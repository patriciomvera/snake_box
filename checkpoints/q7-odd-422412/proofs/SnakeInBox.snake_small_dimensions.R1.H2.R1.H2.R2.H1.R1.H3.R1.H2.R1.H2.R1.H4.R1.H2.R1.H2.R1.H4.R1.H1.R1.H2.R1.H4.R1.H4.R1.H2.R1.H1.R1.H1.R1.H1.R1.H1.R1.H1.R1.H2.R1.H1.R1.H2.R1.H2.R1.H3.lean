import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2576200 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16107044954) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 132504104607919) (lf 16443416725) (lf 3244331)) (node (lf 1812111379) (lf 1515577) (lf 893029) (lf 3424615)) (node (lf 102814874558603) (lf 864795044787683484) (lf 16175194347) (lf 105563317338136)) (node (lf 127005338427527) (lf 58829979623499) (lf 13872528070710125199448) (lf 131953073193006))) (node (node (node (lf 2617434119) (lf 136354877866086) (lf 2617434119) (lf 2617434119)) (lf 92487031319405306755432466) (lf 136903762026649) (lf 3440955)) (node (lf 15944596496403) (lf 136901614297269) (lf 8781695141208057757862) (lf 3457393)) (node (lf 270363) (lf 106115221553312) (lf 132507192074449) (lf 102265050841116)) (node (lf 58827026554891) (lf 13758980237) (lf 16376496348) (lf 105565599039546))) (node (node (lf 614411) (lf 4094074931) (lf 14832803997) (lf 3162443)) (node (lf 3691175955) (lf 1414163272303001642) (lf 9150666052579048063176) (lf 3416479)) (node (lf 10805813393) (lf 1876169) (lf 1666395641519685682) (lf 12482723875)) (node (lf 4094042157) (lf 16174948557) (lf 3285391) (lf 15369502784))) (node (node (lf 647185) (lf 9002857885867424759956) (lf 122060556402848) (lf 3359067)) (node (lf 7969714099905612644488) (lf 35738222026781) (lf 131407411962027) (lf 13087408144)) (node (lf 1482915) (lf 5973286983) (lf 16712114419) (lf 16107462768)) (node (lf 130853629149350) (lf 133604958691475) (lf 3359007) (lf 16107724912)))) (node (node (node (node (lf 1597575) (lf 15436914790) (lf 1597575) (lf 1597575)) (lf 131954281685166) (lf 1540279456575832086) (lf 3457327)) (node (lf 5570256915) (lf 66524816023607) (lf 1941733) (lf 3309929)) (node (lf 102264984453258) (lf 35737953509409) (lf 16040943791) (lf 10201284632)) (node (lf 3288670247) (lf 129206375243915) (lf 136905641238745) (lf 105565330604086))) (node (node (node (lf 11208417415) (lf 133057014022256) (lf 11208417415) (lf 11208417415)) (lf 102816485367955) (lf 136903761928345) (lf 3277117)) (node (lf 117108525703317) (lf 106115288703129) (lf 1908841) (lf 3473779)) (node (lf 1318945) (lf 680003) (lf 132507057856689) (lf 10469720092)) (node (lf 90068884532266470469812234) (lf 15906611405) (lf 134156258083004) (lf 12483076154))) (node (node (lf 11476770955) (lf 4094074901) (lf 14832803997) (lf 3440975)) (node (lf 188423) (lf 103916399648939) (lf 1117024664621449416) (lf 3441023)) (node (lf 12953329817) (lf 1026937276964864194) (lf 134706483585203) (lf 1597475)) (node (lf 3288719403) (lf 14027399313) (lf 3449251) (lf 133053792796736))) (node (node (lf 385031) (lf 1396146674501828646) (lf 1859683) (lf 3490139)) (node (lf 1269787) (lf 35738221912093) (lf 1062978719843958954) (lf 15369109520)) (node (lf 30239724216359) (lf 14027399367) (lf 16443662517) (lf 16644333688)) (node (lf 35737416622121) (lf 5973385299) (lf 3522847) (lf 737358)))) (node (node (node (node (lf 1335443) (lf 16108003440) (lf 1335443) (lf 1335443)) (lf 32439284441139) (lf 1777753) (lf 3309875)) (node (lf 12013707411) (lf 66524816023605) (lf 1612345848116297766) (lf 3441003)) (node (lf 85837127663781805736280076) (lf 11806492703664302850080) (lf 62129722695729) (lf 128653061865496)) (node (lf 3288670217) (lf 6241755211) (lf 136905574121656) (lf 12214550582))) (node (node (lf 110511187370119) (lf 133602945163411) (lf 1558296054712647706) (lf 3506497)) (node (lf 1237015) (lf 864792845495992472) (lf 66528037642313) (lf 3277173)) (node (lf 2214797329) (lf 1728707) (lf 1085498367919390896) (lf 128653330300956)) (node (lf 129205167022219) (lf 1504246261309063238) (lf 8658034801) (lf 131953878499386))) (node (node (lf 13624500363) (lf 12148170901) (lf 14967087265) (lf 3244369)) (node (lf 100615582834823) (lf 846779546229620890) (lf 1630362445917470794) (lf 83572547584016)) (node (lf 417827) (lf 6912860231) (lf 134156727763122) (lf 737315)) (node (lf 97318524510375) (lf 6107603027) (lf 3383707) (lf 737347))) (node (node (lf 1187857) (lf 101717107957927) (lf 106994141370980030466244642) (lf 3318163)) (node (lf 3959644179) (lf 12953559227) (lf 62129722712109) (lf 133050571571216)) (node (lf 56628540203047) (lf 15638077641) (lf 136905641074869) (lf 11677491246)) (node (lf 62125695688721) (lf 7852499029) (lf 3260709) (lf 15704342606)))) (node (node (node (node (lf 73735) (lf 16644874360) (lf 73735) (lf 73735)) (lf 32439284424723) (lf 5973286937) (lf 3522871)) (node (lf 12013756563) (lf 66524279021593) (lf 128108608643239) (lf 3342701)) (node (lf 6936696433977169445004) (lf 106115288670369) (lf 13577312604388730732592) (lf 10469269532)) (node (lf 32438747504683) (lf 7315628109) (lf 16443613405) (lf 128655075131446))) (node (node (lf 109961364447366) (lf 8929043885775664726162) (lf 51133398294557) (lf 3227973)) (node (lf 3691192343) (lf 1531963) (lf 136905372803303) (lf 3424633)) (node (lf 88521223381137) (lf 1679555) (lf 64329148424243) (lf 11677319203)) (node (lf 8633913991695749628042) (lf 62127843434513) (lf 3187075) (lf 13087801408))) (node (node (lf 112160656171146) (lf 16443187381) (lf 14832836817) (lf 3424599)) (node (lf 84628054252200188107210772) (lf 102816283967642) (lf 131407546245347) (lf 95667175669776)) (node (lf 1466531) (lf 109964519030918) (lf 66528306159701) (lf 15436374118)) (node (lf 1071953480082866342) (lf 7718264915) (lf 3178773) (lf 1876163))) (node (node (lf 936845489248239752) (lf 101167352135846) (lf 8929278099347788546210) (lf 3309923)) (node (lf 6107389979) (lf 106115557138589) (lf 132507057873101) (lf 10939990040)) (node (lf 88859811084653856798556166) (lf 15638012041) (lf 70926621122665) (lf 11677769774)) (node (lf 62126769446953) (lf 14832836821) (lf 3211559) (lf 827482))))) (node (node (node (node (node (lf 1138823) (lf 16241279066) (lf 1138823) (lf 1138823)) (lf 132503030849681) (lf 9003002018649834406036) (lf 3309867)) (node (lf 3422740499) (lf 35737953558581) (lf 958565) (lf 3457383)) (node (lf 85772310036618) (lf 1581121) (lf 16175194343) (lf 10201096216)) (node (lf 819750800901554310) (lf 58829979639883) (lf 13872528070710125199416) (lf 133052584837166))) (node (node (node (lf 4764917767) (lf 131957099724906) (lf 4764917767) (lf 4764917767)) (lf 102816619602099) (lf 16711885001) (lf 3473723)) (node (lf 10182981059645284720658) (lf 106115288719513) (lf 1044962122311188646) (lf 3482023)) (node (lf 270359) (lf 869298094524989600) (lf 132507192074417) (lf 105563585773596)) (node (lf 58827831861259) (lf 14832771277) (lf 16376496316) (lf 13087752250))) (node (node (lf 2885902347) (lf 7852171315) (lf 1810637) (lf 3342667)) (node (lf 188435) (lf 1414163272303001626) (lf 1117024664621465828) (lf 3359103)) (node (lf 12953329821) (lf 1745101) (lf 1666395090623021106) (lf 12483584058)) (node (lf 7315267629) (lf 14027432081) (lf 3293443) (lf 126456722931776))) (node (node (lf 5301985297) (lf 1499191) (lf 122060556337312) (lf 3391835)) (node (lf 7969822190145161576596) (lf 33539064504349) (lf 1071986469458690250) (lf 9664315408)) (node (lf 1876149) (lf 7047028807) (lf 136905641320661) (lf 16241279011)) (node (lf 1450033) (lf 116562394103954) (lf 3408159) (lf 16241279043)))) (node (node (node (node (lf 1204363) (lf 15704342629) (lf 1204363) (lf 1204363)) (lf 131953275027600) (lf 188022394601494) (lf 3522863)) (node (lf 82814444134824463330082835) (lf 66524279136297) (lf 2007269) (lf 3342697)) (node (lf 1286173) (lf 11806492703664571351088) (lf 16040911023) (lf 10201374744)) (node (lf 3825541159) (lf 112163810721930) (lf 136905641238713) (lf 12214362166))) (node (node (node (lf 13355901063) (lf 136355548954736) (lf 13355901063) (lf 13355901063)) (lf 133603213615283) (lf 1117012018828214424) (lf 3350935)) (node (lf 117110136316053) (lf 136902151184565) (lf 66528037642343) (lf 3506547)) (node (lf 2214830105) (lf 811075) (lf 132507057660081) (lf 10469810204)) (node (lf 102816082649227) (lf 15906480269) (lf 3129472) (lf 15369453626))) (node (node (lf 13624254603) (lf 7852236853) (lf 14832738461) (lf 3457359)) (node (lf 450583) (lf 103916399648923) (lf 1925227) (lf 3473791)) (node (lf 12953329809) (lf 1630279) (lf 133605898215603) (lf 1597603)) (node (lf 3288719399) (lf 16174948497) (lf 3482023) (lf 136352327729216))) (node (node (lf 647175) (lf 1396146674501828630) (lf 63229100089443) (lf 3539291)) (node (lf 3959660571) (lf 11658617006051033448476) (lf 1071985919098699946) (lf 126453501706256)) (node (lf 56628003282983) (lf 14564270279) (lf 134706483601589) (lf 100067235512366)) (node (lf 62125695688745) (lf 6241820755) (lf 3178789) (lf 827470)))) (node (node (node (node (lf 1597587) (lf 16241279077) (lf 1597587) (lf 1597587)) (lf 63225610018867) (lf 8120901717) (lf 3408183)) (node (lf 10403111059) (lf 35737953443865) (lf 1612345848116068390) (lf 3457387)) (node (lf 121506840682651) (lf 106115557171377) (lf 70926084186193) (lf 131951596797976)) (node (lf 7046832169) (lf 7315497035) (lf 136905573990584) (lf 12214640694))) (node (node (lf 110511187435657) (lf 133603213598867) (lf 1558296054712582170) (lf 3522881)) (node (lf 1677910035) (lf 1116998273120780468) (lf 66528037642281) (lf 3342709)) (node (lf 4362346521) (lf 1859779) (lf 1085498367650955440) (lf 131951865233436)) (node (lf 837765199679471754) (lf 1712209) (lf 8658034753) (lf 133053390143546))) (node (node (lf 42333143965709) (lf 16443154611) (lf 14967054545) (lf 3342675)) (node (lf 83573018345606) (lf 103366643826858) (lf 1630362445917470762) (lf 85771570872336)) (node (lf 811043) (lf 5302181895) (lf 1099011914909499570) (lf 1335386)) (node (lf 131403519221931) (lf 7718215763) (lf 3162383) (lf 1597530))) (node (node (lf 114910844559497) (lf 101717107957911) (lf 133606435250403) (lf 3514795)) (node (lf 6107127827) (lf 103916399665309) (lf 13429720636300764741676) (lf 136349106503696)) (node (lf 56628003266567) (lf 14027399305) (lf 16443416757) (lf 13087653934)) (node (lf 35737416605713) (lf 14564368595) (lf 3309861) (lf 16107044942)))) (node (node (node (node (lf 188423) (lf 128658296356966) (lf 188423) (lf 188423)) (lf 63225878470707) (lf 8120901657) (lf 3211577)) (node (lf 14161240211) (lf 94300641436780481642561560) (lf 131407143526567) (lf 3285391)) (node (lf 8117414157133615939732) (lf 106115490054320) (lf 13577380161132188794928) (lf 10940022812)) (node (lf 58827026571307) (lf 14027432139) (lf 16443613373) (lf 131953610063926))) (node (node (lf 1138699) (lf 8929061900174174208146) (lf 51133398229021) (lf 3293509)) (node (lf 204823) (lf 33539064487979) (lf 132506789404873) (lf 3449251)) (node (lf 106113677893785) (lf 1745091) (lf 63228563054643) (lf 11678277678)) (node (lf 3288703019) (lf 62127843418129) (lf 3195139) (lf 12885540928))) (node (node (lf 139275) (lf 12685058197) (lf 14832836769) (lf 3473751)) (node (lf 84628054252200188107210760) (lf 1548349) (lf 131407546245291) (lf 100065222246416)) (node (lf 1859747) (lf 126457193447558) (lf 66528306159669) (lf 15704342563)) (node (lf 1071953480082866342) (lf 6107586579) (lf 3375385) (lf 15436636262))) (node (node (lf 936845490254913676) (lf 101167352135830) (lf 1876069) (lf 3342691)) (node (lf 50031738707987) (lf 12953559221) (lf 15906726093) (lf 95667712540696)) (node (lf 88859811120682653817520134) (lf 8560262142083443769480) (lf 66528306077753) (lf 15369355310)) (node (lf 62126769446929) (lf 16443449557) (lf 3309863) (lf 1876058))))) (node (node (node (node (node (lf 1204359) (lf 16643981402) (lf 1204359) (lf 1204359)) (lf 132504104607889) (lf 5973368855) (lf 3326251)) (node (lf 5570224147) (lf 35737953558569) (lf 1876195) (lf 3506535)) (node (lf 102265051635858) (lf 35738222010417) (lf 16175194287) (lf 13087473688)) (node (lf 1035923583015338118) (lf 50033081278475) (lf 13872528070710125068344) (lf 136351119769646))) (node (node (node (lf 4765048839) (lf 133056611369066) (lf 4765048839) (lf 4765048839)) (lf 100617462112403) (lf 14564270233) (lf 3506491)) (node (lf 99516071190675) (lf 136902151184567) (lf 1071984270166769830) (lf 3391859)) (node (lf 221207) (lf 581699) (lf 132507191877809) (lf 13087506460)) (node (lf 90067113590792198824411146) (lf 15906513101) (lf 16376365244) (lf 12482887738))) (node (node (lf 5033517067) (lf 4094107701) (lf 14832738461) (lf 3359055)) (node (lf 3691175955) (lf 1414163272302936090) (lf 1080992019110461640) (lf 3383707)) (node (lf 106113677861009) (lf 1876173) (lf 134706483716307) (lf 12885426211)) (node (lf 7315365933) (lf 132505178579089) (lf 3326211) (lf 128655746220096))) (node (node (lf 385035) (lf 31339772796967) (lf 122060287901856) (lf 3440987)) (node (lf 7969822190145161576584) (lf 33539064438813) (lf 1071986469458690218) (lf 9664413712)) (node (lf 15302295714) (lf 5973352521) (lf 136905641320629) (lf 16241680498)) (node (lf 35737416622125) (lf 133055068520594) (lf 3440927) (lf 16241942642)))) (node (node (node (node (lf 1335435) (lf 15705350250) (lf 1335435) (lf 1335435)) (lf 131954281685136) (lf 188022394503190) (lf 3211569)) (node (lf 10134659219) (lf 66524279136281) (lf 1892455) (lf 3359083)) (node (lf 51131384602653) (lf 11806492703664571351072) (lf 1974385) (lf 15369175064)) (node (lf 7046766631) (lf 1679437) (lf 136905641107641) (lf 13087719478))) (node (node (node (lf 13356032135) (lf 136355683172466) (lf 13356032135) (lf 13356032135)) (lf 102816619585683) (lf 51133398278219) (lf 3375425)) (node (lf 954848893111279762) (lf 136901614280857) (lf 62129454243881) (lf 3539315)) (node (lf 2214830097) (lf 1630403) (lf 1085498367919587536) (lf 15369207836)) (node (lf 129205167055019) (lf 5436465223) (lf 1958111) (lf 126456320278586))) (node (node (lf 11476885643) (lf 12416622771) (lf 14967087321) (lf 3490127)) (node (lf 3691175943) (lf 103916399583387) (lf 59930564976683) (lf 3506559)) (node (lf 319523) (lf 5302198343) (lf 134156727894226) (lf 639011)) (node (lf 3154468903) (lf 1080978823225868432) (lf 3514795) (lf 639043))) (node (node (lf 647215) (lf 1396146674501730326) (lf 106993846205060452603936802) (lf 3178845)) (node (lf 6107144219) (lf 106115557187765) (lf 1941613) (lf 128652524994576)) (node (lf 56628540153895) (lf 15638012103) (lf 16712114389) (lf 102266258800686)) (node (lf 35737416622097) (lf 7852433491) (lf 3195173) (lf 1876046)))) (node (node (node (node (lf 873787397950750854) (lf 16242221170) (lf 873787397950750854) (lf 873787397950750854)) (lf 63225878454323) (lf 5973385241) (lf 3424567)) (node (lf 12013723795) (lf 66524816023593) (lf 1612345298024710182) (lf 3178861)) (node (lf 121506572230805) (lf 106115557171361) (lf 13577380161132188991568) (lf 133051108442136)) (node (lf 7046897705) (lf 6241787981) (lf 136904768684216) (lf 15369420854))) (node (node (lf 83572548509830) (lf 6863008549520194945170) (lf 1558295504352788506) (lf 3547567)) (node (lf 1677910035) (lf 1116994424628740248) (lf 108807751456828358694338600) (lf 3252619)) (node (lf 4362346513) (lf 11953940565911115726914) (lf 1085497268139327664) (lf 133051376877596)) (node (lf 1053937981793255562) (lf 62127843434573) (lf 8657969217) (lf 136351925076026))) (node (node (lf 112710479126669) (lf 12685090997) (lf 14967054497) (lf 3359063)) (node (lf 100065692762246) (lf 103366643826842) (lf 1630362445917274154) (lf 9663963152)) (node (lf 1368227) (lf 6912794631) (lf 133605831098546) (lf 1876131)) (node (lf 131403519221927) (lf 63228026200147) (lf 3244303) (lf 1876035))) (node (node (lf 792721505079361672) (lf 101717107859607) (lf 8634112179769926238370) (lf 3162467)) (node (lf 3959644171) (lf 12685107381) (lf 13429734148748914294828) (lf 85772107743256)) (node (lf 56628540137479) (lf 15638143177) (lf 9150688575524852891828) (lf 11677581358)) (node (lf 62126769446957) (lf 14832804051) (lf 3326245) (lf 16241279054)))) (node (node (node (node (lf 319495) (lf 131956831289446) (lf 319495) (lf 319495)) (lf 63225610002451) (lf 16711885013) (lf 3309881)) (node (lf 14161436819) (lf 106115288719541) (lf 1071984270166999238) (lf 3375473)) (node (lf 8117414157133615939724) (lf 106115490054304) (lf 13577380161131920359472) (lf 95667980976156)) (node (lf 58827831877675) (lf 14832738507) (lf 16443482301) (lf 133053121708086))) (node (node (lf 221195) (lf 1482805) (lf 1567303803253391388) (lf 3342661)) (node (lf 1677910023) (lf 33539064487963) (lf 136904835915977) (lf 3187075)) (node (lf 10805813401) (lf 1679561) (lf 1666395641519816786) (lf 12214255651)) (node (lf 4094009387) (lf 62127843385361) (lf 3227907) (lf 12885639232))) (node (node (lf 139271) (lf 16443220149) (lf 14832771233) (lf 3490135)) (node (lf 119309428007061) (lf 35738222026805) (lf 130307900334283) (lf 102264245534736)) (node (lf 368681) (lf 1646665) (lf 13724904574675183108148) (lf 15704809578)) (node (lf 130853696299178) (lf 63228026183699) (lf 3490073) (lf 15705071722))) (node (node (lf 936845490254913672) (lf 101167352037526) (lf 827491) (lf 3359079)) (node (lf 50031738707979) (lf 12953559197) (lf 16175177933) (lf 100065759117336)) (node (lf 100617059360903) (lf 1663051) (lf 66528305946681) (lf 126455514972206)) (node (lf 91882494582086001678942224) (lf 16443482325) (lf 3326247) (lf 15435874394))))) (node (node (node (node (node (lf 1335431) (lf 15435874405) (lf 1335431) (lf 1335431)) (lf 105564995960976) (lf 188022394601542) (lf 3408175)) (node (lf 3422773267) (lf 35737953558553) (lf 1908965) (lf 3228009)) (node (lf 102265051635850) (lf 35738222010401) (lf 16040943847) (lf 10201186328)) (node (lf 1035927981061849222) (lf 99740291179273090748661770) (lf 13872528070709319761976) (lf 102266795671606))) (node (node (node (lf 10134560903) (lf 136355146301546) (lf 10134560903) (lf 10134560903)) (lf 133602945179827) (lf 16711884953) (lf 3522875)) (node (lf 99516339658901) (lf 136901614297241) (lf 1071983720075411622) (lf 3424627)) (node (lf 157232310468630) (lf 614467) (lf 132507057856721) (lf 10469621788)) (node (lf 90068884478223274941366282) (lf 14027432077) (lf 15839494332) (lf 12482986042))) (node (node (lf 10403029131) (lf 7852204085) (lf 1810589) (lf 3408207)) (node (lf 3691175943) (lf 1414162721943142426) (lf 1117020816129425608) (lf 3408255)) (node (lf 10805780625) (lf 1876181) (lf 134706483716275) (lf 12886237248)) (node (lf 1433647) (lf 16174948553) (lf 3350935) (lf 131954281152576))) (node (node (lf 647179) (lf 31339772698647) (lf 120960776274080) (lf 3473755)) (node (lf 7969822190145161560200) (lf 35738221977629) (lf 1071986469458493610) (lf 9664503824)) (node (lf 1368103) (lf 7047094345) (lf 16443662549) (lf 16643981347)) (node (lf 62125695688749) (lf 1744981) (lf 3490079) (lf 16644595832)))) (node (node (node (node (lf 1597579) (lf 16107044965) (lf 1597579) (lf 1597579)) (lf 1466419) (lf 188021991850006) (lf 3277107)) (node (lf 10403094675) (lf 35737953542169) (lf 1612345848116297798) (lf 3391851)) (node (lf 85837127537679366701088780) (lf 11806492703664571285536) (lf 62129722695761) (lf 126454038577176)) (node (lf 3825606697) (lf 5436448843) (lf 136905574121688) (lf 12214452278))) (node (node (lf 84122371432583) (lf 133603213631667) (lf 1558296054712647754) (lf 3440961)) (node (lf 954862087519248530) (lf 136902151184537) (lf 66527500754985) (lf 3178869)) (node (lf 4362346525) (lf 1663171) (lf 1085498367919587504) (lf 126454307012636)) (node (lf 129204361715851) (lf 5302214727) (lf 1949918) (lf 128655343566906))) (node (node (lf 13624369291) (lf 12685058227) (lf 14967087313) (lf 3178833)) (node (lf 100615582834835) (lf 102816351084699) (lf 58830516477995) (lf 3539327)) (node (lf 352291) (lf 6912811079) (lf 134156727894194) (lf 1335374)) (node (lf 1360113478899417126) (lf 1728595) (lf 3547567) (lf 1597518))) (node (node (lf 9961593105863934033926) (lf 1396146124410372118) (lf 106994141352965631956762658) (lf 3244381)) (node (lf 50031738724379) (lf 106115557187741) (lf 62129722712141) (lf 131951059927056)) (node (lf 30239724199943) (lf 14564335817) (lf 16712114357) (lf 105564793733166)) (node (lf 62126769446959) (lf 6241853525) (lf 3227941) (lf 15435874382)))) (node (node (node (node (lf 1105927) (lf 16643981413) (lf 1105927) (lf 1105927)) (lf 63225475784723) (lf 8120901705) (lf 3506487)) (node (lf 14161207443) (lf 66524816023577) (lf 131407277777123) (lf 3244397)) (node (lf 121508719730837) (lf 106115557105825) (lf 13577380161132188991536) (lf 136349643374616)) (node (lf 1400875) (lf 7315529805) (lf 1121530463204868280) (lf 126456051843126))) (node (node (lf 109960827576454) (lf 8929061901273753084066) (lf 1810525) (lf 3178821)) (node (lf 1677910023) (lf 1116998273120764056) (lf 108807751488355205353373736) (lf 3375481)) (node (lf 35736342732817) (lf 1646787) (lf 1990771) (lf 136349911810076)) (node (lf 1053944578863022218) (lf 62127843434569) (lf 3162371) (lf 12885450816))) (node (node (lf 112159850864778) (lf 12416622741) (lf 14966988961) (lf 3408215)) (node (lf 1253401) (lf 103366643761306) (lf 1630361895557480490) (lf 10939924496)) (node (lf 1400995) (lf 98531217785703672605851654) (lf 2007157) (lf 15435874339)) (node (lf 96768768688294) (lf 63227623530515) (lf 3424531) (lf 1597541))) (node (node (lf 936836693155217544) (lf 100617327796375) (lf 8929260084949279064226) (lf 3260771)) (node (lf 6107127819) (lf 12685107357) (lf 16175177963) (lf 10200834072)) (node (lf 88858040197222780681601030) (lf 14564270217) (lf 2039929) (lf 11677679662)) (node (lf 35737416572945) (lf 16443416787) (lf 3162407) (lf 16643981390)))) (node (node (node (node (lf 581639) (lf 133056342933606) (lf 581639) (lf 581639)) (lf 63225878437907) (lf 14564368537) (lf 3391803)) (node (lf 7748434236364146507923) (lf 101717107974297) (lf 1071984270166999206) (lf 3441009)) (node (lf 8117414157133615890572) (lf 106115489988768) (lf 132507192107217) (lf 100066027552796)) (node (lf 58827831894059) (lf 15906480331) (lf 15906611389) (lf 136351656640566))) (node (node (lf 352267) (lf 3825639475) (lf 1810645) (lf 3162439)) (node (lf 3691192343) (lf 32439015923739) (lf 136905372803273) (lf 3219847)) (node (lf 106113677893777) (lf 1745097) (lf 1666395641519816754) (lf 12215148598)) (node (lf 7315234859) (lf 12396576851988690042896) (lf 3260675) (lf 12885729344))) (node (node (lf 385041) (lf 16443154581) (lf 122060556402896) (lf 3539287)) (node (lf 6789122479188201341064) (lf 35738222026797) (lf 130307900334251) (lf 105562780467216)) (node (lf 10773348927599370633250) (lf 5436416071) (lf 13724918087123332661300) (lf 16107044899)) (node (lf 130853696299174) (lf 102158438020455122562727954) (lf 3490077) (lf 16107044931))) (node (node (lf 1204243) (lf 100617260679318) (lf 860261) (lf 3408231)) (node (lf 102814874558611) (lf 12685058205) (lf 1080994218402152652) (lf 102264782405656)) (node (lf 127005875364007) (lf 50033081294923) (lf 66527500640313) (lf 128654538260526)) (node (lf 106114751783057) (lf 14832803989) (lf 3162411) (lf 15704342618))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1dba417c48109e5 0x1b7a418c1f103f6 0x20c641886d903de 0x20ce0a681530921) (w 0x19f241ac36f0691 0x1b142f0467d8d8a 0x20de093862d0bc3 0x49a41cc6c50c59)) (q (w 0x173c319483b81f2 0x20f607482d48c67 0x18bc35cc6bb0d71 0x1a7e35d869e8c5f) (w 0x160241fc4730939 0x3e43d648418956 0x1b0c2d548438ffa 0x1b1436145d18ba2))) (q (q (w 0x18ec33885f2908b 0x1a0a423c33502be 0x212e24a88498b96 0x16ac422c8450d6d) (w 0x138a427c841109b 0x9ea428c32f0666 0xe6c41a48538502 0x1b0c362869c90ab)) (q (w 0x17a242bc5ab0a3a 0x1ad434b48598b9e 0x13ce0af84f30bde 0x73a42dc1ad03c1) (w 0x5f413e485d82e2 0x7bc188485f81a2 0x218e36685aa90c3 0x21962d585cf0d9d)))) (q (q (q (w 0xb8439948678bd2 0xc34170872890d3 0x21b62bf851c90d7 0x21be0ac82330029) (w 0x145a438c28904d1 0x20f20f5c1eb0966 0x93411a44b385b6 0x21ce27b852c907b)) (q (w 0x19bc43ac6b50c71 0x5fc24f4877866a 0x21ee27b84e290f3 0x1e8243ec2a902c9) (w 0x163a43fc2fd05ee 0xbdc16a4881897e 0x2216351864a9107 0x206415784270b2d))) (q (q (w 0x11922cbc4870916 0x19cc3264887878e 0x17262e486149113 0x189230ac6c50cc1) (w 0x1b0430f46618b9a 0x19a2445c5e30c3f 0x1d4c00a46618cc2 0x1d1c00a47538fa6)) (q (w 0x1d0c00a47478f72 0x1b242d547438f46 0x21964328618911b 0x223e221843f0691) (w 0x412304c5cb0c11 0x52082c1070016 0x173430b41078eaa 0x22462f3826d0eab))))) (q (q (q (q (w 0x224e244848b0b41 0x179444ac6bb0cb1 0x1b1432a4897881a 0x179244dc6b71133) (w 0xe942d0489d8b92 0x179c3aa826e913f 0x1cfc00a48a18436 0x173c305473f8f1a)) (q (w 0x228e44a86488c17 0x179a452c17f04fd 0x20e432a45cd8b9a 0x186c35f85ec914f) (w 0x1704307461b82be 0xcd22e0c5f10442 0x564169460f8c6e 0x122c2d148a982ae))) (q (q (w 0x22a443e88ab8912 0x57c2e385f49153 0x17d62b085928b8f 0xb52456c48b0a9d) (w 0x13416948af85e2 0x80418d48b185aa 0x22d630f86129167 0x139245bc5610a9d)) (q (w 0x5fc0ef48b988e6 0x22f636086629177 0xf0422f48bf8cae 0x15b425f888f0692) (w 0x223a460c5930b2a 0x230e1e387cf0fda 0x1f2a462c5610b1d 0x592463c5b10b6a)))) (q (q (q (w 0x9e2464c59304ba 0x165c464815502b2 0x52418e8577084e 0x45c05745978546) (w 0x23408bc25b07fe 0x5fc28584a49193 0x23360bf81e09197 0x233e40f83d90ff9)) (q (w 0x16ac18788390d85 0x1eb4170872e9073 0x1cd417087b291a3 0x1ef41ec87c891a7) (w 0x235e255849291ab 0x236639d87730029 0x23c1ff8115015d 0x1f3c3a78014822b))) (q (q (w 0x94612880ae8e9f 0x236e242848b0a99 0x131a46ec1550309 0x237e298852f06e2) (w 0xb4a366c6730d99 0x1642470c2ed0446 0x9ea471c4870916 0x14ca472c0cf045a)) (q (w 0x1a82473c36f06ea 0x1b1434645cb8b96 0x23a60f683108d1b 0x1ff2475c6bb0d4d) (w 0x184a476c79102e2 0x23c635288ef8d82 0x23ce126825505a9 0x16da47ac62d0619)))))) (q (q (q (q (q (w 0x42f588f78d7a 0x66c0d088f982be 0x68616d82d48337 0x19fa47dc6c10d49) (w 0x233fc6a50d82 0x181a2dbc5b90b6e 0xa2438b45b98d82 0x67c3c24607850e)) (q (w 0xa243b748fd8f6a 0x173c31348ff8ed6 0x189e0b884948b9f 0x11de0ad848508ed) (w 0x13e026804f09d5 0x782480c4f709c9 0x1692481c167032e 0x241e2ab890585b6))) (q (q (w 0x168245ac8b504d1 0xa243f3490989ee 0xfec2ba490b8f72 0x16e62dc86a4921b) (w 0x188c352c6a30d25 0x169c12e85a0921f 0x244e10d82c29223 0x67c26a890f0589)) (q (w 0x1a3e360868e921f 0x1a42295c52b09fd 0x14f426886a70d76 0x1a9e2e782c08d23) (w 0x123a48ac4bb0a59 0x1af432049178952 0x246625485868c83 0x146a48dc2f10b49)))) (q (q (q (w 0x7b4377491d83c6 0x71c0f7891f8f02 0x247e418891e9243 0x1b7a491c28d0f95) (w 0x1aec340492580c6 0x24a61fc8348924f 0x14b2495c0630f75 0xfec1a4492d898e)) (q (w 0x24c62118348925f 0x1f12477c8ef0cc5 0x106c2c2493389ce 0x1f0c23587c4926b) (w 0x24e6262858e926f 0x135249dc1af03c1 0x237413f493d8d4a 0x1c1437c8014927f))) (q (q (w 0x25060f183208df3 0x250e1908255063d 0xcd400088f70c6d 0x8d4127831c8c6f) (w 0x142423a483d907a 0x86447c48f78a16 0xad418e49458422 0x25261e38348928f)) (q (w 0x9fa4a5c4690a9d 0xe8c230494d845e 0xcf41a1842b08ca 0xfec27f85a0929f) (w 0xa0413c49518692 0x118c42a846092a7 0x255611782d890ab 0x255e231836f08c1))))) (q (q (q (q (w 0x16824acc2db0b4d 0x147c1a4895b87f6 0x173c161495d8782 0x11d6242847492bf) (w 0x15324b0c36b06b1 0x17040af496387fa 0x22e628388b88b83 0x15524b2c0bb024d)) (q (w 0x89413d4967845e 0x25ae36085e292d3 0x25b60a583c308c5 0x21162d588450b09) (w 0x10bc4b7c8bd0d8d 0x23bc13549718b56 0x23be1ec821b0862 0x25ce1bf83850c6d))) (q (q (w 0x25d61b883690949 0xb124bbc4730a99 0x222e07589651116 0x25e62c9825502c9) (w 0x117c23081410799 0x150a4bdc343067e 0x160215fc4d7057e 0x198a4bec4a90aae)) (q (w 0x10cc41d896b92d6 0x21d4328497f81f2 0x215243ac3bf066a 0xf4431b48558b5a) (w 0x1b2c2d5498187b6 0x1a0c4c2c6a31307 0x109420f83488d07 0x78c2548532930f)))) (q (q (q (w 0x262614b83110b0e 0x2522498c41d1261 0x3b421949498782 0x199a4c6c3831317) (w 0xb4a349c6930d46 0x49a4c7c25304ba 0x4b437a499181d6 0x19cc35549938da2)) (q (w 0x190a4cac6690a7a 0x41c385c50c56 0x2666117854e932f 0x15342aa825302c9) (w 0xd6419f83e31337 0x15ac0b2499d88e6 0x26861138164933f 0x268e1a4899f0a9e))) (q (q (w 0xcfc4cd877307c5 0x1cec25381831346 0x11cc2d687730ef6 0x1cec2758389133a) (w 0x11cc2d687730ef6 0x15ac11a43898016 0xe242a685550362 0xe26005873b08e6)) (q (w 0x9aa2b5c20f0aa1 0x1d5432e486590ca 0x38c05581648eab 0x1b62055c41f028e) (w 0x9342a8499b80c2 0x21f643e82b304b2 0x161413585570ad5 0x1b1433986b70c2e))))))) (q (q (q (q (q (q (w 0x106c20686550cba 0xe243be80b906a2 0x15ae3b586fb051a 0x266a4cec867024d) (w 0x21f405549a3828e 0xee429987808157 0x266a43ec5ad0766 0x1dd43bd873b0156)) (q (w 0x227644e826a8157 0x15dc00580d50155 0x592055c7750ad6 0x9aa2b5c593049a) (w 0x123c25485910502 0x197433986170d0a 0x2696107876b081a 0x269421080bf0df5))) (q (q (w 0x11a42b5841106a2 0x1cec2b1854d0aa2 0x26963be876b0ef6 0x269e2d884f70f01) (w 0x1dd44d287850156 0x225c09340ab8712 0x10ca44bc0cb0713 0x26044b983b1072a)) (q (w 0x1ac20b83db134b 0x25524d4c40d081e 0x267c2a641b18362 0x1dec39d89ab88e6) (w 0x1544498856a935b 0x1dec39d89af8ac6 0x5da4d8c7730686 0x11c42478495095e)))) (q (q (q (w 0x170c33886790bf6 0x49c06480c30002 0x18d435d85e90d02 0x16ac07c86cf0d92) (w 0x1de439c87710eee 0x1db401d84cb0a6e 0x17a63c2877506a2 0x196432581231351)) (q (w 0x1b0435d86a30cc6 0x3e436386c90d96 0x1e142f487770b56 0x1db43ba83511362) (w 0x1de439c87710362 0x1df4131803b07ce 0x15420d8c0ab135a 0x17ea2f4c22f133e))) (q (q (w 0x6340bb85c30ce2 0x30c24a848f0002 0x1aec41d86810192 0x16ac33986c90bce) (w 0x1ddc2f4876d10c6 0x1dec39d87390ee2 0x13ac23482630076 0x1dd41a885ad009a)) (q (w 0x1b6201dc9ad0efa 0x179e03084670796 0x12ac20687810822 0x1aec340848f0246) (w 0x110433986c90cba 0x17a408288630b56 0x26c43c2803b0252 0x13ac234877506a2))))) (q (q (q (q (w 0x1dec39d81b1009a 0x2ac4d6877d0b5a 0x269c4d787848077 0x1dec39d803b0157) (w 0x16aa01dc3430ee6 0x159c2a641b18d8e 0xee01d84dd0bd3 0x13762d586cd0cb9)) (q (w 0x26a61a886cd881a 0x108437d80bf0eea 0x11cc2b5877d0822 0x1dec2b1854d0aa2) (w 0x137c16c456b8e76 0x20ea4d6c86f0aaa 0x105c4d249af90ce 0x1034207806700d6))) (q (q (w 0x1a8c33186590c96 0x1b2436586c10d76 0x16ac06580f90d8e 0x1db43ba83510eee) (w 0x1de439c8771135a 0x1dcc00a807f07ce 0x198e3be87850e76 0x198c04c85670aa1)) (q (w 0x1cec3b9803b002a 0x21bc0d9456b8ad6 0x198e2d6855509d6 0x1dcc3bd873b0155) (w 0x197420640ab8686 0x218c37d86730836 0x8c404f80b1019e 0x27e39d8773002a)))) (q (q (q (w 0xd4404f8093127d 0x158c20087850eea 0x15ac3b582310aa2 0x198c239877d0156) (w 0x1cec3b9803b002a 0x27c3b9838a813f 0x1c7201dc03b0686 0x18f419a409f85ee)) (q (w 0x1dec39d899e8463 0x18f606586cc8ad7 0x1cec2b589a10aa1 0x110402c46638ef6) (w 0x51c017807708ce 0xec41d980610db2 0x106c1ed86fb12e6 0x10342078411082e))) (q (q (w 0x218c339864d0cba 0x1ddc331876b0196 0x26c43c2877506a2 0xd0c3bc87390ee2) (w 0xec00b800307ce 0x15ac2a6403b8efa 0x1936016849e8ad7 0x1cec4d580ab0075)) (q (w 0x1a0c247403b8ef6 0x198e3c084ab0157 0x16ba341c5270b1d 0x1a8e2a684d989b2) (w 0xf3232ec6730cb9 0x140422f8461028e 0x1b1e0a384648d83 0x1b2e3ba89a308c1)))))) (q (q (q (q (q (w 0xb1c366c5cf0d9d 0x18d430c499f8b56 0x2fc14688648c33 0x1b2e36586fa8c6b) (w 0x266a2a3c5470ad5 0x13642aa456b8796 0xec351803b0a8e 0x13660a4831c8077)) (q (w 0x49c1d9812908c5 0x1aec34e85e50a2a 0x151e32a86590d8a 0x1956208841b0d95) (w 0x1a82351c61904dd 0x2372350c515130a 0x1b2e13c827b0052 0x1dcc01d84fb0691))) (q (q (w 0xfdc49c403b8ef6 0x269628085ae9343 0x117a4d5c0cb024d 0x26824d6c3a9074a) (w 0x13ec4d0c3491262 0x1dec3b9803b1363 0xfd4341845e9367 0x13e41a4893107ee)) (q (w 0xec3b9877b1366 0x213642685869367 0x19641dc869f0a31 0x51c20386d91062) (w 0x104421583510292 0x13b4231845f0eea 0x1e14255803b079e 0x14661d283a90686)))) (q (q (q (w 0x20c414b81470df5 0x1a7435b85170b0e 0x14643c046598ede 0x101a28cc77d1366) (w 0x106c05d80ed0a8e 0x1dd437d871d06a2 0x1e0425586c112f6 0x16bc3bd87730692)) (q (w 0xd241f983f50eee 0x13b43b9877b0a32 0x1e144d3803b079e 0x14664d2877d1366) (w 0x1b622a3c4ab091d 0xecc43e8467028e 0x145c0f1869f8eea 0xc5c10446c18a2a))) (q (q (w 0xec41d9869f08ce 0x1b0434e86c50c8a 0x32406186fb12e6 0x101c20784170836) (w 0x130425585a509ba 0xfcc1fb83f50f0a 0x13ec1a489a107ce 0x1dec3bc87390ee2)) (q (w 0xec1e784ed0ee6 0x1dd41a887770f02 0x1e12260c77d0a32 0x1dec26089a71362) (w 0x102a260c03b0ee6 0x13dc2604519912a 0x191604b827a8983 0x13aa34fc5070b5d))))) (q (q (q (q (w 0x89c2a746c18366 0x25e42d2487d8aca 0x15841a483f307ea 0x18e419a497989f6) (w 0x1dcc4bc803a8c73 0xd624bcc73b0ef6 0x25ee24e849f005a 0x25ea4d3c4c90939)) (q (w 0x141c4bc87730992 0x25e63bd84c108e6 0x1b024d8c4b90b1d 0x60c25346c18716) (w 0x8ac360800306b2 0x141c2398165044e 0x13e41a483f70a9e 0x1dcc3bd873b12f2))) (q (q (w 0xee26084730076 0x139a260c5610b41 0x3e416344f986fa 0x25e6153827c8d83) (w 0x1dcc3bd888f0981 0x26d622184c09367 0x117c4dbc3c31335 0x26ee234848e9373)) (q (w 0x10344dec0bb0df5 0x270607c8432937f 0x1dcc1a4803b1369 0x18ec19a49b58ef6) (w 0x2716234854c9387 0x1a04420848f0aae 0x1b2436286bb0d6e 0x16ac25585b10d86)))) (q (q (q (w 0x11c405546818b62 0xcd431d86710cf2 0xd4434084170826 0x1de439c87710eea) (w 0x16c41c684cb0a6e 0x1df43c087850956 0x1dec3b98349136a 0x12540c684b68157)) (q (w 0xf04496418d891e 0x168c1278164866b 0xc7231dc5610aa2 0x1cec31d468188aa) (w 0x1db231dc77b0076 0x27e07c80ed013e 0xf14361c99b0ee9 0xd2401d863b125a))) (q (q (w 0x2ac280877b0ee6 0xf16187876e8157 0x16aa31dc6730cd1 0x32c13546698d9a) (w 0x1df442787808d8b 0x1df41a886628d93 0x138c028838a8cc7 0x19a416146cd89ca)) (q (w 0x1df42a387808cd3 0x271e21f85a0936b 0xec05589c98ace 0x272e16d831a8157) (w 0x10c2325c9850c95 0x3bc4b7c5ab12de 0x118c1fc8464930b 0x273e17782d4939b)))))))) (q (q (q (q (q (q (q (w 0xec24e8c88f0b41 0x1dec0b249d386a2 0x11cc2aa854d04a6 0x14b2055c73b0156) (w 0x59c24849d58972 0x1dec2a289d093af 0x2766055803b0ee6 0x117c4edc4110d91)) (q (w 0xfdc3c283490736 0x223c4e884c10aae 0xec3b9877b09d2 0x276428085ad0156) (w 0x6160c2827e93b3 0x101a4eec9b70ee9 0x23fc32a85871136 0x25c0d9818505e2))) (q (q (w 0xf8c25580050016 0x13041fb85490f0a 0x276444789d10b4e 0x1dcc3bd873b06a2) (w 0x1df405583cf0076 0x1dd428087810b5a 0x1dbc0a586d8830b 0xa1c188454980c2)) (q (w 0x9ec01482788cab 0x26cc2d887848e77 0x14043c081851137 0xa942c941858076) (w 0x11de199847691ff 0x11d2048c09104a1 0x56411d425182b6 0x60e0aa81828477)))) (q (q (q (w 0x15d21f1c33107c5 0x56c23c44758916 0xd6e196835a88f3 0x8e21acc32d06b1) (w 0x55c0d9423982b2 0x6de0ab81b68367 0xe2a0dac1570369 0xcc41f2438b865e)) (q (w 0x61e0aa818687cb 0x8d211bc159046d 0x55c0dc423582b2 0x13fe24484fe8373) (w 0x1312261c4870985 0x121c2644575890e 0x131e24384c68993 0x243248fc303123d))) (q (q (w 0x56c47b490d8916 0x2586196896091ef 0x21020d3c14f034d 0x120c2ae48418b62) (w 0xe1e19383868abb 0x12d20d4c14f0351 0x11fc25b44b588fe 0x157e241855e896f)) (q (w 0x5da110c1510441 0x120427a4177829a 0xf7e19483de89eb 0x5ea0d2c14f0349) (w 0x5340bc417b829a 0xd5e192835682f3 0x11b2237c15308dd 0x54c238446d82a6))))) (q (q (q (q (w 0x14ae244852a88e3 0x20f20f5c5b103d5 0xcbc42a483d82b2 0x26ce0ab816490ab) (w 0x66a4cbc327132d 0xc9c4b9419b829e 0x257622c895c92e7 0x23024c0c3291301)) (q (w 0x4c441d48c191c6 0x170e2e1800093b3 0x22e2c5c50001 0x16f400045bb8b76) (w 0x62df80008b7b 0x57a045c5d70115 0x17b40af45bf8bd6 0x17ae2f7815e8baf))) (q (q (w 0x57a2f6c5f102bd 0x1b3c2d5415f8be6 0x22e35d808a8b57 0x177a2eec6730bb9) (w 0x1af433a45df8ce6 0x17c635e863e8bdf 0x17da2e9c6bd0ba5 0x1af42ff45f38d7a)) (q (w 0x16ee35f85ba8bef 0x1a1a2ebc6bf0bad 0x1ad42de45ff8d6a 0x17ae35a85ea8b7b) (w 0x19da31cc6b50c71 0x1a6c000463f8d36 0x17b634d85ec8003 0x270a2e1c6710b85)))) (q (q (q (w 0x18ac2fe46718ce2 0x181631586048bfb 0x522e2c62b0b89 0x58400a415582aa) (w 0x56e0ad801482c3 0x520abc1570029 0x1d6400a415982b2 0x19ce3b280148c57)) (q (w 0x5233ac7610029 0x1da400a46778e36 0x1a6e3ae80148d0f 0x59200ac6d70029) (w 0x340b24007800e 0x460088164801b 0x11ba0b2c74b02c9 0xcac236446f8656))) (q (q (w 0x11c6195847088db 0x11b2237c47d08dd 0x11f4238446d88fa 0x41e3ec810688e3) (w 0x11e235ac33304a1 0x121447b4479890a 0x56e199815a8d77 0x14aa0b2c7d902c9)) (q (w 0x1f6c315452b874a 0x19ce3f286728c57 0x19da33ac7e10ce9 0x1f9c34346778e4a) (w 0x1a6e3ee869a8d0f 0x22a200ac6e10029 0xf1c4ae46bd85e2 0x1b3e095888a8d7f)))))) (q (q (q (q (q (w 0x2ac1a483f713a1 0x1b5e3bd87730076 0x163c3c283351369 0x101c24784110952) (w 0x11a44468895124e 0xf3c01d877b0a9e 0x1df405586d7030a 0x105c2098670866b)) (q (w 0x10d4092840e8e37 0x1d6645e88950e97 0xdf43aec1b1111a 0xec19a854509c6) (w 0x2743bb8185079e 0x2ac36b834307c6 0xcd63be877506a2 0x11a42a785650021))) (q (q (w 0x103c32d8849091e 0x237413f876b0196 0xf04496852d0952 0xd4419a889b0f02) (w 0x1dd40028097013a 0xf3c01d877b07c6 0x1b5c1a1877d0156 0x2741f14185830a)) (q (w 0x9ec12c8010866b 0xd642a784a70306 0xf8c0028097013a 0x138c028838b0686) (w 0x61423988b90a0e 0xee3bd803b0156 0x1dd40c2c38313a5 0x17a22a2c983110a)))) (q (q (q (w 0x1b5e01d877304a2 0x1df401d85450efd 0x16c428f87808a8b 0x14842c7451f9392) (w 0x151428f87851342 0xfcc1fb845f0766 0x1dec1a486d707ea 0x153228fc7770ee6)) (q (w 0x148601d877304a2 0x160a28fc51f0b5d 0x1c0ac4545860a 0xb8418646d7801a) (w 0xcd619a854e8ec3 0xd0c01d877304a2 0x6c2290c5210a3e 0xe0c4b84765917a))) (q (q (w 0x1e0427e89d08ed3 0x222e3bd87730b62 0x1dd2454c14b0d85 0x147c45cc4431372) (w 0x1b261e086c891ef 0xf124aec2970621 0x12a429a81e3062e 0x174431986b70b02)) (q (w 0x13f42d382db0b56 0x1b24231812913b6 0x1e142ab851f0886 0x158429088f70822) (w 0x1340da43c58a42 0x1404b893e8d93 0x24fe076871c91ef 0x2c04d81b505b1))))) (q (q (q (q (w 0x26862e8862c92e3 0x1dbc221896d0d85 0x158428f87850b66 0x1b0e0a5899a8a3f) (w 0xf12308c5c30c21 0x102a1e2c5210a3e 0x226c3c0451f89ba 0x26aa290c3a50782)) (q (w 0x13f449649b581da 0xfd44b149b98f02 0x153c1fb855492c7 0x1d741e785e887ef) (w 0x1bea2f4c3510706 0x2ec0b3878512f2 0x124c2c0876b0162 0xd941b3863d081a))) (q (q (w 0x155c033806b1302 0x212432e854d030a 0x218c1e786b7110a 0xe343ae85d11306) (w 0x1de43bd85e90692 0xe0c3b982510e72 0x1ddc3be877506a2 0xb0a2f4c03b0efe)) (q (w 0x27c3b684350cc2 0x1dbc2d282db05e2 0x93436b49798b66 0xfcc4bc87850b26) (w 0x159c2a683cf07c2 0xd244b183f7041e 0xe0c3b982510ef6 0xec3bf87770eea)))) (q (q (q (w 0x8144cd43e18bd2 0x1dec3b9888e92c7 0x15dc2d889b892f3 0x258c29949b98ef6) (w 0x26e42b0878492c7 0x16b43b982510a9a 0xf8429083c50076 0x22fc21a43c58bd2)) (q (w 0x1db406580f9081e 0x27447b89710ed6 0xd0c1e283cf07c6 0x1ddc1c1835107c2) (w 0xec3bf877d0eea 0x218c31d898c878b 0x17a628185ae87c3 0x3ec0d248f78f02))) (q (q (w 0x19c430786030b6e 0xd4c1a681bf0732 0x135c2178435007e 0x1a9431d83b109a2) (w 0x1de44c18863110a 0x26e61c187390ee2 0x170a4e1c4ff138d 0x26c24e9c03d01e6)) (q (w 0xd3431b49db8ac6 0x12c442349df86a6 0x278e20d898893c3 0x10d426883cf1389) (w 0x6c445e868f138b 0x16944e3809f09da 0x1dec1a4888f0ace 0x1ddc3ba83830ee6))))))) (q (q (q (q (q (q (w 0x266a4e3c03b0efe 0x171433d49e58282 0x27a60a0846293cf 0xc424f5c4450786) (w 0xf8c2a649ed9342 0x78c18749ef8022 0x18bc2c349f180f6 0x194e2e286528c5f)) (q (w 0x34008800711b1 0x27d60b384a493e7 0xb9c174829511f1 0xc4400d805b0186) (w 0x17343168127061e 0x17a448f88630ba2 0x1c743b786d901da 0x4a409e8149028e))) (q (q (w 0x22e421589dd08c6 0x1ce43b887790f0a 0x271c2218343078a 0x164424b89ee9173) (w 0x158418a82fb0b5e 0x2ec04f899c892f 0x118c21386fb0252 0x13042d283a508be)) (q (w 0x271c22188b90ac2 0x185434689c49173 0xb6c2cd830d0c5a 0x674423461589da) (w 0xb0c16283eb047e 0x10cc21a81950962 0x27c42285810eda 0x169c2ab82db05e2)))) (q (q (q (w 0x1de43bd877313a2 0x110c1c687390ee2 0x22f430f87850706 0x271c2e886b70362) (w 0x1a3601d877f0eea 0x134423484c912f5 0x1044346884789da 0xe0c2d683c50ee6)) (q (w 0x22e43ba81b10d1e 0x1a363c0803b0efe 0x1c7448fc0ed12c9 0x4a40a481430df6) (w 0x27444be852c938b 0x119c208868d09fa 0x110c3bd8773138a 0x1adc2e687850b5a))) (q (q (w 0x1dd443189b70ba2 0x1342346c9c71172 0x19c4234815f09e2 0x12a425883eb12f6) (w 0x10cc21a82950522 0x155c04f88450b02 0x1dec3b989d10b4e 0xf1439c87710ef2)) (q (w 0xe0c2d68443071a 0x6c434788bd0f0a 0x1dd44e385d10d6e 0x1dbc01d877f1172) (w 0x104442383eb8d1a 0xe0c2d683c50ee6 0x1dfc3ba81b10d1e 0x211e3c0803b1172))))) (q (q (q (q (w 0x27c21a8405024d 0x6c445e85a707d6 0x119c09487810b9a 0x218c4db8443108e) (w 0x1dd401d877f0706 0x1c6c32c43eb938e 0x11bc4bd86790952 0xfac27684d108d2)) (q (w 0x1dcc3c0884708ce 0x123429b87710ef2 0x16b4221838d078a 0x6c434785d10f0a) (w 0xec3bf8383136e 0x1a344e388b90eea 0x19662b489f287d7 0x1dcc1f584fd13a2))) (q (q (w 0x252a1f5c9c70ef6 0x1a3c16184d1041e 0x4ac4b285e30c3e 0xbc417e876d0e3a) (w 0x18b44f8468d85b6 0x259403085e10db2 0x1bec346876f0266 0x1dd41c18467084e)) (q (w 0xeac276803b0efe 0x169404f82db074a 0x110c1f584c10ac2 0x18543b74847938e) (w 0x11542c98281062a 0x169404f88470252 0xe0c1f585610982 0x1dfc22188b90eea)))) (q (q (q (w 0x214a1f5c9c70076 0x106c28c4615841e 0xbc42d345198bca 0x214e14089ca908f) (w 0x1dda45cc86712c9 0x10744ed43eb87d6 0x261c0a485e69297 0xe0c04f868d0df6)) (q (w 0x2744276877f0eea 0x252c3c285b30ede 0x10fc2d2803b1386 0x1dcc3bd83490ace) (w 0x179e3bb83c507d6 0x16924a5c5b111ed 0x16d43b78561092e 0x252c3c283430ef6))) (q (q (w 0x14844bc83c508c6 0xf1447b83eb0bce 0x1dec32c888a892f 0x119a32cc3eb0bce) (w 0x1a3437d84270292 0x1dbc2b085a5013e 0x148444d85b509da 0xe0c4bc83eb0bce)) (q (w 0xec3bf87770eea 0x14b201dc6590f0a 0xec3c084b909fa 0x125c2d686590f0a) (w 0xfac2f38521078a 0xfae1ee89728077 0x10c424bc8bf0815 0x14861ec841b0176)))))) (q (q (q (q (q (w 0xc722f3c44f0b5d 0x3b44b746598502 0x10dc445c3d90d1b 0xd243bb84410e3a) (w 0xec3c187730ef6 0x23de07688b89137 0x18ec342494b8df6 0xe0c1a8848f085e)) (q (w 0x1dec15589f292fb 0x272e4d0830c938f 0xc424edc96b0861 0xa5c05d840b114e) (w 0x20c43b786fb0836 0x4a40a08143027a 0xf340a3894a914f 0x1184453871d0252))) (q (q (w 0xf643c0889b08be 0x25ba4a5c03b0f06 0x100408d49dd87b2 0x27c07685a50e3a) (w 0x13b448e440181d2 0x247617885a7063e 0xebc4b98417080d 0x19744ce80c30192)) (q (w 0x6c445e843510c6 0xa8c4a0851a93df 0x86c273876b09da 0x1db416282c3032e) (w 0x4ac3b786fb123a 0x101a086c10d025e 0x19bc31c8417069a 0x27bc086837f087a)))) (q (q (q (w 0x22f432e843506fa 0x6c4431869d0c3e 0xecc20089dd0ba2 0x1ce43b8877908ce) (w 0x27ba086c3d907ce 0x1006453871d01da 0x16b43ba810d0252 0xf9c39c87791296)) (q (w 0x226c3b9877b0692 0x1e0c1ec87810f0a 0x269c3be410d8076 0x1d74235834b0cdf) (w 0x1dd41ec83831372 0x118423385ad0766 0x226c3bd834907ce 0xec23c877f0f06))) (q (q (w 0x1002086c10d0ee6 0x434094877507b2 0xd241f387390ef2 0x1e0c3c287730ef6) (w 0x1462086c7810076 0xf644e283e78176 0x147a200c1490df6 0x1bec28cc4110176)) (q (w 0xd241ec841f0a3f 0xec3c187730ef6 0x15ac3ba410d821a 0x43444d84670ee3) (w 0x229e47d853c821b 0xec3c183d90a31 0xd24086841f0df6 0x1bea086c7730ef6))))) (q (q (q (q (w 0x247620d85199346 0x16124a0c0bb0815 0x18cc35b830d120e 0xa5c4a0865f1132) (w 0x1dbc48e89a30df6 0x1dd409483d90802 0x24764f3846c8803 0xec3c1889b0801)) (q (w 0x1344352865a8803 0xe0c1a8846b080e 0x1004086494b87b2 0xd44337410d8f0a) (w 0x2672200c77b0696 0x118a337c0bb0256 0x4c44b249a38766 0x279e36184629373))) (q (q (w 0x1472086c10d0eed 0xa042bd832103c6 0x160434e86b70b0e 0x13b435049f18d6e) (w 0x169412a89f28d43 0x226c3bd856d0b26 0x1dec1a4810d083a 0x15b42d0410d8ee6)) (q (w 0x25e44db84669137 0x26324bcc775021a 0x27de0d8877f117a 0x1dbc418895d0df5) (w 0x25760948143027a 0x10c24fcc25d0b4d 0x6c44f788bd0872 0x97423a443981da)))) (q (q (q (w 0x279421c871c93df 0x1de44fdc3d913cb 0x1e0c3c287750e72 0x1ddc4bc81290076) (w 0x25760a0895c92f3 0x27f6074820f05a9 0x10ba4ffc8eb0cc9 0x12a42964995932a)) (q (w 0x225420084069403 0x11e4231888d0b5a 0x1dcc27d84fd074a 0x100608684430076) (w 0x27be2d089ef0b4d 0xec3c183d90801 0x110c01d834313de 0x10443bb8775021a))) (q (q (w 0xe74271440192f2 0x27ce3bd89f29407 0x1126224844b0691 0x3b404f871d0b4e) (w 0x10ba04fc77b0ee6 0x141c1e784e306fa 0x1a62055c0ab08e6 0xfe44ad444b8b8e)) (q (w 0x10d2502c9ef12b7 0x94c16a4a0781f2 0x282e102831e9413 0x14ba506c33d0d99) (w 0x20fa507c53106e2 0x2834055483f8a0e 0x2ae3b9850708e6 0x1572506c47309c5))))))))) (q (q (q (q (q (q (q (q (w 0x15762c08587048e 0xec2508c5690a9d 0x1572509c3950722 0x17bc24e86af0952) (w 0x11be234877d08de 0x11b209fc13f063d 0x140443946af8cf2 0x17fe2ff869690e7)) (q (w 0x127a50ac5c70d15 0xb5a1b6c4a706da 0x167416a4a1785e2 0x28042474a198aa2) (w 0x28341ce86cc9403 0x93c11c4a0d88e6 0x287616c82d71437 0x287e1b7837510e5))) (q (q (w 0x118a510c10105ad 0xe0c5034a239292 0x26fa513c3d9144b 0x26024dfc411084a) (w 0xdfc1c28a2980d6 0x28b621984311457 0x1006200845512f1 0x101a4bcc0c912e5)) (q (w 0x2744b84a2f86a2 0x266e1e4899a92e3 0x28c616986c905a9 0xc7407288c901cd) (w 0xf1c1e0810c9193 0xd0c4f74a3388be 0x255c231810d074a 0x28de50f8886946b)))) (q (q (q (w 0x111c38e888b0eed 0x28d63c18a35086e 0x1ce43bc89fb0eed 0x28d409487850f06) (w 0x1b3425d847693f7 0x28d627b850110e6 0x119c3be83750939 0x1d7421b834b06a2)) (q (w 0x1dfc23c83830ed2 0x16b43b983c7146a 0x1ddc1ec8401067a 0x27ca51cc78313f6) (w 0x20c418f832104aa 0xecc1e4851b03c6 0x10944de840a9477 0x13b451d49bd8822))) (q (q (w 0x28ee19f89ef08ce 0x10dc223893f0861 0x18ec2e589bd1476 0x1e0443189830cba) (w 0x1ddc1ec84011472 0x2792200c78313f6 0x1ddc1ec84010252 0x1e1439c87790f06)) (q (w 0x10dc51b89f68803 0x255c3bb84470e3a 0x20ba49fc4010076 0xec42f7837f0d2a) (w 0x1e14331835108e2 0x70c3be84010a6e 0x1df425585150a3a 0xda41f0877f107e))))) (q (q (q (q (w 0x1e1423283b306e2 0x1ddc223871d086e 0x2214200803b12ae 0x24fc3c089830b96) (w 0x2f42fe817687c3 0x103433d8299051a 0xd4423885870926 0x20fc3be86630956)) (q (w 0x100429b87850996 0x223435c8927112a 0x1bec4fb84938f02 0x1044212836b06ea) (w 0x111c38e843707c2 0x100401d89570eee 0x8bc13c43e1927e 0x1df41a989ba8bfb))) (q (q (w 0x2ac4b984e30952 0xf6c1be84f710e6 0x10c4219877f07a2 0x111c38e80ed131a) (w 0xd7439c8779086e 0xec1e387770b5a 0xe0c23784d08157 0x1dfc1e8835109da)) (q (w 0x287c4de89bf0a5a 0x119c208836b06ea 0x1ae445e868f0156 0x22340d88895124e) (w 0x1ddc2d685370f0a 0x100401d83c707c2 0x198e4cd803a8157 0x134427780671301)))) (q (q (q (w 0x124c23789730efe 0xf441ed835106a6 0xdd44de89bf0df6 0x1de4208842506d6) (w 0xd7429b87850e72 0x1ddc2d684010076 0x1a3c44686b9112a 0xf8405587810362)) (q (w 0x1c740768a2c8157 0x2ac2338437088e 0x1de40d888bd0cc6 0x100401d835d0e72) (w 0x23405740ab8eee 0x28621f0c0e501ce 0x40c1f180e10122 0xd6c00180050056))) (q (q (w 0x11be19f803306f6 0x27143b789e30a31 0x16ac35c85cd0c66 0x4a43c2888d10c6) (w 0x100401d83c70156 0xc32249c7770b5a 0xa5c331c845120e 0x18cc3bb89c50ede)) (q (w 0x1e1443185ab0b9a 0x1bec20880ab0252 0xec2498a33084a 0x19bc28c44938802) (w 0x257438e877701da 0x124c3c085ab0c66 0x10ca249c7850156 0xf441ed899d12f2)))))) (q (q (q (q (q (w 0x6c445e843901da 0xd743c287390ef2 0x111c38e84370252 0xec05584930eee) (w 0x155c2c840ab8802 0x17ac30081a68803 0x124e152831a8873 0x1682016c02d0305)) (q (w 0xb424e451989fa 0x93411d402d893e 0x25ea2f5c27f04fa 0xd221b5c49d06d6) (w 0xc82210c4290842 0xe8c41a4429855e 0xabc2ca43a387f2 0x15bc15085908cdf))) (q (q (w 0x15bc17a85a48e3b 0xb5c04c82388e73 0x17dc0d2482f85a6 0x23ac29e48358b7e) (w 0x88c16a493f911a 0x15bc4f9495d85e6 0x1b341ce890912f3 0x1dcc27b850109c6)) (q (w 0xcfc1a1810c873b 0x13ec4bc85a08d9b 0x1dec3b9810d111e 0x25e64bc858e9337) (w 0x266e055899b097a 0xa8437d80bf0ed5 0x1dae2b78593055a 0x218c32e840f13e6)))) (q (q (q (w 0xf644cd877d06a2 0x266e05587830eee 0x4a43b6876b1075 0xe944f984670e72) (w 0xf6404f84348ed7 0x266c3bf83830f06 0x173431d876b0eee 0x4343bb80ab10c6)) (q (w 0x12f43b9877b111e 0x27e05589790156 0x6fc0c685ff09e9 0x135c1b383970a1e) (w 0x1a3c1d8848f09a2 0x22340d88889124e 0x1df4235835110c6 0x266c3bf8383013e))) (q (q (w 0x1ddc05585770ef2 0xf541f5409f8f06 0xfae0158960821b 0x147a287c3d9145d) (w 0x27c05583d9084e 0x143a04fc7770f06 0x13b42d1451f89ba 0x1dae05c81268bff)) (q (w 0x15423b6c22f05a9 0x15323bcc5650456 0x123c2348335866a 0x1b34446892706a2) (w 0x163c25e877d0952 0x27c01d84230ac2 0x11ac247409f8156 0x15c62b885928157))))) (q (q (q (q (w 0x7f60fe85d70c19 0x183619f856d1271 0x19063078641070d 0xd5a366c56d0691) (w 0x8e20584070046 0x25861a484fb13dd 0x171a4cdc2fb13e5 0x12424ddc1f503f2)) (q (w 0x9aa0b6c4af02da 0xa9418e49bd8a72 0x27162c48334937f 0x13dc50f895b0691) (w 0x278e065883a92b7 0xc8a4f2c24f0469 0x8cc16c432385b6 0x68611781a093ef))) (q (q (w 0x27ee24e8375134d 0x150250cc65d0d55 0x13f44f74a1f8aae 0x16c2db49ef8686) (w 0x28ce1a184fe945b 0x101a51bc3d90815 0x21bc16a4a3987b2 0x10bc45f840e9477)) (q (w 0x198633082c4947b 0xcd24b0c88f12c1 0x27c3ba4a3f8b32 0x29062b78592813f) (w 0x1642521c56f0b49 0x29164e389f30ade 0x291e04f85b50a91 0x11942318423111d)))) (q (q (q (w 0x292e27d85a09493 0x1692526ca4708c1 0x15a42d14a4f8ad2 0x229e453865694a3) (w 0x1684287846b0aae 0x140427e877d0efe 0x1dbc2da87810a06 0xec3c183d90d86)) (q (w 0x2924211893108b6 0x104404f877b0ee6 0x16cc4f3876e8077 0x26524f3c09f0f0a) (w 0x11ac1ec897d0af2 0x15a44f945798706 0x10fc2bc8783066a 0x1dfc12889e7086e))) (q (q (w 0x1e0428185010efa 0x1dcc01d87850b62 0x1ddc3ba809f0b5e 0xec52384648077) (w 0xf644ca42518eea 0x155c2b0878308d6 0x1df43bf858f0706 0x1e042818501097e)) (q (w 0x1dec447843704a2 0x16bc01d845f0ee6 0x1522128c7770eea 0x9443c285498b66) (w 0x27c3ba803b08ca 0x9462b587808077 0x24c22b5c5cf0589 0x1e042d88785136e))))))) (q (q (q (q (q (q (w 0x27c3bd87730d7e 0x1dc452687808af3 0x16bc01d87750af2 0xdc44e385948d7f) (w 0x16d43b786bf111e 0x1dec3b987710f02 0x27c2d7803b0af2 0x16c412845798eea)) (q (w 0x1dd401d85790f0a 0x16242d0403b813e 0x257a128c4fd0a5a 0xc722bcc6ad0436) (w 0x1dbc35fc9c71336 0x9443c047718b6a 0x1dec3b989310ee2 0x16b42298455089a))) (q (q (w 0xc723b8c03b013e 0x266c4f985a504b2 0x1dce3c285b30ede 0x27c22684550ee2) (w 0x291c3ba47718076 0x27c2da876f0d7e 0x197431d874a8d7f 0xe0c235848f0d0a)) (q (w 0x1e0c1ce83d90efe 0x1df41e2847706a2 0x1dd425484b9097e 0x25e435f87810eee) (w 0x15243ba439d8ee2 0xf1604f839d0f0a 0x14a44f982590b45 0xf144cd831f063a)))) (q (q (q (w 0x16c43c085b30ede 0xf1604f839d0f0a 0x1b0c04f839d0ee5 0x1e143ba85b30ede) (w 0x258a2a4c09f073a 0x1dd41e28549089e 0x16cc2d8876f0f02 0xec2d6839d0f0a)) (q (w 0x9742c8403b813e 0xe760778430813f 0xf16014809702a9 0x15262df85f70351) (w 0x77a2fbc2970f3d 0x65c0ee46bf83fe 0x1d2e036878e8d87 0x1dc607880f50b89))) (q (q (w 0x1dce0f281e90b7d 0x1dee16e828f0619 0x1df60f281e902bd 0xb623bfc12f061d) (w 0x1cfa3c2c2d7049e 0x257e3ca8011001a 0x7624b1c43f0b4d 0x1c4af49798402)) (q (w 0xfec1f9854c92bf 0x266e030878e932b 0x7724dbc4690939 0x6b416b49c78406) (w 0x291e239899493cf 0x1692526c3f307c5 0x1044cb4a53849e 0x295e0db81e094ab))))) (q (q (q (q (w 0xe2a52cc22b05a5 0x296e27584e5073e 0xc724afc79512bd 0x297e17c8a5d8552) (w 0xc72530c23305a9 0x23c08f4a6385f2 0xdd41a44a65823a 0x141c5238a6786d6)) (q (w 0x2641694a4788e6 0x78c0ed4a6985ae 0x28064248a0083b7 0x8e233fc67f0a79) (w 0x23c4136423984a6 0x16542ab82810a7a 0x2540ac48f18b1e 0x1534129823494d7))) (q (q (w 0x78c0eb4a6d8aaa 0x29c60de88f894df 0x9f2539c1ab1439 0x5540f04a7582fe) (w 0x60c2534a7782ae 0xb8409b830e94f3 0x22d645a82c2826f 0x1e9253dc1b309d5)) (q (w 0x29f6107821b05b2 0x5ae0b9816b11f1 0x20620b9c21b0a81 0x23ec2a04a7f91c6) (w 0x2a0e30581ce9503 0x168a542c21b04d1 0x7bc32a4a8784a6 0xcac23e88f88cab)))) (q (q (q (w 0x2a2e2808a7a9513 0x127a546c02b094d 0x11ac29f4a8f8972 0x2a4e25f852c9523) (w 0x265454ac5610669 0x93424386d6952f 0x27454b85930b1e 0x2a5e2a7854d0662)) (q (w 0xe7c2754a998ac2 0x184377439f89ca 0x1b7254ec7f31537 0x2a863d28a9f80c2) (w 0x2a8e3f980630ddd 0x1b4552c05f0dc5 0x2aa61dc851c954f 0x1c9a555c0cb0815))) (q (q (w 0x2abe3d28aad81d6 0x2ac63d880eb0e65 0x1eea559caa70075 0x1a9c2d54ab583de) (w 0x2ade03687ba8d4f 0x6960d285c30c05 0x2ae637881ff0f91 0x205400680070ce5)) (q (w 0x3400387429577 0x142c0c34abd8f56 0x7620c3c1dd03ae 0x34003815702aa) (w 0x4455e41d982ca 0x76600881d8957b 0x11d255fc17d03c1 0xff62d385a307fa)))))) (q (q (q (q (q (w 0x1c00680110e8d 0xdb41ac4ac18f82 0x2b1623984a69587 0xb4a563c3510f85) (w 0x26c2a84ac984aa 0x2b361a584a69597 0x13fa1fac3f507c5 0x168c0da83a90a0a)) (q (w 0x9345644acf8b4a 0x2b460aa827e9593 0x14ca569c6bb0a9d 0xe9c08f4ad59292) (w 0x296a56bc44508c6 0x141c2524ad98a12 0x1b9403187e895b7 0x140428186b495bb))) (q (q (w 0x2b862b085a295bf 0x162571c46b0f2d 0xe9e03a807d074e 0x2b961c2837f1301) (w 0x6b4573c3a909fd 0x2b24574c5a50b46 0x6b456c4aeb84b2 0x216e284885a95b3)) (q (w 0x2982576c1ad09d5 0x2b9c2d24acb9596 0x10442304ae78b46 0xbb4575831c95df) (w 0xf0c1e4834895d7 0x2bce01481de95e3 0x16442c983750989 0x26de1a589b6898b)))) (q (q (q (w 0xec257ac4ab0a2d 0xc6a451c4071146 0x27e44844af785e2 0x140c48a49f989ee) (w 0x2be644785a6922b 0x2bee2b782f50b45 0x117a57ec4bf111d 0x16b456a4aff9292)) (q (w 0x223c2d24b0195fe 0x2c1627b85a29607 0x2522583c2511261 0xe0c2194b098ada) (w 0x19fe33f848e9617 0x134a586c2ff0b49 0xa9413c4b0f833e 0x11ac42589829623))) (q (q (w 0x28f61ec8a3c9097 0x2c4e3da841b0dfd 0x2c563cf841b0df9 0x132258bc3d90739) (w 0x106c3434b1986e2 0xd0c1e64b1b8df2 0x94c13c4b1d867e 0x233628588cc963f)) (q (w 0x16ba0eac1d50b5d 0x25411d4b218a16 0x16a2591c27d04f2 0x2c961a1843f09fe) (w 0xda593c5090b5d 0x6bc0ee4b2986e6 0x11c1d580569657 0x2cb608d811f0b4e))))) (q (q (q (q (w 0x2cbe19e8987110d 0x150a598c3cb154d 0x28661ec8a371432 0x13623b5c12b0ed5) (w 0x6ac5354b33855e 0x190a59ac2d505ae 0x12c02c46058c0a 0x190e4cd86da8097)) (q (w 0x39a4cdc5730691 0x2cde263837506f2 0x1aea23cc33308f1 0xcc41e246bb8666) (w 0x275628189d4878b 0x1b5a09dc13b14bd 0x4ac48f4a5f8022 0x2a260a98a88923f))) (q (q (w 0x1832595c5091655 0xc9c320460d868e 0x6960a781a48c83 0x213a262c8e30989) (w 0xcdc51a484f8b62 0x5ae0a6816a946b 0x26224f8c5b113e1 0x1441c549898b66)) (q (w 0x297a1c5c4e309ca 0x8cc5654a5f82ca 0x29ce0058a729597 0x283232ac5b50ca9) (w 0xcf451a4a0d8a0e 0x29161008a44946b 0x17562de85d500dd 0x17aa55ec7ab1579)))) (q (q (q (w 0x80c56a4b3982fa 0x11cc32683589677 0x11ac2484359907e 0xa7417d831a8c9b) (w 0xc6a59fc1d9167b 0x2d0e0ec8b41853a 0x16ba47fc93111fd 0x6dc0ee4b458a0a)) (q (w 0xd14244838a968f 0x14ba5a5c4851693 0x237a297c4870912 0x131246fc50502fe) (w 0x26c2aa4b4d82fe 0x2d465a6827c969f 0x2d4e24f836d0991 0x139427180510365))) (q (q (w 0x2d562fc817680a3 0x153a50aca150969 0x12e42c84b578936 0xd3e1a7898096b3) (w 0x2d6e40f84ab1059 0x1c006801114ed 0x443154a7782ca 0x1a1a5aec007001a)) (q (w 0x2064003800d0022 0x2b0e56184a696bf 0x24ce1be83831265 0x135a5b0c3830869) (w 0x96415a4b638706 0x2d9e049810296cb 0xb521d5c3ab00b1 0xf6429e4b698126)))))))) (q (q (q (q (q (q (q (w 0x75c13882d296d7 0x34008815a96db 0x297a5b7c485000e 0x440aa4b718446) (w 0x2dd60b2800d16e7 0x2dde37883b90fe9 0x18a25bcc1d10635 0x2c8435a46298bda)) (q (w 0x2df605d8a3696f7 0x271a5bfc4ab0b05 0x2dc416c49c78a0a 0x2e0e11782d29703) (w 0x9ea5c2c09305b1 0x2e1e11785fd0052 0x11d25c4c41b146d 0x28ce57383fd1466))) (q (q (w 0xdbc2ca4b8b84b2 0x24c13d436f86e2 0xb4611682d1171b 0x25f25c7c5d716a9) (w 0x5fc13c4b9187b2 0x2e5610d826a9727 0x2dba5cbcac916dd 0xbd416a4b998542)) (q (w 0x3400886f89737 0x1be638680070e1a 0x1a6a4b8c9710aa1 0x2034008800d000e) (w 0x34003874e973b 0x1e3a5cfc7ed0022 0x16425d0c7ef02e2 0x3ac3944ba38a52)))) (q (q (q (w 0x2e462358b90974b 0x2e8e18d8ba30b45 0xb25d3c27912bd 0x16e40e74ba98972) (w 0x18ac23581710a7e 0x2e9c131821b1752 0x5940aa8b6f03c6 0xb4c3a189f3033e)) (q (w 0x2aec0ab8901173a 0x594008800d000e 0x15842b78b6f14be 0x22cc5d185570916) (w 0x18c00a45b98636 0x340038b9f1747 0x1644522856f0022 0x8142dc852314fe))) (q (q (w 0x135a291c5770636 0x21243528495075e 0x5c40cf82c10c46 0x18ac5ce8b9f08d6) (w 0x1414281850113e6 0x12a420045b98436 0x212447584910a7e 0x188c310846b02e2)) (q (w 0x67c5d482c10c56 0x100610d8263038e 0x2e74200897913e5 0x2af416d85b91202) (w 0x22dc55d815705e2 0x1c0aa8b6f14be 0x15dc53f8011001a 0x2e9c29182fb02ca))))) (q (q (q (q (w 0x297c008800702aa 0x5942bb8a7f001a 0x1792200c52305f6 0x15842c8452391d6) (w 0x188623587fc8b73 0x2e92031c0630db9 0x11642d0462381f2 0x122c58449798b1e)) (q (w 0x27424bcc53512f2 0x25e4243858b097e 0x1004155831302ca 0x27ce2c585a292f3) (w 0x11922f3c5e70a59 0x14962d683190a4a 0x149418f845d0a69 0x168c2c685a70bce))) (q (q (w 0x1496200897913e6 0x2524580831908cd 0x24c42c7856d0b32 0x14940b2848909fa) (w 0x119a18cc4010556 0x149c581888f062a 0x24c418c858b097e 0x149424484fd02ca)) (q (w 0x25fa18ac4010556 0x140c01643198706 0x100617882d2805b 0xb2292c5011201) (w 0x14bc0ec402d8972 0x24060018b468bcf 0x1c824bcc0610fd1 0x2ec37f49f381da)))) (q (q (q (w 0x32c05d86fc948b 0x2c0e00680149603 0xc72584c80916b9 0x4455d4b4785f6) (w 0x2a0e54185aa9577 0x4225aec05f0de5 0x9b25d2c00f0026 0xfc5384ba78196)) (q (w 0x3ac3b54a71839e 0x2eae1158a109753 0xc325d6c1ef061d 0x9ba5d7c2870266) (w 0xf640b942198432 0x122c243858e82e7 0x248441887c69763 0x16d42d9882a9063))) (q (q (w 0x2ed6104807a9767 0x27b25dbc1330e1d 0x7fc18f4bb98512 0x2e7a5dec14b1777) (w 0x8bc2a84bbf855a 0x2f0e1fd842a9783 0x2f1635d84e10369 0x5ea330c6610865)) (q (w 0x5e20bdc1cf003a 0x17cc0bd4bc78042 0x5c4248417b8b7e 0x216e0bf885a8be7) (w 0x9ea5e4c6a509a5 0x3d42db4bcb96d2 0x2f3e2138592979b 0x7722b5c56b0b55)))))) (q (q (q (q (q (w 0xf2c2994bd183c6 0x104421b846697a7 0x11842208af097ab 0x27ac4c38bd788ca) (w 0x2aa60fd8aa897b3 0x2f6e2aa83f707c5 0x75a5eec19717a1 0xaac2c94bdf82ce)) (q (w 0x11925f1c56517c3 0x31c2db4be595e2 0x4fe0ff813e97cf 0x2fa61bc83730a65) (w 0x157a5f5c5b31771 0x12fc56a43ed87da 0x15b4578846695ab 0x14240ef4bed884e))) (q (q (w 0x288c20e846097df 0x118c20f8af097e3 0x15842d24bf388c2 0x2fde10d866897eb) (w 0x16925fcc2a909b1 0x28b43074bfb84b2 0x2ff62d88b7e945b 0x12da5f0c56f17c1)) (q (w 0x12de248849506c6 0x14c447383a90691 0x2ffe092826e8753 0x2f9a5e6c0f11799) (w 0xaac18e4be78182 0x1a9e0cf86a69803 0x118c23284451261 0x14fc1f68542888b)))) (q (q (q (w 0x300e359846d07db 0x17be2df85c70bde 0x301603480650b85 0x8d20ccc199039d) (w 0x19ec6014235813a 0x145c1b384b49807 0x12d60e081c50a36 0x301e27b85010a61)) (q (w 0xea24f4c3cb13d1 0x223c23043a987f2 0x302e1578bce9813 0x2b6e56d84790945) (w 0x303612c82550b45 0x16a2607c46b0a85 0xdd42ba4c1185b6 0x164a609c5f50b72))) (q (q (w 0x1c742b7857506ea 0x15bc1278ae68e3b 0x305e1138a10982b 0x13d2225c44b09e9) (w 0x7bc41c4c198726 0xe4c34c84f49837 0x307658784d70b8e 0x215a60fc56f15cd)) (q (w 0x1a3c26b4c218956 0x95413c4c238362 0x30143be4c25849e 0x30a60cb89c6984f) (w 0x16cc255854515e9 0x30ae49884608a8b 0x2fca616c3c9111d 0x25242224bf3828e))))) (q (q (q (q (w 0xa2438f44418882 0x8863088220985f 0x2882308c0610f75 0x345684a218356) (w 0x2dc40b28011000e 0x30c60ef803a95a3 0x8860a880870441 0x26aa619c1f70621)) (q (w 0xbaa44ec0cb113a 0x1b43f842eb8c52 0x30d61a886268c53 0x1b7a61bc2830b7d) (w 0x1843934c398c22 0x1843784c3b8da6 0x274a61fc7f5187b 0x1b43fa4c4180d2))) (q (q (w 0x311603687f29887 0x17de30385f70df9 0x181e30389230e01 0x1b7a1d6c3ad0f75) (w 0xab42c949239256 0x2dbc45b492b8ade 0x440068102988f 0x20ac27b88269893)) (q (w 0x1bbc27b86ec9897 0x313e17485c6989b 0x2b4613d829f15a1 0x2aea628c06d0f9d) (w 0x1b45cf4abb902a 0x2dbc4d984e498a7 0xa2436d4c558b5a 0x55413c4c578de6)))) (q (q (q (w 0x316e003800d18b3 0x317639980ed1001 0x282262fc5b70d29 0x26cc16c4a0985e6) (w 0x312416c4c6194be 0x2dc45684c639366 0x319e075899c98cb 0xec634c06d0f49)) (q (w 0x31b6107866898d7 0x31be241847f0b01 0x1652623ca5f188d 0x22c40ad4c718972) (w 0x23941178b8717b6 0xccc196849c91cb 0xc002810298e7 0x318e52f8c6298eb))) (q (q (w 0x2c0a63bc0d501c5 0x3182581c0070022 0x3e43c34c7985ea 0x31f62b6859298f7) (w 0x46a62dca5f18b5 0x316263fc0a705fe 0x23f44134c5982b2 0x2b461178ad091fb)) (q (w 0x2ee62d981ef1771 0xb4c458873b02ad 0x320e0e282ea9903 0x296a60dc5b51835) (w 0x2a1c1fe4a5b8b5a 0x32161a88546950f 0x321e15685650b25 0xb52644c3510929))))))) (q (q (q (q (q (q (w 0x4c3154c8b8456 0x245c2ca4c8d801e 0x323e01f85c2922f 0x324639382f3173d) (w 0x1fda617cc2f0e6d 0x2d7a649c78f0512 0x19da64ac95f0512 0x325e00680070022)) (q (w 0x19d264cc2ff1579 0x326e00680070022 0x327610d83d90a85 0xccc007832f1515) (w 0x3ec07e85c29517 0x3f643f872281f7 0xa6a43fcab70edd 0x15942c8461b8c36))) (q (q (w 0x2b360b38acc993f 0xd3e205834f0819 0x2752360c19f0d81 0x5c43264ca189fa) (w 0x32961028aa69947 0x2f6a653c1671509 0x1fa2654ca5f0022 0x2dfc3da4cab80da)) (q (w 0x2dba5bfc7ad0f62 0xbec5af4cad85f6 0x32c617d8ae6995f 0x153a659ca5f17b5) (w 0x1e3a65ac24f04ba 0x18400a4cb78196 0x29761768a5c9973 0x316e0b2801118b5)))) (q (q (q (w 0x7c63f981f10dc5 0x16b452d8b491365 0x33c0aa4a5b96de 0x1cee13d82790e76) (w 0x2d2616a88b10205 0x32ce0088b6f1965 0x4400680070ea5 0x326e4088c9a9977)) (q (w 0x1ed265ec3511039 0x32ea65fc80501f2 0xa845204cbb8ff6 0x10064d984009983) (w 0x2c0a661c8ab16e2 0x2abc4b24b038dd2 0x1b43f64cc58e0e 0x33266128b22998f))) (q (q (w 0x2aea665ca7f14bd 0x1b43f74ccd85f2 0x140427b8050999f 0x33462f4847700a3) (w 0x32ae634883b1955 0x2dca669c4870939 0x2dce0068165000e 0xb0a66ac4ab1099)) (q (w 0x3b43d34cd781f2 0x25a6067896899b3 0x462249c25d0925 0x1bca08cc049009a) (w 0x33763fb8cdb80c2 0x337e4c8883b0e51 0xe264bc72d192d 0xe603a807b06e6))))) (q (q (q (q (w 0x326203ac1c71061 0x142c43c407b85ee 0x21e62da8aa89063 0x2da21acc50706b1) (w 0xcdc5974aa9812a 0x21862da8860965f 0x2bd245dc50b1175 0x16b40ef4af58b62)) (q (w 0x285623f8a1496d3 0x25c241ac14f1069 0xcfc56a42338466 0x4e609c8bd892e3) (w 0x12d2225c4810895 0x5444a2415d82ba 0x25161a08b2e896b 0x25c22b3c5671385))) (q (q (w 0x14bc1d44971866e 0xb4c2448a5e8753 0x1f8a4e1c8e109ca 0x100256ac3251472) (w 0xa745a3440194be 0x2f660a58aa6965f 0x153264cc0bb1321 0x27342154ce18662)) (q (w 0x253c1e6842b88ca 0x338e20d8844939b 0x1c22672c0bb1711 0x1b4a673c6e50262) (w 0x4ac3994ce98262 0x33b6095899099d7 0x33a2677c98708c9 0x288a4c9c9930256)))) (q (q (q (w 0x146a511c461083e 0x268e276859f1346 0xe7421b8a0508c1 0x22f44d18cbb07b2) (w 0x325c2e881b10d3a 0x78c55e8abb1936 0xc7419082f105fa 0x325a4d1cbd9165e)) (q (w 0x155c48f85a5088e 0x106c43188450b9a 0x33a65af86f91976 0x2436230890d0b49) (w 0x268c14082a319d1 0x18da674cbd9165e 0x15ac21d8045029e 0xe7421a80b5017a))) (q (q (w 0xf645c480ef15aa 0x22f444688950836 0x12c42ac8cbb0362 0x106c426884508fe) (w 0x326c37c8abd192e 0xbc417e8caf1576 0xa041518ce905b6 0x2d65ec8b2f1346)) (q (w 0xf6466189851579 0x10dc2238cbb192e 0x2f65978abb121a 0x67c2b580ef1975) (w 0x243655e8c97173a 0xb6c17882fd19a2 0x2cbc0e380b5017a 0x2dcc59140b597b2)))))) (q (q (q (q (q (w 0xa9447189bf05e2 0x2d65ec8b2f016a 0x1c4205ec41b1099 0xbc466149858836) (w 0x2c6c42249a3965e 0x2d7c003800d0022 0xc741518281165e 0x2f64573848b0aae)) (q (w 0xb6c17e890c95ab 0x2f6459789a315aa 0x169421f8334921b 0x268c2458ca89347) (w 0x2d45ec8b2f16de 0x122c1a383349347 0x167442a84e895ab 0x297c1fb854f0b36))) (q (q (w 0x268c6568ad51366 0x2cbc05a85af121a 0x2b5465443f797b2 0x16bc59783f715be) (w 0xea05ac0b517b2 0x2d4a1fbc5af0a16 0x270a274c17f0a16 0x1fba42ac509035a)) (q (w 0x2592486c6eb00c2 0x319a4d1c7131562 0x1c5c3da87370176 0x2c6e593803a9387) (w 0x106c36880611989 0x1c4c55888b898cf 0x32be45d803a9173 0xea5f4cbe9006d)))) (q (q (q (w 0x2ca407340b5816a 0x14242724b2988ca 0x14144a185e699a3 0x1cba2f3c03b0402) (w 0x33a63d6870f1932 0x1c5c3da8c990e6d 0x33ae675871299e3 0x20d233ec67d13ad)) (q (w 0x2f644544835808a 0x275e07582c29153 0x33ce38a812b0e69 0x2382531c29d14c5) (w 0x74e1788a3303a6 0x2bdc5a089b316d9 0x2156178885491c3 0x22ac2d781d311c1))) (q (q (w 0x2d423b885505e2 0x8042828b4283a7 0x1ad45088cc290ab 0x21540e98b27045e) (w 0x74e17888ab016a 0x78c18b85ff15e9 0x2af464c86f88bff 0x33a242ac2fb192e)) (q (w 0x23864d18cf119aa 0x155c2ff88550635 0x33c467488410502 0x173435c85cb11c2) (w 0x4a4431888d1306 0x4a445c81490286 0x17fe0e981490286 0x218c4e185cd18cd))))) (q (q (q (q (w 0x50c0a4814b0bfe 0x32ea2ffc1d30252 0x118c64b8437162e 0x27c418e83b305fa) (w 0x218c2e882810c76 0x12ac55e8abb19aa 0x33541408c5890ab 0x2b54003800d0022)) (q (w 0x2cbc5b7816510aa 0x22e60f1885690ab 0x1be41d982a30642 0x2154208841b08ca) (w 0x326c5af8b090956 0x74e0e985ff165e 0x804282852f167d 0x169a0e9c1d3016a))) (q (q (w 0xbf4231831f0a56 0x2c8405a45ff888e 0x23744a640b583a6 0xb54116815683a7) (w 0xa5c38a485585ae 0x1e944d787e891c3 0x270e1ec87bc9347 0x1eea42ac2f710a9)) (q (w 0x27c63e287bd16c2 0x2c5e0af801b191d 0x150a5a1c3510fe9 0x303a0a8c15102a6) (w 0x2d0c40f4b6d87b2 0x30ca5a1ca37081a 0xa5c49a4c0f852a 0x30ce14f827a926b)))) (q (q (q (w 0x198e2e8862d0cc5 0x294a322c09d0c89 0x2b1c3dd4a5384a6 0x26604c8b4e98cf) (w 0x2d3e3dd846b16c5 0x189418686150585 0x50c2ff46318c62 0x323e09987068bff)) (q (w 0x274264cc9b303c1 0x1dda661c33d09f6 0xd41bd477795ba 0x121c244852c806b) (w 0x27ee66989fa95bb 0xd22669c41b0e0d 0x29b2674c8110fc2 0x29b619983310026))) (q (q (w 0x3840728257015d 0x33c627b838a815f 0x1e22195c32b1239 0x77c559491d8c0e) (w 0x4d409786d299eb 0x1b435f803a99ef 0x33e603086e48d7f 0x10c267dc9a3135e)) (q (w 0x20ec4b58cfd81f2 0x1fb403086e899ff 0x340e31d86309a03 0x1ca2682c06d0075) (w 0x4ac3804d07825e 0x4cc37a4d098e46 0x343609987b89a17 0x20de5d780b9106d)))))))))) (q (q (q (q (q (w 0x1192687c0610dbd 0x2ec449c4d118792 0x344e0a184449273 0x2dba685c12f1a15) (w 0x141459d4d158276 0x1b1e1e486c69677 0x345e3dd81350dc5 0x34663dd85b30fed)) (q (w 0x346e40285b30f79 0x231e4638bb30f8d 0xb1247ac2e111e9 0x22440934bb397ba) (w 0x16b41018a0e9123 0x13dc2808a0e9a3b 0x347e14885be941f 0x34863fb85b10fe5))) (q (q (w 0x348e41385b11045 0x349640285b11001 0x3442693c12d0029 0x16c440e4d118296) (w 0x34445534d299042 0x34b605c88909a57 0x3422434c8690f8d 0x4ac3834d099a16)) (q (w 0xa3466a4d0b8e4e 0x1fdc38387ef0f1e 0x34c6076876a9a5f 0x34ce38b87370f3e) (w 0x28ea69ac22b14bd 0x34d416a4a3b9442 0x34de07f815a9a6b 0x21bc07f815705a5)))) (q (q (q (w 0x34da510ca211476 0x6ac0ab41018202 0x20740b8879a9477 0x34e62d98b5c9a6f) (w 0xc4269dc12f0e59 0x1345c14bd197a2 0x15bc55d404d8eda 0x34f621184bf0b1e)) (q (w 0x164c2d282551575 0x205427e83490ada 0x97455d4d3f8fca 0x223c69f85a70b42) (w 0xe2269fc8150fca 0x2c1c69f4d418176 0x1f9440a8d3d111e 0x1fd40a58c3c960f))) (q (q (w 0x15c615585709a7b 0x2c1c61ec3cb1879 0x310c3c14b078fea 0x2c1e58385051887) (w 0x19ba3c1c06d0f05 0xccc670466f884e 0x158427e834919c3 0x103269fc8930982)) (q (w 0x34fa342c6850cba 0x89c6654d438846 0x351e5ec84629a8b 0x32a619a85651951) (w 0x22062b088811a7d 0x12fc2c785651965 0x350c4404d3f9762 0x350e12a8c469103))))) (q (q (q (w 0x158c2c9834717ea 0x882440c881083a 0x4c436f4d4980d6 0x22064408b069a97) (w 0x34fa330c0ef0cc1 0xcd4242888f1262 0x1584670843f0886 0x2bf657e858e9a7f)) (q (w 0x35365838d3f1101 0x1a161a886851869 0x27ca61ac4550b25 0x20ba4f9c1271076) (w 0x353e57b82f10556 0x26ca6a8c167096d 0xbc46a782ab1156 0x2c842ba4d5395ee))) (w 0xac26aac5910846 0xd5784b2 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,15302295687),(6,15302295691),(8,15302295699),(10,657604719695413264),(17,103375185313602399072010312),(22,9187564043226314096814),(26,574469467897426504578755592326),(28,6493974573458757091462),(29,1425454),(37,112163810410637),(38,1094478076094898315),(39,1071985919098314891),(40,1085496717980680366),(49,837748700830187567),(58,1080969473349263407),(61,12684861498),(69,127242468005662085500534803),(72,116560246309013),(76,133605830647955),(79,1121523863249158325),(85,13208386729564038815814),(87,534854175943384603354314457224),(90,1117014766332076160),(94,576527279736684569),(125,122407096840672632358789126),(126,864795036599402524),(128,1022419930287661190),(130,12483526811),(131,125903880405126),(134,2332724719933924086383570313297926),(138,121508115734677),(139,121508719665298),(140,6936745975222539288715),(155,96718788228419618215272465),(156,8412715203391997026449),(157,106115020071065),(159,869298093920854161),(168,203417369329699),(170,873790146729820294),(171,873792345753075846),(172,873796743799586950),(173,124804368777350),(174,911232676960712175905661231149),(175,14905419600110310195234),(176,873797843311214726),(178,1597620),(181,2089335797133173826439968242941962),(182,13208413748962376736809),(185,13651113095329869160503),(187,10846928735012546469894),(188,10847144907794660253702),(189,411078048925814595148352666896638757109794),(193,100067236438150),(194,12322906983029065515087),(195,819751900950118534),(198,7302553858654636807934968194465862),(204,11142099159290017587238),(205,2170465435547780508135207559380998),(208,1094477526070411325),(210,163425616307353245215308726278),(211,10994736874783114616842),(212,10994736881380184383498),(216,3408000),(217,102266259726474),(218,128654538793098),(219,128655344099466),(220,1053944579064422538),(233,73450729886136376067539078),(234,122057670385831),(236,1071982067720781999),(237,1071952929991475249),(245,13577348635934796931113),(248,1080943080641011759),(254,2271877479334687806636249575604240),(268,11437247068317056942099),(272,282270278373146871828672757766),(280,15052993570294320398402),(281,9003105611335123452051),(282,950361788171845811),(283,1089973376620331187),(284,1103514961828012178),(285,1089973376486105234),(296,75264524673631866286899405),(351,7505387856700126030729720984199195),(360,6936818046012461760659),(373,247606446115881701997610811420),(394,16712081601),(396,32342160285471893740584982),(401,869295894964731965),(405,32040297801453765893636102),(410,134156727894228),(423,56826586155609843855132955425151991814),(427,12027736546106405347334),(428,1094503917638443208),(429,15436669062),(437,8781695141208057913538),(438,1071983720075436198),(439,136903225057464),(451,12175328513094859710474),(452,396355252263272470),(453,1071986469458690252),(462,12765561280206010277917),(463,1071985919098724522),(465,1026942225639678146),(467,6493974575657780330632),(468,72846562277375322143342768),(469,130302598029450),(470,105558552666176),(482,116009685147786),(495,12470512453668838203410),(496,534854176828936409132123234440),(497,14228807826),(498,16242073746),(499,157788039430169),(501,14564253847),(502,112443752355270242096021554),(506,14832787602),(507,15503966254),(510,1117025764334076084),(512,125357279109300),(528,9187505488733100589209),(532,1121502421899804825),(533,9150584974039846224024),(540,2150183021712667094620374800023562),(544,616566985757466376545426997405),(546,75264044986221757186965661),(548,1026942224498704541),(549,33853944681719847509622818),(566,194620672491619),(567,2709856361877761168782390677248236135935844497),(568,194621209395299),(570,1117027414004367540),(571,16242229475),(572,16242262243),(585,9187582036731216961712),(587,190771173670934),(601,102816283074587),(602,2028404386284037923462673126735878),(603,891425031574052344718489354278),(608,136905507045596),(609,136355549880550),(610,1121530463741853880),(611,136355080093896),(612,136355549880520),(620,106115490054297),(622,2809984),(628,9150666051479267631279),(633,269902968788123804504984715298),(634,1639371844329504812),(636,1071986469458231371),(639,131957302051020),(647,12618090917005437370447),(652,134156593627341),(655,4722884453457749278799),(656,4464630030378501095449),(657,3039519),(658,132506923581610),(661,130307833077937),(663,132507124932784),(674,7627097171416228316220263823319101),(675,13208413754460270772294),(676,2150183023526277184971203076702218),(686,931043344366741608341088960596),(687,1675405039931916340),(691,1094506666551582924),(693,576493741612023834),(696,1121515068766822581),(698,131957033582792),(700,13688002049638943612954),(715,136902151168153),(725,3539072),(731,14351864145614343323654),(732,136905507012792),(733,14499438098204019736582),(734,14647012050793696149510),(735,14315123789751604543522),(736,2312442300355490579888528234397714),(737,14942159955973048975366),(738,15089733908562725388294),(739,15089887040847405711394),(740,3449143),(741,3481969),(742,3514655),(743,3547451),(744,3383424),(745,3186959),(746,193138595101796551330933850118),(747,14499591230488700059682),(750,3514649),(751,3514653),(752,3383583),(755,132504104468526),(756,16175128798),(757,8929061901822569136274),(758,14794739135668052885538),(759,503637843795665278203456558679590902759458),(760,3187015),(761,13208337187768711438383),(762,136905506881720),(763,1116992773347090489),(766,1094477526137757862),(767,128657760198813),(770,2711851),(771,1116998270905163831),(772,3481903),(773,3547439),(774,1121528264047395029),(775,14315123807345938333762),(776,12885426193),(778,100615380738099),(780,3547447),(781,2434136759790973803798492227059736),(783,3416379),(784,1035891143395270746),(785,10469466139),(787,13208332681418425950255),(788,15704342575),(789,1035908187906162790),(791,11843386222601269084216),(792,8681324441756734285428465414176794),(793,3547457),(794,576527276448301081),(795,2028448957264014187361744988487686),(796,14647165200672710262850),(797,3514715),(798,70374650331191),(799,3285347),(800,262473514573395310948597170186),(801,12214992950),(802,116010826260627),(805,2744448),(806,13208386729564038815782),(809,12507189738243388162054),(810,96718234826095207838384153),(812,106115489857593),(814,3514711),(816,27808651491857247890653213),(817,66495642990271412040040480),(820,576493741612089370),(823,136904768495769),(824,14942313105852063088706),(825,1089951383434608754),(826,1080944184179867760),(827,702641815480746012),(830,1860078462305099874),(831,35063091988392191936053318),(832,1004422026868785336),(833,9187577559523492823249),(834,31133455813275349930074134),(835,1116972981198831736),(838,576511335945879581),(839,3416427),(840,35063092006408789468790858),(841,2974043),(845,1053922586415644778),(847,15772475614),(848,1067423488015138896),(849,1950088878576943126),(850,3481963),(851,4722848401019082522671),(855,222108463186019),(858,15705358563),(860,3449209),(861,16040878255),(862,106115422953625),(863,1071962825327517775),(864,11585037213481465954351),(865,130853696299051),(866,170428060852274),(867,999917878022185105),(868,128654538793115),(869,1035929081647349934),(870,9187582055974079889602),(871,270248416054059033),(875,1026927379749429394),(892,12080840728),(909,14942407690241203339330),(910,9187559539074112348341),(924,136903963140277),(925,7158165463548002771082),(927,819735405792378934),(929,837749804301860922),(931,864771402066083904),(933,12214255663),(935,80273610948686),(937,80273610948698),(938,2810167),(940,15534036561141338554438),(942,576510785586020422),(944,96718788228419618752167965),(946,2842752),(948,4722848418613416312911),(949,1288059731944095769),(950,1094478076094898330),(952,15089733922307694616582),(953,117269494144196338226946082),(955,11678122074),(956,1121529911972421813),(957,96718788228419618550841369),(958,122105197422654854925770786),(959,11806492703664571285533),(961,133052584837199),(962,102816485294234),(1047,8929070911221921120426),(1048,1044962122311065775),(1049,196819561537571),(1050,247610677356250354299502420008),(1051,38688024574643932191997977),(1052,576496490458251296),(1053,1288079525166710806),(1054,7121280982050149761170),(1055,1094503917638443206),(1056,13872496542763753201752),(1057,126456320278555),(1058,576527280542253112),(1059,129757137608891),(1060,3481959),(1061,4722884455657577693222),(1062,576527279736946744),(1063,544999334170386520),(1064,130857723322563),(1065,106114683740217),(1066,58639802157838136153030790),(1067,576522881690370096),(1068,3547423),(1069,1058472918575931567),(1070,11142297321521979711530),(1071,828762948495417479),(1072,11806425149669892284448),(1073,3506304),(1074,576491542320398358),(1075,2351232),(1076,8855301932278463569979),(1077,792328777972380189047449387040),(1078,911162559004888571988586995760),(1079,8965991420966902775942),(1080,11437526296992653131814),(1081,132506923630800),(1082,247613398288011824690650169360),(1083,12876277769596593307714),(1084,13577312602188029632529),(1085,1085498367852429514),(1086,1121529913046130869),(1087,12886327360),(1088,136905372696690),(1089,102816283861146),(1090,3481935),(1091,1085489570484134048),(1092,3514703),(1093,576523980396781597),(1094,3440768),(1095,125359158264002),(1096,2066283055127843782678),(1097,1876188),(1098,3449175),(1099,396355253806825498),(1100,3383639),(1101,136905037152469),(1102,252231819058216986),(1103,134155184251085),(1104,10588949044705714552854),(1105,3246996296128092782662),(1106,1040432131183337622),(1107,1544798451580813394),(1108,12953436321),(1109,1876156),(1110,133606032556210),(1111,106115422896282),(1112,103366643826827),(1113,1085473625686343855),(1114,18136064262251954405949466),(1115,136905506963634),(1116,797207510372909136),(1117,127005875372207),(1118,3416411),(1119,2842967),(1120,9187564038277840781496),(1121,132505983918158),(1122,136905507012824),(1123,136355549544577),(1124,66801121396443998319747208),(1125,1044962120432017583),(1126,127005875364010),(1127,133056342835283),(1128,8486340029205837258813),(1129,8929061886975671803965),(1130,133053792542784),(1131,13208413754460270542886),(1132,783706608773414958),(1133,16309330130),(1134,126455515504774),(1135,614091105974070521880817033383),(1136,8928908745346887721017),(1137,16711983288),(1138,8965964399369474465945),(1139,1085498366644265136),(1140,96718788228417968880746513),(1141,3449203),(1142,1035927975893524519),(1143,284754017687061764280986845206),(1144,5050894460773731803735194545209366),(1145,102816753819802),(1146,124524082079556089770410013),(1147,576510782230208537),(1148,2028404384168011861222355525255174),(1149,3416435),(1150,9150639005139001606187),(1151,75264635309051514633855159),(1152,8781704123664945242247),(1153,130853628108839),(1154,16376365117),(1155,14764908605),(1156,134156593750236),(1157,1116999922856960055),(1158,15436218470),(1159,32644945066126123295170586),(1160,15839494325),(1161,11585073225236054728730),(1162,1085497268072218825),(1163,108208048306936699987705926),(1164,13873000952519625211960),(1165,134155184119995),(1166,9150449851754151936057),(1167,157236269916185),(1168,1080943079768596527),(1169,105562780467247),(1170,864770298594459695),(1171,3449191),(1172,8412710712439907877058),(1173,136903694655641),(1174,614091106047893552814687387848),(1175,9039931536143424225474),(1176,1121521666105114818),(1177,589330792407513660247492878400),(1178,13872528070710124879897),(1179,8634112159971199967296),(1180,9187577558973267247304),(1181,1071985915675852939),(1182,1914089222441615402),(1183,576524531696156754),(1184,188022394601497),(1185,106115020226720),(1186,1085489569477165209),(1187,74960522106096258303393944),(1188,1085492868750647490),(1189,34760602292582301121052751),(1190,1094477526070509718),(1191,1117014767137194136),(1192,594281949430136196598580445378),(1193,100617260679225),(1194,1094477526070542490),(1195,122060556279968),(1196,15839494205),(1197,8892389114799325806786),(1198,842273747780214938),(1199,12215287862),(1200,74962330098709955241115842),(1201,15839436988),(1202,157232310468633),(1203,1094498968359362743),(1204,828762948898070675),(1205,2842911),(1206,999920077314203793),(1207,576511335945879578),(1208,9187564047074739167408),(1209,2028466290842674116885172300431366),(1210,1071983718934585510),(1211,1099011915513651410),(1212,737297),(1213,8781695141208057774274),(1214,264950604278852041718247342159),(1215,3394610777814538125334),(1216,247615513981974117185715519494),(1217,3473536),(1218,1053925883809448025),(1219,1026940025743884441),(1220,62480206769723252257225476491819876377),(1221,1558296054712582173),(1222,12765628834750780792861),(1223,134702725243050),(1224,1288061931168702486),(1225,85772108693537),(1226,133605831155925),(1227,262466865186225991416331452422),(1228,1099011914909311159),(1229,9039931528996330160309),(1230,70370891874326),(1231,576493191252230170),(1232,2629760),(1233,837739904669843478),(1234,16175161566),(1235,614090803816416130059610947782),(1236,576517383058481174),(1237,157233854021658),(1238,130307027828941),(1239,576510784042172438),(1240,1121530463808970968),(1241,15302295723),(1242,1288079524898275357),(1243,1071984270165958727),(1244,157231907807249),(1245,123616834470152191827386402),(1246,93696068076206599713513494),(1247,1121502422705299616),(1248,1558296054712582203),(1249,105560834465856),(1250,9187573051525080752340),(1251,132502896590993),(1252,16309387477),(1253,576496490458316832),(1254,74962256253171468594249872),(1255,869297544366366874),(1256,1099008066752938178),(1257,14942272563556993163270),(1258,1121528814205984976),(1259,1414163272303001629),(1260,10551947470165225160721),(1261,1292583676697788442),(1262,576523980396781594),(1263,2028448958170856148560897942634506),(1264,164715443065075300034506961113725666656290),(1265,1288079525166899232),(1266,851282596369686674),(1267,1058449279075868826),(1268,1085489570752209041),(1269,122059549286545),(1270,576496490189815840),(1271,1117025764669882573),(1272,12766200846878434131994),(1273,10552375365460568571926),(1274,1071984270166769703),(1275,1094477525197996179),(1276,132506923532469),(1277,74962256325246109492125894),(1278,103366642786331),(1279,3039579),(1280,1052321879954918158025959948358),(1281,8781713157805590683853),(1282,1117025764334338265),(1283,1558295504352788539),(1284,1103484725190959258),(1285,1085473625686147217),(1286,8966180598543021744322),(1287,132506923376816),(1288,133605830860978),(1289,1504253408134668358),(1290,297137347494716228791800496162),(1291,106115422830746),(1292,4243192539750364233750),(1293,1089975025887764626),(1294,8929066404872709161106),(1295,1666466560019677234),(1296,73449401725068867697614982),(1297,72846193346999095907319961),(1298,12765628834200420999227),(1299,12765664871794136965179),(1300,247615513981987630186171219978),(1301,30226503171629349320851490),(1302,2028448957264014187361744988545030),(1303,1540287703315791951),(1304,1053945679448522926),(1305,9150675063626861609140),(1306,1090003616747094217),(1307,1540294300586934294),(1308,1540294300586934342),(1309,7158178969948368552070),(1310,4243165518151660650518),(1311,1094505016747335892),(1312,136903694680245),(1313,136903963148469),(1314,102264782405655),(1315,73450914551760238665105602),(1316,9187505491482148094112),(1317,134156190974157),(1318,14564352146),(1319,133605428265141),(1320,133606502006965),(1321,14765433011),(1322,32039412254177977467813894),(1323,8781704123664878059658),(1324,1094478076094881962),(1325,129207583015050),(1326,869297544567718041),(1327,15302295731),(1328,1094478076094660755),(1329,869295345544462493),(1330,8117414157133615882380),(1331,589329282578656986125404045506),(1332,103366643761299),(1333,873796744135131270),(1334,133603750527158),(1335,96218677297201),(1336,3367548648892260790728930442054176270729756678),(1337,8929066404873044705419),(1338,1040432681274695830),(1339,130857186001071),(1340,71939609680754869359984774),(1341,71939757254709658328088714),(1342,6272586602631016144947),(1343,15369437304),(1344,1878064824006098994),(1345,576487143736950822),(1346,11437499272096421175334),(1347,1117025764334076083),(1348,29922832695026112912244742),(1349,1085496715900305582),(1350,8781690634855624401031),(1351,9187564047074940698790),(1352,13651113095330943262770),(1353,9187564047075276095689),(1354,136905506963668),(1355,136905574211810),(1356,16712098018),(1357,131951059927119),(1358,16107307120),(1359,102264245706810),(1360,12483428410),(1361,131951059927087),(1362,9664315439),(1363,1179695),(1364,103366643605651),(1365,188022394601527),(1366,85767141941275),(1367,102265051004955),(1368,1080966175620202523),(1369,1425552),(1370,864753256096997423),(1371,12885426223),(1372,8929021365024385925136),(1373,16241819762),(1374,12483723322),(1375,1071957328373563527),(1376,12886376512),(1377,1071983720075149446),(1378,8966189605742276296870),(1379,1035933472713662528),(1380,102816753819818),(1381,1099011912359174291),(1382,1071983720074371111),(1383,9003087596936681054346),(1384,8966144543354501931158),(1385,9003105614084372316335),(1386,16309330146),(1387,8191277710015483584660),(1388,1058470169796796554),(1389,1089998668676251814),(1390,132507124932816),(1391,16175194339),(1392,136905507045564),(1393,8486321992267675230262),(1394,247615513981987629636415406086),(1395,134156526633148),(1396,9003092075247473909931),(1397,8855306452925152616608),(1398,8781708649256550097071),(1399,122060555944025),(1400,1026937277300359313),(1401,1071953480082710663),(1402,13577348635934797389872),(1403,106115422945456),(1404,1062974869808365756),(1405,136905036882101),(1406,75264635367611505741332674),(1407,72846193346999097384140994),(1408,12215058455),(1409,12080775184),(1410,134156593750204),(1411,136905439977586),(1412,15436513382),(1413,12765628834750780792858),(1414,134155184021661),(1415,13355929156955920621615),(1416,1121502422369714342),(1417,1116994972370542650),(1418,1116992773347287094),(1419,2028404384168011874736454016098322),(1420,136355549880529),(1421,15772401710),(1422,131955691233424),(1423,1103483076057931942),(1424,15503966383),(1425,8929061902373466046630),(1426,1099010266178953404),(1427,15772401839),(1428,549710666226090511218712379526),(1429,129204428857483),(1430,8117414157133615890576),(1431,106115154485408),(1432,16174948399),(1433,136902151209113),(1434,58639839069350577686372486),(1435,74961998034774437586477204),(1436,73146875099735434166681735),(1437,72846340947968885301567633),(1438,106115154485424),(1439,8781677105915941486767),(1440,869298094457921712),(1441,12618662943977101787158),(1442,16175055023),(1443,106115221594272),(1444,846779546229506194),(1445,15973834981),(1446,75264635363083714307678375),(1447,896326621125189899971633610794),(1448,75264635363083714307678358),(1449,9150666055327894225062),(1450,14462490573459618586630),(1451,9003105614086855344295),(1452,1121530463808970936),(1453,9150675058121249792105),(1454,136349106503727),(1455,16644472952),(1456,12765628834200420999194),(1457,13355924648408021327914),(1458,1117027410178916504),(1459,85772310077578),(1460,122607359090854),(1461,1666395641519816795),(1462,13651108587333000847410),(1463,1859764),(1464,125356876423347),(1465,15302295719),(1466,125356406530182),(1467,1089950282312196177),(1468,7121289990348647784615),(1469,128658095980719),(1470,1540294300586934297),(1471,7626800101776549144912080545464376),(1472,1026923531659985050),(1473,1094478076094898346),(1474,842270998262898835),(1475,1094477526137757831),(1476,12618117945200270843926),(1477,74962440810706193436082361),(1478,828762948696760467),(1479,2028374673607142817089751238328326),(1480,34760565385583354886971471),(1481,1040432681274720431),(1482,11437499272096421175318),(1483,124807120625834),(1484,136904432885943),(1485,102816485359770),(1486,15704948842),(1487,1474638),(1488,1035927975088218151),(1489,5387097863744825974831),(1490,13087752347),(1491,170428060852262),(1492,1288061932712206361),(1493,133605830910133),(1494,96718788444595699669393440),(1495,11806492703664571342873),(1496,16711983320),(1497,94909458278090400059498522),(1498,72543223887199210361200780),(1499,1035911484024561697),(1500,4464621008333423632416),(1501,869298093920878737),(1502,106115489980561),(1503,136901614051406),(1504,1099011913835569335),(1505,1117027412326547608),(1506,131406874632330),(1507,10847144907794660253719),(1508,1914089222441812010),(1509,6936818046012461826195),(1510,14351864159359312551942),(1511,136905573728409),(1512,792353562686036554479437283360),(1513,1085498367650693265),(1514,114359947468889),(1515,68916963045286772877795473),(1516,12953329711),(1517,133605830836370),(1518,130853628157995),(1519,96768768688167),(1520,136903694753973),(1521,1121529912375124149),(1522,68916963045296670764171409),(1523,14351864157160289263626),(1524,8892402597006006100102),(1525,544971292731113504),(1526,616568194683276969129658228881),(1527,129204428857510),(1528,75264524628596969726034080),(1529,8412715217688131215505),(1530,136905506914492),(1531,4722884429816101527578),(1532,106115490029721),(1533,120958897037493),(1534,13872496542763753201720),(1535,1396146124410372123),(1536,1121502422705283232),(1537,1010270902122921207444747485234),(1538,1823994136123162642),(1539,132506923434160),(1540,8412715215489510949024),(1541,136905573802137),(1542,15839207605),(1543,96718788480624495413166097),(1544,134156258082877),(1545,1121529913986039992),(1546,1121528264315543731),(1547,133605830877365),(1548,1639371844329496620),(1549,508942496047685664),(1550,4036587345214876296287292840751223722029154338),(1551,1121528264315601077),(1552,4722911480553876881456),(1553,576519582752784426),(1554,103916131229862),(1555,247607957531410640065261748242),(1556,132502896386091),(1557,75264044986228354928099488),(1558,1026942225102684305),(1559,9150404801458388541468),(1560,130853696225326),(1561,824258249557745814),(1562,1121530462600626337),(1563,960671696029278924051612762146),(1564,12886081600),(1565,10470162460),(1566,1090003615001493583),(1567,16241524850),(1568,14942272563557865635867),(1569,16241770610),(1570,16107044911),(1571,136905506980020),(1572,125356406440091),(1573,1117023007769755754),(1574,1067432284041068560),(1575,1012665177679282908346349535261),(1576,1597487),(1577,1474607),(1578,1062978719978348724),(1579,9150404794861318774800),(1580,7158165463545855164550),(1581,125356675096756),(1582,131951865233435),(1583,13466420430076284846086),(1584,125356876398746),(1585,125356876398748),(1586,1026923531659845782),(1587,126456722677824),(1588,12482723887),(1589,12483674170),(1590,806214706070511642),(1591,1693423836756484184),(1592,1121528813870317752),(1593,130857454854339),(1594,10470252679),(1595,534845714274322054591687049350),(1596,125357010673818),(1597,837769592356388891),(1598,136903694917816),(1599,8117382631936224346265),(1600,58639839069355527435075730),(1601,269901153960467280018316476444),(1602,13208413754460270772303),(1603,1121529912375025817),(1604,1612345298024783910),(1605,1094478076094881946),(1606,126456924520550),(1607,83568118734881),(1608,103916398821404),(1609,1116992768381034553),(1610,1116992775226138681),(1611,12080873500),(1612,1071982067720773798),(1613,16107602032),(1614,13651108582384392953911),(1615,1121529913448792245),(1616,1121528813870252237),(1617,108203104088588605979025455),(1618,132504104607791),(1619,11437733490063571353655),(1620,1121529913180700884),(1621,1288131751163723798),(1622,15235293373),(1623,127005875372078),(1624,1099010266178789557),(1625,16309321908),(1626,133605830926517),(1627,12214452247),(1628,657604719695413327),(1629,1474650),(1630,1080990361922953287),(1631,136351925075995),(1632,136903694672053),(1633,1099007516997165250),(1634,10552375365464662589472),(1635,1876015),(1636,8929075414271926919334),(1637,101167150817400),(1638,1089977225380601970),(1639,15435874351),(1640,1062978719843737770),(1641,83571004612686),(1642,4722911480553876947000),(1643,1414180314800414770),(1644,102258473934875),(1645,136349106503759),(1646,16644178040),(1647,1288115259294613526),(1648,16376553667),(1649,576527280541990937),(1650,1540297600732454937),(1651,83572548124705),(1652,1080980472493310064),(1653,1080949682677350433),(1654,1288061930967343126),(1655,68916963009263475698696345),(1656,1085498367852429516),(1657,1089956881932107809),(1658,130853696225424),(1659,85771571175457),(1660,9664413775),(1661,6862837384138998415382),(1662,1558296054712647739),(1663,3394610782212584636438),(1664,1876112),(1665,7038449263860948981088738060009498),(1666,1425487),(1667,85767947296801),(1668,105563586494497),(1669,85772108152865),(1670,107215268880409),(1671,105562780590144),(1672,999917878022512785),(1673,75264044986221757187235997),(1674,124807523049625),(1675,105562780581921),(1676,136352327802958),(1677,136352327802970),(1678,8892393615649100128401),(1679,960678044181140015910979174434),(1680,136355549028430),(1681,1117024664687747178),(1682,136355549028442),(1683,5387097863744825597981),(1684,1117024664419311718),(1685,999917878022512687),(1686,2066283055127843782681),(1687,614087779435475917877476524110),(1688,1288079524898250777),(1689,86447346507247450219020379),(1690,1094500066394595482),(1691,8855473083357954695207),(1692,1116971881082658863),(1693,125904550895649),(1694,133053860290674),(1695,136905507086557),(1696,396355252263272473),(1697,1121529913180397753),(1698,1094475876803174520),(1699,999920077515530287),(1700,282274207677235546701974167562),(1701,864770297587572761),(1702,16712081522),(1703,75264561364439886183399594),(1704,891425033308082321392344514600),(1705,9187568525932603293872),(1706,75264635363104607310381231),(1707,1103487474238668952)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576200,get4 s2576200 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576200 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32ba650c3c11941 0x32be1878bad03c6 0x2c7e1508b1f0b25 0x16526acc3a908c9) (w 0x7ec3784d5b8aea 0xc00580d29abb 0x35860c581ce9abf 0x5ea50ac1951429)) (q (w 0x204093417b9ac2 0x2aea040c0b301b2 0x2eec3c14d618552 0x1e0e66681290fea) (w 0x1bc2666cae50865 0x1e0e38a87830262 0x33ca6b1c59f0a69 0x35866b087838f06))) (q (q (w 0x1cd40968ab91885 0x4a46b083210606 0x358409d8aba9ac3 0x4d43e447838f06) (w 0x1cd26b0c6f10f06 0x1f9440a812f0272 0x35866b087830f92 0x1f246b081330e29)) (q (w 0x67c4cf47838f06 0x198e2d986629ac3 0x35960a3898708cd 0x1ef226cc2a309b1) (w 0x8b45c24d67946e 0xd2c4658ac6970b 0x35ae09887009ad3 0x5526b6c2031a1d)))) (q (q (q (w 0x9f413d817d045a 0x35c60bf84a69adf 0x16b41c584430b4d 0x9bc566840e9ae7) (w 0x2b362d685c9112a 0x35d627b8a0f15f1 0x35de10d80eb1139 0x28dc2348a110f91)) (q (w 0x1994352889509a2 0x12745634d798cce 0x1f12563c5ad0696 0x2b94276846909a2) (w 0x13042b0833512ee 0x1f246338353069a 0x102c51b840d079e 0x178c2f2868f112a))) (q (q (w 0x1eec3de87450f7e 0x35f60a38d0e9af7 0x3f607c80ed01f9 0x1f246bfc3d90869) (w 0x93c07e85511af2 0xfec1f980bb0b4a 0x261c1a48ac10e02 0x1f1427684fd0706)) (q (w 0x1f042d68c070a62 0x10443dd87bd0f72 0x2b021f9c453089a 0xfcc2948d799222) (w 0x1c8a1f9c375089a 0x2b046bd82ff123e 0x10742d287010176 0xfcc4638589084e))))) (q (q (q (q (w 0xfce3de8411089a 0x15bc2c982550b49 0xfcc6c1cac11b03 0x33342184d85918e) (w 0x22442f18175117a 0x1e240bacb01123e 0x24ac15087011a12 0x3b43e182811582)) (q (w 0x1c8c1ae84bd0b26 0x10dc223888f0b32 0x1efc3dc87c11b0a 0xfcc3dd87bd0e8a) (w 0x30342c94ccd918e 0x33345608d858ade 0x21fa666c3f3118e 0x223c30886df1a3a))) (q (q (w 0x18463dc87c11af2 0x2ac3e44d1d999a 0x1ad433383351092 0x12ec4c687c318ce) (w 0x10fc44785990e46 0x1ee43e08437088e 0x1f1425487bb0f7a 0x2ae6668d1d09ee)) (q (w 0x3594380841b1a81 0x1ee43e080610dbe 0x21644f187889a83 0x27c43b7866b1176) (w 0x100c3d083cf121e 0x169416d825b05ea 0x319c25d83490ae6 0x13b43dc87c11a82)))) (q (q (q (w 0x1f141c1852909fa 0x4a43dd87bd09ee 0x36043e5852708ce 0x333468e8ac10156) (w 0x28242d243f387e6 0x3b407e87a10e46 0x2ac1f980e901f2 0x247a055c7bd1582)) (q (w 0x1ab438083f390b2 0x155c3c4853d054e 0x292a293c58f11e2 0x149c22689310b1a) (w 0x1ee43e0853708f2 0x1eec56384690f7a 0x2ac1a584a502ce 0x125a293c5ad18ce))) (q (q (w 0x20fc2c789f10822 0x2ac29387c90ac2 0xac224bcc670696 0x163c1268271084e) (w 0xf643e485610aa2 0x319c2528497079e 0x2ac3de85ad0696 0x109c684838884e3)) (q (w 0x15bc56044978822 0x9c424b858f094b 0x1e22138c7230156 0x2ec0658701054e) (w 0x32c477427184e2 0x2b243c487c90f42 0x11a40cb829f066a 0x247c26884d50e02)))))) (q (q (q (q (q (w 0x19ac33388590d4a 0x169421b843f0866 0x2b041c1825504b2 0x184427684f70f8a) (w 0x1ef41408271118e 0x1e22138c7230f76 0x32c3e1876f14ea 0x28f42358ab70162)) (q (w 0x11a419a8ac70f92 0x10cc33386a509a2 0x2ac21b843f0b32 0x1f141c184ed04e2) (w 0x1eec3de861109ee 0x103c45f89f0892f 0x32d43e483d90a4f 0x1dbc6b48b930d6a))) (q (q (w 0xb6c17a87a1121e 0x1f141c184ed0156 0x2c43dd87bd09ee 0x125c529827104f6) (w 0x149a41fc6111582 0x1f2423c83d9158e 0x20fc2d285690a4f 0x1eec3de827b0162)) (q (w 0x294c27b82710156 0x20fe3088ac1092e 0x2ac3dd85270f79 0x27c434984d08a4f) (w 0x154450883cf08d2 0x1e2406585270ad2 0xe0c24b8a53107e 0x13b427b87c51582)))) (q (q (q (w 0x125e3dd87bd0c22 0x1c0405d8d7b123d 0x10442268427083a 0x9c424b88c70b2a) (w 0x9c605587bd0e46 0x2b0224bc4a50b21 0x111c2c685a504aa 0x111c05584971b06)) (q (w 0x9ec3c440ab84e2 0x96429380b10196 0xbfc52985a50ad2 0x231c30884f71582) (w 0x2ae13884470156 0x169416b8a091365 0x1e84391844700f6 0x2ac07480f901da))) (q (q (w 0x326a055c7c10f7a 0xd2138c0ab0b6a 0x12fc1ad813d0282 0x25241a4836d08ce) (w 0x342b6893102aa 0x2dbc5af8011000e 0x16b413884fd02ca 0x169c44980ab0b66)) (q (w 0x5ca01ac4470b4a 0x14a40ec41558af2 0xe0c487858f0076 0x5945cf8b9d1262) (w 0x3e45af84ed0b5a 0x14642d08abd1976 0x16cc13888931212 0x162c62d435b8156))))) (q (q (q (q (w 0x25240aa852d12be 0x32ec03d816501f2 0x224c2d688810ada 0x166c2ab82db088e) (w 0xbdc138835b16be 0x2ac2d9803505b6 0x50466d4035888e 0x208425d836b08ce)) (q (w 0xf6423c869108d6 0x252426583830692 0x20143fb89ef105a 0x15cc3f38c4b1056) (w 0x16942ab856f0ad2 0xd448882ff09da 0x16cc2d684471126 0x1bca01ac0ab0b6a))) (q (q (w 0x1842338717028e 0x216425d836b123e 0x10d4235866b1042 0x25241a483d90d22) (w 0x15a42b9882d08f2 0x3b43f388190aae 0x9c63fb838313f2 0xf64234854d1059)) (q (w 0x1a3c21a84d1079e 0x1c5c48f85e3117a 0x18437983cb1aca 0x13f4625838304e2) (w 0x1f9c40c891109da 0x209a138c0ed0fee 0xc644bf819709f2 0x2cdc38b80bb0d9e)))) (q (q (q (w 0xbd429689150f6a 0xb6c12a859f04b6 0x11ac413435b886e 0xd441ec867f06db) (w 0x12a4410882d146a 0x14b448a85570ad2 0x125e3fb88050b46 0x1bcc01d8c2909a9)) (q (w 0x199c030806d0d4a 0x13b46258383131a 0x1144227835b092e 0x16b41388437111e) (w 0x20143fb87e71032 0x9c42d98b5e84e3 0x16d42d98737025e 0x1b6c0bf86ea84e3))) (q (q (w 0x11ac0cb89c703c2 0x199c35284d109aa 0x16b41ec89b5086a 0x1b401d80610706) (w 0x125e4b5843486b7 0xd6e1ec838306b6 0x2e7c252c9311b01 0x129465d44bb8f9e)) (q (w 0x12945ce44d58fa6 0x12ec26a835b0fba 0x13f427b859f025e 0x9c46a6848909da) (w 0xc02252c0ab006a 0x224c48884f998c6 0x2ec46c284f88a4f 0x1f3a27cc527089a))))))) (q (q (q (q (q (q (w 0x2400780131972 0xd427c82708a4f 0x3b426a45798156 0x122427e859f094a) (w 0x2ac01a82710af2 0x2d644a5872e894b 0x1cc46c082550822 0x13dc2cf859b192e)) (q (w 0x1c9c39484f909da 0xd41388d4d094a 0x11ac4be44a58156 0x32345c8869a89f3) (w 0x4c3e987cf1ae6 0x11dc2548009001e 0x2a4c4ea852d111e 0x16b42d38437089e))) (q (q (w 0x1f722bcc8ab0a6e 0x12a425f888f09f2 0x10dc22685990b1e 0xd6a27cc3d909ee) (w 0x2e741adc12f01da 0x13b42d2856f192e 0x9c46a6857909ee 0x206c1ad872e8b17)) (q (w 0x11342cc84f91362 0x13dc27688ab0b16 0xd6e1388d4d0af2 0x24c425d859915f9) (w 0x135225dc4fd0f9e 0x32ec498856f15fa 0x13f425d835b0fa6 0x353425288ab0af2)))) (q (q (q (w 0x9c601a80ab04e2 0xa8438981750f35 0xa04407875f1256 0xd7425e881d1936) (w 0x1664447858f0b26 0x20444008437089a 0x326a0bac7f30fc2 0x1534414435b9b02)) (q (w 0x134451b83cf08d2 0x22f43478895086a 0x208c2f185e50706 0x1c4c27d80bb123e) (w 0xd6c20884271262 0x1fcc3f088111002 0x15bc64d435b89da 0x3920bac17506b6))) (q (q (w 0x1bbc0a38033054e 0x18405887130f36 0xd6e093891f136a 0x33a40a383c308cd) (w 0xd6c38986ef111e 0x1f84408891f00c2 0x11a4271882286b7 0x10d429e837d0706)) (q (w 0x1c4a252c8bd11f6 0x178c48f835b084e 0x158441483d9094a 0x326a252c5570ada) (w 0x12942d0844d1b0a 0x20043f9812f02ea 0x9c462e8733118e 0x2ac2da85ad006a))))) (q (q (q (q (w 0x2ae0d68d04806b 0x1b7a0bacc5f09e9 0x16cc3d0427193d6 0x16cc41644a58f6a) (w 0x16d43e444bb8f92 0xf6440044d59052 0x20ba27cc9c30b6a 0x16d456045799592)) (q (w 0x21dc21e458b9936 0x125c4da459f8832 0x9542c5461181da 0x108c463458b8b4a) (w 0x209c2d987c48ccf 0x2d7c2d98ac08cff 0xd45a282068d23 0x1a1c2d98746840f))) (q (q (w 0x1f043dc83488d0f 0x1e82349cce90b6a 0x1c8a367c7b10b6a 0x2002417c7330b6a) (w 0x1c0241fc7bd0b6a 0xac243bc7130b6a 0x15842fa87791782 0x10c41e784f909aa)) (q (w 0x10dc4b285e3117a 0xac643b883f118e 0x143c2768a010cb5 0x220623583511296) (w 0x5d60d1819d02e9 0x22ee3ee89310cfd 0x23be3e789311a31 0x24c225dcb070975)))) (q (q (q (w 0x1f0c2d988210fb6 0x3c0098686921f 0xd45a246878012 0x107469c89229257) (w 0x248e495803b0796 0x25f625c850318e5 0x2400780131745 0xec1e588ef1292)) (q (w 0x224c49183c11256 0x2b7c2d7492388b2 0x1a42495c035132a 0x3e425285a505ea) (w 0xfec32b88bd086a 0xf6445d88ef0706 0x256c68d892b0976 0xfe41a183470676))) (q (q (w 0x17a4487433b883a 0x1044477833b0a1e 0xd468d892b0976 0xcee1a18347083a) (w 0x24721fcc06d1a31 0x10dc21744a58bee 0x195c27688bd140a 0xe0c287894b07b2)) (q (w 0x3464208890f1a36 0x58c348467f8cfe 0x243e22189ee8d23 0x19fc23c850314cd) (w 0x1a1c348890f12b6 0x2d8a19dc4bb0676 0x1a9401d8495039a 0x11ac32d85051092)))))) (q (q (q (q (q (w 0x3234287888106a2 0x22ec004897d0fa6 0x248c20888ef1262 0x143a33fc33b0976) (w 0xf64404842f117e 0x1fec4ea84370706 0x12243f68893101a 0x12ec49184110cfe)) (q (w 0x141468244bb8676 0x110c19d892304a2 0x13f44888b9f0976 0x2422128c4bb0886) (w 0x21442438589111e 0x94427b88730a02 0x94619d84231246 0x94429b8d4d07f1))) (q (q (w 0x94601a8b450076 0x107401a8b7b1529 0xcee2658251118e 0x20ec417807b0b49) (w 0x110c2138877123e 0x199c463841d0d26 0x118a1fcc12904a2 0xdac2c483f9113e)) (q (w 0x110c19c80350a16 0x199c463841d0d26 0x16d440e43f984a2 0x228c0c28c670977) (w 0x143e1c182510822 0x6fc00e80870349 0xf450c84d7057e 0x11ac1a8894b092a)))) (q (q (q (w 0x1a9442487df103a 0x22f421a88fb0cb6 0xe0c1ec840b0cae 0x144c4a587c2810f) (w 0xfe428780870b6a 0x197c32d8859110a 0x11e40e384110816 0xcec26a83d90996)) (q (w 0x12ec3e1408784a2 0x21dc05d8086834b 0x341412888c7084e 0x1fca043c251107e) (w 0x2c6a0dfc7bb0b6a 0x16d441182bf80da 0x9440df8087006a 0x26e4138882e8677))) (q (q (w 0x28dc32f8859123e 0x13543de80bb01fa 0x1f1427d84c10b4e 0x110c0df80870676) (w 0x109c20e88770d26 0x104412888c70cce 0x5042304087806a 0x28ac67e40fd888e)) (q (w 0x178c36788bd1382 0x21dc684891f0562 0x10dc447835d0d8e 0x1d143df87b90f82) (w 0x21c07e882f01da 0x162c2c94251806a 0x231c2b6808704e3 0xd4128845f15e2))))) (q (q (q (q (w 0x343c3dc87c1010e 0x86c13742518f7a 0xcee07781548563 0xfe612885b51535) (w 0x231c578856d04e1 0x21c22f88110fc2 0x9442da83f9006a 0x694234818c84e3)) (q (w 0x15844bb854d0d12 0xdfc26a867106a6 0xf3c27c83d115ca 0x263421884331046) (w 0x178c2f288bd124e 0x21c62e812f06b6 0x1f7c3af88c70aee 0xd7421f8437101e))) (q (q (w 0x16d440887e1111e 0x111c417883f04a2 0x221c604418d84e2 0x1f742808850834b) (w 0x9c61f2840284a3 0xd6e447845d1469 0xfe637985b30dbd 0x1e41d5804903b9)) (q (w 0x14cc298888f06f2 0xf2c07e820308be 0x18401d83f90a0a 0xd4343869100da) (w 0x81a03cc18d010e 0x223c25f89711676 0x1e42828add087e 0x247c3824207831a)))) (q (q (q (w 0x4c00a8677028e 0x21641038009001e 0xf641c1842f0cd6 0x10dc0c680791a9a) (w 0x2cea103c45d088e 0x1f4c372888f097e 0xec2828add040e 0x1e40c6806d00c2)) (q (w 0x1922103c45d087e 0xd440c286470eb2 0x31cc4bd43ab8706 0xeac37584b907f3) (w 0x141403086e507b2 0xf1c1e58b310076 0x11e4103845f0766 0x14dc04380350996))) (q (q (w 0x81e0c680791a9a 0x313442886cd1211 0x141403086e90dda 0xf1c1e58b310076) (w 0xeae286845f0782 0x1bb4626885106b5 0x1f74447435b8a1a 0xd6c1018971180e)) (q (w 0x18401d850515ba 0x81c1d5845d00da 0x353429b8087006a 0x5203cc18d00f2) (w 0x69200ac00f0026 0xf2c03086e90dc2 0x21c01a807908ca 0x226c57f4079831a)))))))) (q (q (q (q (q (q (q (w 0x21c3f687cf006a 0x1a0c03c81bf1a32 0x346422f8aff0ada 0x1e40df87cf0fda) (w 0x2e7a01ac035010e 0x12fc2c7818d8ade 0x1f3c68c8035111e 0x1e40df87ed010e)) (q (w 0x1e61ec840e806b 0x1e9a043c0e91339 0x219c0dfccdf13e6 0x13dc4288af8840f) (w 0x138c1cd838a86b7 0xeae2e888f48737 0x2da21e0ccc1173d 0x223222ecb451aa2))) (q (q (w 0x20da24ac53f11d6 0x155c2d044bb8266 0x1fd41ec893f097f 0x1eec2b88b9e8983) (w 0x14740f881ef15e2 0x114c1d989830b96 0x12a43f987ed0f9e 0x135614b870683e3)) (q (w 0xda64bd83690939 0x1e3c28d817f03b5 0x130464e84ed09be 0x23ac23484730fea) (w 0x76e4c185cb111a 0x134c16d84ed15f1 0x25d40f081970ad6 0x1a3c3d287ed0f9e)))) (q (q (q (w 0x137e3f88d210362 0xa243dd8cad0639 0x5fc3c78ba70502 0x1fcc0ed84df02ce) (w 0x3e423483b30fee 0x22342e487e90f4a 0x25642b541db9a42 0x137e587819f09da)) (q (w 0x90c1c881e713c1 0x7ac28d85150ab2 0x13b449f84350a86 0x1fd426083d913ba) (w 0xec26f87f108e6 0x23ac34785cb03b6 0x6c44c180f90c76 0x1fac3d28863111a))) (q (q (w 0x1fa43f9874d0f9a 0x11a41d98d210fee 0x146c48d8ab483b7 0x24fc2e584ed0aae) (w 0x1fd41ec89830982 0x7ae1d284fe83cf 0x2bc416d8d171759 0x211c4e485a70f76)) (q (w 0x11cc2e8862d03d6 0x1fcc3f687cf03ce 0x11a41d98d210fd2 0x16b4227845703b6) (w 0x345c0fd830e83cf 0x1eec57882db0dc6 0x13b442389c90b4e 0x113c3f987ed0f9e))))) (q (q (q (q (w 0x146c5ee84d283d7 0x1a3c2e5862d03d6 0x11e40d889830ba2 0xecc69087f30fe2) (w 0x113c22b81db08d2 0x79e0f387750b5a 0x169417b82f518c5 0x1fd41ec893f0aae)) (q (w 0x11a40ed81e708e6 0x34843f487ed0b5a 0xda20edc457089e 0x1f3c2d681db1632) (w 0xecc690885683b7 0x1fcc0ed87ef0956 0x250c5cf41e78fee 0x1302121c7bb03d7))) (q (q (w 0x159c27687f508d6 0x1fc44c185cb0a2a 0x113c1d98d210fd2 0x1fcc0ed87ef0956) (w 0x1f3c57883c30fee 0x1a841cd43698fda 0xecc69085ad06d2 0x1fcc0ed87ef0956)) (q (w 0x7ec12143698fee 0x79c0f183690dc6 0x7aa0f3c7f308ae 0x19f45b4436988ae) (w 0x1eec0fd851d0d3a 0x12ac1d98d2106d2 0x1fdc3f981db0fde 0x22e437181e708d2)))) (q (q (q (w 0x1fbc25583b31a42 0x2acc0ed87f70fe6 0x145427689c886d3 0xda457889830b96) (w 0x1fbc25581e708ee 0x1fb43e783b303b6 0x76e69087f70fe6 0xa5c0a083210f75)) (q (w 0x247c42687270502 0x218c2e687e90836 0x104425f884083cf 0x13b444686b908ce) (w 0x12ac4c185cb0a2a 0x10cc020806e86d3 0x174c46b835513a6 0x2da42df815f02ce))) (q (q (w 0x1d343e687eb0522 0x7e43ba81e30fee 0xb6c097830c80df 0x155c22385a30e4e) (w 0x12ac3f4806f0b06 0x1ae4431863b0fee 0x1744316888d124e 0x90c21b81c309da)) (q (w 0x79c383814700e2 0x1be3fb81e30956 0xa8c3c78ba1174d 0x7bc3dd83210502) (w 0x1c1c0a3836900de 0x17242e5851503ce 0x12340f1888d1306 0x2e9a037c7f70956)))))) (q (q (q (q (q (w 0x59c0bf878f1926 0x16b40f7877503be 0x79e44685c903c6 0x79c3dd814b03d5) (w 0x1be0f1806f0fde 0x172c28d84ed1819 0x178448f41e79306 0xc4438387270c5a)) (q (w 0x7ae09481470282 0x19c42f883d10045 0x13c427785bf02be 0x13b42ab85a28487) (w 0x10fc51f436985b6 0x7aa1cdc473141a 0x52c0a387bb09aa 0x1044223846683d7))) (q (q (w 0xc2c39383690b0a 0x172c316812f0a36 0x260c2e889ed0d72 0x34843fb87f3111a) (w 0x26dc51c436983b6 0x12a42bd857f127e 0x260c32e85cb0a3a 0xf0e2d683d910c6)) (q (w 0x11cc1ac833d0715 0x15fc27682430fe2 0x147428d84a90962 0x218c4c1865d0b96) (w 0xa5414883c30fea 0x1f343f585ad06d2 0x1fdc3f487f30e9a 0x2e7a121c7ef1a42)))) (q (q (q (w 0x1eec1b4c31d05f6 0x76c03781eb0486 0x1fa43fb8d210fe6 0x7ac0f38b9e83d7) (w 0x1fcc69081db00de 0x11bc48f870683cf 0x1134223888f0e4e 0x7ae3f487ed0f9e)) (q (w 0xbdc3dd877f0e4d 0x79a121c2db05e2 0x1fdc3f9806f1842 0x7aa037c1db1a42) (w 0x219c22881db0986 0x1c9c07689dd0fea 0x10dc69087e9088e 0xe0443a41e7891a))) (q (q (w 0x25bc31d83d10866 0x1fd41cd87f110c6 0x1c9c1ae80ed13ba 0x79c3f78447111e) (w 0x1fb43e687eb0f9e 0x1bc0388d210fd2 0xd7444741e7886e 0x10cc1e8838f10ea)) (q (w 0x218c07c863b12de 0x1f3c21b81e70f4a 0x1fa43f687cd0fd6 0x79e03780711a42) (w 0x1e9407c89050cd1 0x155c13d8bc1041e 0x1e3c20685810162 0x18f432e86b90502))))) (q (q (q (q (w 0xf3c431888d109a 0x7ae3f483d90fea 0x32c3838ad10f1d 0xe063f680b10176) (w 0x7aa1c5cc930f75 0x1fdc1b2836706be 0x1e3c107863483d7 0x119c1fd8bc10aa2)) (q (w 0x270439387a50282 0x218c2e6863b123e 0x1fa41ec87f5079e 0xa344fa8ba686cb) (w 0x1c1c20d878f1a5e 0xbdc3b6439b8fee 0x119c1ba839b0787 0xd2c07487a50282))) (q (q (w 0x103421989c10e4e 0x197431d85c9123e 0x16b4431888d0b9a 0x2ec3fb841b0fd2) (w 0x1c1c1b283490e0e 0xe341c783951aca 0xf443fa81eb10ea 0x1f343f587cf07b2)) (q (w 0x1c43fb87e90fda 0xd9620d894083d7 0x3dc42783f112dd 0x193c2f885b70046) (w 0x3241af8875077e 0x104420584070186 0x51c6b28467071a 0x218c32e83650e0e)))) (q (q (q (w 0x1c403781e703d6 0x1d343e687eb0f9e 0x1fdc3f487f30fda 0x28b2011c1db1a42) (w 0x1f343f5896f07e2 0xef41dd87e90e9a 0x102c06480c30dc6 0x15641c087f480df)) (q (w 0x3dc3d285b70c1e 0x1f343f5806f01f2 0xeec3fb87e90e9a 0x32406186e3077a) (w 0x29d4559406f8816 0x213c42287ef0502 0x2aac3c787f700de 0x1eea037c40b0162))) (q (q (w 0x79e178824303f6 0x1eec0f5c1fb0a35 0x169c26c84ed0487 0x1334151824286bf) (w 0x83c1c8899704f6 0xb143348435008a 0x79c3d280f919fa 0x1fa43a6835f05b6)) (q (w 0x6c430f88630c76 0x174431689830b96 0x1e3c05880c30192 0x1374555840b00de) (w 0x172c436406f8dc6 0x7ec3fb898313da 0xa541228c4e83cf 0xeec11889ed1072))))))) (q (q (q (q (q (q (w 0x1d343e687eb03ce 0x4a43fb84170826 0x1eec0fd813d0e4e 0x1bc20884670292) (w 0x3a40d0406f8dc6 0x111c34687268343 0x1e3a0f3c4370fd2 0x1362121c7f717d6)) (q (w 0x79c037435f85e2 0xa0416d88e480df 0x7ec4f688390486 0x79e37187bb1a2e) (w 0xd7c3c780cb1339 0x1c9c07686e3025a 0x1fd40f387e9088e 0x76c011806f07b2))) (q (q (w 0x79e3f487f31a42 0x43c08882490145 0x16dc4c085d900a6 0x4b44d1801b00b6) (w 0x111c447872706ba 0x1d343e687eb0f9e 0x10dc1ed83d10fda 0x177c3f487a501f2)) (q (w 0x1bc37181e710c6 0x34840ed80230e0e 0x345468b40538fe6 0xa7c4d940a39346) (w 0x12ac3f78a75119a 0x1dd400086b10aba 0x16c05884050f1e 0x268c4f18aa50036)))) (q (q (q (w 0x1fb43a687cd025a 0xf6c1e883d90dc6 0x218c2e687a50fd2 0x982000c88d0d72) (w 0x15a452980a705fe 0x32c3c78b9f053e 0x27ec1a787ee821f 0x28c02e805b0696)) (q (w 0x261c1c6810f081a 0x1c9c09e84670822 0x16b4431865d0002 0x1fb43a687eb0f9e) (w 0xf643fa86e30fee 0x76c011870700de 0x14c3f487f31a42 0x345c0fd8bea8003))) (q (q (w 0x2e7a029c6e30f76 0x6843c740a394ba 0x14c0fd8839133a 0xe0405187bb1a2e) (w 0x1fd43fb813d0dc6 0x14e3f4806f07b2 0x1b8c09683811339 0x4029872701da)) (q (w 0x1c1c03783d90fea 0x76c69087e90fe6 0x23dc3f440018046 0xe6c146891880a7) (w 0x1fd41a583c30f1e 0x17240748b89081a 0x22344ce865d0d72 0x268c029872710c6))))) (q (q (q (q (w 0x35c098841b0176 0x16b401186e30002 0x34843fb87e90fe6 0x33f40948bd48003) (w 0x197431d8127146e 0x8e1ec80f90b9a 0x18941378903058d 0x16b410d80230c2e)) (q (w 0x14e06587e901f2 0xe441c38605034d 0x33f421a81bd008a 0x173c31d82c70586) (w 0x3e42a186ad0d56 0x28e5cc8b9280df 0x83c051821b0f1d 0x11a423c84cb00de))) (q (q (w 0x1be0e387f507b2 0x14c22784531b01 0xac2f589b30f1e 0x129c56181e1000a) (w 0x1fa43f685ad00de 0x14e3fa87a50002 0xd841c884cf0c81 0xb1c64e803f07de)) (q (w 0x2aac2078cfd086a 0x197431d861f11f6 0x86c13786170c26 0x59c0bf878f0196) (w 0x1e9407c87eb00a6 0x14e3f487f507b2 0xd841c8846b0c81 0xb1c64e803f07de)))) (q (q (q (w 0x2aac2078cfd086a 0x197431d861f11f6 0x86c13786170c26 0x1be1ec80f90196) (w 0x267c5a684930069 0x26cc0cb81d10542 0x26fa051c5ad09d6 0xb6c2ab82a5186a)) (q (w 0x6c41618541006a 0x199445e85cf11d6 0x11542ca410f8cd6 0xb6c25482a5137e) (w 0x6c41618491006a 0x1aa447d85cf1092 0x1fc423585430d5a 0x43c21a837d0146))) (q (q (w 0xf6407c80010fda 0x1e940b3806f0f1e 0x29da051c7eb0fd2 0x26fc22884551b02) (w 0x356a087c7ed0b5a 0x2672088c45306de 0x1c1c05d81a18266 0xa9415380350f76)) (q (w 0x34c17d801083b7 0x218c01a8597021e 0x9ec08880b10046 0x5f4051820f03b6) (w 0x1fac0b3806f0f1e 0x1e9407c80010fda 0x15d2037c7ef0fd2 0x94c58f85910846)))))) (q (q (q (q (q (w 0xd2051c2791646 0x8c0d88457063a 0x5cc16d86ab11f6 0x1fa43d280f902aa) (w 0x34c2ab84c481a7 0x28c3c780cb0002 0x14c23b806f0002 0xaac5cf40538fea)) (q (w 0x2194051c03500df 0x76c3c780cb0436 0x4029810f8502 0x1fd43f487a501f2) (w 0x114c0f8859480a7 0x43f488630046 0x14c01d87f50f4a 0x83c50f8bce80a7))) (q (q (w 0x2c405d827b0e0e 0x4446805311d6 0x4463f487f507b2 0x2e7c6608455165d) (w 0x4460008111006a 0x155c01a8c3506d1 0x1e3c06580d300a6 0x43c3fa80010222)) (q (w 0x1e9407c80010fea 0x28c00040538fd2 0x43e16d8bf481a7 0xa9c3834111861a) (w 0x5564d589650f1e 0x44417084470e4d 0x5542f0862d061a 0x1eea088c1330502)))) (q (q (q (w 0x2efc383811100de 0x1e9407c800101a6 0x2d1a088c0530fd2 0x14c0008565186a) (w 0x2e7a0aacb9f0222 0x304c00041db8aca 0x32ba0f3c11100a6 0x25943c785e10c5a)) (q (w 0x14a0f8c1330976 0x7c2121c0010ac2 0x2f3c2268707021e 0x1fcc0f382430b26) (w 0x1fa43d280f90002 0x1eec01a811100a6 0x4cc4b2405382aa 0x109c5df8594821f))) (q (q (w 0x43c0aac7070223 0x25744d941e790b2 0x1c1c5d7878f12aa 0x3a407687270222) (w 0x18cc3f487ed03ce 0x1bc18e41e78b56 0x247c393814305de 0x7c602980010fd2)) (q (w 0x40f8866f0e0d 0x83c14386c48487 0x3a43b682d50f1e 0xb6c0888707021e) (w 0x186412187bb03ce 0x14c00085ab10b2 0x44406985b88223 0x1a042ca41118002))))) (q (q (q (q (w 0x1be01a82f100de 0x3cc1aa81fb0ba9 0x103c430831101ee 0x55405d8133021e) (w 0x1fa43a687cd0502 0x19742d588590c66 0x1c1a0aac7ef10c6 0x10442138a370176)) (q (w 0x79c0aa859483cf 0x216432e82430f76 0xf6403785ab10c6 0x1fa43f981110fea) (w 0x23c2088c0530002 0x127456d846902ce 0x11a424f41558b5a 0x23ec5d3853d02ce))) (q (q (w 0x103c32f86570c32 0x155c06581550696 0x109c153858f0f1e 0x1fd41ec82810b5a) (w 0x137420741558fd2 0x90e2d6849d0696 0x155c1218469127d 0x13740f342438fea)) (q (w 0x1c1c05d82430b1e 0x1fd403783d902aa 0x44402980010fd2 0x232c1198a4c80df) (w 0x10243c7834b1782 0x1e3a0aac4111556 0x15445e0820f10ca 0x2ec26e8155079e)))) (q (q (q (w 0x108c2c6870706b2 0xa040888053084e 0x34e03780d30002 0x216418684b3021d) (w 0x103a0aac1330c66 0x76c2c742338cba 0x1be000806f01a6 0x34e1ec88a703cd)) (q (w 0x11a406985b90fe9 0x16542c8836b0aae 0x1f3c2d6811100de 0x2e7a037c0010fd2) (w 0x34e00080530ef2 0x197c42c891f1921 0x152c04d840b05aa 0x1fa406983cf149a))) (q (q (w 0x1c1c05d841100a6 0x42fa8001084e 0x44620e89c481a7 0x164c2b187ed1951) (w 0x403780d30222 0x34e0c6800080df 0x1974088c03510c5 0x164c22681e71236)) (q (w 0x1fa4029800101a6 0x24c2037c06f0fea 0x34e2c9844d1496 0x63615781f10e0d) (w 0x1c1a0edc12f0e4d 0x14c0008155177e 0x1eea029c06f0502 0x83c2e68053031a))))))))) (q (q (q (q (q (q (q (q (w 0x443288630b56 0x28c065806f0502 0x14e3c7806f0002 0x1bc02982a1173d) (w 0x7bc4f640018002 0x1f744c6867680a7 0x6c2037c009001e 0x93c2a840a39502)) (q (w 0x2ac169415584ba 0x10d41d7840e8157 0xbb45e58c80831b 0x4fe177813e83cf) (w 0x288a0f8c93d1305 0x27a121c9450892 0xaac64f409f84aa 0x163c6ab8594869f))) (q (q (w 0xd66155831a86ab 0x1b1a1afc0ed1339 0x2fcc4478369884a 0x14e2da805286d7) (w 0x9b412080830b81 0x18cc30c830d04d2 0x27b42d581f903ea 0xe1e12085c08703)) (q (w 0xe360d6850917a1 0x15121c7c0350ba1 0x168a1cac55709da 0x90a1cdc2f5131e) (w 0x99425b4243827a 0xeee146884484cb 0x2b2447984f70d91 0x2b2c1fa43bd981a)))) (q (q (q (w 0x15421e1c91b0aa2 0x8ae565822b07ea 0x27c20f8c38303e1 0xf645b043f591aa) (w 0x1e443c7879907f7 0x15f40b944058f3a 0x18640658aab172a 0x199447588950cd6)) (q (w 0x21ac3de440987b2 0x151c3e14453806a 0x6c0ce88f888ab 0x187c4ce82c5007e) (w 0x192c0c244578362 0x18b435b898888df 0xedc1da82308927 0x70412488f88463))) (q (q (w 0x20406c81910032 0x347a00cc0db0622 0xc3c18681f303ee 0x109c2ce84668103) (w 0x36601a8c0b1666 0xb4a06dc12f0ec1 0x926408819196e2 0x338a24ec81118c9)) (q (w 0xd43e3882b052e 0x2b9c59e8c1f0aae 0x6b40e889b30e26 0x9264088249093a) (w 0x92612482f51935 0xb4224ec12f0e65 0x88c36b42d196f2 0x12c61118c9a893f))))) (q (q (q (q (w 0x9fa259c29f1935 0xc32124c2490962 0x173431680198032 0x17444ce803d0bba) (w 0x1d7c3ef813310c6 0x12c63e38035101e 0x20ac64d829d0836 0x1c4c12482810162)) (q (w 0xa8464d44b38966 0x4bc4ce44b38966 0x1ccc62e80350f8e 0xbc412480b105ee) (w 0x20443f086d68977 0x12ec169822305a6 0x259a25fc249170a 0x17f40bf83c50d6a))) (q (q (w 0x12c2260c1ab035a 0x1c4c20d87c7052e 0x9e4116849e8963 0x127e25987e11022) (w 0x19d406782d10961 0x2c425d849f02fa 0x92425981ab1056 0x104448b417d897e)) (q (w 0x11ac44689a9124e 0xf142aa44b186a2 0x12c4414822f0bfa 0x142c35d87f3103a) (w 0x5f425982490162 0x13045c28674878b 0x12fe2598249170e 0x20740bf8a8d1585)))) (q (q (q (w 0x92405887f30962 0x20a423c817d0966 0xf1641183c5097e 0x6b45c28abf0ce9) (w 0xf12258c2490a12 0x326a1e2c4b1006a 0x9e45a682d104ba 0x9243f08a6b0cea)) (q (w 0x9e20bec4b302fa 0x20440be802916e2 0x5f61e284b30492 0xb4a168c0350361) (w 0x9dc0be81ab0976 0x1ef20bec49f0492 0xa243d042499a0e 0x270439043c58f6a))) (q (q (w 0x924229449f8e52 0x262c24f44538f4e 0x6c431988bd08a6 0x4bc39b449f8b56) (w 0x3e43d844b18f96 0x1a8c2d544b39002 0x12fe10d899e8977 0x102a0e7c1ef039d)) (q (w 0x1ae444a85850a72 0x2e444e876b0bca 0x1d545ca44c18836 0x103620d80bf081a) (w 0x1ecc412819f1505 0x131616e815e8987 0x2f9c16182dd0b7d 0x2f3461b44d5824a)))))) (q (q (q (q (q (w 0x12d426a899d10ca 0xc0c01a85ab0b9e 0xa14033806b09ab 0x18b4187831105be) (w 0x136618180350ba2 0x26ba26ec0610fe9 0x4f44ab44df8172 0x111c09e846289f3)) (q (w 0x38c1bb892889f7 0x10944b040df81be 0xe8c1d44377883e 0xea627b82508747) (w 0x1252212c50915d9 0x41c5b8449588d6 0x1b446c4107845a 0x2dc2116c74f0a16))) (q (q (w 0x1a287c27311c6 0x41c139822311c6 0x1fc45b687ee820f 0x30aa139c7e90fea) (w 0x112622489eb0282 0x12a289c35100f1 0x31143c0404b8742 0x359c3e443a182fa)) (q (w 0x152e2818a8e8a7b 0xf644018a910ffd 0xd44ce45418a82 0x15c655a87f28ac7) (w 0x33422c0c41d18f9 0x804297458b835a 0x29fc62d458f8b5a 0x9ea2c8c577054a)))) (q (q (q (w 0x2f922cbc0b118da 0xd9c50a45b99762 0x170647989b286cf 0x165615384270b29) (w 0x174e0a581ff0641 0x332a2ecc97d0fc1 0x15dc13d8b5104a6 0x2d022eec0b5054a)) (q (w 0x2d345cf825d03aa 0x35520eac0b5054a 0x238c36b8b1f04a6 0x2c4404a87cf054a) (w 0x2562ee81d5016a 0x15dc4df8d451991 0x2b9a0eacb11054a 0x93c66545dd8ac2))) (q (q (w 0x177e1528577137e 0x27722fec0951565 0x1fd421b87e9155a 0x23fc24c887d12da) (w 0x2e7c531825d013e 0x26fc0ea85df0d96 0x1f3c3d285fd0296 0x2d415288e3012a)) (q (w 0x52c5978b74812b 0x9ec01482a511c6 0x2d7a014c2a51622 0x2cbc04fcc9b0b62) (w 0x52c2ef41d58296 0xa604a81d50052 0x187c1f682e319ad 0x348404a449991f6))))) (q (q (q (q (w 0xa60148ab2812b 0x2e7c2efc56f1961 0xa604a8029164e 0x2564548b2f173d) (w 0x2522cbc5971339 0x2e7a014c029168a 0x8145594095967a 0xa400080950402)) (q (w 0x2d742d88aa28053 0x9f6287827c812b 0x2e7c5b8829d03cd 0xa601487ed0f9e) (w 0x25542e08b6f1159 0x259a0f3c255045e 0x143e0ab815b0662 0x259a2fecb831552))) (q (q (w 0x2c5c28097178a 0x9ec0f3876c8c0b 0x126c0e941e7845e 0x9fc0f380990d76) (w 0x26611780050c0a 0x126c35a84e1172d 0x8bc13f827b0b5e 0x8bc04c8bda83a7)) (q (w 0x23720e9c1d30b5e 0x30946708ad316ae 0x16bc1178b9f04ba 0x2e1c12a8b9e84bb) (w 0x684383425d84ba 0x2c401480350f76 0x17f4068876d01d2 0x1360e9825d009a)))) (q (q (q (w 0x1f0c3e48b6d0f79 0x12543e441a18f8a 0x74e01a87c50f86 0x9761a488e715fd) (w 0x26ca13ec27d04f1 0x9644a344958912 0x1c8c09686de8937 0x15842a644e199ee)) (q (w 0x181618a80348bfb 0x159a0eac1d50069 0xa7c4b443438686 0x18962da8bac8acf) (w 0x330a323c48515a9 0x16cc6074345868a 0xe8e29783a28b67 0x2be2297cadd1259))) (q (q (w 0x53c21c46499156 0x1be009806e8873 0xdda206c28d0819 0x16c46104377884e) (w 0x193e2da8cae8c97 0x5d232bc48b17d9 0xd424f4175829e 0xc0c01a830e893f)) (q (w 0xd1619c83448cb7 0x33c2333c5b119a9 0xa8438e466f8a02 0x195e0a386568ce3) (w 0xf0a33ec2a9000d 0x7411043c385e2 0x50c230467f807a 0x1a0e1008b3e8d03))))))) (q (q (q (q (q (q (w 0x1a1e37985b10ddd 0xfcc2d5468d80c2 0x33e403086d10da6 0x52c0a181490052) (w 0xa7614e8b5e87e7 0x1a0a348c2fb149d 0x1ba41f986870a0a 0x52c03680610db2)) (q (w 0x179c34343f38052 0x179c0ea468387e6 0xa403680610d06 0x18458141d587e6) (w 0xfcc0148b2f0d07 0x202420d86668d27 0x179c64d817f0e1a 0x76414082a3053a))) (q (q (w 0x7fc2e9894303be 0x75405a85ad038e 0xa468283f30d26 0xbc44558400816b) (w 0x296c5a5800c83ab 0x1bc44dc8714853b 0xa762d6829c8547 0xfce39b85b10e65)) (q (w 0x1ed2200c62319b1 0x2d22f3c7b10b62 0x294a2c8cb2f0b22 0x29043388b9308b6) (w 0x52c55386830076 0x164405a82a50052 0x2d605a83150053 0x233a152c3d913b5)))) (q (q (q (w 0x150605188fb0a82 0xe7a2c8ca5314bd 0x46c684439f9366 0x2e43c846938252) (w 0x11c08f46a18e12 0x1ed2023c109020a 0x2882351c6ff052e 0x3e43d246a985ee)) (q (w 0x137c38346ab8fd2 0x1b1e076871e8d5b 0x1e1a110c23f0441 0x3e42b543c5878a) (w 0xe7e1cf866e8d93 0x1fa43c786ad0f49 0x219407b8d488d5b 0x1b2e05c84df133a))) (q (q (w 0x46a366c5691619 0x12542754047808e 0x1d54207449589c6 0x83c45244e384de) (w 0x14dc23484770a86 0x159c42f8c588d9f 0x32f43f946d9853e 0x1d56284803a8e3b)) (q (w 0x2a5a3acc03d0031 0x24ec0ac45658aca 0x10c0dd843882b3 0x34223b6c2c30582) (w 0x7c23bac2f105ee 0xf242244779832e 0x255c4974445888a 0x2f3a224c44701fa))))) (q (q (q (q (w 0x2c04103477f854e 0x247a3c0c0351a12 0x349c33b47cd92d6 0x19de004800f0026) (w 0x7640b285ad06d5 0x1f7e5dd82fb03fe 0x20be5dd82fb0df2 0x325a41bc2fb17f1)) (q (w 0x2f6401a483f825a 0x21166bb87909083 0x39c04880a51691 0xb843d3884787c2) (w 0xc44187828105b6 0x9243de8729006a 0xcc03e81e31342 0x1f4c44789790dca))) (q (q (w 0x113c21f84470ff6 0x215e01a844d08a2 0x217e072825701c1 0x3182435caa91691) (w 0x3b407c872111e6 0x4bc188486d81d2 0x2bc14f80d490e7 0x164001800b001a)) (q (w 0x110c21f844700ee 0xd042268451089e 0x8245c98476853f 0x8262d684f709d6) (w 0x218c261865d00f1 0x14a401d837b0696 0x59c10484ff0406 0xc02480d504f2)))) (q (q (q (w 0x1f402c804b03c6 0x1544058803500ee 0x29442385a307c6 0xf8412d825f0122) (w 0x111c14f80e701ca 0x11442278443087e 0x2052024c857089a 0x223c39686471116)) (q (w 0x12403b8059001e 0x113c2218447086e 0x12642b803508a2 0x2a82025cadd0419) (w 0xa0416d82e1108e 0x17843168873061e 0x29dc42f80b1024e 0x3b461c8aa70076))) (q (q (w 0xd42268451087e 0x78c22384e110ae 0x16b422780490096 0x12e02484471876) (w 0x39c1f0825b108d 0x24408a82d480ef 0x27ca03cc0e110be 0x114407280b110ce)) (q (w 0x138442b8035089a 0x76203ec4470092 0xc0445582570b5a 0x111c12b8aa70076) (w 0x1e243b0878681cb 0x59c13a8ba70e3e 0x18b467a8281006a 0x27cc2f285e10b92)))))) (q (q (q (q (q (w 0x1f407280e10162 0x215c22684510b5a 0x12c223804909c2 0x3963418b9e80fb) (w 0x22ac03c8b670b81 0xc34560407980ee 0x18b403c82db04aa 0x2acc0ee81ab071e)) (q (w 0x12c03e80770502 0x1134228843f0b5a 0x111c02484e1006a 0x18b43b08c3a8093) (w 0x12e14084470ba2 0x1de07680f90e41 0x1e63dc87c1111d 0x111c3968725111d))) (q (q (w 0x1be24a806e80fb 0x223a08ac3ab00f9 0x452104c7ab0f46 0x1e403e8209025e) (w 0x12c61c4115806a 0x2a8422384e1006a 0x12414081150066 0x8240198a9e8097)) (q (w 0x1b6a08ac0490f4a 0x18ec05880cb0c62 0x25ba104c43312fe 0xb84035820915ca) (w 0x18437386d50da6 0x215c07c8035086e 0x124019835d088e 0x78c4d081368413)))) (q (q (q (w 0x1c9c00086e30a66 0x113c22385ad0412 0x1240198379006a 0x27743394137822a) (w 0x1f942cb8a6c8413 0x9d63238814841b 0x10dc4ee820d111e 0x4dc03e82e101f2)) (q (w 0x4540258857006a 0x1e40198d0e8097 0x12e024804b0f76 0xcc03c812f00f9) (w 0x2aea08ac44709c2 0x4de0b1864713ba 0x2a545d582b318ed 0xb5404882090a1e))) (q (q (w 0x4c0818c7905ae 0x4dc4478333001e 0x10fc2238437005e 0x12c01a844d08a2) (w 0x1f40768049022a 0x4dc447402f90ae 0x1f4076802f0a4e 0xbe42b8035086e)) (q (w 0x318a081c16118c5 0x454025802f0682 0x2b9a0b0c4470092 0x78c5f48ab3071a) (w 0x9642e8862d0622 0x29455480e30502 0x16b4081816105ea 0xd42268451088e))))) (q (q (q (q (w 0xd0419b81150096 0x12401780310066 0x93406a80de814b 0xbd45a4809116e2) (w 0x111c052800b18c6 0x12c2288443087e 0xc41a08337022a 0xcc61c8049005e)) (q (w 0x392017c049005e 0x1c40178031906e 0x19f406a80ae8093 0x12e46480b50022) (w 0x12402580331605 0x20dc226843f088e 0xce4478451005e 0x12631180770f4d))) (q (q (w 0x27c09b404b83aa 0xcc56e87fb1762 0x111c21b85ad0096 0xbc41b844d089e) (w 0x178c45e806e8067 0x1f3c3c680ed1356 0xccc19787d30e4a 0x111c21b85ad0066)) (q (w 0xce01780b5106e 0x36404f858f0fbd 0x22f403681b10076 0x2e7441f8b0b1606) (w 0x10dc14e8b9f1976 0x20dc019804b089e 0xbe2238451005e 0xce376812d0e61)))) (q (q (q (w 0x342c036882f0df5 0x225409383651326 0x10c4335866510b2 0xbc05a8b01086e) (w 0x2b92025c44708a2 0x22f41a98433069a 0x26ac20d85e3112e 0x204c3b1879d0e2a)) (q (w 0x12c1ec8cf30fea 0x111c01780b5086e 0x20b41528d3280df 0xaac05a843700de) (w 0x58c17d831d10da 0x1be2238451005e 0x1ed4038c12b19fd 0xf3c02587370e2e))) (q (q (w 0x21b403785510786 0x111c0178b01086e 0xaac12c824d02c6 0x2d422882fb063a) (w 0xf3c1f381be8097 0xef2037c5510786 0x3a42608d250402 0x200c42287a705aa)) (q (w 0x2014384812b00de 0x96402587290f22 0xc7414082ab049a 0x2d4580894305f6) (w 0x12e2238451005e 0x12c037c6471965 0x2af41ec80708123 0x75437c8c971576)))))))) (q (q (q (q (q (w 0x2c040258cbb0122 0xbc2238437016a 0x342401a82068097 0x111c017804b00e3) (w 0x2961af87348123 0x325a057c9db024d 0x2941ec80af01da 0x12c6848035086e)) (q (w 0x1bd2052c447005e 0x29405d87151116 0xd40178447086e 0x1be0378cbb0096) (w 0x18cc38087610de9 0x2962d580bb148a 0x3566848035133a 0x1c206cc4bd111d))) (q (q (w 0x12c0178b01088e 0x1f8c365871480e3 0x279a06fc79d1006 0x4036803b010e) (w 0x111c0258d09006a 0xbc580806f05ea 0x15a451a888e810f 0x113c27b8b0504a2)) (q (w 0x40e265806f02c6 0x21e03782f5010e 0xec5da80751505 0x65c0d6805902ce) (w 0x21ac16988b104fe 0x111c08180870446 0xd4228844f0886 0x1d603782f50096)))) (q (q (q (w 0x1e443c781f10f31 0x1294543826b09da 0x2902043c20f006a 0xb5c0cb808711e6) (w 0x18644ce80e91736 0x2c0417a80350b56 0x277438440879a12 0x21644ce82a30176)) (q (w 0x1640e880390b56 0x28c40748c7504fe 0x2e6c43582d31162 0x110c21b80870446) (w 0x342401a844d08a2 0xbd4223802f0096 0x8aa01cc07500de 0x1bc17a80390ad2))) (q (q (w 0xa0402480d48073 0x89c2a883e30c8a 0x10fc22387810ad2 0xe4037804b005e) (w 0x3304580809080b3 0xe4037802f089a 0x1c601c807080df 0xd405280390121)) (q (w 0x111c017804b1a12 0xb8468140758072 0x1c0437a83d90862 0x2c405d8a450e12) (w 0x2440248d09006a 0x12c0178447086e 0x1f2201cc0710072 0x1d401c882d11c2))))) (q (q (q (q (w 0xbc025805900de 0x12405d8562805f 0x185458040399a12 0x267406a86690162) (w 0x1bfc1708d09006a 0x12401c87010dea 0x1c9c17087ba8073 0x9fc6198b728097)) (q (w 0x83c4ce87870162 0xf64051812f136a 0x1e843d387b30e42 0xd443185cd0092) (w 0xb845d9830e80b3 0x16ac2e78633025e 0xd464b8ac100df 0x16402485ad1a0a))) (q (q (w 0x224c01c85a50aae 0x2bc40114071805e 0x138409787250e6a 0x8e2e681bf0492) (w 0x1c7c03ac06f1a09 0x8c05880cb1866 0xd443180490b5a 0x119c1b980e68047)) (q (w 0xfd46be837712c2 0x15cc12c80230f72 0x1c4529856f04be 0xd4431863b0092) (w 0xe42d2855700b2 0x1fc2038c02f1126 0x13dc162803b033e 0x43dd804b00de)))) (q (q (w 0x173c02c80710e4e 0xd444985ad0b56 0x155c2d380390092 0x1cc202cc02f0b4a) (w 0x1d43948735144e 0x316a037c8630c76 0x1ebc01d8b2b0db2 0x31a43c381e30502)) (q (w 0x26ac41c830d0706 0x1e941ec812f086a 0x1e8c3d387b30e42 0x218c31d85cd0092) (w 0x38c5ab0c66 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16107954254),(3,15302295687),(6,15302295691),(8,15302295699),(10,107212048482320),(12,239478555724340992991440336951216474191485872852090890),(17,22107754853149638858917490152874927259747623641147),(20,16107708599),(22,9187564043226314096814),(23,1827037),(24,12953264272),(25,1053928084376207393),(26,1572993),(28,105565599793304),(29,1425454),(35,66497856892333821558685842),(36,12483526683),(37,864776895597092923),(38,1094496767792570446),(39,1071985919098314891),(40,1085496717980680366),(41,508942495779250208),(44,8929228539958060859548),(49,837748700830187567),(55,4908932454270320491717078270042138),(56,4908907680962425061352958910234682),(58,71935808989373414190063642),(59,102265051111451),(60,121509458214976),(61,12684861498),(62,14832697372),(64,64474048483590812123112580156039102481),(69,127242468005662085500534803),(74,1117024658647949359),(76,1094506113641406611),(79,136355549446273),(85,1058449279075893327),(87,3394610782210772647958),(90,1581239),(94,576527279736684569),(105,75264635340589908111147192),(108,9187528014429429670082),(109,11806492703664504242205),(111,4908793780201908146307868364537888),(114,1474704),(125,122407096840672632358789126),(126,122060287484049),(128,1022419930287661190),(130,12483526811),(131,9187320822455002652810),(134,2332724719933924086383570313297926),(135,157234525061145),(136,3506368),(139,121508719665298),(140,6936745975222539288715),(156,8412715203391997026449),(157,106115020071065),(159,869297544165040273),(168,203417369329699),(170,133604757184693),(171,873792345753075846),(172,589330490249886311467011162246),(173,124804368777350),(174,911232676960712175905661231149),(175,14905419600110310195234),(178,1597620),(181,2089335797133173826439968242941962),(182,13208413748962376736809),(185,13651113095329869160503),(186,2271899778879121177442568313651206),(187,10846928735012546469894),(188,10847144907794660253702),(189,411078048925822023393198867443441444667426),(190,1080966727188471920),(193,100067236438150),(194,12322906983029065515087),(195,819751900950118534),(198,104584701379484492314656790),(200,1026924081684340906),(204,11142099159290017587238),(205,2170465435547780508135207559380998),(208,111834567592453643610619954),(210,8892357586303332139168),(211,10994736874783114616842),(212,10994736881380184383498),(216,3408000),(217,102266259726474),(218,128654538793098),(219,128655344099466),(220,1053944579064422538),(223,1288131758478589974),(231,11142342363015744405542),(233,73148646198845036336513074),(234,12953542836),(236,1071982067720781999),(237,85767141990433),(243,1094477526070411414),(245,111225898279994890608189457),(248,4722852930459380867114),(254,2271877479334687806636249575604240),(268,11437247068317056942099),(272,282270278373169389826809610246),(278,1076487314333581446),(280,123314603015258981840576578),(281,235850747658262),(282,950361788171845811),(283,1089973376620331187),(284,1103514961828012178),(285,1089973376486105234),(289,8892357586301855441049),(292,105563585986593),(302,4888650042855715476493209488081072),(306,59822521210098784730594229708680224808),(312,73753404211534734652768402),(313,13651680614313187983410),(314,1876082),(318,1121499123901980838),(334,15772410036),(344,11437499272096353927190),(351,15772401743),(360,3408064),(373,247606446115881701997610811420),(394,16712081601),(396,32342160285471893740584982),(401,869295894964731965),(405,32040297801453765893636102),(410,134156727894228),(413,35063091929821754662772765),(417,133606770819285),(418,16376488141),(423,1121529913448865973),(426,9187523502581048852632),(427,12027736546106405347334),(428,1121502422705283248),(429,8892402629447236780220),(434,188024609194009),(435,297137347494756763937762803746),(436,122059280818321),(437,1026942773851529361),(438,9150638968851158327395),(439,136903225057464),(443,8929282602946744828057),(448,174243515654620321212117155498786189230112),(451,2312442301262406305528384630046738),(452,396355252263272470),(453,1116998272918601785),(458,7627097208897392872371151748735037),(461,129754922918058),(462,12765561280206010277917),(463,8892402629447236993204),(464,131953946189936),(465,8892402621749917139120),(467,6493974575657780330632),(468,132506923327594),(470,105558552666176),(477,4722911482202137485337),(478,1085470326950109358),(480,136903694671950),(481,1099011912694718642),(482,9150449853955188408377),(495,12470512453668838203410),(497,14228807826),(498,16242073746),(501,14564253847),(502,112443752355270242096021554),(505,1117024659453255708),(506,12766236898772579254298),(507,15503966254),(508,1071984270166999240),(509,12765664871794136965146),(510,1117025764334076084),(512,102265050603547),(514,12766236898771908083738),(516,12802585385937366638647),(518,4464630018281725943833),(528,9187505488733100589209),(530,1058470170803527855),(532,1121502421899804825),(533,9150584974039846224024),(540,262473513392659557448776220682),(544,616566985757466376545426997405),(546,75264044986214058323845265),(548,606659536212827578277920219281),(549,33853944681719847509622818),(553,11806781000567619272760),(554,886434588447054839993682411584),(555,1427393350175690777636576004053539818221813778),(558,59822521509699619707200346346832543784),(566,194620672491619),(567,4722848424660730249295),(568,194621209395299),(570,1117027414004367540),(571,16242229475),(572,16242262243),(585,8356949515742184425547805761994777),(587,1292583126337929242),(588,8458685868383992670689152393953309),(589,614092313313290003285789638808),(590,1080949679992610849),(591,7084387479603240321080),(594,1116998272919207993),(600,1116998271174115361),(601,131953878499355),(602,2028404386284037923462673126735878),(603,891425031574052344718489354278),(605,576490992228941846),(607,4722884429266077171738),(610,1000285777286429109445917474850),(611,136355080093896),(612,136355549880520),(618,136123914217843328727649065152280560484358),(620,2028436574841048498591740620718112),(622,16241278993),(623,4722776342875020197913),(624,105563586428961),(625,3025581310302207918102),(628,9150666051479267631279),(633,269902968788123804504984715298),(634,1639371844329504812),(636,999920077045473433),(637,122059750613145),(639,131957302051020),(647,73449143448125039587704966),(649,12618090917005437296662),(652,134156593627341),(655,4722884453457749278799),(656,4464630030378501095449),(657,3039519),(658,132506923581610),(661,130307833077937),(663,74962293218737005958660296),(670,12618662923086179336214),(672,1032515141410205959117834444850),(674,7627097171416228316220263823319101),(675,13208413754460270772294),(676,2150183023526277184971203076702218),(677,1121528813870399654),(686,931043344366741608341088960596),(687,1675405039931916340),(690,136905506963637),(691,100617461899411),(693,576493741612023834),(696,1080969468920078383),(698,131957033582792),(700,8929070911222122463402),(704,16711852216),(709,1062978719843836079),(712,15302623411),(714,136904768413849),(715,55617339787097661344317466),(719,247616118666280884383007342617),(725,3539072),(729,11806461178465904492561),(731,14351864145614343323654),(732,75263823598273473931378833),(733,14499438098204019736582),(734,14647012050793696149510),(735,14315123789751604543522),(736,1026923531794210970),(737,14942159955973048975366),(738,15089733908562725388294),(739,15089887040847405711394),(740,3449143),(741,3481969),(742,3514655),(743,3547451),(744,3383424),(745,106115221545105),(746,193138595101796551330933850118),(747,14499591230488700059682),(748,136904701403248),(750,1121529913986072764),(751,1121528264315642037),(752,3383583),(755,1117024661466521658),(756,16175128798),(757,8929061901822569136274),(758,14794739135668052885538),(759,503637843795665278203456558679590902759458),(760,3187015),(761,13208337187768711438383),(762,136905506881720),(763,1116992773347090489),(766,136905506963666),(767,128657760198813),(770,16712081537),(771,1116998270905163831),(772,3481903),(773,3547439),(774,1121528264047395029),(775,14315123807345938333762),(776,3357676757270204252189),(780,3547447),(781,2434136759790973803798492227059736),(783,3416379),(784,1035891143395270746),(785,10469466139),(786,11806425149670160719904),(787,13208332681418425950255),(788,15704342575),(789,1035908187906162790),(791,11843386222601269084216),(793,3547457),(794,576527276448301081),(795,2028448957264014187361744988487686),(796,14647165200672710262850),(797,3514715),(798,70374650331191),(799,3285347),(800,262473514573395310948597170186),(801,12214992950),(804,129755795439804),(805,544997684231667760),(806,13208386729564038815782),(807,96722588789153246367678496),(809,12507189738243388162054),(810,96718234826095207838384153),(811,9187582051575361904785),(812,106115489857593),(813,1441187618913386528),(814,3514711),(816,27808651491857247890653213),(817,8117112376369988698144),(819,544997684231733304),(820,576493741612089370),(823,132506923581644),(824,1121528264047124661),(825,1089951383434608754),(826,1080944184179867760),(827,107212853870625),(831,34456821090472030252621851),(832,999920078052401309),(833,12080775247),(834,31133455813275349930074134),(835,1117024658647949328),(838,1117024658647949391),(839,3416427),(840,133605428306101),(841,66498004475290311619412001),(845,1053922586415644778),(847,15772475614),(848,100065759412247),(849,9150422813657874776121),(850,3481963),(851,4722848401019082522671),(852,8965991420966634496134),(853,12482887707),(854,6863008534123608916000),(855,222108463186019),(858,15705358563),(860,3449209),(861,16040878255),(862,106115422953625),(863,1071962825327517775),(864,11585037213481465954351),(865,130853696299051),(866,170428060852274),(867,819740900195745819),(868,576510784109502506),(870,133605428207773),(871,111834013960417611940257874),(875,1026927379749429394),(892,12080840728),(909,14942407690241203339330),(910,131956831289415),(924,136903963140277),(925,7158165463548002771082),(927,819735405792378934),(929,837749804301860922),(931,864771402066083904),(933,12214255663),(935,80273610948686),(937,80273610948698),(938,16040943662),(940,239478555724340992991440336951216474191485872986333206),(942,576510785586020422),(944,96718788228419618752167965),(946,2842752),(948,4722848418613416312911),(949,1288059731944095769),(950,52174349017582079009859655311515041832),(952,15089733922307694616582),(953,117269494144196338226946082),(954,103916399427617),(955,11678122074),(956,6309362993341779370063),(957,96718788228419618550841369),(958,122105197422654854925770786),(959,136905573720217),(961,133055806062625),(962,102816485294234),(998,190771374563353),(1048,1044962122311065775),(1049,196819561537571),(1050,247610677356250354299502420008),(1051,12953493657),(1052,576496490458251296),(1053,1288079525166710806),(1054,7121280982050149761170),(1056,10805583919),(1057,126456320278555),(1060,3481959),(1061,4722884455657577693222),(1062,576527279736946744),(1063,544999334170386520),(1064,130857723322563),(1065,106114683740217),(1066,58639802157838136153030790),(1068,3547423),(1069,1058472918575931567),(1070,11142297321521979711530),(1072,11806425149669892284448),(1073,3506304),(1074,576491542320398358),(1075,2351232),(1076,8855301932278463569979),(1079,8965991420966902775942),(1080,11437526296992653131814),(1084,13577312602188029632529),(1085,1085498367852429514),(1087,12886327360),(1089,102816283861146),(1092,3514703),(1094,3440768),(1095,125359158264002),(1096,2066283055127843782678),(1097,1876188),(1098,3449175),(1100,3383639),(1102,252231819058216986),(1104,10588949044705714552854),(1106,1040432131183337622),(1109,1876156),(1111,106115422896282),(1112,103366643826827),(1113,1085473625686343855),(1114,18136064262251954405949466),(1115,136905506963634),(1118,3416411),(1119,2842967),(1120,9187564038277840781496),(1121,132505983918158),(1122,136905507012824),(1124,66801121396443998319747208),(1126,127005875364010),(1127,133056342835283),(1128,8486340029205837258813),(1129,8929061886975671803965),(1131,13208413754460270542886),(1133,16309330130),(1135,614091105974070521880817033383),(1137,16711983288),(1139,1085498366644265136),(1140,96718788228417968880746513),(1141,3449203),(1142,1035927975893524519),(1145,102816753819802),(1149,3416435),(1150,9150639005139001606187),(1152,8781704123664945242247),(1155,14764908605),(1157,1116999922856960055),(1158,15436218470),(1159,136355684163789),(1160,15839494325),(1161,11585073225236054728730),(1162,1085497268072218825),(1165,134155184119995),(1167,157236269916185),(1168,1080943079768596527),(1170,864770298594459695),(1171,3449191),(1176,1121521666105114818),(1177,589330792407513660247492878400),(1178,13872528070710124879897),(1179,8634112159971199967296),(1180,9187577558973267247304),(1181,1071985915675852939),(1183,576524531696156754),(1185,106115020226720),(1187,74960522106096258303393944),(1188,1085492868750647490),(1190,1094477526070509718),(1191,1117014767137194136),(1192,594281949430136196598580445378),(1193,100617260679225),(1194,1094477526070542490),(1195,122060556279968),(1197,8892389114799325806786),(1199,12215287862),(1201,15839436988),(1202,157232310468633),(1203,1094498968359362743),(1205,2842911),(1206,999920077314203793),(1207,576511335945879578),(1209,2028466290842674116885172300431366),(1211,1099011915513651410),(1214,136905372786883),(1216,247615513981974117185715519494),(1217,3473536),(1218,1053925883809448025),(1219,1026940025743884441),(1222,12765628834750780792861),(1223,134702725243050),(1224,1288061931168702486),(1225,85772108693537),(1228,1099011914909311159),(1229,9039931528996330160309),(1230,70370891874326),(1231,576493191252230170),(1234,16175161566),(1235,614090803816416130059610947782),(1236,576517383058481174),(1237,157233854021658),(1238,130307027828941),(1239,576510784042172438),(1241,15302295723),(1242,1288079524898275357),(1245,123616834470152191827386402),(1246,93696068076206599713513494),(1248,1558296054712582203),(1251,132502896590993),(1253,576496490458316832),(1254,74962256253171468594249872),(1255,869297544366366874),(1256,1099008066752938178),(1259,1414163272303001629),(1260,10551947470165225160721),(1262,576523980396781594),(1263,2028448958170856148560897942634506),(1266,851282596369686674),(1268,1085489570752209041),(1269,122059549286545),(1270,576496490189815840),(1271,1117025764669882573),(1272,12766200846878434131994),(1273,10552375365460568571926),(1275,1094477525197996179),(1276,132506923532469),(1278,103366642786331),(1279,3039579),(1281,8781713157805590683853),(1282,1117025764334338265),(1283,1558295504352788539),(1285,1085473625686147217),(1287,132506923376816),(1288,133605830860978),(1289,1504253408134668358),(1291,106115422830746),(1293,1089975025887764626),(1294,8929066404872709161106),(1298,12765628834200420999227),(1299,12765664871794136965179),(1300,247615513981987630186171219978),(1303,1540287703315791951),(1304,1053945679448522926),(1305,9150675063626861609140),(1306,1090003616747094217),(1307,1540294300586934294),(1309,7158178969948368552070),(1312,136903694680245),(1313,136903963148469),(1314,102264782405655),(1315,73450914551760238665105602),(1316,9187505491482148094112),(1320,133606502006965),(1321,14765433011),(1322,32039412254177977467813894),(1323,8781704123664878059658),(1324,1094478076094881962),(1327,15302295731),(1328,1094478076094660755),(1330,8117414157133615882380),(1332,103366643761299),(1333,873796744135131270),(1334,133603750527158),(1335,96218677297201),(1336,3367548648892260790728930442054176270729756678),(1337,8929066404873044705419),(1338,1040432681274695830),(1339,130857186001071),(1340,71939609680754869359984774),(1341,71939757254709658328088714),(1342,6272586602631016144947),(1345,576487143736950822),(1346,11437499272096421175334),(1348,29922832695026112912244742),(1349,1085496715900305582),(1354,136905506963668),(1356,16712098018),(1357,131951059927119),(1358,16107307120),(1359,102264245706810),(1360,12483428410),(1362,9664315439),(1363,1179695),(1367,102265051004955),(1368,1080966175620202523),(1369,1425552),(1371,12885426223),(1372,8929021365024385925136),(1373,16241819762),(1374,12483723322),(1375,1071957328373563527),(1376,12886376512),(1377,1071983720075149446),(1378,8966189605742276296870),(1380,102816753819818),(1382,1042415336883305605417190965270),(1383,9003087596936681054346),(1385,9003105614084372316335),(1387,8191277710015483584660),(1388,1058470169796796554),(1389,1089998668676251814),(1391,16175194339),(1392,136905507045564),(1393,8486321992267675230262),(1395,134156526633148),(1396,9003092075247473909931),(1397,8855306452925152616608),(1399,122060555944025),(1400,1026937277300359313),(1401,1071953480082710663),(1402,13577348635934797389872),(1403,106115422945456),(1405,136905036882101),(1408,12215058455),(1409,12080775184),(1410,134156593750204),(1412,15436513382),(1413,12765628834750780792858),(1415,13355929156955920621615),(1417,1116994972370542650),(1418,1116992773347287094),(1419,2028404384168011874736454016098322),(1421,15772401710),(1422,131955691233424),(1423,1121515066753458342),(1424,15503966383),(1425,8929061902373466046630),(1426,1099010266178953404),(1427,15772401839),(1428,549710666226090511218712379526),(1430,8117414157133615890576),(1432,16174948399),(1433,136902151209113),(1434,58639839069350577686372486),(1436,73146875099735434166681735),(1441,12618662943977101787158),(1442,16175055023),(1447,896326621125189899971633610794),(1449,9150666055327894225062),(1450,14462490573459618586630),(1453,9150675058121249792105),(1455,16644472952),(1457,13355924648408021327914),(1458,1117027410178916504),(1461,1666395641519816795),(1462,13651108587333000847410),(1463,1859764),(1464,125356876423347),(1465,15302295719),(1467,1089950282312196177),(1470,1540294300586934297),(1471,7626800101776549144912080545464376),(1472,1026923531659985050),(1473,1094478076094898346),(1476,12618117945200270843926),(1477,74962440810706193436082361),(1478,828762948696760467),(1479,2028374673607142817089751238328326),(1481,1040432681274720431),(1482,11437499272096421175318),(1484,136904432885943),(1485,102816485359770),(1486,15704948842),(1487,1474638),(1488,1035927975088218151),(1490,13087752347),(1491,170428060852262),(1492,1288061932712206361),(1493,133605830910133),(1495,11806492703664571342873),(1496,16711983320),(1499,1035911484024561697),(1500,4464621008333423632416),(1501,869298093920878737),(1502,106115489980561),(1505,1117027412326547608),(1507,10847144907794660253719),(1508,1914089222441812010),(1510,14351864159359312551942),(1511,136905573728409),(1513,1085498367650693265),(1515,68916963045286772877795473),(1516,12953329711),(1517,133605830836370),(1519,96768768688167),(1520,136903694753973),(1521,1121529912375124149),(1523,14351864157160289263626),(1525,544971292731113504),(1527,129204428857510),(1528,75264524628596969726034080),(1529,8412715217688131215505),(1530,136905506914492),(1531,4722884429816101527578),(1532,106115490029721),(1533,120958897037493),(1534,13872496542763753201720),(1535,1396146124410372123),(1536,1121502422705283232),(1537,1010270902122921207444747485234),(1538,1823994136123162642),(1542,15839207605),(1544,134156258082877),(1545,1121529913986039992),(1546,1121528264315543731),(1547,133605830877365),(1548,1639371844329496620),(1549,508942496047685664),(1550,4036587345214876296287292840751223722029154338),(1551,1121528264315601077),(1553,576519582752784426),(1554,103916131229862),(1555,247607957531410640065261748242),(1558,1026942225102684305),(1559,9150404801458388541468),(1560,130853696225326),(1564,12886081600),(1565,10470162460),(1566,1090003615001493583),(1567,16241524850),(1568,14942272563557865635867),(1569,16241770610),(1570,16107044911),(1571,136905506980020),(1572,125356406440091),(1576,1597487),(1577,1474607),(1578,1062978719978348724),(1579,9150404794861318774800),(1582,131951865233435),(1585,125356876398748),(1587,126456722677824),(1588,12482723887),(1589,12483674170),(1591,1693423836756484184),(1592,1121528813870317752),(1597,837769592356388891),(1599,8117382631936224346265),(1601,269901153960467280018316476444),(1602,13208413754460270772303),(1603,1121529912375025817),(1604,1612345298024783910),(1605,1094478076094881946),(1607,83568118734881),(1610,1116992775226138681),(1611,12080873500),(1612,1071982067720773798),(1614,13651108582384392953911),(1616,136905372786893),(1617,108203104088588605979025455),(1618,132504104607791),(1619,11437733490063571353655),(1621,1288131751163723798),(1624,1099010266178789557),(1625,16309321908),(1626,133605830926517),(1627,12214452247),(1629,1474650),(1631,136351925075995),(1634,10552375365464662589472),(1635,1876015),(1639,15435874351),(1641,83571004612686),(1646,16644178040),(1648,16376553667),(1650,1540297600732454937),(1651,83572548124705),(1652,1080980472493310064),(1653,1080949682677350433),(1654,1288061930967343126),(1655,68916963009263475698696345),(1657,1089956881932107809),(1661,6862837384138998415382),(1662,1558296054712647739),(1663,3394610782212584636438),(1664,1876112),(1666,1425487),(1668,105563586494497),(1669,85772108152865),(1670,107215268880409),(1671,105562780590144),(1672,999917878022512785),(1673,75264044986221757187235997),(1674,124807523049625),(1675,105562780581921),(1680,136355549028430),(1681,1117024664687747178),(1682,136355549028442),(1684,1117024664419311718),(1685,999917878022512687),(1686,2066283055127843782681),(1688,1288079524898250777),(1690,1094500066394595482),(1691,8855473083357954695207),(1693,125904550895649),(1694,133053860290674),(1695,136905507086557),(1697,1121529913180397753),(1699,999920077515530287),(1701,864770297587572761),(1703,75264561364439886183399594),(1705,9187568525932603293872),(1708,596759038213170141544192540832),(1710,8928872712701510950961),(1711,10201784459),(1712,4722848400468722704410),(1713,8892375600151548895408),(1714,68916889222287180860432529),(1717,864774695634083857),(1718,8892195431974982770752),(1719,58639802162356030840946826),(1720,8781690634857772146863),(1722,8892389114797782171824),(1723,4243016880121228558365),(1726,864779649409474624),(1727,1558308699096301594),(1728,136903963377845)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576200 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x96c2b382710045 0xdf427383010b36 0xf645fb84350e3e 0x1c94394873506ee) (w 0x18ec2d6806f00ea 0x83c2b5819710c6 0x224c01c80710cd2 0xd402c82db005e)) (q (w 0xa042cb40238092 0x29f409780db0f1e 0x65c01187270fea 0x18cc038856b0cd2) (w 0x41401788930b56 0xb6c01c8049006a 0x1d941fa402380b2 0x159c138406f806a))) (q (q (w 0x24cc2cd830104b6 0x119c3c4843515e2 0x2fdc36f863b032e 0x18443186c91afa) (w 0x1f241ec806f06ee 0x1ee43de87bb0f42 0x16b402c82db0046 0x12401a802f1126)) (q (w 0x55418040238072 0x32144024059879e 0x105c3cf40718ffa 0x9ec3c9873d12e6) (w 0x2c406580c90186 0x1d6203840f07de 0x197421a896f075e 0x2002043c8630c76)))) (q (q (q (w 0x2234493808700e2 0x32d45e7846908e6 0xbc529856904aa 0x16418080010092) (w 0x1660118039006a 0x20e4185812f185d 0x18cc4f8818703c6 0xec43185ab0c76)) (q (w 0x2c2b3806d036e 0xf3c1f18bcf000a 0xc042b4815504aa 0x401c8049006a) (w 0x164011834305b6 0x21e5788d6480b3 0x1642d285691965 0x166011802f1126))) (q (q (w 0x190a048c3cb1ac9 0x2e4c051c99d0196 0x2442708aa70076 0x169467086b504aa) (w 0x32cc2c885691422 0xbc44984f709fa 0x8c01c8049006a 0x2444180402380b2)) (q (w 0x8e01780230b4e 0x213a01cc19f0ad5 0x224c65940598aae 0x8c0178691014b) (w 0x35dc14687f681ab 0x1e3c6858707062a 0x1c9c00087a50fea 0x39e06a8023016a))))) (q (q (q (q (w 0x187c5ca88531225 0x40e2f285c90bc6 0xf645b689ff1449 0x2b0c315821b020b) (w 0x257c55e8cbb173a 0xa740068011000e 0x2aec5b98b6f173e 0xbc44985ad106e)) (q (w 0x3606a8023016a 0x20142088d811975 0x1c24095840d0712 0xbc1a881050e52) (w 0x8c05a8b010092 0x41610d800d01ce 0x1cbc3b5896b1449 0x45638788cf0ffa))) (q (q (w 0x10ec20c80671451 0xe0c18c83890c22 0x204c3b1873519e6 0xd4408287151006) (w 0x2d458080d50092 0x41600680e70046 0x2b0c0018a571a09 0x1242d68105022a)) (q (w 0x35423c800d01ce 0x103c1a8881a820b 0xf642f28895159a 0x1cc43ff876b0436) (w 0x1240828711104a 0x39c01180b51602 0x41606a8479001a 0x1e4438f87cd0809)))) (q (q (q (w 0x8c05a81050dfa 0x41600680d50092 0x104458a8d810539 0xf642f288950816) (w 0x1e743c8871f123e 0x241c0b941158dfa 0x4de47d861f1226 0x15bc43185b11059)) (q (w 0x169427b8829053a 0xbec55d41558b4e 0x178c2e6813702aa 0x6fc35f899282ab) (w 0x20142b7829c82c3 0x2e5416d828d0b4a 0x55438488031226 0x1240178105022a))) (q (q (w 0x17242f1861f01aa 0x2c0407381610bca 0x16b4011800d016a 0x10446c08abc820b) (w 0x1ecc5c48a370f6a 0x225408286ff0f4e 0xbc2d681610bca 0x8c05a8b0101aa)) (q (w 0x2dca082c00d01ce 0x1ed43d780d30ade 0x1844140828d0706 0x1e1c09583d91122) (w 0x1bfc3d387b30e42 0x12401788930f46 0x8c05a8b0101aa 0x4140b3800d01ce)))))) (q (q (q (q (q (w 0x4dc309826e81a7 0xbec5b941378436 0x184378814b063a 0x4dc67988910502) (w 0x354024802f1126 0x39c01180b51602 0x34c0828167001a 0x200c4508cec81cf)) (q (w 0x35407387290e12 0x8c05a800d1602 0x39e069810502ce 0x454676896b0809) (w 0x34c07386fd0e3e 0x12406a800d1602 0x360178023016a 0x1014011c0b50221))) (q (q (w 0x34e2f188bd0b9a 0x169418e82590539 0x218c01a82fd0286 0x1734006802f01a6) (w 0x3e4011879081a7 0x46a069c5cd01a6 0x32ec17f85a504be 0x3e403086e50282)) (q (w 0x3401780e90d56 0x46c5c6878881ab 0x96412f831d008e 0x257a073c2ff0b4a) (w 0x16440738ac1016a 0x43c09381291126 0x3401780d301aa 0x11c049811a81a7)))) (q (q (q (w 0x169412c825f04f6 0x224c37c859105fe 0x219c384883b0252 0x34c37e80b5006a) (w 0x24fa069c00d005e 0xfc41f7851f08da 0x170c3368679087a 0x33f41bf83850b6e)) (q (w 0x8c31d8a25086a 0x1c5401a80f907b2 0x1c1c38486f70e06 0x32405d80c3016a) (w 0x3408580d31602 0x34e36680a48047 0x35605a82fd128d 0xbc00680d30045))) (q (q (w 0x3401780d28047 0x1f2409980de81a7 0x86c10887150fea 0x37e01a826310ca) (w 0x34c01180cb0c0e 0xc7424d85a481cf 0xbc07382fd0286 0x39e0118263001a)) (q (w 0xaac14e852b08cd 0xc742d385a50b1a 0xbc17e8143063e 0x32c14080de820b) (w 0x46e1438714822b 0x4de07c817300de 0x55638482870f79 0xb4406f88fb026e))))) (q (q (q (q (w 0x34c011829d0196 0x15bc2ab800d020a 0x28dc08d413781ce 0x37c32e81550a7a) (w 0x4542c9841110c6 0x39c0828035026e 0x3401180cb01a6 0x2af403d8a428047)) (q (w 0x34e011800d005e 0x2c4c3da86a30cc5 0xbc3d0813301a6 0x352011c0230dfe) (w 0xc7408285a504b2 0xbc01182fd0286 0x2a40234023801a 0x1694659801108ea))) (q (q (w 0xbf40828837008f 0x8c09e802f1126 0x15404340d3801a 0xbc449811f165a) (w 0x1560068023027a 0x4f40178893008d 0x292023c00d0046 0x4d436d4087805e)) (q (w 0x4d437240a58f12 0xfec5ce40d58f7a 0xa7403d8abb01f2 0xb4445e8cbb173e) (w 0x21c006804701a6 0x100c04b83e4808f 0x1e42043c0a901c2 0x15cc02a40a998f6)))) (q (q (q (w 0x31fc05385a5174a 0x8c09e802f05fe 0xa7427f4055801a 0x195c34140a7874a) (w 0x119c00080a70b42 0xbc02a8047084e 0x29e0068023027a 0x1c2b68037010d)) (q (w 0x29c4a483cb078e 0x11c21384671126 0x8c09e802f00aa 0x11c6238165001a) (w 0x36017889300aa 0x1f2441488790de1 0x26cc03d82d28047 0xae44498c630b22))) (q (q (w 0xe9428a8ce8808f 0x11a02ac4ed0766 0x1ee006802f0e72 0x21e006802f008d) (w 0x2aa053c14b0415 0xbc0438a5305ea 0x208a043c001001a 0x10d2055c80103e2)) (q (w 0x27741ec835100ea 0x22f40f888251036 0xd4431865d05a2 0x1c431087fe80eb) (w 0x2ac03a880300e3 0x2e6c26480e907f2 0x263c529833d032e 0x28cc27684ff04b2))))))) (q (q (q (q (q (q (w 0x11e42d685a70b4a 0x1d601a888d124e 0x1d4055c2f5008d 0x1ec0438001001a) (w 0x1a344ce4075805e 0xc740748bbd0252 0x9645cd8a311602 0xbc45198a53106e)) (q (w 0x21c03a80b51236 0x1ec006802f0002 0x28c45b288b28003 0x224c2c84075816a) (w 0x1af403a4087805e 0x340438a311166 0xbc2d2807b0002 0x21e12c804680eb))) (q (q (w 0x1f4c3e781f10fb9 0x3540f886ec81a7 0x1bc4d581351a2e 0x34c048873b080a) (w 0x22c40748197010e 0x3444982d505a6 0x169c27685a513de 0x173416888bd005e)) (q (w 0x403a803510c6 0xbc449859100f6 0x344c7804680df 0x1c22043c02f0b4a) (w 0xd43de8805126a 0x26145be87108123 0x21a069c827104a 0x34c2d384ed0ef2)))) (q (q (q (w 0x155c2e886b70122 0x1974037802f0b4a 0x1ec03a803510c6 0x1fdc6728706810f) (w 0x1bc04880870fea 0x174443186b70cba 0x16942ab8075006a 0x34055807b005e)) (q (w 0x27e462a406f805e 0x224c000806f09ee 0x1a942684001805e 0x1ef43e283831306) (w 0xbc055406f806a 0xee40f54075801a 0x16942b4804680f7 0x34017800100ea))) (q (q (w 0x360f7851a8003 0xa5c38f80b50e45 0x323c3dd402f851a 0x28dc45f839c808f) (w 0x2fc4d4407587b2 0xbe01786f4810f 0xa143b981990b7d 0x31410c40918506)) (q (w 0x6540c584908157 0x17d45d88d4281a7 0x11ac3d640df97ea 0x2b8c3cc40e18f5e) (w 0x4160cf885c81cf 0x19ba08ac5071589 0x46e28084f71406 0x296208fc2ed1915))))) (q (q (q (q (w 0x4d4377413785da 0x90c6b541558f8e 0x5863e087b90dbe 0x1b4437086e90485) (w 0x584099813502e7 0x66622384e082c3 0x7461ec840919f9 0x204a0f5c3d9140d)) (q (w 0x120c23e87f916d6 0x8262a081b0840f 0x1c4a106c1330e2d 0x102a10cc4b3021e) (w 0x1459c422b8cba 0x106c317886084a3 0x25c0f3425f852e 0x8bc4b38bdb0136))) (q (q (w 0x79e69d87c08137 0x942138c00106d5 0x2dbc2a5425181a2 0x142c6b8427996e6) (w 0x54c5b1875a84f7 0x59c448427f829e 0x49c02e8bcc853b 0x2bc42248b2480bb)) (q (w 0x111c000846313d6 0x5046ae87c8853f 0x2ec4d442a38286 0x11844b68930854b) (w 0xc0660089b28567 0x27b218cc2db0cb1 0x118a149c1e90526 0x21421a434d9ab2)))) (q (q (q (w 0x218c31d80f3133a 0xd7e5938c4286a7 0x9aa1b5c39709e5 0x186405c899d057a) (w 0xc3c3e443798b56 0x20b455c8d4e861f 0xa42da85b100c2 0x267441487f5006a)) (q (w 0x1e0c07485af0a0a 0xa662181ab0162 0xd43e48a6f1071 0xb5c05a827705b6) (w 0x310c0d58a7305b2 0xd2014c7830052 0xbcc55d4277915e 0x173409380ed0e6a))) (q (q (w 0x2c43c1880310c6 0x24c13b8c43166a 0x1f940148a6b0ce6 0x1f8c33f81268053) (w 0x52c09f83a684ef 0xc0c62186f11572 0xa4001802709ba 0x94c0838a3286f7)) (q (w 0xb5416b8acf0472 0xbd455d41078a0a 0x140018c43020e 0x16bc058899d01d2) (w 0xd7c014837b006a 0x80418740038f06 0xd6a014cc4303c6 0xa740ef4107941e)))))) (q (q (q (q (q (w 0xc3e0008b26853b 0x1f9440a82a3053d 0x1f946b7435b8a1a 0x96455d437b9886) (w 0x20540c881ab06f6 0x6462868ae71886 0xe0405c827704d5 0xb9c00181910f3a)) (q (w 0x1c5439a88d305c2 0x1734378827106b6 0x223443181fb0b92 0x1d8c000835f13da) (w 0x16d43f288151026 0x30c0c6400385b6 0x934452418d87b6 0x6ae000835e8323))) (q (q (w 0x141413bc0010b5d 0xd7e4148c4306b7 0xdee0008b211885 0x223a1beca411575) (w 0x169c1c0c7e5102a 0xc0c01a883905b6 0x19221c4c0010f06 0xe243e48abb05f6)) (q (w 0xe363f281e30a56 0x1fd21c7c9431575 0xe3a043c715010e 0x2d0a1c6c38d1a7a) (w 0x107c4018715017e 0xdec3f288151292 0xe3e00084610822 0x20b45ad84a51099)))) (q (q (q (w 0xd41bd841d083e 0x7ec1c4439d8822 0xd2457883a50de2 0x11841c78829073a) (w 0x43f28815111e 0x218c32e87c904c6 0x27f21a4c38d006a 0x2ebc43287b305b6)) (q (w 0x2e43b582871752 0x5040a387350e2a 0x16ac42c85d10c5a 0xd43e48349187e) (w 0x109c38a4349871a 0x27b45f58287105a 0xc0c01a80010f06 0x20545f98c3e8713))) (q (q (w 0x21c00083810fca 0xd41c0845f0822 0xdec40f80010606 0x34f423140878692) (w 0x43f283a3071b 0x21c3e482010a0a 0x117a043c3491886 0x2054043838f911e)) (q (w 0x21e1a480010fca 0x43f28815071d 0xe041c6438f8692 0x1d621cec0010692) (w 0x1c5405c876b050e 0xa8c3788735028e 0x18b42ed885903f6 0x1f242e885ab0712))))) (q (q (q (q (w 0xe04231839d006a 0x1f8c3b1838f0822 0xd2400087831026 0x272a043c0871052) (w 0x1c5414380038006 0x21c000878306d2 0xd2622384f88547 0xa041bec37d1059)) (q (w 0x7ec4f68beb0712 0x43c182a30de2 0x52467742a386be 0x207c0c2880286bf) (w 0xf2461f418586f6 0x200a1c4c0870703 0x1c5422387351a62 0x1f94000833d06be))) (q (q (w 0xe241c6438f902a 0xe3c00082a30f92 0x216415187c90712 0x1fd2151c0870b56) (w 0x34c42f188bd131a 0x141410088e68713 0x292441685b11052 0x310c3f2881508ca)) (q (w 0x2d0a1c6c0350002 0x179422f88950822 0xdec1c48d31086e 0x2e40a18735104a) (w 0x419e835f0e2a 0xe3440188150fca 0xa8c0438381006a 0x124c38a40878356)))) (q (q (q (w 0x1f9440a8411130e 0x2d43e480010f06 0x19220d5c0870f3a 0xa0416d84ed06de) (w 0x1f944f688390a36 0x1a741d987c90f06 0x2d401a80010ba2 0x1832151c0870f3a)) (q (w 0x7ec3788af1083a 0xdec3f288150546 0x21c3ce80b50f92 0xa5c00142a38a1a) (w 0x2d6c01182710e2a 0x205428682a3105a 0x1a743e487830fca 0x2d401a80010ba2))) (q (q (w 0xdec3fa80870f3a 0xa8c61e88288547 0x106c33142a38fea 0x1e0c0014381852e) (w 0x2d43e480350002 0x1c52001c0870f3a 0x12ac14b802304e2 0xdec40f87e5102a)) (q (w 0x21c3ce80b50f92 0x2092011c50d0fea 0x46218b27030a 0x2d401a88631112) (w 0x6163fa80870f3a 0xcf619e84fd0a5d 0x11dc08d898d1049 0x10dc31d837b0fea)))))))) (q (q (q (q (q (q (q (w 0xe2640184470e6a 0xc140802306f9 0x422f83891052 0x174434e88630546) (w 0x21c3ce80b5006a 0x9c415287148007 0xd43f2881516ee 0x1fd4043879d016a)) (q (w 0x10440c2837b103e 0x162460840238006 0x13f4298852d0052 0x1e0c3f288151262) (w 0x174431682a30002 0x21c3ce80b5006a 0x8c41485050006 0xcf40d540299886))) (q (q (w 0xd42e882a3105a 0xdec043879d016a 0x8c41485050006 0x116c01440239886) (w 0x205400180231492 0xe15180010fca 0x20ea011c0b5156d 0x148442c84370d26)) (q (w 0x1ef429e80f90cbe 0x25dc00187010836 0xa8412c8c250f96 0x24c067808d1366) (w 0x23340d78747012e 0x216c3d0817f0f82 0x2e4c45280b1016a 0x2e6405e87ca8053)))) (q (q (q (w 0x2b6c25387010952 0xa401580d1022a 0xd44528b930502 0xa6285817f016a) (w 0x35b2043c0351099 0x7142df408d816a 0x173c5e685170582 0x17442d5899f0d3a)) (q (w 0x21c14c808d0f8e 0x78c56d81970952 0x2bcc0158abf0f76 0x17ac3a3823d002e) (w 0x1edc3a280350476 0x1e84285817f0f7e 0x2d442d8029041e 0x89415b8b228057))) (q (q (w 0xa442d817f016a 0x357c015408781ae 0x216c0bf80870bd6 0x2b02015c57701ae) (w 0x2d4043c029044a 0x1dc447d8c02811b 0x2afc0cb899f0362 0x8f449d8747002e)) (q (w 0xd4015808d0476 0x5fc24687b70e8a 0x83c3d084cb0a16 0x2d442d80030052) (w 0x1f2c58f8ac0802f 0x5fc00b84110836 0x21c3b74017816a 0x5fc3dc8159016a))))) (q (q (q (q (w 0x1c0412880290a16 0x2d43b7885b002e 0x2d41138ac0802f 0x2d43b780170052) (w 0x5fc1f58b1e802f 0x1dbc00b847904f6 0x80c61c4029816a 0x17ac0148b530057)) (q (w 0x77c52b89b30016 0x11e4285817f0f82 0x2dc405a876f002e 0x77a014c0b50f82) (w 0x11e42858b530056 0x2d43b7817f002e 0x1f0415089b2802f 0x2d43b780291726))) (q (q (w 0x2d43b788cd002e 0x85c1eb8542802f 0x1a5434b85b70c72 0x64c28884f50896) (w 0xd8c020801f0386 0x260c424864d1506 0x308c1c981b111f6 0x141401d402988d6)) (q (w 0x37c06c88c48057 0x2362238460810f 0xa049cbe3188d 0x2e2c57340979532) (w 0x7542b483c2817b 0xbc445585c1059e 0x33e178831b03ba 0x33c35d8bab03a9)))) (q (q (q (w 0x4dc2b48ae8819f 0xbc4067820103aa 0xccc1978424819f 0xbc41878ae681a3) (w 0x18469040d98402 0x524580899d0d0e 0x2bac09481ff016a 0xb54074856f0402)) (q (w 0xbc40ea80d904a6 0x6b41ad80bc81b3 0x36418d8d530af2 0x2f606782f1016a) (w 0xc72067c56f03a9 0x93457b80d9814e 0xc5417880bd03aa 0xffc04780ac822b))) (q (q (w 0x7541558260811f 0xb4c1808113011e 0x22ac067811505aa 0x1ce40ea408f85e2) (w 0x2f4559408f811e 0x2b9c26d85ae815b 0x251c12c8c0d1592 0x2b40a58a0b063a)) (q (w 0x23c17880b50002 0xc740a28ab2811f 0x23c05e82f10d7a 0x118c1e58062811f) (w 0x358a056c7a50002 0xdd40318a0b040a 0x1e94056888f08b2 0xd400085e7034a)))))) (q (q (q (q (q (w 0x18a40cf87ab0f46 0x10fc5788062815b 0x18a067c7ab0f46 0x29243d280cf0566) (w 0xd43d187ab015a 0x23c0008629033e 0x16c43cf4063806a 0x2b601a80b50f36)) (q (w 0xd2031c84100c5 0xaac06c40cf994a 0xd405a85dd046e 0xd40a5809481b3) (w 0xc74126809e8227 0x71c01a80d90226 0x33e01a808f019e 0x24e5fa845b0125))) (q (q (w 0x33c01a8bd9063d 0x27446d8a5e819f 0x2d417889e5046e 0x276067824f006a) (w 0x135c3c883830f1d 0xa067c79901ce 0x34ac44740d98aaa 0x45600087cf006a)) (q (w 0x14d456f85990a9d 0x81455241458746 0x1e9403a8003028a 0x10441ba808f017e) (w 0x1fa43938707022a 0x2d4447835f0f1e 0x1f3c000809d006a 0x230c2238443086e)))) (q (q (q (w 0x351c01a41158fda 0x45608a80011662 0xad20a2c2f11461 0x2d418f831b0292) (w 0x1b408a4159806a 0x252089c113022b 0x28120c2c03512da 0x61427f895114da)) (q (w 0x2d4449895708c2 0x61608a85ad006a 0x349433083831a41 0x179c0898185086e) (w 0x17fc1f98d2300c6 0x18e08a85ad006a 0xc6a089c1450069 0x27c12c831d014e))) (q (q (w 0x18c16d8ae7006a 0x45404e81c70226 0xd42ef8c5280c7 0x18e13b8063022a) (w 0x52c5248c2d0565 0x58c04f409d8002 0x44e2b48cb0814f 0x45601a82fb013d)) (q (w 0x2fc1a883d909c5 0x1f3c10d81710fa6 0x155428380030fb6 0x71c3d1883d14f6) (w 0x3c198833300c6 0x2d43c6832f0026 0x1c1401a808f006a 0x108c2398574830b))))) (q (q (q (q (w 0xd41a78be30aca 0x6942428c46834b 0x27455341a59532 0x238a0c2c185006a) (w 0x86c07788b50502 0x75455e817105b6 0x22ac3fd880900fa 0x58c1a087951126)) (q (w 0x1a7c0d28003030a 0x18c01a80b50002 0x148c5d441858c0a 0x120c23e81a58a7e) (w 0x2f640c241ab8436 0xf740454185806a 0x3ac059821f0142 0xb8c10a82c28117))) (q (q (w 0x6be18d80348143 0x3e41f9812b1121 0x2b469284470172 0xa0412c8b050b4a) (w 0xd417d8063035e 0x179c3d18d74835f 0x4a469680ac8407 0x250c1de828101d2)) (q (w 0x6bc1018af711e6 0xbec0318163038e 0x16c438941af806a 0x1c1438b8d750407) (w 0x58c0c28063035e 0x24520d7c03505f6 0x258c44784771292 0x14427b89f914a2)))) (q (q (q (w 0x1c5c2d8808f0e26 0x58c0c281c70e0a 0x85e01a82fb00c6 0x258c44789491469) (w 0x13dc4fc885114a2 0xbec03181630a02 0xf3c1154225806a 0x93413685530c2e)) (q (w 0x89e01a831d0502 0x89c23486851a41 0xc2b48a471a52 0x23c05f85e700ea) (w 0x34941f98d110822 0x10dc2218447111e 0xbec03181630002 0x52c0c280ad042e))) (q (q (w 0x6bc0e382250416 0x2f0c2d240bf806a 0x61405f846112ae 0x82c0a582fb0002) (w 0xd40d781c7044a 0x1f9c2d887e0817f 0x2fe0c28225017e 0x1f9c2d883a90fc1)) (q (w 0xf2c1a641af8996 0x1a7c694420b840a 0x405f80ad02e2 0x2fe0c2822500c6) (w 0x1420c2c185013e 0x71c01a8b6f03aa 0x2fc0c2821780c6 0x6161018716817f))))))) (q (q (q (q (q (q (w 0x2fc05382710129 0x1a7a031c063035e 0x20dc10b40958002 0x18e01a80bf00c6) (w 0x14013811701c5 0x23240398373006e 0x10a4000846108ca 0xabc21381491666)) (q (w 0x9e01a80bf00c6 0xd418d8bfb02b1 0x18e1ad803a806f 0x3b414e4073804e) (w 0x50c1f98d250252 0x61405c831b0502 0x9c01d831f0292 0x29e03980ad006a))) (q (q (w 0xc05386bb0aa9 0x2bc1e785e70436 0x83c09480ed086e 0x34c42f285c904d6) (w 0x50c1f980371a4a 0x61405c831b0502 0x9c01d831f0292 0x2f403980ad006a)) (q (w 0xde01a80270076 0xd401380bd0075 0x86c23581a4814f 0x44c1f985570006) (w 0x34a42ff8ae71a46 0x2b4000850b0a12 0x179c04f8837030a 0xec01b8201014e)))) (q (q (q (w 0x42d78035004e 0x126400e8a88806f 0x6ac04585c70d66 0x244c17280a10aee) (w 0x187c16381a3029e 0x2e540c580ed0bc6 0x6fc2f285c904de 0x22e10d810b0572)) (q (w 0x62c045870b0c35 0x2e5413782e5029e 0x172448982c70142 0x6fc2f185e50c3e) (w 0x3b42bb80350606 0x86c15c810b1326 0x27e2088a368117 0x27c5f081d51579))) (q (q (w 0x49c04585e5112a 0x7fc08580ed1326 0x32c18a85dd0006 0x9c01d80371666) (w 0x111c340408b806a 0xd401b8be1192e 0x276455e40a18002 0x216460f86f91606)) (q (w 0x28404f808f0cbe 0xc0ff80cb0116 0xdc59983150bba 0x22e01a80270076) (w 0xc5405a8c1f12bd 0x2e7204fc035006e 0xc5404f808b183e 0x24a045c037006a))))) (q (q (q (q (w 0x24e01a80371156 0x32c4f981031541 0x1dc001814b0252 0xdc05a80931aa6) (w 0xd4045831f0286 0x22c18f814b0c86 0x177c65d8035016a 0xde01a8037062a)) (q (w 0x9c03bc30f0075 0x32ea01bc0370117 0x223c2d085570676 0x2924001836f0a56) (w 0x9dc28588e31826 0x59408a8c970002 0xec10083170626 0xbec17e82db004e))) (q (q (w 0x24e0458035006e 0xb0c001820f15a5 0x2c2c33585cf1226 0x10dc2ce8cbb01de) (w 0x59417e8c9705b6 0xec5cf808b173a 0xd401b82fb004e 0x26cc5b981d68117)) (q (w 0x9c01d808b1126 0xd401b82fb0126 0x274321402784ee 0x1cc05687950f1a) (w 0x2af401a80b5004e 0xd401b82fb05e2 0xd64d58867004f 0x186401bc0270b55)))) (q (q (q (w 0x22e4fb800280e7 0x1f1c434849d1071 0x9c2049c0270f62 0x342427081e70f72) (w 0x4bc3928270813f 0x138468481e7013e 0x2860ed87ba813f 0x29e37581350f85)) (q (w 0x1b42056c2190f8d 0xea057c1350266 0xe1421a40bd84f6 0x3cc0c640bf81ee) (w 0x3be22a87c681c7 0x3ce3d885470f59 0x63c10d82830ed9 0x44e0ea8c688207))) (q (q (w 0x12fc10d81cd0975 0x153c0014115804e 0x5262a68002822f 0xa0acc5510005) (w 0x14dc23c418590de 0x6960138310831b 0xa0d5c0270615 0x9c2c241af8ac2)) (q (w 0x79e013858683b7 0x146a101c0270b05 0x9c28a4217804e 0x89601385168433) (w 0xc32113c22f0005 0x9c28e422b804e 0x8de29b8476845f 0x219211dc9670005)))))) (q (q (q (q (q (w 0x2534001424d804e 0x9460138634849f 0xa130c0270c79 0x9c3ae42998686) (w 0xa8601385d0853b 0x6c2151c0271119 0x9c43141b1804e 0xaae0138982854b)) (q (w 0x1572159c0270ed1 0x9c4ce42b7804e 0xb8e19a8002858f 0x2812172c0270a3d) (w 0x9c3bd42f18a6e 0xc0629b8a7285f7 0xa185c0271095 0x9c49f430d94c2))) (q (q (w 0xc4e45b80028623 0xa18ac9990005 0x2b8400143179706 0xcee29b83fc866b) (w 0x19a219ec5371465 0x9c3534343804e 0xd3e0138838869b 0xa1b1c5f50005)) (q (w 0x2f6c001436f982e 0x576013815c86eb 0x31ba1bdc0271505 0x9c474437d804e) (w 0xe26013856a870b 0x2fda1c6c02716fd 0x9c4d7438f804e 0xe8e69a8002873b)))) (q (q (q (w 0x25ba1d3c5371435 0x29b400143a9804e 0xebe0138cfa8757 0x27721dcc537121d) (w 0x255400143bd804e 0xf1e65980028787 0xa1ebc02713d9 0x17f400143db952a)) (q (w 0xf86462800287bb 0x8e21f1cd3f0005 0x9c06d42398a6e 0xf9601384be81b7) (w 0x137a1f3c02708ad 0x9c3b043eb804e 0x66013801887df 0x26a2040c0270101))) (q (q (w 0x9c61143f3804e 0x7c601381f087eb 0xa1fdc02708dd 0x14dc0d0404d809a) (w 0xff601385968343 0x74a139c53704e5 0x143c00141d38a6e 0x100e29b8a1c87ff)) (q (w 0xa1bbc53706ed 0x9c05140998132 0x101635480028147 0x1ea203c0271395) (w 0x9c6b0407b804e 0xeee01383ba8813 0x152206c0270d59 0x9c1494055804e))))) (q (q (q (q (w 0x97e013825e8527 0xa08fc11f0005 0x9c01c4137826e 0x14dc01382088073) (w 0x81e29b82068413 0x3206fc0df0005 0x26c001400d804e 0xde601383788137)) (q (w 0x5a1a9c02706a5 0x9c01440178a6e 0xa60438002804f 0x1b7a001cc870005) (w 0x4230408798ae 0x41e28081068833 0x1f1220ec8690f61 0x10963de87a10d82))) (q (q (w 0x10a63e18b4f0f79 0x10c61868a3b05ad 0x93221dc287080d 0x13f44cd443f8436) (w 0x11360b185a70b4a 0x113e155846b1791 0x134a228c7ef0fe2 0xaac35281f10c42)) (q (w 0x2994084811c83e3 0x476255864c8213 0xd9e10b83670449 0x1f0c3e28ca30f11) (w 0x115e10d840888ab 0xa8a22dc2710db5 0x11b651b8467912a 0x111c237c12b0e3d)))) (q (q (q (w 0x4b422d44738dfa 0x116e239878d0f2a 0x116e22d84470e3d 0x11ce3c6879504e1) (w 0x11be239846f0df9 0x27ac17e84490b49 0x11bc09987890002 0x1e343ca84730dfa)) (q (w 0x2b5a224c45b0252 0xc74000898701ba 0x4c417e86fd0832 0x4a43c68795014a) (w 0x29622486db08b6 0x1b6c052812d0e3d 0x109c00140a58892 0x37610781588007))) (q (q (w 0x4fc3c484a50031 0x20ec01d80f70f0e 0x2ec20d806d12ca 0x1e2c39e879301ae) (w 0x2f5a00cc79f014a 0x173400c40f78282 0xa84152862d0bb6 0x111409c86fd0f22)) (q (w 0x1e543c680010282 0x255c5e140198f1e 0x6600c8642827f 0xbdc27d83a50b4d) (w 0xbbc1d141598002 0xe960008b208747 0x16a2224c8490555 0x17cc3e1445b80fa))))))))) (q (q (q (q (q (q (q (q (w 0x1a2c13283ec88df 0xa142f685c70d62 0x2f1c13442658506 0x74439b426b84d6) (w 0x1c22239c7290e42 0x11cc09586ff00ea 0xf246888a490822 0x44c98129066e)) (q (w 0x23c05a80a50196 0x4ac38240759a12 0x10dc03a807d111e 0x1c34095872c80eb) (w 0x1e9a03ac44700ea 0x4ae126846d0436 0x2d7c65d81d11579 0x23c46482af0552))) (q (q (w 0x1d4094843706e6 0x116427080b5014a 0x223c09686e883a3 0x7441af42af80fa) (w 0x138433b82af0682 0x74603a80010886 0x3b41c782db1155 0x58c3fd81d5157a)) (q (w 0x1e405a80a504e2 0x1d41b4807d025e 0x10dc1de41d58002 0x1f43e980ed055f) (w 0x1d40ea800106d2 0x155c06e407583a2 0xf4c1f8831080fb 0xd0424383f881bb)))) (q (q (q (w 0x746208846c81db 0xa920eac2890455 0x11b43fd42338466 0x10dc15987ec86bf) (w 0x12142c5880d1126 0xb8422d42b38912 0x1224245834105b6 0x14d41e58b028683)) (q (w 0x121c0b181e303da 0xda60f788110912 0x20ec51b83150f55 0x122c24285e11132) (w 0x1eac1af831486e7 0xdcc316822b0682 0x104414081330176 0x1dfc5d888e30e1a))) (q (q (w 0x1fec560848b090a 0xf64159434182c6 0xace242848b062a 0x122c18a82e50fd9) (w 0xd7e0b18b09090a 0x194402f806d077d 0x2bd432583970c72 0x11ec40689a51022)) (q (w 0xb6c0d543738faa 0x11ac188857d0b46 0xd7c209841706e6 0x18b4159803b06d2) (w 0xf6415582a10b96 0x122c24283150002 0x20643fd8ac10912 0x6ae0b18b090682))))) (q (q (q (q (w 0x224a159c3b30431 0x1eac07c83bd086e 0x6ae3fd81ab04ea 0x20c418accc70075) (w 0x6ae24384850356 0x58c14088e31929 0xd040398ba68683 0x6ac3ca81631582)) (q (w 0x2c241a887ec80e7 0xf64207834b0946 0x59c243848502c6 0x122c24282e3112a) (w 0xa8c06587fb068e 0x1ce03981ab0f2a 0x20620d5c28107f9 0x2d1418a43418a8e))) (q (q (w 0xd7e0a586828697 0xc54242850b01d9 0x1cc0b1835e81db 0x16e41a0435f8fda) (w 0x1b1420784110a76 0x174c14080cb04c2 0x20441af82751a02 0x2c241a880010696)) (q (w 0x186444a892701da 0x1fb418a80370546 0x1f6403980b50f2a 0x125a039c163068e) (w 0x1e82076c83b01f2 0xe8a0b1c7b100a6 0x6bc49c427580e6 0xd06039888e862b)))) (q (q (q (w 0x269a1a3c0731365 0x1cc498434b80e6 0x46039801086bf 0x2742003c073000d) (w 0x1cc4ad436980e6 0xe5e0398a4886e7 0x297a1d1c0730841 0x1cc36b43bf80e6)) (q (w 0xf4e0398af08793 0x2dc20ecc07303b1 0x1cc5c043f980e6 0x103e03988de87fb) (w 0x4e2210c07317e5 0x1cc631413980e6 0x11660398c488887 0x29da22dc0731931))) (q (q (w 0x1cc1e3447380e6 0x90e0398242878f 0x9c223ac0731a25 0x1cc5b9427180e6) (w 0xdde039837688ef 0xe7a222c0730889 0x1cc13c439f80e6 0xa7e039829e84f3)) (q (w 0xa223cc07317e1 0x1cc04e402980e6 0x976039825c813b 0x1102083c073020d) (w 0x1cc07b444180e6 0x3de4a181d880e7 0xfa4044865307bd 0x1ac1a883f30466)))))) (q (q (q (q (q (w 0x1522044c2c7007a 0xc9414e43df837a 0xa763e88329064e 0xf32192c2e113ad) (w 0x9c40ac84630486 0x566223800112ae 0xdd2193c50714f1 0x1c11380ff0202)) (q (w 0x1c1a080c31705e6 0x4d41eb42f3821e 0x1b45d0431783f6 0x6b43c284728653) (w 0xf411043e98a12 0x18644d5826f174e 0x1c02110c29d10b2 0x11a057c0af1a96))) (q (q (w 0x3434382447b80da 0x7bc0f4844a890b 0x72c11044878386 0x32c01b83d700d2) (w 0xa7462081268443 0x46e08d89f88913 0x18da0f3c4ab03cd 0x10bc21a803d1426)) (q (w 0xf6420b841312e6 0x32243ab442f853a 0x101a245c14d02a6 0x46c1cf41ab8356) (w 0xe7e14e89de8237 0x36c0c782fb07cd 0x2d43e3841d0126 0xdc05c86330f36)))) (q (q (q (w 0x1ec4407875f058e 0x101a05cc29d0e66 0xe2217dc7c7083a 0x10743d880930392) (w 0x6ec0c78b168927 0xe2417d8093042a 0x203c3af82c70686 0x1f1c24e841d0f62)) (q (w 0xdea049cab1053a 0x208a0c7c29d184e 0x11ac41140b98172 0x10b62168a2e892b) (w 0xa94444865d0762 0xec63f9881d0e3a 0xc3409982db0875 0x3fc0c289cf0f8e))) (q (q (w 0x6160058013000a 0xeec12883cf00f9 0x1cc415841106ca 0x4c432e86ef088a) (w 0x6143d883eb054a 0x2a7203ec8010026 0x1f438981858272 0x2642d7407d8026)) (q (w 0x1ec405d839c8133 0x1f1c09988010132 0x1c4c03e879b016a 0x1f4009818480fb) (w 0x1f40a08a9c80fb 0x61605882c680fb 0x215203ec00100f9 0x2c009800501fe))))) (q (q (q (q (w 0x102c20a859e8017 0x33fc07688950722 0xf6405680bb0bca 0x1c4c3d88801101e) (w 0x2d403e810b053a 0x9c454e400b8016 0x1c4a005c0130016 0x2c0aa813304e2)) (q (w 0x2e00980b50f8e 0x2b654e801304e1 0x2c3cd80cb03a1 0x1ca005c80100fa) (w 0x4c005807d8002 0x3174163400b953a 0x9c437740ed8016 0x4c0768ceb025a))) (q (q (w 0x3b6065800b0e66 0xe8403f80b50125 0x3b600580ed0f36 0x2d40e8c0350f35) (w 0xec59380b884a3 0x1c4c03f80990926 0x2b467582510002 0x74400580ed18ba)) (q (w 0x2c62e80ad19d6 0x1fe14e819a8017 0x16f204cc29d0e35 0xa742e140ad853a) (w 0x3b614e85c48173 0x16da0cdc29d0c1d 0xa742dd41d1853a 0x5ae14e816a84a3)))) (q (q (q (w 0x3012186c29d14e1 0xa745f34365853a 0xeee14e84b48743 0x3ea1e7c29d1799) (w 0xa740ba40fb853a 0xf9e14e83e682eb 0x13621f5c29d09a9 0xa741184415853a)) (q (w 0x125e14e85d48463 0x9a02ec29d00b9 0xa740444027853a 0x40608083c28113) (w 0x13ea07ec00101f9 0x44ab429d8002 0x100608584008787 0xd221cbc001072d))) (q (q (w 0x42ff43498002 0x110622084788933 0xeba23cc0011181 0x58427043af8572) (w 0x126e075838882c3 0x9ba251c1ff01ed 0x112432644b5843a 0xa244de81da8893)) (q (w 0x12ee1ce880483b7 0xb0a249cab10925 0x1c4a021c2c10086 0x12740aa81330272) (w 0x9920aac7c70fc2 0x11ac16f884911d6 0xd3c15582a307ae 0x1d7c407882317d6))))))) (q (q (q (q (q (q (w 0x10e601f84388587 0x12763fb828d0e0d 0x2c0a25ec1d10b7d 0xc1c16044bf85f2) (w 0xdc2e485cf172a 0xc9a260c21b0546 0xeac0ab44c3835a 0x135e065826e89ab)) (q (w 0x1d0c10d82a30b92 0x55c19684a702ce 0x129a26cc15b0a16 0x6e226dc50b065a) (w 0x56c13184d9064e 0x29ea193c157065a 0x1e3413d81b90a0e 0xcbc196815b064e))) (q (q (w 0x9ec0d941b982ae 0xcb40ad81b909aa 0x314401d41b382ae 0x55c196827b0373) (w 0x130c60f427b82b6 0xc9e17a832d12fa 0x21ec0c184c90941 0xd2a0c1c1ad0a0e)) (q (w 0x6d4285835b02b6 0xcbc13d83270306 0x56c0ab8337065a 0x11dc25341838366) (w 0x56c0c1822d065a 0x5c426b418382ae 0x6d615185c90367 0x1adc101808f1215)))) (q (q (q (w 0x2d1433a82a10956 0x1f9c2d681490aae 0x18ac1ff873f07ba 0x55c0ad83310306) (w 0x5240da803a8293 0xffc06c873f041e 0x18ac0ab833102b6 0x9c22740d98306)) (q (w 0x56e0dc81568293 0x11ac1fa83830fa5 0x56c068869b0e9e 0x18ac0ab819701b2) (w 0x14240db40d98306 0x9dc0ab81b901b2 0x55e0c88a7481b3 0x8aa0adc041092d))) (q (q (w 0x60e2af828f0496 0x6463de80f90f41 0x86c1c783190499 0x6de1468666836b) (w 0x31a20c3c1ff030d 0x271c01d4115822a 0xe3c183843e8373 0x83610687ca845b)) (q (w 0x1382125cb211a09 0xde40b1427b84e2 0xd5a146c2870876 0x12ea0cdc19b0be2) (w 0x1ef2147c41b0176 0x2012183c191077a 0xb7c0bd4319946e 0xc9e1f4803a82f7))))) (q (q (q (q (w 0xcbe3dd83f30f85 0x11c19783f3176d 0x1e4436382c6865f 0x76c205434b8032) (w 0x76e35c85c9112a 0x55e0bf815708b5 0x5e40bfc0b90bf5 0x2e54182810286af)) (q (w 0x17e403382508207 0x2e54137828b02f2 0x5e601b86190436 0x76e44a81db0631) (w 0x822158c0cb0561 0x2b0a104c557041e 0x4ec68a800708ee 0x8ac0fd8086800f))) (q (q (w 0x3b433d40878cb6 0xdf440b431988e2 0x55e058815686b7 0xb1a1bcc0010bd1) (w 0x17dc06d415782ae 0xdf6321871f04e2 0x1b721c7c0011349 0xb7c26243e984e2)) (q (w 0x74405c80810b66 0x1f3c12180a08103 0x55a1ffc001008e 0x3e40ab440b8a16) (w 0x1b4205803a82af 0xec28581568837 0xa44641415780da 0x1a7418b85b300f6)))) (q (q (q (w 0x1a7c14f445b8542 0x116c36e84978282 0x1ea43d180490802 0x416d87b10e82) (w 0x18cc327841b0803 0x1e943da87b1006e 0x9c4179445b86f2 0x102c01d84a1954e)) (q (w 0x1f3c07c82a50b9a 0x2e2222dc45b02ae 0x1e8c13886ff0196 0xc5c32e86dd094f) (w 0x1e1c1e287b1054a 0x641be44bb8f6a 0x329c26d44c38196 0x130c199878d1216))) (q (q (w 0xdc1ce86330c32 0x116c25d806d0076 0x86c44e44c386f2 0x3e4261878f0716) (w 0x116e1bc845b0976 0x50407e8271027d 0x1694276807b0dca 0xb6c02484470b4e)) (q (w 0x20043e9864f0836 0xa8434e80370c66 0x9c4372407b8002 0xa245ca83170d42) (w 0xdc30c807b0f22 0x1fa43d388051002 0x1ee1bc845b0fa6 0x8ca09fc001092d)))))) (q (q (q (q (q (w 0x1b3c06e80b1073e 0x1bfa1cfc4e908d2 0x116e3d186dd04e2 0x38c05f839f1a09) (w 0x23ec0a8865d1a2e 0x18ec21a839105a2 0x3e41de83d9054a 0x12c409c820c817f)) (q (w 0x7421cfc0010fce 0x8cc336801f0082 0x150c058843d043e 0x13a423486cf01ba) (w 0x18ec21a839102a2 0x3e41de83d9054a 0x7c209819a8163 0x1b4119846d06c2))) (q (q (w 0xa9431d84350722 0xec09183bd07b2 0x81c05f839f0162 0x4bc1bc82d111f6) (w 0x4d4099845b01f2 0x1c22058c48d00f6 0x1f4c12480d50272 0x403d81330162)) (q (w 0x116c07c822c8163 0x2fe0658133026a 0x1e9c4028289087d 0x2c405280cb017e) (w 0x32c3c4407b80f6 0x1ef43dd839d0836 0x5e2058c7a10322 0x5c05280cb00d6)))) (q (q (q (w 0x197431d80e300da 0x1d1424687bb054a 0x1f2c05887bd0f42 0x32c3cd401780f6) (w 0x200420d839d00f7 0xde43f987b10966 0x1fdc0ab87b4817f 0x3e4200864e81ab)) (q (w 0x37601b86330836 0x12c01d813f154d 0x1aac327840b05b6 0x18cc06e87cf0f4a) (w 0xde405f803701aa 0x37609f86e481ab 0x3543f483a51a09 0x9ac063817e81ab))) (q (q (w 0x7e41a98387049a 0x7545dc838303ea 0x1e1c1e287af17d6 0x186431987a90f6a) (w 0x1a3c13f803700ce 0x1e341be413385a2 0xe74065813f8032 0x4ce01b86330266)) (q (w 0xc5c22982db01b9 0x20143c8828903aa 0x35401b86330fa6 0x1b8a06ec379017e) (w 0x103418b815784e2 0x37409987cf0716 0x123405f809501aa 0x12041124017802e))))) (q (q (q (q (w 0x5c05840bf88fe 0x2c60008154802f 0x1f9c10681390de5 0x11c1388d1681ab) (w 0xe9401d806d0f9e 0x2e43014017802e 0x415f40dd834e 0x19c03583ea8267)) (q (w 0x55620a81f503f2 0xea0bcc19d0581 0x73c3af417f874a 0x140408d419b829a) (w 0x69e0f884508237 0x1420f8c2e10935 0x5c0008237164e 0x13441a9817480a3))) (q (q (w 0xe641ce801b07ea 0xea0bac4d11382 0xe4452a420797be 0x6c1de81eb0186) (w 0x8361e785be83d7 0x8540b5c16b031d 0xe41a680f501e2 0x1d9c40b803b11fa)) (q (w 0x3f466e418f904e 0x65c1b981f10e6e 0x1f9c11b85250772 0x134c60c83f48493) (w 0x1a6435983ed0576 0x23ac16e82df0b8e 0x3e4402426b8546 0x14fc10f821507ce)))) (q (q (q (w 0xa8c4758767102e 0x6740e184d284ff 0x63c345845c8387 0x9fc12381c30b8e) (w 0x34c135834f03c6 0x11ac2868767102e 0xa8c4938821104e 0x11220c7c7b50492)) (q (w 0x9ac0c981898312 0x64e235840707ae 0x209c168868f031e 0x1d9c40b850d0492) (w 0x63e3da80171042 0x1c5c37980bb00b9 0x118c14e85bf0282 0x85c11283b3095a))) (q (q (w 0x1cdc22385a709da 0xb8416e82df060a 0x1ed43b3881705b6 0x306c58d42178002) (w 0x1734150869d042e 0x2f0a10bc001054a 0x3f40a085a50786 0x1bcc39b8271088e)) (q (w 0x101c18b83ef05b6 0x18b43da87e7042e 0x10405c42178542 0xaec16383f50036) (w 0x1acc1f6821f057a 0xb7416f85c702be 0x2012112c2a311d6 0x60c29c83f119fa)))))))) (q (q (q (q (q (q (w 0x9c4359871707da 0x7ec12386f31376 0x34c112834f04fe 0x18b43f38767102e) (w 0x249c152863b0542 0x60e23582a311d6 0x101c1eb81f90449 0x85c413846b0306)) (q (w 0x20843da818f1056 0x60e00b88170ece 0x439782430e1d 0x2cc02d80b8831f) (w 0x16fc0fe805d016e 0x32c5ca405d82be 0x1e8c1388aa08173 0x113c41a84d0842f))) (q (q (w 0x103c32684ed095e 0x1ebc3d481df02ce 0x2aba124c505038e 0x5b43b581fd00c2) (w 0x1c8417382490f0e 0x249c15285cd0a1a 0x1bfc3a087a90546 0x1a8c1eb81c103c6)) (q (w 0x8f412441fd838e 0x93211ec50503b2 0x5b406582eb0482 0x7f4085823d0f0e) (w 0x1d043d482a3124e 0x7040f180e10f5a 0x31ac10b86a307ae 0x7cc11e803a8383)))) (q (q (q (w 0x78c13886dd00be 0x101c1a783c50d46 0x1e8c3d680e10382 0xa8c49380510306) (w 0x70600b82d10d1e 0xfca0c7c7db031d 0x123c0bb857f0042 0x1c1c23583510616)) (q (w 0x1c2c37b85d70bf2 0x63c15189270e22 0x9c461d4021838e 0xf2c02b41fd8e4a) (w 0xa7400783390212 0x7f41218447027a 0x400b802100af 0x42613886d28043))) (q (q (w 0x17c3e78707053a 0x8401d806d1662 0xb6c1448297052a 0x8f616f82dd05c2) (w 0x1bd402e84af0311 0x1cc439787190e56 0x131c5e986ea8313 0x97402e833f03ee)) (q (w 0x201c3ab87db0e1e 0x14140e381e30a1a 0xcfc22642418002 0x13f4223850504ba) (w 0xe0c0ba42498002 0x1f3c3ee875308d6 0x904124800f0026 0x24040ef840f09fa))))) (q (q (q (q (w 0x624223801903b2 0x18ec2e6850d0172 0x78c15185c9054a 0x15c28281c707ae) (w 0x67c60e40578002 0x1c64395818988d6 0x27a2120c7310e5e 0x1b9c0c4424d8002)) (q (w 0x93437686eb0daa 0x7b40f48241088e 0x8f41eb80570076 0xb6c17082dd05be) (w 0x1a3c028850d0306 0x15e0e0801705a2 0x3ac192821f07cd 0xbc388870b0dee))) (q (q (w 0xa5c14880370b9e 0x7c20c4c407052a 0x78c28281fd0d86 0x9040e481f083d3) (w 0x6240f4803b03ca 0xa54148834f0a1a 0x7cc3704189880e 0xbfc20780210492)) (q (w 0xa4428281d903be 0x42c0f18295052e 0x86223824d0032 0x8401d81ed02e5) (w 0xa5c0c48447049a 0x15c203834f03aa 0xb44316868f0382 0x1440c180170542)))) (q (q (q (w 0x7141b540218002 0xa541828af5045e 0x56a028c4ab0522 0x2dc059849f0462) (w 0x6fc21b86ff0432 0x169413880fd09da 0x104436e85c70b46 0x7e42ab855b0ab2)) (q (w 0xe34333831703ea 0xb6c028816307ae 0x173415086b70d3a 0x1d043d487a3054a) (w 0x60c01087b10956 0x15e26580170f5a 0xd3c35181fb07d1 0x2e3a059c7a3080e))) (q (q (w 0x2bd436e84f100be 0xa4414a830504e2 0xa8434e86a30512 0x2cc3a087a90f46) (w 0x1e9c2538176816f 0x156c36e85d70bf2 0xe3418b81f503f2 0x9405b816307ae)) (q (w 0x1ebc070811d01e6 0x1eb43d880b300ae 0x840c187a90e82 0xa9432e82a10d6e) (w 0x15e00b82a3124e 0x1c2c37b80510e1d 0x23205bc2970e26 0x1f6c3978377027a)))))) (q (q (q (q (q (w 0x1cac02840e18002 0x1f82079c41d0e32 0xddc2ab84ed0a8a 0x4f404685a50b4e) (w 0x2dc07080f3088e 0x2de00082db0996 0x1cbc38784470701 0x10744308b1a81e7)) (q (w 0x248402e410b8002 0x1d7c4078713095e 0x10445fe820301fa 0x111c2d286630aae) (w 0x1adc31680f30216 0xb6c15285cd0542 0xf5c16f82dd05c2 0x1c9418b810881e7))) (q (q (w 0x2bbc331410b883a 0x3cc0858447027a 0x1adc34e82e1016e 0x7c205bc0010542) (w 0x13b415940f38872 0x504178846302b7 0x3cc017844701fa 0x7ec0f781f50da2)) (q (w 0x1c4c385870f0956 0xa5c14882a10d3a 0x42207ec001052a 0x426399872503f6) (w 0xfc00d821f01b9 0xc940a781c90376 0xa942e681f11322 0x7aa06ec0370b9e)))) (q (q (q (w 0x1d2407c883b05ca 0x118420883770fa6 0x3840848447027a 0x101c1a780fd01ba) (w 0x840c184cb016e 0x5c152863b0b9a 0x16205bc00100ae 0x13b427785a90132)) (q (w 0xbc57a815f088e 0x1c4c38586f70e1e 0x17c0bb402f8e22 0x151c01286d30bf2) (w 0x11ac08e82710bae 0x1cc439287190e56 0xa8c493841d11a2 0xa54182802f0512))) (q (q (w 0xa8434e82db052e 0x1f6c138890c80b3 0x20041d883bc81c3 0x12ac11740fd8966) (w 0xecc20880e101fa 0x111c09e829d08c2 0xa54182802f00b2 0xb6c150869d052e)) (q (w 0x416f82dd05c2 0x960128b54805f 0x47423585d7091e 0x1cac255886103f2) (w 0x107446887310e32 0x58e0a0829e80b3 0x248437781f700b9 0x1d7c407871302c6))))) (q (q (w 0x58c375405d8fc2 0x56c2d441638fb6 0x2ff4208855708be 0xc5c0b184ab0cce) (w 0x2e402c844700ba 0xa8435b869d0c5a 0x249c2e482a50b9a 0xb7417082db0546)) (w 0x401783d705be 0xb3 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,223),(1,136901345615986),(3,1071983717860483225),(5,16107331696),(6,13577312604387119996975),(8,1474707),(10,107212048482320),(11,136354945564858),(12,12215099446),(16,74962293011543927590232096),(17,12281446447),(18,14462567139051733057575),(19,19109863487005265641663488428377161762),(20,1121523315305365618),(21,16175194158),(22,9187564043226314096814),(23,326709956828407267748607085120229447524409),(24,12953264272),(25,1053928084376207393),(26,3691249690),(27,432),(28,481918149437284378),(29,1425454),(33,1414163272303001611),(35,105563317452833),(36,12483526683),(37,864776895597092923),(38,999901933895303246),(39,1071985919098314891),(40,61146942257474661218891827075759939618),(41,508942495779250208),(42,111230030909170938604486760),(43,74960485203564070271664160),(44,2676407966338312337405958637993044075264565280),(49,1974318),(55,8633940977004730507328),(56,886440030163260501476472733775),(57,999917877552455825),(58,121506504794145),(59,1925166),(60,121509458214976),(61,131953610063895),(62,118760276205713),(63,264949393471234821048244518918),(64,435581536260639390488881671462789463490566),(67,6490985149463174689204974150713376),(68,34458186293663515101364246),(69,842266599142613106),(70,122060287508637),(71,1581243),(72,64473683330876377718920003313610309666),(73,72542633564357355266506770),(74,1925351),(75,16711958642),(76,1824024376250146892),(77,124257364795506),(78,136902218358929),(79,12886179873),(80,105563585888289),(81,100065222066202),(82,12214255649),(83,1035933477075992609),(84,102266795638811),(85,1396148323769171987),(86,1787947744971800582),(87,105563317993505),(88,131954281152545),(89,74960263513844924832759840),(90,1581239),(91,74962071650615043075612704),(94,1040455772025577518),(95,202317723639856),(103,109416420787278413952368682),(104,129205704024239),(105,1612345298024603689),(106,74961592035253184043950096),(108,94018043199622),(109,1441187618846343197),(110,34760528316430629858443293),(111,136903963377778),(112,15436292198),(113,1558433493666095123),(114,1474704),(115,8634112154473641828406),(118,1841990940500246534),(119,886437612163876186140134916160),(121,2150183025642155659744282621050909),(123,1071962825998852256),(125,14942272559708702466054),(126,72544035516884417002537040),(128,842273747042017394),(129,427446162770274953533887961668028731867158),(130,91277847448039477437923375),(131,132506923270320),(132,8855139801039456575516),(133,4868253730072293173090636785975324),(134,2332724719933924086383570313297926),(135,157234525061145),(136,3506368),(137,106114952151087),(138,6862706739616824901654),(139,134155586650226),(140,6936745975222539288715),(141,16175161570),(142,108203325485551235583762470),(143,869297544567668850),(149,6862706757759370977302),(153,1925199),(155,869297544567799922),(156,999905780441489553),(157,106115020071065),(159,11807033199941621604406),(162,1053948428227592366),(164,2332742054721878693805620354924578),(168,203417369329699),(170,279804674938864637917742252064),(171,106662896189456),(172,873801142785777817),(174,111234457600773039487164461),(175,14905419600110310195234),(176,1085489568873054241),(178,1597620),(181,17115838847639079907625460946723553290),(182,13208413748962376736809),(186,7343088964882961170463322123231264),(187,10846928735012546469894),(188,11585037196439035723821),(189,27586980878749665626088987342541916282733447168034),(190,1080966727188471920),(191,1892398),(193,74960485203566822406234144),(194,10133700634),(195,7121262963802745479302),(198,15705333875),(199,1085493960878817304),(200,105565599039515),(201,4036598235580089173314504023808665951700008992),(204,121508920950817),(205,11142914320168420458531),(208,111834272426513169860001842),(210,1441187618644951072),(211,8634112117639532601386),(212,10994736881380184383498),(213,6751801097942783492122),(215,16712114290),(216,416),(217,1396172513025081391),(218,58336574272455841167917078),(219,4464621029226359218201),(220,132502560841774),(223,1288131758478589974),(225,13355924648405873598509),(231,11142342363015744405542),(232,1751918947952836614),(233,70730646814484620961644594),(234,11806461178467179749408),(237,127248592617462620597182486),(243,13872496541113814548536),(248,35738087669789),(259,96768432128039),(260,1103510567002726515),(261,72846562281866276380082321),(262,247605841431574934802063908870),(267,12483502138),(268,1657386792527921232),(272,34456784196986082125275168),(274,163354645944955315847759547251088553164832),(275,102816619585650),(277,1441187618913452064),(278,34759015656392787813941270),(279,1657386792259289136),(281,5503500310),(282,950361788171845811),(283,15436898419),(284,1103481976277581939),(285,1017928977057505394),(289,1085489569007378585),(293,15503966287),(294,132505916383377),(295,842273746773524594),(296,1769933346462318598),(303,36574175475913289422340121),(304,5906153527),(306,33801217360022313011377338762068873468206637219874),(309,4036598235580089173313597255656979784693776418),(312,13020373137),(313,13651644583309428244530),(314,869297542957056114),(315,238),(316,136905372786868),(317,873803891296378913),(318,1121499123901980838),(326,594269254158805593787421949977),(327,1116941639815004185),(329,292759817054060569),(332,131957100552306),(334,13959930009),(336,413),(337,420),(338,428),(341,424),(343,121503753134106),(344,1396179110363324454),(347,113652751966364216383438932),(351,15772401743),(353,39881586242154793436902133908132724768),(355,2147696662),(360,3408064),(369,134155586928754),(370,517970588104065103),(376,1117022464725688435),(377,1288113061546696730),(381,72542633564357355064721440),(384,6899902034917157068915),(387,864793390754791488),(389,517972787932479526),(390,411077715827796721407849408258558233034758),(391,1925295),(392,63779392733266),(393,136904365719666),(394,9187559539076259971186),(395,62126769504273),(396,34458297014635613919461382),(401,869295894964731965),(402,1414166021082071069),(403,129205166882862),(404,126456051392551),(405,32040297801453765893636102),(407,8486367048603638439958),(410,136905036890226),(413,1117022462577901683),(414,9150666053125984911475),(416,14832697538),(417,32989308665882),(418,16376488141),(419,1474731),(420,13490167961),(421,100059182268438),(422,481918149437308975),(423,35738154827808),(426,9187523502581048852632),(427,252553672137058329290067755014),(428,1121502422705283248),(429,206724829847640),(431,136903761952962),(433,136903694680178),(434,222654259019794),(435,61146921975065661993044060364001869858),(436,134156257919170),(438,9150638968851158327395),(439,124257096343666),(442,124256760512626),(444,1974503),(445,26391433527334),(450,11806208971939372072977),(452,32989308600346),(453,1116998272918601785),(455,1974507),(458,7627097208897392872371151748735037),(459,136903157891232),(461,129754922918058),(462,50031738748950),(464,1751930493898776586),(465,1121515617918664857),(467,851280397144834163),(468,50583642456090),(469,107214867447922),(470,105558552666176),(471,79168796885014),(477,247605841542286926641138581510),(478,63228093358106),(479,1474739),(480,136903694671950),(481,14765596832),(483,1474674),(484,106664708956306),(489,116562259886225),(491,35737886392352),(493,136904365998194),(494,136904365981810),(495,2150183024433192946639856491315210),(496,136904768684146),(497,136905372704882),(498,517946396431958042),(499,17780452833154253255857309269333590034),(500,873800592559390736),(501,16616668450029234759063359579467366406),(502,112443752355270242096021554),(505,56630755057686),(506,58830449360938),(507,15503966254),(508,12550856883),(509,481941791085035599),(510,102816619511962),(511,132504036687905),(513,6899902032168378056819),(514,7158178969947428929650),(515,35738154893344),(516,481917599077490714),(518,837769596450226208),(524,14765719712),(528,999920076575678609),(530,94909310780768273616486447),(532,109416273042152204259557418),(533,9150584974039846224024),(534,103366958025214777635758155),(535,3858483556694910338239653052761086873103908870),(536,58639839069350577686233202),(541,292766964819165209),(544,9187564038276364107933),(545,12550832284),(546,9187478454487999553681),(548,517972787999858726),(549,33853944681719847509622818),(550,8892321545410208825525),(551,517973337956999210),(552,8634112117639532363818),(554,7261682063566002567025611843829807),(555,4243233054552609906714),(556,12080873627),(557,102258473893904),(563,343),(567,886434588446978270551398080559),(568,194621209395299),(569,15973384367),(570,9187478462186862944413),(571,1474727),(572,1121528812863504568),(573,105563317198881),(578,107215269855265),(579,32946032782360415232712738),(580,122414291183444772698456086),(581,196828017057827),(585,8855301948774091194415),(586,8855491060922825105507),(588,15705055389),(590,1116976275706552375),(592,10552411351374889345050),(593,1071962825931620497),(594,1116998272919207993),(601,131953878499355),(602,11437499269896189689875),(603,891425031574052344718489354278),(606,247603725516224686323537100806),(607,869298642468601872),(608,34759015656392788417978390),(639,131957302051020),(649,12618090917005437296662),(652,134156593627341),(658,132506923581610),(675,13208413754460270772294),(696,1080969468920078383),(698,131957033582792),(704,16711852216),(714,136904768413849),(740,3449143),(741,3481969),(742,3514655),(743,3547451),(745,106115221545105),(747,14499591230488700059682),(748,136904701403248),(758,14794739135668052885538),(759,503637843795665278203456558679590902759458),(772,3481903),(773,3547439),(780,3547447),(785,10469466139),(786,11806425149670160719904),(787,13208332681418425950255),(797,3514715),(799,3285347),(800,262473514573395310948597170186),(801,12214992950),(806,13208386729564038815782),(810,96718234826095207838384153),(813,1441187618913386528),(814,3514711),(817,8117112376369988698144),(819,544997684231733304),(824,1121528264047124661),(826,1080944184179867760),(839,3416427),(849,9150422813657874776121),(850,3481963),(853,12482887707),(855,222108463186019),(858,15705358563),(861,16040878255),(866,170428060852274),(892,12080840728),(933,12214255663),(938,16040943662),(953,117269494144196338226946082),(954,103916399427617),(955,11678122074),(958,122105197422654854925770786),(962,102816485294234),(1049,196819561537571),(1057,126456320278555),(1060,3481959),(1063,544999334170386520),(1068,3547423),(1070,11142297321521979711530),(1072,11806425149669892284448),(1076,8855301932278463569979),(1080,11437526296992653131814),(1084,13577312602188029632529),(1087,12886327360),(1089,102816283861146),(1092,3514703),(1111,106115422896282),(1128,8486340029205837258813),(1131,13208413754460270542886),(1141,3449203),(1142,1035927975893524519),(1145,102816753819802),(1149,3416435),(1158,15436218470),(1170,864770298594459695),(1171,3449191),(1179,8634112159971199967296),(1191,1117014767137194136),(1193,100617260679225),(1195,122060556279968),(1202,157232310468633),(1209,2028466290842674116885172300431366),(1214,136905372786883),(1216,247615513981974117185715519494),(1225,85772108693537),(1237,157233854021658),(1238,130307027828941),(1242,1288079524898275357),(1248,1558296054712582203),(1254,74962256253171468594249872),(1269,122059549286545),(1289,1504253408134668358),(1291,106115422830746),(1299,12765664871794136965179),(1304,1053945679448522926),(1309,7158178969948368552070),(1314,102264782405655),(1321,14765433011),(1323,8781704123664878059658),(1332,103366643761299),(1346,11437499272096421175334),(1349,1085496715900305582),(1357,131951059927119),(1359,102264245706810),(1363,1179695),(1369,1425552),(1371,12885426223),(1374,12483723322),(1376,12886376512),(1388,1058470169796796554),(1395,134156526633148),(1402,13577348635934797389872),(1405,136905036882101),(1408,12215058455),(1413,12765628834750780792858),(1415,13355929156955920621615),(1417,1116994972370542650),(1422,131955691233424),(1427,15772401839),(1428,549710666226090511218712379526),(1442,16175055023),(1482,11437499272096421175318),(1485,102816485359770),(1488,1035927975088218151),(1491,170428060852262),(1499,1035911484024561697),(1500,4464621008333423632416),(1501,869298093920878737),(1516,12953329711),(1525,544971292731113504),(1527,129204428857510),(1532,106115490029721),(1534,13872496542763753201720),(1535,1396146124410372123),(1546,1121528264315543731),(1549,508942496047685664),(1560,130853696225326),(1564,12886081600),(1570,16107044911),(1576,1597487),(1577,1474607),(1582,131951865233435),(1587,126456722677824),(1588,12482723887),(1589,12483674170),(1592,1121528813870317752),(1614,13651108582384392953911),(1616,136905372786893),(1621,1288131751163723798),(1624,1099010266178789557),(1627,12214452247),(1631,136351925075995),(1634,10552375365464662589472),(1639,15435874351),(1641,83571004612686),(1646,16644178040),(1651,83572548124705),(1668,105563586494497),(1669,85772108152865),(1671,105562780590144),(1675,105562780581921),(1691,8855473083357954695207),(1727,1558308699096301594)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576200 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x384208866701f9 0x4f414e84610766 0xbc02c810b088e 0x151a017c00105c2) (w 0x70c0f785d7004a 0x1bdc387846b023a 0x9638887130e16 0xf9c0b3811d100d)) (q (w 0x87c01d81d70126 0x37401c814f032e 0x42407581f1064a 0xdc2e782a3124e) (w 0x78c20382950522 0x1541784059869e 0x104420f80fd0956 0xa7423083b301c2))) (q (q (w 0x164223813d0692 0xa4414b8295004a 0xbc203834f03aa 0x840c18057016e) (w 0x249c150869d0c5a 0x5c168868f0546 0x8541f340218002 0x9616383430106)) (q (w 0xbe49b806f0f75 0x1ef40ba84cd0851 0x18ec28687a1005e 0x24dc168868f054a) (w 0x841c787c5002e 0x15601083ac805f 0x78c0e58bef0075 0x86402a88d702ce)))) (q (q (q (w 0x1f2c3e384ab15ea 0x249c150869d0f86 0x8400b802f0546 0xe4c086864080ab) (w 0x27041ae83d50082 0x169c21b80790752 0x18ec3df87450f7a 0x21fa020c4ed054a)) (q (w 0xe240cb84e50a12 0xb1c00d804105b6 0x132c02a84ed0322 0x5c01087a1046e) (w 0x24dc63380ee8037 0xbc15189270036 0x6e00b80210f96 0x90c3518b130cc5))) (q (q (w 0x422387b50f46 0x169c1ca85a48043 0x8425980b305b6 0xa8434e86b7088e) (w 0x12400b87b50f5a 0x2d1412687768043 0x144029402f8002 0x132c593803b1836)) (q (w 0x10600082a10d3a 0x5041e983c30855 0x156000844704e2 0x15437288790d55) (w 0x200425580410532 0xa8434e8447005e 0x1ff43e987510ff2 0x12401080f9100a))))) (q (q (q (q (w 0x2912010c01b002e 0xbe01082c7042e 0x1c5c3f3827119b9 0x10601082c70176) (w 0xb7416f808302d5 0x67c01c840900ca 0x1fbc3f887eb0e9a 0x128201cc2c700da)) (q (w 0x2a2c152806d0b9a 0x45a2803b0072 0x1c3c13886ea80af 0x15e00b805680b3) (w 0x14202dc05b0101 0x21843f787eb0e9a 0x18b4622806d0c4a 0x132c03b82a10d3a))) (q (q (w 0x1c4c14b82fa80a3 0x1f8454d827100aa 0xa540bb88d680ab 0x16202ecbfd06a2) (w 0x17e402a805d0fb6 0x122c030806704a2 0xa8435b8263002e 0x32405d82a3124e)) (q (w 0x55a02ac2c70186 0x1fac3a682f300b6 0xb8c2ab80550f9e 0x14435a80390532) (w 0x18b42e680c90186 0x5c15082a5058e 0xbc02080570036 0x26ac09f401b8042)))) (q (q (q (w 0xa942e682a10c5a 0x6e010802f0036 0x1eea010c2710949 0xbe00d8001057e) (w 0x10dc05d84210e01 0x1ee43dd8c391616 0x1ef41ce87c50322 0x4152863b0f42)) (q (w 0x10ba00dc01b005e 0xd4407185130192 0x18ec32e888905ca 0x4e45db402f854a) (w 0x4bc05387db0e5e 0xe600080170036 0x19c1f984171301 0x10621a812300d6))) (q (q (w 0xf441bf8099056d 0xa8435b83a90866 0x1ac433c82a50c76 0x26421640518c7e) (w 0x19e40288a130082 0xa9431d865d1112 0x284c020405186a2 0x1061a88b0b0706)) (q (w 0x6c04f813501a9 0x48c1f940558002 0xf2c232841107fe 0x15e000812902c2) (w 0xecc3338309045d 0x111c04684630822 0x16600084ab0252 0x2224020805108e1)))))) (q (q (q (q (q (w 0x249c41982a50c76 0x16405840418546 0x15c150869d013e 0xe600d803900aa) (w 0x1f1c07784ab0081 0xbc1518057124e 0x1efc3a287bd0322 0x319c3dd87c30f96)) (q (w 0x6e00b801b0072 0xbe14281f90349 0xe61db83b51301 0x11ac0c981c304c9) (w 0x146125878e8083 0x3d403482df07d5 0x18b401784571836 0x10416140558542))) (q (q (w 0x2e5414085d28083 0x15e15185c9075e 0xa942e68cab07ed 0x2d402880010196) (w 0x5341ab40518002 0x2e54078826f0316 0x334c3fb40598436 0x1760a180f680b7)) (q (w 0x32c09481210369 0x1be05a8051014a 0x29406581210229 0xf3203cc051016a) (w 0x206000846312ae 0x1bfc390813b1579 0xef2049c131025a 0x118403984370092)))) (q (q (q (w 0xa0409587a70822 0x1e8c04986dd0ba6 0x4a403c803b00de 0x14405a80a50196) (w 0xa04191406f8002 0x2660368d0a80f3 0x2d41d582711565 0x126404c40b380de)) (q (w 0x2ce028803b0166 0xbe425f81310df1 0x1e2858006816f 0x9841ad801f0775) (w 0x9b4594828b0822 0x6740f081670302 0xb141a181970346 0xcc66e82db04b6))) (q (q (w 0x128c00182a917f2 0x4a4003804908e6 0x1adc037850b0196 0x173c15185c90542) (w 0x2d402880a5006e 0x95c08c40038002 0x59c2398a5703c2 0x2dc18e8281174e)) (q (w 0x142c094805d03fe 0x14405282a30b92 0x128c4c94007816a 0x2cc2858003000e) (w 0xe04a80510252 0x128c36e400798d6 0x4a4003850b0126 0x2ffa001c00300a2))))) (q (q (q (q (w 0x32c0da400791da 0x2d407c8006803f 0xc15185c90076 0x54c18c40078436) (w 0x34c255829a8067 0xd94019861d0922 0x9bc13680ab0422 0x31143f7874d1742)) (q (w 0x249c2e480b50606 0x194034806d0546 0x1e413640338196 0x77c0cb81670712) (w 0x14615185c903ba 0x1a410e821300fd 0x17615185c904de 0x1b74284814b0945))) (q (q (w 0x1e9403680610076 0x1c2414781b680df 0xe742598843197e 0x4cc3c74079858e) (w 0x1a059c0b50196 0x2d416380a900ae 0x222003c06f0166 0xe7442186ab0ea2)) (q (w 0x2cc0038003058e 0x16c0f3400780de 0x1fcc3f787f7093a 0x1e9c28987a480af) (w 0x48400f405b8f5a 0x4a4152865d00b6 0x1c05280cb0006 0x119c02d406f816a)))) (q (q (q (w 0x2a603680568113 0x1b72059c0010415 0x1b9c4b940938126 0xea44e0806107a2) (w 0x122c1ae843700d6 0x273404080f901c6 0x4a44a78ce700ae 0x1adc152863b0cba)) (q (w 0x415189270542 0x1adc09c80a880af 0x31a2040c0010542 0x132c04c80d70066) (w 0x2d4003806f014a 0x111404040338006 0xcc553806f8002 0x2d400380a50252))) (q (q (w 0x2aca019c0770006 0xcc28080b3061e 0xeaa019c0070252 0x4a43e980f9036a) (w 0x2d400380a50196 0x1ed2003c0330f46 0x1eb43d886ff036e 0x1cc580841100f2)) (q (w 0x640a18139088a 0xce0008003016a 0x1ce05a80cb0031 0x49c1d78a9f0d55) (w 0xa942e6803300e6 0xec17e8bba8067 0x64001814300de 0x4ec072406f816a))))))) (q (q (q (q (q (q (w 0x7c58e83da80e7 0x339c02b80f908ea 0xcc037809300e6 0x2d435a80190286) (w 0xe00080070006 0x1e00180490069 0x2d400fc2711601 0xce05a80070696)) (q (w 0x2d401980070c85 0xce0a580a2800f 0x2eec02bc2550569 0x9c404c803b0ba6) (w 0x1c0018129013a 0xc44c9406f816a 0xe001800700de 0x8141908057063d))) (q (q (w 0x50c2208243016a 0xebc54f40078002 0x1440494031881a 0x2a9c01d85050402) (w 0x1c018812100a3 0x640a182430196 0x1e0008003016a 0xec163806d196d)) (q (w 0xc05a80b30a0a 0x28a018c0070092 0xc40038049016a 0x95409583c68063) (w 0xc8418f84110502 0x41e5820508ca 0xc405280cb00a2 0x1c0248003016a)))) (q (q (q (w 0xc09480328007 0xe05a80070092 0x1b82003c0f90fa5 0x1b4030803b030e) (w 0x2400980d9016a 0xe00187cf001e 0xc6066832b1939 0x1aba013c0270c4d)) (q (w 0x2c3a019cc9d01f6 0x8d41ee4027804e 0x423240498626 0x15e00089ea80a3) (w 0x1082037c0011359 0x409c40738002 0x136000804c80f3 0x232040c0010889))) (q (q (w 0x10441f940018002 0x24e0d6803a811b 0xea04cc6bb0075 0x2b6401d409d8602) (w 0xb60e3802c8153 0xea059c1c71461 0x34401d40b782fa 0x326202803a8173)) (q (w 0xea068c1c70289 0x10c401d40d59476 0x35e1388aa68077 0xf5c0b381e31861) (w 0x37601b8619150a 0x60948001013d 0xc32070c0030035 0x9bc055814f019a))))) (q (q (q (q (w 0xaec071c17110ba 0x217401f83de81cb 0x17ba077c7410f5a 0x86c16f80e30eae) (w 0xbc029824501de 0xa8431681ef1836 0x23ac01b86190c16 0x11f429f40e38546)) (q (w 0xc55b40ef8906 0x226065808881e3 0x26ac00e814d0419 0x15c68440f78562) (w 0x4213835f015e 0xa3402f845a80af 0x1f0a057c0030f42 0x3e601b86190366))) (q (q (w 0x3bc2bb84cb01c5 0x38e07082a311d6 0x38c69b807b04dd 0xc057821b01f2) (w 0x1dc01b861904c6 0x4213848480f7 0xc03d805780ae 0x14c237407b81c2)) (q (w 0xdc41cb812905f6 0xf8414084470952 0xd7c1b180df062a 0x25c1d5834508d2) (w 0xa8c493807b035e 0x384131800300ee 0x2060a0808080f7 0xdc42c80cb1955)))) (q (q (q (w 0x91414280e4812f 0x182c1a783d710ba 0x1ea057c0370c32 0x9ba03dc095071e) (w 0x9e206fc0cd02de 0x25f41d18c71055a 0xc0c889aa81c7 0x2072072c03710b2)) (q (w 0x1a3c493875f0082 0x23ac10d80ef0362 0x5543f840418546 0x3ee24a881c81f3) (w 0xa8c475821b0341 0x1d6c07c882281fb 0x9cc245815481f3 0x23ac10d80ef124e))) (q (q (w 0x3842bb80410546 0x23ac10d80ef01f2 0x1ec04480fd0546 0x15c07040418006) (w 0x10602080f98006 0x5c408283051509 0x16207ec21b069a 0x32c4d580f5003a)) (q (w 0x5fc020401d8562 0x314267803080b3 0xf941168d7f008a 0x54464e82a50c76) (w 0xc615188eb07b2 0xc3d0821b0849 0x1ec02c80370b9e 0x5e0018016808b)))))) (q (q (q (q (q (w 0x1ec402f865508b5 0x11402c82a10c5a 0x4160a7819a81eb 0xa0c16f80550bdd) (w 0x18b401788611836 0x86c07785770542 0x115a02ac2a311d6 0x3d402a88230966)) (q (w 0x4140208017091a 0x1ec01b860b008a 0x31a402c401780b2 0x3140b484bc80ab) (w 0x13040e782dd05be 0x67c22b834d007a 0x1ffc0198030807b 0x182c01e82a311d6))) (q (q (w 0x37c15188eb01de 0x1ec01b86190436 0x208c09084568063 0x11408280550062) (w 0xdc3058041091a 0x5e00b807b00b2 0x122018c42700a1 0x1ec1318313182a)) (q (w 0x26413b4033802e 0x25c01ec0e10066 0x1eec1e989248083 0x5c14c80e1072e) (w 0x10400187b90252 0xeaa022c07b007a 0xda2028c263002e 0xa4006842309da)))) (q (q (q (w 0x6bc1cb86b50766 0x5c02880e10066 0xa8434e80450252 0x2c403d803d0082) (w 0x932006c0410006 0x5e41324017888e 0x3401580dc8053 0x11ac13580288057)) (q (w 0x1a3c49380370b9e 0x23ac10d80ef0362 0x9a014c2850546 0x1f0c49b819f02e2) (w 0x1a3c49387450f8a 0x23ac10d80ef0362 0xc1402140278546 0x33405580af03a2))) (q (q (w 0x3f4137875b0122 0x173c30c860b02e2 0x23ac10d80ef006e 0xac07240338546) (w 0x5c468402b8112 0xe140b884070dd6 0xc542802b004e 0xa84316800d00f6)) (q (w 0x5e04480370c32 0x67422781c50581 0xfb406986b10bda 0x74c3e18937048e) (w 0xdc2e787450f8a 0xa8c47580ef124e 0xb7c081834e804f 0x7407b814d0052))))) (q (q (q (q (w 0x186442c82b10196 0x86c07780370b9e 0xa1414182a311d6 0x5c013800d0a1a) (w 0x3842bb80890436 0xd3200ec00300f6 0xcc40d818f05c2 0x5c0138287003a)) (q (w 0x1ec00180890436 0x5e0708577001a 0xf8c1898a530091 0x1ec13186b5002e) (w 0xd5200bc0e1001a 0x12e4650835f01c6 0x98c00180170bb2 0x3e4070800d0a1a))) (q (q (w 0x5e0698024801b 0x3ca00ec0d30449 0x101c0dd81f9047e 0xb840f8834f0686) (w 0xb740bd402581d6 0xdc60d80530c16 0xa60cf802783de 0xb84424846b002d)) (q (w 0x18b401280eb01b6 0x1e5c150871f0556 0x1e1c39e87930032 0x5e00680030f12) (w 0xc5c235801d069d 0x1fac37187f103f6 0x6615588490e9a 0x16c03083e91489)))) (q (q (q (w 0xa9432e87a30f4a 0x10dc0398700803b 0x1ee40c8830712ca 0x165438240258006) (w 0xcdc003857512ca 0xb8413886f48057 0x6fc31180bb0356 0xdc42c802b0102)) (q (w 0x216400b80250057 0x1bb2012c0e1006e 0x6403086e5144e 0xa9431d857700ee) (w 0xc00e80251872 0xac486401981c2 0x5c00c87c30f5a 0x21a200bc0e10006))) (q (q (w 0x12cc54d81ab0102 0x1f843e387b10fe6 0x3400180170f36 0xa641ed401781c2) (w 0x38403b86b50033 0x2045534017802e 0x965538016803b 0x124c036804b1835)) (q (w 0x31a400180250102 0x314400b80e101e2 0x16041e94017802e 0x960298281072e) (w 0x3c4015c17f002d 0x940a386f48067 0x961498aa70102 0x13b401285ef0669)))))))) (q (q (q (q (q (q (q (w 0xb7c0cf82bb06ce 0x9c16d82dd05c2 0x41460d8053017e 0x3401981ef18d2) (w 0x172c2bb8017091a 0xa8c47582ab0c12 0xac622802b01c2 0x25401487dc804b)) (q (w 0x1ee43d187e1017a 0xcb43a487d70f1a 0x5c24680250666 0x5e07c800d0006) (w 0x343a5402580c6 0x341538478801b 0x5c0708025084e 0x173400e8cc4801b))) (q (q (w 0x1b407080030222 0xffa006c00d004a 0x5c001800d00da 0xa44243400d804a) (w 0x1c24289870e803b 0x51c01840258e0e 0x43c37087050796 0x1c01b885900c2)) (q (w 0x1e8c00187b90036 0xe00687cf002e 0xc9c00140078572 0x5e11c8ae6801b) (w 0xfd41c982e70895 0x5b422781d505d2 0x20ac399882301f6 0x18b43cd875f103a)))) (q (q (q (w 0x6e15588490542 0xa013c08f0005 0x8a400140298446 0xc617680028057) (w 0xa019c2f50005 0xb3c001403d8126 0x10e16580028083 0xa022c2ef0005)) (q (w 0xb4c001404981fe 0x14616b80028097 0xa02ac2d50005 0xb64001405985ee) (w 0x1ce00381a880b7 0xa03dc2270005 0xb3400140818592 0x23e11d80028113))) (q (q (w 0xa048c24f0005 0x29a4001408b8116 0x25e04e80028127 0xa04eca170005) (w 0x2bec00140a98152 0x2be47980028157 0xa058c3f90005 0x2e6c00140bb87fa)) (q (w 0x2fe2218002817b 0xa062c39b0005 0x2dc00140b38166 0x1360268002816f) (w 0xa066c27d0005 0x1dd400140d38806 0x37608f800281b7 0xa06fc1370005))))) (q (q (q (q (w 0x26c00140e1915e 0x38e00381128137 0xa072c7850005 0x32400140b98172) (w 0x34606880028193 0xa06ac0d50005 0xec00140eb84ea 0x3be0ac80028077)) (q (w 0x882078c1010005 0x220c0014007800e 0x21407385428007 0x9ba041c0c10106) (w 0x21630c80cb040e 0xcf2073c36d1041 0x2a2015c0810056 0x12a027c755009e))) (q (q (w 0x2002049c093002e 0x2a2038c7e900e2 0x13e11b804f012e 0x1f12040c0810679) (w 0x8411540978852 0xb6c04b8021810e 0xa84316805501c2 0xac043c2ab0d4a)) (q (w 0x35403181970016 0x6c04b402b801a 0x1a9400180e1010e 0xe9c00b40038556) (w 0xac00280630006 0x42001c197001a 0xe00180d301ca 0x36150862d0041)))) (q (q (q (w 0x4600180dd068d 0x1ef43c489b50e45 0x32416d800b001a 0xa942e6803b01aa) (w 0xe2c1448d0e8017 0x18643218cdd0d8a 0x1b141a5400d806e 0x3413884a51602)) (q (w 0xdc30c8375041e 0x1ad4008800b000a 0x160318003007a 0x16c072808b0791) (w 0xb1a001c003000a 0x3a4002c0a3003e 0x2001c0030017 0x32c000c1db0822))) (q (q (w 0xa8c00180a5012e 0x9c03b82ab0d4a 0x16413d80da801b 0x1dc00180630126) (w 0x360068197004e 0x4606e80eb017d 0x1f403c8411065d 0x29c0468418802f)) (q (w 0x32c00b8d170332 0x5e04f80a50252 0x4600680030022 0xd1c18e8259022d) (w 0x6e09480410112 0x12402283c90095 0xc00d80df017e 0x4400680770d6a)))))) (q (q (q (q (q (w 0x16a001c003002e 0x824573400d877e 0x26d4372401180aa 0x9408481fb04e2) (w 0x16421d834f18ba 0x14065801105b6 0x1a3c0cb80cf012e 0xa9432e85cd05a2)) (q (w 0xd2a008c027009e 0x140f18125010a 0x83c16d81a1069e 0xdc008805b00a2) (w 0x9c02782d111f6 0x62002c0630016 0x18c13b87550132 0x15a002c003000a))) (q (q (w 0xe0018005004e 0x1fc423583d90621 0x1ea002c7ef0fd2 0x101a005c0290102) (w 0x2f41a3401192a6 0x2ec03b80030016 0x19c41a3400b8006 0x2c05d80178006)) (q (w 0x213a005c0630006 0x1bc413881b0822 0x6627684ff034e 0x1c400c82af0b4d) (w 0x65c07482ab1092 0x2b9c2ab8003016e 0x26c005808900ee 0x18c03b86b50006)))) (q (q (q (w 0xa4021833c8033 0xcc02c84588037 0x64005801b0096 0x24200dc00300ee) (w 0xdbc04f8477030a 0x1ad405a801b01e2 0xc00c800b01d2 0x11dc008400b80ee)) (q (w 0x12c16d80331582 0x18c0054011816a 0x4200bc0170017 0x2c00b80b500ae) (w 0x18c00180b10006 0xd1c006400382fe 0x3655b80028017 0x73a008caa70005))) (q (q (w 0xaac3048c450652 0xa0c1344017956e 0x156c0e940198426 0x20c063807f0426) (w 0x12bc185814900ba 0x1efc3e2845502e2 0x1f0c3e587890e8a 0xa8c47582ab1092)) (q (w 0x7e0e58bea8037 0x1df4438821d06c9 0x863ad88271016 0x112423f874d0291) (w 0x217403680210616 0x172400c82ab0c12 0x39c13240218546 0xd3c5f581bd102e))))) (q (q (q (q (w 0x840a781c907ae 0x23ac15588490a1a 0x7411540218546 0xe4c19d82db069e) (w 0x18b422783f509da 0xe84136401d8542 0x1d3400c8beb0ee6 0x172455b838b0fd6)) (q (w 0x66032806d0546 0x124425b8195174d 0x2f6418e402582e2 0xc00580af0062) (w 0x3940cb80168057 0x5e01580030016 0xae06882531961 0xa01dc17106f5))) (q (q (w 0x30425a403d999e 0x65c0f1803a8083 0xf40198525020e 0x5c00582370006) (w 0x1163a580028087 0x112024c03106b1 0x2bc18d40438086 0x81402440318062)) (q (w 0x6f432d87c4808b 0x11ac3768073008a 0x3b4300868b004a 0x104034805f015a) (w 0x53c2bb81710a1a 0x8400d4025807e 0x65c04e80250037 0x2124150862d0076)))) (q (q (q (w 0x5c415185c90556 0x13b40e484508043 0x6c00180ab00da 0x5c401081e30062) (w 0x10c00b800b007a 0x6e001874b0006 0x1132010c44700e9 0x2c01980210786)) (q (w 0x2e00b801b0252 0x1e3c00580e90069 0xc32005c00300da 0x5e017828304ce) (w 0x1d1200dc1490615 0x306a010c14f0336 0x1fcc2b88861002e 0xb1c06087eb0f76))) (q (q (w 0xa84316806d00d2 0x5e01b860b0042 0x96344815d02bd 0xa0c01284890fd1) (w 0x21845dc8c1b005e 0x1b43f587bb0fe6 0x2164150869d0c5a 0x49401b860b0042)) (q (w 0xc005848d002e 0x1fdc00f8018802f 0x5c016806d0f76 0x5e0c6800b0006) (w 0x9dc281802b01c5 0x1d2c0058003002e 0x2e00580950006 0xa00bc06d0005))))))) (q (q (q (q (w 0xb1a00cc00b0046 0x180407480ad0186 0x65c0de807300a2 0x59c032806906f6) (w 0x7bc14082db019a 0x311426580531836 0xdc3058021156e 0x7e0058003016a)) (q (w 0x12ac12f80d70e0d 0x6400b87ef0fee 0x311400f80950006 0xcc629401f8006) (w 0x7c00180b10166 0x861bc801f8016 0xd0428c85570009 0x5c1e0842306be))) (q (q (w 0x8400f800b071e 0x8dc08d801e800b 0x72c00d401f8042 0x734326401b8392) (w 0xa429f801d0af6 0xf5c16d80b3041e 0x1fc4235801b069e 0x1fbc3f5874d0fee)) (q (w 0xa8c49388eb002e 0x84001800b003e 0x2ada002c019000a 0x15a005c003004e) (w 0xc0c00080050606 0x29406582a30016 0x3bc0234001800a 0x1409480170142)))) (q (q (q (w 0x132000c001016a 0x1e3a002c001002e 0x1e3c0038707050e 0x34001800100da) (w 0x9c002800308f6 0x413880108003 0x2001c3330003 0xcc400040058012)) (q (w 0x260078000800f 0x2005c0130001 0x1f5c000400d8e92 0x1400580d8801f) (w 0x314400040118012 0x8ca00bc17f0027 0x32c1a883fb0072 0x2e43ee806700d6))) (q (q (w 0x4006800f0fa6 0x13b40628164801b 0x1e34047846b09a2 0x1a3c3e98383001a) (w 0x4c05c87dd0362 0x5c3ed86750f9e 0xc008800b0002 0xe0028009000e)) (q (w 0x18462881b90029 0x400880030f9e 0xa 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h7 h15 h31 h43 h55 h59 h61 h79 h84 h86 h95 h103 h107 h109 h112 h123 h125 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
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
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u43 (R u15 Z2401 15) 43) 63)
  have good : Claims4 f s2576200 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4129 u109 109),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1217,(R u98 Z2163 98),Z3521⟩,⟨(R u1 Z411 1),Z1394,(R u34 (R u18 Z2560 18) 34),Z3787⟩,⟨Z652,(R Z1547 u86 86),(R u127 Z2834 127),Z3925⟩,⟨Z962,Z1860,(R Z3092 u59 59),Z4030⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4156,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1260,Z2265,Z3593⟩,⟨Z460,Z1424,Z2643,Z3829⟩,⟨(R u15 (R u7 Z726 7) 15),(R (R Z1657 u95 95) u128 128),Z2891,Z3945⟩,⟨Z1039,(R u98 Z1938 98),(R (R u126 (R Z3224 u125 125) 126) u128 128),Z4050⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u18 Z1293 18),(R u112 Z2368 112),Z3661⟩,⟨(R u15 Z524 15),(R (R Z1469 u31 31) u61 61),Z2694,Z3875⟩,⟨(R u112 Z818 112),(R u98 Z1737 98),(R (R Z2935 u59 59) u61 61),Z3985⟩,⟨(R u18 Z1087 18),(R u112 Z2051 112),Z3324,Z4072⟩⟩,⟨⟨(R u15 (R u7 Z309 7) 15),Z1337,(R (R u112 Z2484 112) u128 128),Z3733⟩,⟨Z613,Z1503,Z2739,Z3905⟩,⟨(R u82 Z903 82),(R u34 Z1801 34),(R u126 Z2992 126),Z4010⟩,⟨(R (R Z1181 u71 71) u95 95),Z2100,Z3460,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4142,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1230 u84 84) u86 86),(R (R u43 Z2192 43) u47 47),Z3540⟩,⟨(R u1 Z424 1),Z1401,(R u98 (R u82 Z2586 82) 98),Z3799⟩,⟨(R (R Z670 u79 79) u109 109),Z1623,(R u127 Z2847 127),(R Z3930 u109 109)⟩,⟨(R u18 Z971 18),Z1888,Z3111,Z4035⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4162,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1267,Z2269,Z3602⟩,⟨Z498,Z1432,Z2647,Z3839⟩,⟨Z777,(R u34 (R u1 Z1668 1) 34),Z2898,(R Z3951 u109 109)⟩,⟨Z1048,(R u98 Z1948 98),(R (R u126 Z3229 126) u128 128),Z4057⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1305 18),(R u126 Z2374 126),Z3683⟩,⟨(R u43 (R u15 Z530 15) 43),Z1478,(R Z2699 u84 84),Z3883⟩,⟨(R u112 Z822 112),(R u98 (R Z1745 u66 66) 98),Z2948,Z3990⟩,⟨(R u7 Z1132 7),(R u112 Z2055 112),Z3333,Z4076⟩⟩,⟨⟨(R u15 (R u7 Z317 7) 15),(R (R Z1363 u31 31) u59 59),Z2488,Z3739⟩,⟨Z618,Z1514,(R Z2751 u125 125),Z3911⟩,⟨Z922,(R u98 Z1826 98),(R u126 Z2998 126),Z4014⟩,⟨Z1187,(R u34 Z2119 34),Z3467,(R (R Z4104 u103 103) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4146,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1236,Z2223,Z3560⟩,⟨(R u65 Z440 65),Z1407,(R (R Z2616 u55 55) u59 59),Z3805⟩,⟨Z695,(R Z1631 u31 31),Z2872,Z3935⟩,⟨(R u18 Z982 18),(R u34 Z1910 34),(R (R Z3119 u123 123) u128 128),(R Z4040 u109 109)⟩⟩,⟨⟨Z176,Z1277,(R (R Z2299 u47 47) u61 61),Z3618⟩,⟨Z512,(R Z1441 u84 84),Z2664,Z3847⟩,⟨(R u15 Z782 15),(R u98 (R u65 Z1694 65) 98),(R Z2909 u128 128),Z3956⟩,⟨Z1069,(R (R Z1979 u47 47) u55 55),(R u63 Z3269 63),Z4061⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1322 82),(R u112 Z2465 112),Z3691⟩,⟨Z546,(R Z1494 u95 95),(R (R Z2721 u55 55) u61 61),Z3895⟩,⟨(R u18 (R u1 Z838 1) 18),(R u43 Z1763 43),(R (R Z2961 u123 123) u125 125),(R Z3997 u109 109)⟩,⟨Z1156,(R u43 Z2065 43),Z3341,(R Z4083 u109 109)⟩⟩,⟨⟨Z353,Z1369,Z2513,Z3756⟩,⟨(R u15 Z630 15),(R u126 Z1530 126),Z2757,Z3915⟩,⟨Z935,(R u98 Z1837 98),Z3007,Z4020⟩,⟨Z1192,(R u34 Z2134 34),Z3493,(R Z4109 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4150,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1247,(R u43 Z2232 43),Z3579⟩,⟨(R u65 Z449 65),Z1414,Z2624,Z3817⟩,⟨Z718,Z1649,(R Z2882 u55 55),Z3941⟩,⟨Z1025,(R u34 Z1922 34),(R u126 Z3220 126),Z4045⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1285,Z2336,Z3635⟩,⟨(R u15 Z518 15),Z1447,Z2678,Z3860⟩,⟨Z814,(R u98 Z1731 98),Z2922,Z3981⟩,⟨Z1075,Z2021,Z3318,Z4066⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u82 Z1329 82),(R u112 Z2472 112),Z3719⟩,⟨Z588,(R (R Z1499 u95 95) u125 125),Z2727,Z3900⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1794 u103 103) u107 107),Z2968,Z4006⟩,⟨(R Z1177 u95 95),(R u43 Z2076 43),Z3412,Z4090⟩⟩,⟨⟨(R Z402 u71 71),(R (R Z1389 u95 95) u123 123),Z2539,Z3773⟩,⟨(R u15 Z634 15),Z1538,Z2782,Z3921⟩,⟨Z940,(R u98 Z1841 98),Z3082,Z4026⟩,⟨Z1200,(R u98 Z2154 98),Z3500,(R Z4125 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4130 u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1218,Z2166,Z3524⟩,⟨(R u1 Z420 1),Z1395,(R u34 (R u18 Z2561 18) 34),Z3789⟩,⟨(R (R Z666 u79 79) u109 109),Z1606,(R u127 Z2837 127),Z3926⟩,⟨(R Z964 u84 84),Z1866,(R Z3093 u59 59),Z4031⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4158,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1262,(R u112 Z2266 112),Z3594⟩,⟨(R Z483 u2 2),Z1426,(R Z2644 u123 123),Z3830⟩,⟨(R u15 (R u7 Z729 7) 15),(R Z1658 u128 128),Z2892,Z3946⟩,⟨Z1043,(R u98 Z1942 98),(R (R u126 (R Z3225 u125 125) 126) u128 128),Z4052⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1297 18),(R u126 (R u112 Z2369 112) 126),Z3670⟩,⟨(R u43 (R u15 Z525 15) 43),(R (R Z1470 u31 31) u61 61),(R Z2695 u84 84),Z3880⟩,⟨(R u112 Z819 112),(R u98 Z1739 98),(R (R Z2938 u59 59) u61 61),Z3986⟩,⟨(R u18 Z1089 18),(R u112 Z2052 112),Z3325,Z4073⟩⟩,⟨⟨(R u7 Z310 7),Z1341,(R (R u112 Z2485 112) u128 128),Z3735⟩,⟨Z614,Z1506,(R Z2747 u125 125),(R Z3906 u103 103)⟩,⟨(R u82 Z914 82),(R u34 Z1802 34),Z2994,Z4011⟩,⟨Z1182,(R (R Z2112 u107 107) u109 109),Z3462,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4143,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1231 u84 84) u86 86),(R (R (R u43 Z2193 43) u47 47) u59 59),Z3543⟩,⟨Z429,Z1403,(R u98 (R u82 Z2587 82) 98),Z3800⟩,⟨Z671,(R Z1628 u31 31),(R u127 Z2850 127),Z3932⟩,⟨(R u18 Z972 18),(R (R Z1900 u103 103) u109 109),Z3112,Z4036⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4163,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1268,(R Z2273 u107 107),Z3613⟩,⟨Z501,Z1433,Z2652,Z3840⟩,⟨(R u15 Z778 15),(R u34 (R u1 Z1669 1) 34),Z2901,Z3953⟩,⟨Z1063,(R u98 Z1950 98),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4058⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1306 18),(R u126 Z2375 126),Z3684⟩,⟨(R u43 (R u15 Z531 15) 43),Z1479,Z2700,Z3884⟩,⟨(R u112 Z823 112),Z1746,Z2958,Z3992⟩,⟨(R u7 Z1135 7),(R u112 Z2057 112),Z3335,Z4077⟩⟩,⟨⟨(R u15 (R u7 Z318 7) 15),(R (R Z1364 u31 31) u59 59),Z2499,Z3741⟩,⟨(R u15 Z621 15),(R Z1525 u62 62),(R Z2752 u125 125),Z3912⟩,⟨Z924,(R u98 Z1827 98),Z3001,Z4017⟩,⟨Z1189,(R u34 Z2122 34),Z3488,(R Z4106 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4147,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1239,(R u43 Z2226 43),Z3574⟩,⟨(R u65 Z443 65),Z1411,(R (R Z2619 u55 55) u59 59),Z3806⟩,⟨Z701,Z1643,Z2873,Z3936⟩,⟨(R u18 Z983 18),(R u34 Z1911 34),(R (R Z3120 u123 123) u128 128),Z4042⟩⟩,⟨⟨Z185,Z1280,(R (R Z2300 u47 47) u61 61),Z3619⟩,⟨(R u15 Z513 15),(R Z1442 u84 84),Z2665,Z3849⟩,⟨(R u15 Z783 15),(R u98 (R u65 Z1695 65) 98),(R Z2910 u128 128),Z3957⟩,⟨(R Z1070 u86 86),Z2011,(R u63 Z3271 63),Z4062⟩⟩,⟨⟨Z262,(R u82 Z1323 82),(R u112 Z2466 112),Z3706⟩,⟨(R (R Z560 u79 79) u107 107),(R (R Z1495 u95 95) u125 125),(R (R Z2722 u55 55) u61 61),Z3896⟩,⟨(R u18 (R u1 Z840 1) 18),(R u43 Z1764 43),(R Z2963 u125 125),(R Z3998 u109 109)⟩,⟨Z1159,(R u43 Z2067 43),Z3382,(R Z4084 u109 109)⟩⟩,⟨⟨Z398,Z1370,Z2525,Z3763⟩,⟨(R u15 Z631 15),Z1532,(R Z2778 u62 62),Z3916⟩,⟨Z936,(R u98 Z1838 98),(R u126 Z3010 126),Z4021⟩,⟨Z1196,(R u98 Z2145 98),Z3495,(R Z4110 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4153,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1248,(R u43 Z2233 43),Z3582⟩,⟨(R u65 Z450 65),Z1420,Z2633,Z3823⟩,⟨Z720,(R (R Z1654 u95 95) u128 128),(R Z2883 u55 55),Z3942⟩,⟨Z1027,(R u98 Z1932 98),(R u126 Z3221 126),Z4046⟩⟩,⟨⟨Z194,Z1286,Z2338,Z3639⟩,⟨(R u43 (R u15 Z519 15) 43),Z1452,Z2679,Z3861⟩,⟨Z815,(R u98 Z1732 98),Z2932,Z3982⟩,⟨(R u18 Z1077 18),Z2027,Z3319,(R Z4067 u103 103)⟩⟩,⟨⟨(R u15 (R u7 Z302 7) 15),(R u82 Z1331 82),(R u112 Z2474 112),Z3721⟩,⟨Z590,Z1500,Z2730,Z3901⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z1798 u103 103) u107 107),Z2969,Z4007⟩,⟨(R Z1178 u71 71),(R u43 Z2077 43),Z3432,Z4092⟩⟩,⟨⟨(R Z403 u71 71),(R (R Z1390 u95 95) u123 123),Z2541,Z3774⟩,⟨Z637,(R u126 Z1539 126),(R u126 Z2787 126),Z3922⟩,⟨Z941,Z1850,Z3086,Z4027⟩,⟨Z1202,(R u98 Z2157 98),Z3505,(R Z4126 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4131 u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1228,(R u43 Z2174 43),Z3525⟩,⟨(R u1 Z421 1),Z1399,(R u98 (R u82 Z2577 82) 98),Z3791⟩,⟨(R (R Z667 u79 79) u109 109),Z1617,(R u127 Z2841 127),Z3927⟩,⟨(R Z966 u84 84),Z1867,(R Z3094 u59 59),Z4032⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4159,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1264,(R u112 Z2267 112),Z3595⟩,⟨Z488,Z1427,(R Z2645 u123 123),Z3835⟩,⟨(R u15 (R u7 Z735 7) 15),(R u34 (R u1 Z1663 1) 34),Z2895,Z3948⟩,⟨Z1044,(R u98 Z1943 98),(R (R u126 (R Z3226 u125 125) 126) u128 128),(R Z4053 u103 103)⟩⟩,⟨⟨(R u1 Z213 1),(R u18 Z1299 18),(R u112 Z2370 112),Z3680⟩,⟨(R u43 Z528 43),(R (R Z1471 u31 31) u61 61),(R Z2696 u84 84),Z3881⟩,⟨Z820,(R u98 Z1740 98),Z2946,Z3987⟩,⟨(R u18 Z1094 18),Z2053,Z3327,Z4074⟩⟩,⟨⟨(R u15 (R u7 Z314 7) 15),Z1343,(R (R u112 Z2486 112) u128 128),Z3737⟩,⟨Z616,Z1508,(R Z2748 u125 125),(R Z3908 u109 109)⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86),(R u34 Z1810 34),Z2995,Z4012⟩,⟨Z1184,(R (R Z2116 u107 107) u109 109),Z3463,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4144,(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1234 u84 84) u86 86),(R (R (R u43 Z2195 43) u47 47) u59 59),Z3546⟩,⟨(R u65 Z434 65),Z1404,Z2594,Z3801⟩,⟨Z687,(R Z1629 u31 31),Z2859,Z3933⟩,⟨(R u18 Z974 18),Z1905,Z3113,Z4037⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4165,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1273,Z2281,Z3614⟩,⟨(R Z507 u66 66),Z1436,Z2654,Z3841⟩,⟨(R u15 Z779 15),(R u98 (R u65 Z1689 65) 98),(R Z2906 u128 128),Z3954⟩,⟨Z1064,(R u7 Z1965 7),(R u127 Z3260 127),Z4059⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1316 82),(R u112 Z2462 112),Z3686⟩,⟨(R u43 Z532 43),Z1481,Z2710,Z3885⟩,⟨(R u18 (R u1 Z833 1) 18),(R u43 Z1751 43),(R (R Z2959 u123 123) u125 125),(R Z3993 u103 103)⟩,⟨(R u7 Z1141 7),(R Z2060 u103 103),Z3337,(R Z4079 u103 103)⟩⟩,⟨⟨(R u15 (R u7 Z320 7) 15),(R (R Z1366 u31 31) u59 59),Z2511,Z3742⟩,⟨(R u15 Z622 15),Z1527,Z2753,Z3913⟩,⟨Z926,(R u98 Z1828 98),(R u126 Z3003 126),Z4018⟩,⟨Z1190,(R u34 Z2125 34),Z3489,(R Z4107 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4148,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1242,(R u43 Z2227 43),Z3575⟩,⟨(R u65 Z446 65),Z1412,(R (R Z2620 u55 55) u59 59),Z3810⟩,⟨Z704,Z1644,(R Z2880 u55 55),Z3937⟩,⟨(R u18 Z985 18),(R u34 Z1916 34),(R (R Z3122 u123 123) u128 128),Z4043⟩⟩,⟨⟨(R (R Z188 u66 66) u84 84),Z1282,(R (R Z2302 u47 47) u61 61),Z3620⟩,⟨(R u43 Z516 43),(R Z1444 u84 84),Z2671,Z3854⟩,⟨(R u15 Z785 15),(R u34 (R Z1729 u2 2) 34),(R Z2911 u128 128),Z3958⟩,⟨(R Z1072 u86 86),Z2014,(R u63 Z3273 63),Z4063⟩⟩,⟨⟨Z288,(R u82 Z1325 82),(R u112 Z2468 112),Z3716⟩,⟨(R (R Z564 u79 79) u107 107),(R (R Z1496 u95 95) u125 125),(R (R Z2724 u55 55) u61 61),Z3898⟩,⟨(R u82 (R u65 Z859 65) 82),(R u43 Z1766 43),(R (R Z2964 u123 123) u125 125),Z4004⟩,⟨Z1162,Z2070,Z3385,Z4088⟩⟩,⟨⟨(R Z400 u71 71),Z1375,Z2537,Z3765⟩,⟨(R u15 Z632 15),(R u126 Z1533 126),(R Z2779 u62 62),Z3918⟩,⟨Z937,(R u98 Z1839 98),Z3015,(R Z4022 u103 103)⟩,⟨Z1197,(R u98 Z2148 98),Z3496,(R Z4111 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4154,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1251,(R u112 Z2261 112),Z3586⟩,⟨(R u65 Z452 65),Z1421,(R Z2641 u123 123),Z3826⟩,⟨Z721,(R (R Z1655 u95 95) u128 128),(R Z2884 u55 55),Z3943⟩,⟨Z1032,(R u98 Z1936 98),(R u126 Z3222 126),Z4047⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1288,(R (R Z2355 u48 48) u62 62),Z3641⟩,⟨(R u43 Z521 43),Z1453,Z2681,Z3866⟩,⟨(R u112 Z816 112),(R u98 Z1735 98),(R (R Z2933 u59 59) u61 61),Z3983⟩,⟨(R u18 Z1081 18),Z2030,Z3321,(R Z4069 u109 109)⟩⟩,⟨⟨(R u15 (R u7 Z305 7) 15),(R u82 Z1332 82),(R u112 Z2476 112),Z3722⟩,⟨Z607,Z1501,Z2732,Z3902⟩,⟨(R u18 Z890 18),Z1799,(R Z2990 u62 62),Z4008⟩,⟨(R (R Z1179 u71 71) u95 95),Z2083,Z3437,Z4094⟩⟩,⟨⟨(R Z404 u71 71),(R (R Z1392 u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),Z3784⟩,⟨Z638,(R u126 Z1542 126),(R u126 Z2793 126),Z3923⟩,⟨Z960,Z1852,Z3087,Z4028⟩,⟨Z1205,(R u98 Z2160 98),Z3506,(R Z4127 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4141,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1229 u84 84) u86 86),(R (R (R u43 Z2191 43) u47 47) u59 59),Z3538⟩,⟨(R u1 Z423 1),Z1400,(R u98 (R u82 Z2583 82) 98),Z3795⟩,⟨(R (R Z668 u79 79) u109 109),Z1618,(R u127 Z2843 127),(R Z3928 u103 103)⟩,⟨(R Z967 u84 84),Z1875,(R Z3096 u59 59),Z4034⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4160,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1265,(R u112 Z2268 112),Z3596⟩,⟨Z497,Z1430,(R Z2646 u123 123),Z3837⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u34 (R u1 Z1666 1) 34),Z2897,(R Z3949 u103 103)⟩,⟨Z1046,(R u98 Z1944 98),(R (R u126 (R Z3227 u125 125) 126) u128 128),(R Z4055 u109 109)⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1303 18),(R u126 (R u112 Z2371 112) 126),Z3682⟩,⟨(R u15 Z529 15),(R (R Z1473 u31 31) u61 61),(R Z2697 u84 84),Z3882⟩,⟨(R u112 Z821 112),(R u98 Z1742 98),Z2947,Z3988⟩,⟨Z1129,(R u112 Z2054 112),Z3328,Z4075⟩⟩,⟨⟨(R u15 (R u7 Z315 7) 15),Z1349,(R (R u112 Z2487 112) u128 128),Z3738⟩,⟨Z617,Z1512,(R Z2750 u125 125),Z3910⟩,⟨Z917,(R u34 Z1811 34),(R u126 Z2997 126),Z4013⟩,⟨Z1186,Z2117,Z3465,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4145,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1235,(R (R (R u43 Z2196 43) u47 47) u59 59),Z3559⟩,⟨(R u65 Z437 65),Z1406,(R (R Z2615 u55 55) u59 59),Z3803⟩,⟨Z693,(R Z1630 u31 31),Z2871,Z3934⟩,⟨(R u18 Z981 18),(R u34 Z1906 34),(R (R Z3118 u123 123) u128 128),(R Z4038 u103 103)⟩⟩,⟨⟨Z172,Z1274,(R (R Z2297 u47 47) u61 61),Z3616⟩,⟨(R Z510 u66 66),Z1439,Z2656,Z3842⟩,⟨(R u15 Z780 15),(R u98 (R u65 Z1692 65) 98),(R Z2907 u128 128),Z3955⟩,⟨Z1065,(R u7 Z1971 7),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4060⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1319 82),(R u112 Z2463 112),Z3689⟩,⟨Z541,Z1490,Z2719,Z3886⟩,⟨(R u18 (R u1 Z836 1) 18),(R u43 Z1754 43),(R (R Z2960 u123 123) u125 125),(R Z3994 u103 103)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2064,Z3339,(R Z4080 u103 103)⟩⟩,⟨⟨(R u7 Z323 7),(R (R Z1367 u31 31) u59 59),Z2512,Z3745⟩,⟨Z628,Z1529,Z2756,Z3914⟩,⟨Z934,(R u98 Z1836 98),(R u126 Z3004 126),Z4019⟩,⟨Z1191,(R u34 Z2128 34),Z3491,(R Z4108 u103 103)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4149,Z88,Z88⟩,Z1245,(R u43 Z2231 43),Z3578⟩,⟨(R u65 Z447 65),Z1413,Z2621,Z3813⟩,⟨Z716,Z1646,(R Z2881 u55 55),Z3938⟩,⟨Z1023,(R u34 Z1917 34),(R Z3123 u128 128),Z4044⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1283,Z2329,Z3632⟩,⟨(R u15 Z517 15),(R Z1446 u84 84),Z2673,Z3858⟩,⟨Z791,(R u98 Z1730 98),Z2912,Z3959⟩,⟨(R Z1074 u86 86),Z2017,Z3317,Z4065⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u82 Z1328 82),(R u112 Z2470 112),Z3718⟩,⟨Z565,(R (R Z1497 u95 95) u125 125),(R (R Z2726 u55 55) u61 61),Z3899⟩,⟨(R u82 (R u65 Z862 65) 82),Z1769,Z2965,Z4005⟩,⟨(R (R Z1176 u71 71) u95 95),Z2074,Z3405,Z4089⟩⟩,⟨⟨(R Z401 u71 71),Z1381,Z2538,Z3771⟩,⟨(R u15 Z633 15),(R u126 Z1536 126),(R u126 Z2781 126),Z3920⟩,⟨Z938,(R u98 Z1840 98),Z3071,(R Z4024 u109 109)⟩,⟨Z1199,(R u98 Z2151 98),Z3498,(R Z4112 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4155,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1254,(R u112 Z2262 112),Z3591⟩,⟨Z455,Z1423,(R Z2642 u123 123),Z3828⟩,⟨Z723,(R (R Z1656 u95 95) u128 128),Z2888,Z3944⟩,⟨Z1038,(R u98 Z1937 98),(R u126 Z3223 126),Z4048⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u18 Z1290 18),(R u126 (R u112 Z2367 112) 126),Z3642⟩,⟨(R u43 Z522 43),Z1464,Z2690,Z3868⟩,⟨Z817,(R u98 Z1736 98),(R (R Z2934 u59 59) u61 61),Z3984⟩,⟨(R u18 Z1083 18),(R Z2033 u48 48),Z3323,Z4071⟩⟩,⟨⟨(R u15 (R u7 Z308 7) 15),(R u82 Z1334 82),(R (R u112 Z2482 112) u128 128),Z3724⟩,⟨Z612,Z1502,Z2733,Z3903⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1800 34),(R Z2991 u62 62),Z4009⟩,⟨(R (R Z1180 u71 71) u95 95),Z2089,Z3456,Z4095⟩⟩,⟨⟨Z406,(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2557 18) 34),Z3786⟩,⟨Z650,(R u126 Z1545 126),(R Z2802 u86 86),Z3924⟩,⟨Z961,Z1854,Z3091,Z4029⟩,⟨Z1216,(R u98 Z2161 98),Z3517,(R Z4128 u109 109)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
