import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2576200 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 31339772796951) (lf 122610379350219) (lf 3342661)) (node (lf 3691192343) (lf 68723839311925) (lf 131407143297191) (lf 13087473688)) (node (lf 8117288054694580748428) (lf 15638012103) (lf 16040911023) (lf 133053121708086)) (node (lf 129205167055019) (lf 102158438020455122562727954) (lf 2072701) (lf 128658296356966))) (node (node (lf 10268778631) (lf 35737953558581) (lf 68725718605909) (lf 3293533)) (node (lf 963870386017198226) (lf 35738222010417) (lf 136904835915977) (lf 13087506460)) (node (lf 532513) (lf 1053954476615417994) (lf 1085497268139327664) (lf 13087801408)) (node (lf 1071953480082866342) (lf 7852433491) (lf 1139544861982818492) (lf 1071953480082866342))) (node (node (lf 114908697043081) (lf 136901614297241) (lf 995415378645057692) (lf 3178869)) (node (lf 3959660571) (lf 811075) (lf 130307900137643) (lf 14630469667)) (node (lf 434221) (lf 15906611405) (lf 2007157) (lf 15436636262)) (node (lf 16174686353) (lf 47834259308566) (lf 3195173) (lf 16174686353))) (node (node (lf 10403111059) (lf 103916399583387) (lf 128658297348290) (lf 14362476630)) (node (lf 981870491076804746) (lf 5839069255) (lf 68727060930605) (lf 15436464230)) (node (lf 1450151) (lf 132505178579089) (lf 138555110105330) (lf 133055269191766)) (node (lf 133602945163411) (lf 8120885321) (lf 3309873) (lf 133602945163411)))) (node (node (node (lf 1204363) (lf 30790016974870) (lf 122610245001371) (lf 3342663)) (node (lf 5838659603) (lf 95507501207548606221221916) (lf 1071984270166769830) (lf 126454038577176)) (node (lf 8117414157133615890572) (lf 1044949476249747592) (lf 62129722499121) (lf 12482797626)) (node (lf 128654538793098) (lf 133605361361107) (lf 68727262249052) (lf 138553901154406))) (node (node (lf 13490135177) (lf 66524816023607) (lf 8389369933) (lf 3309923)) (node (lf 3825410071) (lf 35738154827808) (lf 16175145161) (lf 126454307012636)) (node (lf 88521223381137) (lf 7315497035) (lf 63228563054643) (lf 126456722931776)) (node (lf 1450033) (lf 7852499029) (lf 3187075) (lf 1450033))) (node (node (lf 936845490254913676) (lf 16711622809) (lf 14967070935) (lf 3252619)) (node (lf 6107127827) (lf 1859779) (lf 1071986469458690218) (lf 16107044899)) (node (lf 1368103) (lf 5436432455) (lf 68727329415253) (lf 16107724912)) (node (lf 63225610018867) (lf 122609976533143) (lf 3326245) (lf 63225610018867))) (node (node (lf 14161240211) (lf 103366643761306) (lf 860261) (lf 15704653930)) (node (lf 1286173) (lf 127008023060679) (lf 139104396091627) (lf 16644423800)) (node (lf 1515697) (lf 131955422757008) (lf 2039929) (lf 126458467762266)) (node (lf 133053122240658) (lf 991305) (lf 3309875) (lf 133053122240658)))) (node (node (node (lf 10134560903) (lf 101717107859607) (lf 999920078253801626) (lf 3342667)) (node (lf 100615582834835) (lf 139101174472891) (lf 62129454243913) (lf 136349643374616)) (node (lf 221207) (lf 7181393995) (lf 62129655382064) (lf 12483076154)) (node (lf 7315234859) (lf 133605361344659) (lf 139104664527069) (lf 138554169589866))) (node (node (lf 13624369291) (lf 66524816023577) (lf 139103053766869) (lf 3309929)) (node (lf 6789122479188201341064) (lf 106115490054320) (lf 58830516477995) (lf 136349911810076)) (node (lf 88521156264080) (lf 7315628109) (lf 63228495937586) (lf 136352327729216)) (node (lf 12953460911) (lf 14832803989) (lf 3285391) (lf 12953460911))) (node (node (lf 1812127763) (lf 33539064422427) (lf 663585) (lf 10470162460)) (node (lf 102814874558611) (lf 1646787) (lf 1941613) (lf 12215238710)) (node (lf 11745419399) (lf 1712209) (lf 66528305913909) (lf 16644595832)) (node (lf 63225878470707) (lf 118211594469526) (lf 3162411) (lf 63225878470707))) (node (node (lf 86321931657363) (lf 35738222026797) (lf 57731273482311) (lf 16912613500)) (node (lf 121506840682651) (lf 963880284776317062) (lf 131957302051020) (lf 12214362166)) (node (lf 1908921) (lf 63227757764691) (lf 66528238960696) (lf 136354072559706)) (node (lf 7852171315) (lf 1794139) (lf 3277117) (lf 7852171315)))) (node (node (node (lf 13356032135) (lf 101167352135830) (lf 6241869909) (lf 3342675)) (node (lf 118209782161559) (lf 138551351550138) (lf 13282196226605860028488) (lf 100066027552796)) (node (lf 4362346525) (lf 129206375243915) (lf 1085498367919587536) (lf 133053390143546)) (node (lf 7315365933) (lf 8929206032956583854226) (lf 139104597410012) (lf 136355683172466))) (node (node (lf 112710479126669) (lf 106115288719513) (lf 139103053766813) (lf 3244397)) (node (lf 828750302635278472) (lf 869298094524989600) (lf 58830449360938) (lf 12482723875)) (node (lf 319523) (lf 13758980237) (lf 134156727894226) (lf 14630469699)) (node (lf 132504104607919) (lf 5839151175) (lf 3162391) (lf 132504104607919))) (node (node (lf 5570256915) (lf 32989308600346) (lf 106993846205060452603936802) (lf 12483428410)) (node (lf 120409073885339) (lf 1745097) (lf 68726792478797) (lf 1597614)) (node (lf 100617059360903) (lf 7583965257) (lf 139104933028083) (lf 14362124374)) (node (lf 92487031301390908245950482) (lf 8120885333) (lf 3326251) (lf 92487031301390908245950482))) (node (node (lf 116558702747794) (lf 68723570860085) (lf 57181517430822) (lf 100065759117336)) (node (lf 103914654638229) (lf 7047028807) (lf 16175194343) (lf 12214640694)) (node (lf 58827831877675) (lf 63227757748243) (lf 16712106168) (lf 16107044965)) (node (lf 7852236853) (lf 50583642456138) (lf 3195205) (lf 7852236853))))) (node (node (node (node (lf 1138823) (lf 31339772698647) (lf 122610379350171) (lf 3162439)) (node (lf 5838675991) (lf 35738221912093) (lf 1071984270166999238) (lf 117657945423896)) (node (lf 8117414157133615939732) (lf 13490512009) (lf 1080995317913796782) (lf 136351656640566)) (node (lf 129204361715851) (lf 120410953392339) (lf 68727329366109) (lf 131956831289446))) (node (node (lf 10268844169) (lf 31339772813337) (lf 68725718605853) (lf 3342685)) (node (lf 963870386017198214) (lf 35738221944865) (lf 16712016103) (lf 117658213859356)) (node (lf 2214830105) (lf 1679437) (lf 1990771) (lf 117660629778496)) (node (lf 130853696299178) (lf 761941) (lf 1958111) (lf 130853696299178))) (node (node (lf 792721505079361672) (lf 12953526425) (lf 1135028616763703452) (lf 3277173)) (node (lf 6107144219) (lf 1630403) (lf 131407411962027) (lf 827427)) (node (lf 827437) (lf 14832738445) (lf 68727597867123) (lf 15704342595)) (node (lf 132504104607889) (lf 122609976631495) (lf 3227941) (lf 132504104607889))) (node (node (lf 12013723795) (lf 102816351084699) (lf 133056343859394) (lf 14630912090)) (node (lf 981886983818403986) (lf 6912811079) (lf 110016382146554406048989228) (lf 15704899690)) (node (lf 1515687) (lf 132505178546321) (lf 136355885498580) (lf 136353804124246)) (node (lf 133603213598867) (lf 8120885273) (lf 3326257) (lf 133603213598867)))) (node (node (node (lf 1597579) (lf 30790016876566) (lf 999920078253867210) (lf 3162443)) (node (lf 47832446984211) (lf 95509714816837451367415836) (lf 1071983720075411622) (lf 128653061865496)) (node (lf 2214813719) (lf 1663051) (lf 62129454063665) (lf 13087752250)) (node (lf 128655344099466) (lf 133605361377491) (lf 68727262249020) (lf 131957099724906))) (node (node (lf 10403029131) (lf 66524279136281) (lf 6241755165) (lf 3342691)) (node (lf 84122774184073) (lf 35737886392352) (lf 16712016073) (lf 128653330300956)) (node (lf 106113677893785) (lf 6241787981) (lf 63779392733266) (lf 128655746220096)) (node (lf 62126769446957) (lf 14832804051) (lf 3195139) (lf 62126769446957))) (node (node (lf 936845490254913672) (lf 1531963) (lf 14967062742) (lf 3187075)) (node (lf 6107389979) (lf 827465) (lf 1071986469458493610) (lf 16241279011)) (node (lf 161631833481250) (lf 663627) (lf 68727329415221) (lf 16241279043)) (node (lf 32439150206995) (lf 122060220809414) (lf 3162407) (lf 32439150206995))) (node (node (lf 14161436819) (lf 102816283967642) (lf 893029) (lf 16107307120)) (node (lf 3394471143134332141588) (lf 118210990497927) (lf 132507057873101) (lf 16912859260)) (node (lf 1450121) (lf 131955422724240) (lf 8121131113) (lf 128657491050586)) (node (lf 133053390676114) (lf 598041) (lf 3326259) (lf 133053390676114)))) (node (node (node (lf 13355786375) (lf 100617327796375) (lf 990912328639266970) (lf 3162451)) (node (lf 118207768879251) (lf 139100906021021) (lf 66527500755017) (lf 138548666662936)) (node (lf 2147696662) (lf 12175328519691929477186) (lf 62129386946608) (lf 126456320278586)) (node (lf 4094042157) (lf 8929206034056162730178) (lf 139104664527037) (lf 133057014022256))) (node (node (lf 13624500363) (lf 11511056563710617616408) (lf 121510733455517) (lf 3342697)) (node (lf 720660063086346376) (lf 106115490054304) (lf 59380809351242) (lf 138548935098396)) (node (lf 105563922071704) (lf 14027432139) (lf 134706483716307) (lf 138551351017536)) (node (lf 11879702673) (lf 16443416725) (lf 3293443) (lf 11879702673))) (node (node (lf 3422740499) (lf 32439015923739) (lf 6174670880) (lf 1179683)) (node (lf 120407060603027) (lf 1679555) (lf 68727060930667) (lf 12483674170)) (node (lf 15503581351) (lf 663629) (lf 112434528969722038816768052) (lf 16912449603)) (node (lf 63225610002451) (lf 122060220711062) (lf 3195179) (lf 63225610002451))) (node (node (lf 117108525670547) (lf 35738222026781) (lf 57731273482279) (lf 85772107743256)) (node (lf 86322065875085) (lf 1035937878814244998) (lf 138554371817676) (lf 13087719478)) (node (lf 1908873) (lf 63228026200147) (lf 136905641238713) (lf 138553095848026)) (node (lf 4094107701) (lf 51133398278219) (lf 3326269) (lf 4094107701)))) (node (node (node (lf 891803995751907463) (lf 101167352037526) (lf 6241869901) (lf 3178841)) (node (lf 118209782145171) (lf 138551150198940) (lf 136905372803303) (lf 102265050841116)) (node (lf 270365) (lf 129207314768011) (lf 1085498367919587504) (lf 136351925076026)) (node (lf 131403519221931) (lf 1744981) (lf 139104597409980) (lf 138554706460786))) (node (node (lf 85771571798154) (lf 136902151184567) (lf 139103053717661) (lf 3309933)) (node (lf 828750302635262088) (lf 581699) (lf 131407546245347) (lf 12885426211)) (node (lf 352291) (lf 14832771277) (lf 134156727894194) (lf 14631329882)) (node (lf 132503030849681) (lf 5839151127) (lf 3211543) (lf 132503030849681))) (node (node (lf 5570453523) (lf 32438948806682) (lf 106994141352965631956762658) (lf 12886081600)) (node (lf 120409073868947) (lf 1745101) (lf 68726792478765) (lf 14362722390)) (node (lf 127005875364007) (lf 925777) (lf 136905641320661) (lf 126458199326806)) (node (lf 92487031319405306755432466) (lf 712777) (lf 3178801) (lf 92487031319405306755432466))) (node (node (lf 116558702772373) (lf 68723570860077) (lf 56631426072614) (lf 102264782405656)) (node (lf 121508719763613) (lf 663625) (lf 16175194287) (lf 126456051843126)) (node (lf 1342104577746755618) (lf 63228026183699) (lf 136905574121656) (lf 16241279077)) (node (lf 4279914871868140961812) (lf 50583642456090) (lf 3227973) (lf 4279914871868140961812))))) (node (node (node (node (lf 1204359) (lf 30239992635415) (lf 121510733439179) (lf 3211591)) (node (lf 47832447000599) (lf 68723839311917) (lf 1071984270166999206) (lf 119856968712216)) (node (lf 8117414157133615939724) (lf 15638077641) (lf 1974385) (lf 138550679928886)) (node (lf 129205167022219) (lf 133605092925651) (lf 68727329235005) (lf 133056342933606))) (node (node (lf 110511187435657) (lf 66524279136309) (lf 8389369941) (lf 3318163)) (node (lf 963870385950048390) (lf 35738154893360) (lf 136905372803273) (lf 119857237147676)) (node (lf 4362346525) (lf 5436448843) (lf 64329148555315) (lf 119859653066816)) (node (lf 130853696299174) (lf 958549) (lf 1949918) (lf 130853696299174))) (node (node (lf 936836693155217544) (lf 16711688377) (lf 1135028616763637916) (lf 3309941)) (node (lf 50031738724379) (lf 1663171) (lf 129207851638955) (lf 15435874339)) (node (lf 827445) (lf 15906480269) (lf 66528306159701) (lf 15705071722)) (node (lf 1466419) (lf 122609976631447) (lf 3260709) (lf 1466419))) (node (node (lf 14161207443) (lf 103366643826858) (lf 133056612294850) (lf 1179749)) (node (lf 981886983818403978) (lf 6912925767) (lf 110016824868412175078228012) (lf 16107552880)) (node (lf 1368201) (lf 131955422757064) (lf 138554908754132) (lf 138552827412566)) (node (lf 102266796662930) (lf 991317) (lf 3162419) (lf 102266796662930)))) (node (node (node (lf 1597587) (lf 30239925518358) (lf 8191345281055680184474) (lf 3195211)) (node (lf 5838921751) (lf 95509714830349899516968988) (lf 1908841) (lf 131951596797976)) (node (lf 270363) (lf 6107537483) (lf 62129655578704) (lf 117660227125306)) (node (lf 3288703019) (lf 120410953375891) (lf 68727262117948) (lf 133056611369066))) (node (node (lf 13624254603) (lf 35737953542169) (lf 8389369885) (lf 3178857)) (node (lf 101715094462613) (lf 106115288670369) (lf 1925227) (lf 131951865233436)) (node (lf 106113677893777) (lf 7315529805) (lf 63779392733234) (lf 131954281152576)) (node (lf 167130062790700) (lf 16443416787) (lf 3227907) (lf 167130062790700))) (node (node (lf 7674638256168252833928) (lf 33539064487979) (lf 761937) (lf 3219847)) (node (lf 50031738707987) (lf 827469) (lf 1062978719843958954) (lf 16643981347)) (node (lf 161635054706722) (lf 614471) (lf 68727597867093) (lf 16241942642)) (node (lf 63225878454323) (lf 999917328870719638) (lf 3211559) (lf 63225878454323))) (node (node (lf 7748434236364146507923) (lf 1548349) (lf 958565) (lf 16241524850)) (node (lf 3394471143134332141580) (lf 127008023044231) (lf 139104127639757) (lf 102266795671606)) (node (lf 1908913) (lf 1728595) (lf 8121131065) (lf 131956025983066)) (node (lf 3825639475) (lf 991257) (lf 3211577) (lf 3825639475)))) (node (node (node (lf 11208417415) (lf 828762948696850582) (lf 999919527894007962) (lf 3277139)) (node (lf 100615582834823) (lf 139101174472861) (lf 66528037642313) (lf 10469269532)) (node (lf 1318945) (lf 129207314784459) (lf 132507057856689) (lf 128655343566906)) (node (lf 3288702989) (lf 8043744303020015894674) (lf 139104664395965) (lf 136355548954736))) (node (node (lf 909820593553113227) (lf 11511308765289750364184) (lf 139103053766861) (lf 3178861)) (node (lf 828750302635278484) (lf 106115489988768) (lf 59380809351210) (lf 1425443)) (node (lf 105563922071696) (lf 14832738507) (lf 134706483716275) (lf 14362001475)) (node (lf 16174686383) (lf 1098999269653364884) (lf 3326211) (lf 16174686383))) (node (node (lf 5570224147) (lf 32989308665898) (lf 1859683) (lf 1425552)) (node (lf 102814874558603) (lf 1745091) (lf 62129722712141) (lf 12886327360)) (node (lf 12282290311) (lf 7583965261) (lf 112434676543674628493180980) (lf 16913031292)) (node (lf 63225878437907) (lf 999917328870719638) (lf 3244331) (lf 63225878437907))) (node (node (lf 117108525703317) (lf 68723839311931) (lf 57181517660230) (lf 10200834072)) (node (lf 103914386186389) (lf 1646665) (lf 138554573168844) (lf 117659958689846)) (node (lf 1044936280432230536) (lf 63228026216531) (lf 16712106216) (lf 15435874405)) (node (lf 3825639445) (lf 51133398278171) (lf 3350935) (lf 3825639445)))) (node (node (node (lf 84122371432583) (lf 100617260679318) (lf 8389369947) (lf 3211609)) (node (lf 118209782145159) (lf 138551351550108) (lf 132506789404873) (lf 105563585773596)) (node (lf 4362346521) (lf 1053962173263995074) (lf 1085498367919390896) (lf 138550948364346)) (node (lf 131403384971431) (lf 696403) (lf 139104597278908) (lf 138555109113976))) (node (node (lf 112159850864778) (lf 12416639129) (lf 139103053652125) (lf 3342701)) (node (lf 1269787) (lf 614467) (lf 130307900334283) (lf 1597475)) (node (lf 417827) (lf 15906513101) (lf 134156727763122) (lf 1597541)) (node (lf 12953460881) (lf 5839052823) (lf 3244315) (lf 12953460881))) (node (node (lf 10134659219) (lf 103916399648939) (lf 106994141370980030466244642) (lf 1179715)) (node (lf 120409073868939) (lf 116561924391106) (lf 59930564993069) (lf 14631157850)) (node (lf 127005338427527) (lf 7583965261) (lf 139104664576213) (lf 128657222615126)) (node (lf 102816619585683) (lf 991319) (lf 3211569) (lf 102816619585683))) (node (node (lf 1237015) (lf 68723570860061) (lf 128108608643271) (lf 105563317338136)) (node (lf 121508719730837) (lf 860233) (lf 16040943847) (lf 128655075131446)) (node (lf 1342130966025822242) (lf 102157552558725185994768402) (lf 16712007864) (lf 16643981413)) (node (lf 1499191) (lf 50583642390554) (lf 3260741) (lf 1499191))))) (node (node (node (node (lf 1597575) (lf 30790016974886) (lf 121510733439131) (lf 3293511)) (node (lf 3691175955) (lf 68723839311901) (lf 1044962122311188646) (lf 10201374744)) (node (lf 8117414155484147122316) (lf 14027399305) (lf 62129722695729) (lf 105565599039546)) (node (lf 102266259726474) (lf 118211795902611) (lf 68726792364093) (lf 136354877866086))) (node (node (lf 13490069641) (lf 35737953558553) (lf 6241820701) (lf 3162467)) (node (lf 1253401) (lf 35738154893344) (lf 16712081641) (lf 10469810204)) (node (lf 4362346521) (lf 6241755211) (lf 64329148424243) (lf 12885729344)) (node (lf 130853629149350) (lf 696341) (lf 3162371) (lf 130853629149350))) (node (node (lf 936845489248239752) (lf 136902151184537) (lf 1135028616360984732) (lf 3342709)) (node (lf 3959644179) (lf 1728707) (lf 1071986469458690250) (lf 15704342563)) (node (lf 1315106070263595042) (lf 8707854109071898132620) (lf 66528306159669) (lf 16107044931)) (node (lf 32439284441139) (lf 118211661586583) (lf 3309861) (lf 32439284441139))) (node (node (lf 12013756563) (lf 103366643826842) (lf 827491) (lf 15436218470)) (node (lf 981886983751221386) (lf 12027736550504451858498) (lf 110016824881924623227781164) (lf 16241770610)) (node (lf 1908903) (lf 114912656949392) (lf 138555110105300) (lf 14630559834)) (node (lf 133053390700723) (lf 696345) (lf 3277107) (lf 133053390700723)))) (node (node (node (lf 106662426919046) (lf 101717107957911) (lf 999920078253867162) (lf 3244363)) (node (lf 10256777044238889312274) (lf 106115557187741) (lf 66528037642343) (lf 133051108442136)) (node (lf 270359) (lf 7181279307) (lf 62129655578672) (lf 119859250413626)) (node (lf 4094009387) (lf 133605092909203) (lf 68726725247036) (lf 136355146301546))) (node (node (lf 11476885643) (lf 66524816023605) (lf 105181121517887267174711324) (lf 3211625)) (node (lf 101715631349911) (lf 869298094524989600) (lf 59930565173323) (lf 133051376877596)) (node (lf 106113677861009) (lf 5436448781) (lf 63779392602162) (lf 133053792796736)) (node (lf 167133284016172) (lf 16443482325) (lf 3260675) (lf 167133284016172))) (node (node (lf 1204243) (lf 33539064487963) (lf 761889) (lf 10201727000)) (node (lf 10404369013426366930962) (lf 11953940565911115726914) (lf 1071985919098699946) (lf 16912449571)) (node (lf 12282355879) (lf 5369315398) (lf 68727597867061) (lf 16643981379)) (node (lf 32439284424723) (lf 122060220809366) (lf 3309863) (lf 32439284424723))) (node (node (lf 46732801122323) (lf 35738222026805) (lf 1892455) (lf 16644178040)) (node (lf 88521223397525) (lf 1035945575462789314) (lf 139104396091597) (lf 105565330604086)) (node (lf 1515657) (lf 50033618231379) (lf 8121032761) (lf 133055537627226)) (node (lf 4094074931) (lf 12691900401952093700120) (lf 3178813) (lf 4094074931)))) (node (node (node (lf 13355901063) (lf 101167352135846) (lf 1810525) (lf 3293523)) (node (lf 118207768879239) (lf 105565801365660) (lf 13282196222757368004680) (lf 11678220316)) (node (lf 2214830105) (lf 120410282221707) (lf 132507057660081) (lf 131953878499386)) (node (lf 7315267629) (lf 8929188018558074372242) (lf 139104127525053) (lf 138554572243056))) (node (node (lf 86321394720907) (lf 12953526455) (lf 121510733389981) (lf 3195245)) (node (lf 828746454143238280) (lf 106115221553312) (lf 59380809154602) (lf 12214255651)) (node (lf 105563922038928) (lf 15906480331) (lf 134706483585203) (lf 14362894422)) (node (lf 106114751783057) (lf 1761367) (lf 3350935) (lf 106114751783057))) (node (node (lf 3422773267) (lf 32989308665882) (lf 63229100089443) (lf 12214992950)) (node (lf 120407060603019) (lf 1679561) (lf 62129722712109) (lf 1425475)) (node (lf 15503646887) (lf 663625) (lf 112434676557187076642734132) (lf 119861129461846)) (node (lf 92484965266054652776169490) (lf 712789) (lf 3309867) (lf 92484965266054652776169490))) (node (node (lf 116558434312338) (lf 33539064504349) (lf 57181517660198) (lf 11678187544)) (node (lf 121508719730843) (lf 598087) (lf 16175194347) (lf 119858981978166)) (node (lf 1400875) (lf 50033618214931) (lf 136905574121656) (lf 15704342629)) (node (lf 7852204085) (lf 51133398212635) (lf 3178821) (lf 7852204085)))) (node (node (node (lf 9731907719) (lf 1515577) (lf 6241869853) (lf 3244381)) (node (lf 819738705199775878) (lf 1581121) (lf 16175145191) (lf 10469531676)) (node (lf 270361) (lf 981896882577490058) (lf 1085498367650955440) (lf 12885450816)) (node (lf 96768768688294) (lf 6241820755) (lf 139104060407996) (lf 96768768688294))) (node (node (lf 112160656171146) (lf 16711622839) (lf 1135028616763703500) (lf 3285391)) (node (lf 1946378259) (lf 680003) (lf 130307900334251) (lf 14362001443)) (node (lf 811043) (lf 14027432077) (lf 133605831098546) (lf 15435874371)) (node (lf 16174817457) (lf 47834326425623) (lf 3178789) (lf 16174817457))) (node (node (lf 12013707411) (lf 103916399648923) (lf 133606435250403) (lf 1597584)) (node (lf 837755303000948874) (lf 1630279) (lf 68727060930637) (lf 1425509)) (node (lf 127005875298439) (lf 7583965257) (lf 139104933028053) (lf 131955757547606)) (node (lf 133603213631667) (lf 712729) (lf 3244337) (lf 133603213631667))) (node (node (lf 1677910035) (lf 35738221977629) (lf 127008828350631) (lf 10201096216)) (node (lf 6936696433977169445004) (lf 14027399367) (lf 16040943791) (lf 131953610063926)) (node (lf 102816082649227) (lf 102158438002440724053245970) (lf 136905574121656) (lf 16912449637)) (node (lf 31339772796967) (lf 50033282596890) (lf 3293509) (lf 31339772796967))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13923cfc38b0795 0xd6c1a747a188d6 0x13923d2c7950f47 0x11ac2868513032e) (w 0xaec16084748f4f 0x86429b83ce8f53 0x4e409f84768f57 0x1ebe1f686888f5b)) (q (w 0xfb434647b1891e 0x32c08947b38f2a 0x1dc438d81210f6b 0x1ebe3d787868f6f) (w 0x120a3dcc0bd04cd 0x32c38947bb88be 0x18942e347bd8ed2 0xb3c3dfc1470bfe))) (q (q (w 0x1f0e0b182188f83 0x1f1616282c9098d 0x18e23e3c21f0431 0x13942e187c98c92) (w 0x1f242fd47cb828e 0x69a272c2cf09ca 0x56410d47c98302 0x107c35647cd812a)) (q (w 0x9cc35647cf8eda 0xa9c13986a48fa3 0x1f5603e82188fa7 0x144a3ebc09707a5) (w 0x1f6e15587d98ade 0x17923eec1e3001d 0x51c0ec85bf0c96 0x1f7e11482068bcb)))) (q (q (q (w 0x162a152c2750549 0xf4a3f0c54f04f2 0x9b43dc47e385fe 0x1f9627485188f73) (w 0x14f23f3c15b0909 0xa3c38e47e98ab2 0xa4c38347eb8e66 0x15d23f5c7eb052a)) (q (w 0x1cdc00747ed894a 0x1fc60df82b68fdf 0x1c3c06980d7001d 0x1cec00747f38e16) (w 0x36406880d50feb 0x1d5400747f38fe6 0x1fe6390800e8fef 0x38a3fdc70b001d))) (q (q (w 0x37a071c0e50012 0x102a06fc00b001a 0x95a072c2c5058e 0x18405247fd838a) (w 0x2006379800e8fff 0x1c8c37a82290ec5 0x20160ad821c9007 0x1c0a21ac43505b9)) (q (w 0x2ea403c6f507ba 0x19342e04809848e 0x862405c1470bda 0x16c42f3480d8482) (w 0xb3a2d8c5c503b6 0x16dc2e4480f8bee 0x7d43df45b7828e 0x5fc0d341f5859e))))) (q (q (q (q (w 0x1efe2ac85788b93 0x99a408c1670af9 0xbc13248138522 0x6040d0481584ce) (w 0xb0c16383d4902f 0x206e0c084ca9033 0x14ea40ec1b90561 0x117c264481f8ab2)) (q (w 0x208e0ad81a49043 0x15f2412c5590ae9 0x3f403c482782da 0x17602e88298762) (w 0x1aca415c15b034d 0xaa2416c27504e6 0x9cc354482f850e 0x9cc38c48318e26))) (q (q (w 0xb2424548338d5e 0x123c23c48358586 0x1df44058234906f 0x17262d185c89017) (w 0x3a41cc6d9001d 0x5fc0d1483b9032 0x20fe1c383ce907b 0x692420c1670a3d)) (q (w 0x21160a788438362 0x211e38980c10d51 0x212604881dd0431 0x212e36d83dd0dd1) (w 0x169a426c1a90349 0x42df884f8c96 0x8a43954851828e 0x169c00048538f1e)))) (q (q (q (w 0x150c29745a78b52 0x89c11486908b53 0x6fc14d82b090ab 0x1b4411486d490af) (w 0x216e268858e90b3 0x162242ec5430b19 0xc4267485f885a 0x11cc1034861805e)) (q (w 0x219611482aa90c7 0x1662433c4e90991 0x6040d148698a82 0x1504136859c90d7) (w 0x21be274859890db 0x21c639082290ea1 0x10d2439c1d10a61 0xe3420a44358862))) (q (q (w 0x24c1e6487581b6 0x14ac268886890ef 0x21e606d840e90d3 0x95a43dc1610345) (w 0xeb41cb487d83a2 0x220611b82b090ff 0x1462441c1b30349 0xb1c20a488589a2)) (q (w 0x192c3094887858a 0x11d2444c5f70c27 0x192c305488b891a 0x223e148859c911b) (w 0x5d2448c1a90a21 0x163a449c3030602 0x8ac398489589a6 0x22661c58414912f)))))) (q (q (q (q (q (w 0x68a44dc4d30a21 0x5b428e489d805e 0x71410e489f8a32 0x228e2b285749143) (w 0x229639484570e55 0x15d2434c8690965 0x22a624688a78a82 0x15e2455c48d0af9)) (q (w 0x872456c57502e2 0x1a0400748af8f86 0x22ce0d482b69163 0xb3c000884f0bed) (w 0x140427f8460909f 0x71c0e78850916b 0x22e62ca8566916f 0x22ee15a81690565))) (q (q (w 0x87245ec30505b9 0x77c13548bf83be 0x230e136859e9183 0xb72462c4ab0ae9) (w 0xb6c2224027804e 0x77c45744438886 0x231e1c583ce888b 0x103c464c3af0a71)) (q (w 0x167437548cb8712 0x16c62d88146919b 0x3a410c4fd1041 0x103a467c09b013a) (w 0x44a468c415066a 0x77c29f48d38106 0x235e20e83f891ab 0xc8246cc30d109d)))) (q (q (q (w 0x236e207840b0062 0x158a46ec287054d 0xd0427948df8a6e 0x12e4129853091c3) (w 0x23960df851a91c7 0x147a473c4d30965 0x4ac15948e98936 0xddc1b7884e91d7)) (q (w 0x23be0a5847a91db 0x23c618880c307f9 0x44a470c8e10a31 0xe0c18f48f38182) (w 0xff247ac2c505ba 0x21ec0d348f7883a 0x23e627684c690f7 0x143247dc1df0a75))) (q (q (w 0x13d247ec49106be 0x584134851f0b26 0x14fc0ab85a303ca 0xbfc1ca84850a72) (w 0x132417882d90602 0x122a47fc45f0b46 0x240e241890182ce 0x1622482c45f0b46)) (q (w 0x15042ae86eb083a 0xba429c82dd120f 0x1b7448288ff0786 0xc6c18c803109a2) (w 0x168c36c84cf0992 0x79247fc00908be 0x117c47f853f030a 0x1f41e848ff8012))))) (q (q (q (q (w 0x24261f68676920b 0x1952485c1c50411 0x1b6a484c9090046 0x2404f83d107c6) (w 0x30c089490d8cee 0x244603a890f8d2e 0x46c05d80750d2d 0x4a44874913822a)) (q (w 0x244648989110176 0x10c022851706c9 0x48448782db006e 0x244405782430daa) (w 0xf4448289090caa 0x23fc17986dd121a 0x22b2057c44b0db2 0x112442548ff8ab6))) (q (q (w 0x2be47f86e9015e 0x1432484c26b0da5 0x23fc425490d86b6 0x244601b8034921f) (w 0x44a48ac1851181 0x1b4c0658917920a 0x245622486dd122a 0x47c33b809907a1)) (q (w 0x1b6417989151233 0x127c2424915815e 0x14e42ae84f502ae 0x246e2d182db08be) (w 0x245448c80bd122d 0x2bc48d86d905e6 0x24560de82b6815f 0x1a5a48cc3f10895)))) (q (q (q (w 0x2bc487491b8236 0x247608f8676815f 0x1f7429f84bf04d5 0x248604983d0923f) (w 0x44c36980bd123d 0x248433b811f0f6a 0x112417986dd120a 0x212c36c80af001e)) (q (w 0x1f740c3491f91fe 0x24862d1853f099e 0x2bc490845f123d 0xbc448149218db2) (w 0x12f418f891f0892 0xb6c36c80af1242 0xa4c34b40af8b46 0x107420f86eb097b))) (q (q (w 0x233620e88cd123f 0x554490c23d0435 0x233620b88cc9247 0x19da492c28f11d5) (w 0x1b6446783ed1246 0x244a467c0af0006 0x195436a801d0486 0x244e08f81210cee)) (q (w 0x11c0258129007d 0xd6c37286550382 0x794466845306a2 0xf4400989070a7a) (w 0x244c1f68677012e 0x134422486dd119e 0x2bc002800305b6 0x233e30082ce815f))))))) (q (q (q (q (q (q (w 0x23aa483c0b50ced 0x2bc4254913852a 0x11d2057c8ff0dd2 0x24a63728927891e) (w 0x1692495c0990ced 0x2bc2ad85390976 0x24be0c287dc925b 0xbcc1e5892d1095)) (q (w 0x61a496c0af0db2 0xd3a498c1e50012 0x90c15b493386a2 0x2141158208926b) (w 0xf2c00b83ce810b 0x2bc496890f126f 0x24b610f8570921f 0x61a49cc171056d))) (q (q (w 0x6fc158493b84c6 0x13f405785a4927b 0xbcc1e540af921e 0x5c10d490f926e) (w 0x8fc2be493f8032 0x250e2a085889283 0x14324a2c6eb0a72 0x251e45686e9091e)) (q (w 0x1b944a2853506b6 0x1344375841d0dc2 0x2bc16e84ed09d6 0x250c29e49458db2) (w 0x1bac268841d128a 0x1b6405782dd09da 0x133c017893a928b 0x222c2be493b8a7e)))) (q (q (q (w 0xf7c33b82491293 0x24ec22a89270dd2 0x168c22486db05ca 0x251436e840b0826) (w 0x1b843728341066e 0x1b6405782dd09d6 0x55c49789309277 0x128c24184850032)) (q (w 0x14e429f84cf0ace 0x13b449d845f09fa 0x1b6405782dd066e 0x14ec29b88ac815f) (w 0x13444a185a50976 0x90433b44bb815e 0x1bac20e84ba925f 0xeb445644bb89da))) (q (q (w 0x2bc36c84bb05ba 0x24c6268890c8977 0x1b9425d86e9091e 0x13dc2d244bb8dc2) (w 0x222a25dc4bb1277 0x924314857d08ba 0x19dc16785ff0c4a 0x250e1ed83df07ae)) (q (w 0x1b7c35a86d705ca 0xc8c37084ad0a46 0x1b6c36c838905ba 0x2bc25d86dd0716) (w 0x252e0468112928b 0x1b741c589451095 0x251a25dc0af0976 0x1bac20e85890a82))))) (q (q (q (q (w 0x1b7416e835b09da 0x134436c8449070a 0x1b9425d86e1015e 0xb944a1884a8977) (w 0x1b7c35a86d70646 0x1b6c37084ad0a46 0xad436a49438976 0x212a4a2c1150242)) (q (w 0x250c16e83ad115a 0x12ee05786d90976 0x24d24a1c1690435 0x1b5432a86770386) (w 0x251e08a8121023e 0xffa4a6c237042d 0xf0404488d90222 0xb9445686e907c2))) (q (q (w 0xdb436f86b50dae 0xe2436e83ad0736 0x13ac16e83850db6 0x1b8405786d90976) (w 0x253e03282188977 0x12ec4a8c4fd0b49 0x12140b1857c92a7 0x13f422f89558946)) (q (w 0x24be49786d092af 0x12ea2fdc5fb059d 0x45405a495792ae 0x256e246850c92b3) (w 0x2bc4a983c31095 0x117c27e89571206 0x126c2ba40af8976 0x254e36c890e8977)))) (q (q (q (w 0x24724abc5590b31 0x257636c800f0126 0x91c4afc827056d 0x47c09086770daa) (w 0x258620e8453022a 0x1bac4b1c5591159 0x112436e835b12c2 0xf024b2c6e512a6)) (q (w 0xf5c47688d90116 0x1b5c17287a307b6 0xb7419186df0d6a 0x1b4437086e50db2) (w 0x74022408b8db6 0x25a608d845292cf 0x10dc34b896b86b6 0x1b7418a840b082e))) (q (q (w 0x1b9436c82dd0116 0x1174477408b92ca 0x17fc31286290b9e 0x1b5c1ed83d7059e) (w 0x148c17286df0d6a 0x1b6416e8323095a 0x7f437089650db6 0x15042c6408b8116)) (q (w 0x25b622a847491df 0x24624b7c0cb07f9 0xc4a045c08b12ca 0x17dc32587a30c16) (w 0x1b5c1ed83d7059e 0xb9437284ad0dbe 0xb74191808b0dc2 0x22e4b286db0db2)))))) (q (q (q (q (q (w 0x14e22fbc5ff059d 0x159c29c460b88aa 0x254e4a9884a9233 0x13840d649658116) (w 0x114c28685130242 0x17fc31285e112e3 0x10741f483e5059e 0x1ba424786df0dae)) (q (w 0x65c272497386b6 0x144c1f483e512eb 0x123c36f86d70a1a 0xc8c372835b12ef) (w 0x1b744b984ad0dc2 0x1b9437483230892 0x117423a49738dc2 0xb3c2ff86250c52))) (q (q (w 0x1b5c17283e107b2 0x12b429186df0d6a 0x1b94374848f0646 0x25944b986db0dc2) (w 0x22e36c82dd0116 0x11d21ecc3610a39 0x24c33b43e18932 0x19522ffc3ed079e)) (q (w 0x12f4369496586c2 0x227a4b9c0cb0186 0x1b6416e80af12ca 0xb3a045c08b09ee) (w 0xaa436a48899112 0x1b540e1865492f3 0x37420a497b8242 0x25fe47f808a92fb)))) (q (q (q (w 0x1b924c0c08d0411 0x25fc4a949839276 0x24a649486e092a7 0xed24c2c4f7113d) (w 0xcc18f498780ea 0x24aa4c4c4c9098e 0x24ae36a88590462 0x105c20e85990dd5)) (q (w 0x26364bf884a9317 0x143430084df059d 0x25c417b85e30bea 0x1b7c36b841d1252) (w 0x1b941ad86e1091e 0x105c4b486968bc7 0x178c37585990876 0x18061cd86e506b6))) (q (q (w 0x114a4b4c41d08a5 0x1bac2cc8971882e 0x227c1a8894712d2 0x25a2300c6e90c02) (w 0x178c44f894706a2 0x1154300855d0dd6 0x263422486dd1312 0x25fc37489530b46)) (q (w 0x1b6404582db0736 0xa3c133408b815e 0x1806172834e8bc7 0x61a4a9c2e50f45) (w 0x18c007497f84ba 0x11241e78937131b 0xcc36c831f1096 0x14fc29c82db0ab6))))) (q (q (q (q (w 0x2bc22f84c71042 0x24624c7c08b09fa 0xcc4bf859f12aa 0xb7419a88210a7e) (w 0x117c26386d9131e 0x22e04584fd015e 0x85a4bfc14908ed 0x15e24c7c219002a)) (q (w 0xb2423149918476 0x264e02f807888c7 0xbba1cac2c70729 0xb0c17842ef8586) (w 0xe66163839885e3 0xe4a18fc2c5063d 0xb1c1cb4393858e 0xbce16182f2872f))) (q (q (w 0xc72190c2c50641 0x112444c431d858a 0x21fe163887e9133 0x5f245cc3af1171) (w 0x11b42aa417d8276 0xb9e15d82e68aab 0x125a189c2bd0625 0x11a424c449788d2)) (q (w 0x155e23685568933 0x76a2a9c46d0aa5 0x4f40ec41db827a 0x75e09e81d683b3) (w 0x139a0a5c1390295 0x11ac27144e788d6 0xe0615f838089c7 0xdfa1bec2bf06f9)))) (q (q (q (w 0x4ec0bd437f857e 0x53609c814c82f7 0x116222dc13f08b5 0x4fc22e4459827e) (w 0x20fe049883e88bb 0x1792491c0951245 0x1b3440545e5827a 0x236615e88d89017)) (q (w 0x2476c2bf11d9 0x16d400045b38b66 0x16ae2d580008b6b 0x22d6c5ad0001) (w 0x16fc0a340018b5e 0x16fe2e081468b5f 0x51a2e0c5c3028d 0x171c0a345c38b8a))) (q (q (w 0x17162fc82ce828f 0x189a167c5fd059d 0x192c30145c78c96 0x16e632585b88bf3) (w 0x17422e5c64b0b95 0x193431b45d18c96 0x174e32685d28bfb 0x16aa301c64d0c19)) (q (w 0x19342df45ab8c9a 0x171632685c48b7f 0x17022d6c6490b59 0x19242fd45c18c92) (w 0x631f80008bf7 0xb3a2e1c63f0b85 0x189430342cf8c7e 0x183631286168c0f)))))))) (q (q (q (q (q (q (q (w 0x16ca30bc6250c41 0x18942fb45b38c4a 0x17662fa85d88bef 0x17ca2f5c5f50bd5) (w 0x17d42da45f38bea 0x116e160845a8b6b 0x117222cc2c108b1 0x119c22d445d8582)) (q (w 0x1166233845888b7 0x118222ec46708b9 0xeb446f45f58592 0x1896164800e8c43) (w 0x3a313c6bd001d 0x1d0400746378e7a 0x19263a6800e8c7f 0x3a325c749001d))) (q (q (w 0x1d44007464d8d42 0x26563a2800e91bf 0xf024cbc65f001d 0x18024ccc3ff0222) (w 0x13cc44f46018622 0x267610781e49337 0x143c2c582a10ae1 0x268613982a6933f)) (q (w 0x14724d1c31107f1 0xbec3e049a58682 0x26a624987c0934f 0x3824d5c065115d) (w 0x26be13389ad805e 0x17a24d8c18904d5 0xc5c20845e98b66 0x26d6277889e9367)))) (q (q (q (w 0x14fa464c3ab1191 0x16924dbc53b075a 0x239c37249b989f2 0xa142db49bb8dc6) (w 0x182e1b6860a937b 0x18624dfc15f0435 0x90c15949c18b6a 0x27161b6853c9387)) (q (w 0x23824e3c157117d 0x7143e348e18936 0x27260d482a88f8f 0x167a4e5c49b0a3e) (w 0x36436949cd8522 0x27461b6840e939f 0xff44e9c37b11b1 0xb7c1a749d587f6))) (q (q (w 0x2766268858893af 0x16324edc92b054d 0xecc08145278a4e 0x25cc061859d0d2e) (w 0x134444849dd817a 0x277e03e81129123 0x87c4958231120d 0x1f41e949078daa)) (q (w 0x1f560e287d493c3 0x14aa4f1c26d054d 0x17dc31849e58a82 0x27a604488d893cf) (w 0x27ae27185f70c75 0x18441c49ed8332 0xc44f7c3cf126e 0xe0c4f8c40b081e))))) (q (q (q (q (w 0x21dc04b883893e7 0x138426f87c090ef 0x27de269850c93eb 0x16624fcc55f1159) (w 0x27f62af89fb89e2 0x102a497c94b125d 0xd3c1b689ff8616 0x2f44a54a018782)) (q (w 0x281613081869407 0x15e2503c36d079d 0x163410f8a098a82 0x283613a82a89417) (w 0x15f2507c1d10411 0x1ac4d54a118476 0x284e11c88ea9357 0x16621eac2df07a9))) (q (q (w 0x2bc2784a158ac6 0x1b6416e855d1316 0x286630282e6942f 0x146250dc97307f9) (w 0x61c264496592ca 0x262c2cf8533123e 0x6442734a1d882e 0x168c3d54a1f8966)) (q (w 0xa54495885912ca 0x87c277898b0b3e 0x1eae20f8697082e 0x131a42cc88906fd) (w 0x262c50e85330632 0x28761b689a292cb 0x288627b890f0dc6 0x247c2cf4a238b46)))) (q (q (q (w 0xb9c3d1491f882e 0x9b40c68258944b 0x23342ce81470da6 0x1ad436f85410a8e) (w 0xfcc29548cd882e 0xc441fb8459119a 0x17dc3028629144a 0x144424784950b8a)) (q (w 0x106c36b86df0a1a 0x12ca466c35b0832 0x13a4371831108ae 0xa9c36a4a2789a2) (w 0xecc1368295120e 0x1ba44c58a150b3e 0x241e20f8697082e 0x12cc1a7845705cd))) (q (q (w 0x1b9427486e30622 0x148c48384d1119a 0x11342e286050dd2 0x1b5c36f841b089e) (w 0xf941ee83e91096 0x16d430448cd8dd2 0x268c4c5ca2506f6 0x262c1fc4a298622)) (q (w 0x11644e9852a9317 0x262c18685f70c52 0x14342b5848f1452 0xfa435a86d70dbe) (w 0x262e1ad83e507ba 0x28a621d843d05b9 0x1b5414a8a2b8b3e 0x1b6408d81210d2e)))))) (q (q (q (q (q (w 0x114c4c584d1145b 0x10ec34b4a2f86b6 0xc441fe88f113ba 0x13bc27482dd0dc6) (w 0x70432a49dd8db2 0x114c1a8851d1463 0x168c27c8a209467 0x1b944ee8a2d1466)) (q (w 0x1b524eec6d9145e 0x144c09081a9126a 0x28861ad848f08a6 0x30c4b98a2b0d2d) (w 0x27724b9c3fd0db2 0x1ba442586dd119a 0xff4086845293bb 0x2bc3718a2b8622))) (q (q (w 0x28b42294a2f86b6 0x131c18583f8945b 0x117c27e836d146b 0xc444b94a378116) (w 0x28b251cca370dc6 0x28ee36e835b145e 0xe1429c84550965 0x1b8c16e83110aba)) (q (w 0x1b6426880af09de 0x28e45118a32947b 0x28f436c8a2d08a2 0x212c36e8a3b0dca) (w 0x288e37589dd0dce 0x28943d184710a19 0x1b8c1888a258966 0xf741f484d1015e)))) (q (q (q (w 0xb7c4ed83d2945b 0x25942d184fd1252 0x285c256808b08ba 0xa5436a826d0dce) (w 0x107c34b84170b3e 0xa9c11781469253 0x1b8c1888a2509ae 0x9b414a86d51252)) (q (w 0x1ad43728a2d0b3e 0x113c20b86e707ba 0x181420f8697089a 0x106c2fb86290b8a) (w 0xfa41f286d70dbe 0x15741c289869253 0x261e0b980b892cb 0xa9c10f87ab1256))) (q (q (w 0x167c14a86d504da 0x107c34b841709de 0x1a5c494896505ba 0x288c20b844f083e) (w 0xfb433b89dd0dce 0x1b7437486d91096 0x16dc31e47ab8dd6 0x24860ab89209253)) (q (w 0xd3a495c8e307fd 0xfa422685c51432 0x277609382a693b7 0x1b9c50bc5430b11) (w 0x116250cc4d1015e 0x7cc2968571091e 0x17dc314814703de 0x16242c684e109be))))) (q (q (q (q (w 0x288e2a183e907ca 0x14402b82250411 0x13840a588d9028e 0x123c22e850d08ee) (w 0x17dc37085cd0c52 0xc3451b83fb0b8a 0xd6c46b83e907ca 0x1b9c045836d1432)) (q (w 0x1ad420e86e51446 0x1ba437186df0dae 0x2866269858880a3 0x289620e85431446) (w 0x1ba451283f10f55 0x28e636f86d70d6a 0x19dc51dc1290ca9 0x114c20f83ed0d2e))) (q (q (w 0x158c2cd4a3d822a 0x110409086d5052a 0x148c1f88a3f942a 0x134416c82d70dd6) (w 0x1b7c36b86b5144a 0xd6c2298a3d1472 0x1baa4c5c6e91316 0x1b5c35a8a25119a)) (q (w 0x1ba41ad8a3d0dbe 0x1941cc48cd9316 0x28fa4c5c3d30796 0x1eac27482d705b2) (w 0x12344964a258dd6 0x25ec36a851b0572 0x270c36a492d8242 0x9b449649c38242)))) (q (q (q (w 0x150c2c4858d09a2 0x13dc3748523144a 0x13dc2748a32944b 0x16340cc84e29473) (w 0x1bac2a18a3f8b12 0xd4c2fd86391472 0x1b5c36f8a2508a6 0x1ba41f283e90dca)) (q (w 0x30c4ea4a258dc6 0x1b7c32a81290d2e 0x18e427149d58d6a 0x13e424e848289c7) (w 0x1b5c2da463985d2 0x233c4d1837b0d6a 0x27545128a2b06a6 0xfa41f283ed0cee))) (q (q (w 0x23341f886d70dbe 0x123444249d58dd2 0x28960e182b4910b 0x289c371831113b5) (w 0x106c36b86df09d2 0xf7420e86eb0832 0x1bac51d8906944f 0x212c20f8697083a)) (q (w 0x1ba41f68677089e 0x27543748523144e 0x120a466c8cd0dca 0x117c27e890785d2) (w 0x1434246848f0dc2 0x27561ad8a2b0dc6 0x286a513c4d1145e 0x6a44bb8945061a))))))) (q (q (q (q (q (q (w 0x117c370848f0a26 0x114c51586e30dd6 0x1b824a2c6e506b6 0x262427e89779442) (w 0x1b8c3d582d7128a 0xfc436c8a2b147a 0x289c1ad83ed0cee 0x2334373884b0dca)) (q (w 0x8942b847ab8dd2 0x11dc0a581470a9e 0x1ad436f86e1091e 0x13f44c449458dca) (w 0x18a422e894508be 0x137c2e285f70b9a 0xb5c4ea84d109c2 0x1b6451586e300a2))) (q (q (w 0xfa41f886d70dbe 0x2334373884b07ca 0x1eac372835b0dd2 0x1eae16b898880a3) (w 0xb3c064861506fd 0x268c515835307fa 0x251636b86df0622 0xdfa4eac45f0c71)) (q (w 0xd2446b88f700b2 0x1854314845d08ea 0x114c1a982cf0bee 0x1b7c2c4856b128e) (w 0x13a437584d10dae 0x1b8c05789d50dc2 0xfa41ee83e5128a 0xbfc28c43498dce)))) (q (q (q (w 0x251c51949d58602 0xf944a286e309ee 0x1441a483e907ba 0x14637488cd1096) (w 0xc1628e83050a35 0x6a40e182ab0da9 0xb9e173834e8693 0x1eea4a2c2ed0fad)) (q (w 0x1eac51b47bb89fa 0xfc436c84fd08be 0x286e09086d48f57 0x1b8a510c353109d) (w 0x276c17483110f76 0x1434246848f0dc2 0x181422683dd145a 0x1b5c36f83e90b8a))) (q (q (w 0x289e26884190836 0x28b61fa80550225 0x16d451680c907fd 0x1b9427486e30622) (w 0x107437586b5144e 0x1b7c1f488cf089e 0x289e20c841b0dae 0x762516c45f098d)) (q (w 0x63412c8255019a 0xaa41178229028e 0xa5436986d5054e 0x289c2cf891f04da) (w 0x107c34b84170d6a 0x212c227841d0dd6 0x179c2fb88cd0dce 0x1b7c37483e9059e))))) (q (q (q (q (w 0x14420c841b0dae 0x15741c2853880a3 0xb3e04c83d2819b 0xd3a466c3571441) (w 0x236a510c32b064e 0xe02513c5a309ee 0xcdc19043819382 0xb741c4808a945f)) (q (w 0x4b415a4a338db2 0x28e63f0817a946f 0x49436a89150ca9 0x90c33b4a3b822a) (w 0x4940918a3b0daa 0x17ec30f842e8247 0x28ee1b685388c3f 0x14b4295805b06f9))) (q (q (w 0x103c18d89ee947b 0x131a4f7c4490816 0x1692520c4eb062a 0x27cc50a4a438892) (w 0x20e2522c44909d2 0x102c208838d01ae 0xc4c1a74a478892 0x1f9627b87e49493)) (q (w 0x24764ae80971239 0xb7441c82e90fad 0x112436c83150636 0xc2c4a28a4692bb) (w 0x1b5c36f86e113b6 0x19dc1f28449076e 0x20e24a2c41707da 0x11244f787d7071a)))) (q (q (q (w 0x25c5234a4b8636 0x292416f83d31496 0x11244a284570dc6 0x1b7c2fd860f089a) (w 0x19dc1f483e50dae 0x10a436e841707da 0x184c51e842d0d2e 0x1b7c2148543101e)) (q (w 0xf941f483b70dae 0x13bc31c82dc928b 0x1b645228a1508ca 0x276c3078312949b) (w 0xc4e1f283e90bf6 0x1a5c16f87d7148d 0x2574189842b1442 0x1b7c25689ef071a))) (q (q (w 0xfb433b83b70dae 0x1b7422486e113e6 0x12c412d4313882e 0x1b4c2da81d50a62) (w 0xf4c176883901ba 0xdb41c680bd13be 0x276c185840b0822 0x1ad436b86df119e)) (q (w 0xfa422483b7082e 0x276e370844f07ca 0x174c0a381cd02f5 0x1814303818d0a5e) (w 0xb9c25b836d0ad6 0xc9c46d850d0a22 0x1b8c4ed83230662 0x27cc52686e50626)))))) (q (q (q (q (q (w 0x1ad436f86d90dc2 0x11341f48449076e 0x148c37489450dd6 0x14436e84171096) (w 0x144c19889748627 0x181624785d38a1a 0xeb418d8a05081d 0x28542cf84c70992)) (q (w 0x1b9427b84e910de 0x1b5c36f84ad0c0a 0x118c37584170dd2 0xb7c1e9460788de) (w 0x2f42b589df08ea 0xc2c1b684110a56 0x134427784b311b6 0x1ba436c89f3142a))) (q (q (w 0x1b8c22b85230892 0xcc419384b293b7 0x276e4ed86dc949f 0x1b9428684d7028d) (w 0x28f42a3856b13b6 0x293c2fb880f0c26 0xc4c30386e308ae 0x1b7c29189450dd6)) (q (w 0xedc20b86b50dae 0x14436e884b0892 0x113422783e507d2 0xe2c4f843138dd2) (w 0xc4c37346078892 0x1b7420b884b0c0e 0x16dc319431380a2 0x276e18a8a32928b)))) (q (q (q (w 0x111a4f8c4491371 0x246a528c89901ae 0xba41e54a538872 0x10cc05f869694ab) (w 0x103c46882dd0b4e 0x1b641e789df017a 0x295e22486b50dae 0x28fa4f8c9f10db9)) (q (w 0x270a52cc5f70c76 0x29641a98453022a 0xfa436b86df095a 0x14141f6867707ca) (w 0x270e2a1858d04da 0x115c26c88891479 0x1b842c489c30dc6 0x1b7c373854313e2))) (q (q (w 0xf941ee83e90dae 0xb5c16c8a509113 0x270e1c5808b0636 0x203c52b81151259) (w 0x163426884d904da 0xfa436b86df0b12 0xf2c17484f907ca 0x242c29e492d8892)) (q (w 0x2462485c5410ada 0x242c49684611192 0x20e436889c30dc6 0xf3c49b807d0132) (w 0x22241c586070bfe 0x112418986d90b02 0x19dc02886dd1096 0x12222ffc6e907da))))) (q (q (q (q (w 0xba424e830502c2 0x13dc36c8a45086a 0x28142cf449d89d2 0x21dc1e64889881e) (w 0x1b64444843513aa 0x101450a43cd8892 0x132418d83cd0706 0x13a424e8463098e)) (q (w 0x27cc52643cd89ee 0x112436c8639086a 0x28f402d89c0880b 0x11d42b5852b0a5a) (w 0x1ad436b83cb05be 0x1b7422483e507ba 0xc3c26e84b2893b 0x16d42d388cf0b5e))) (q (q (w 0xf4c04c86d103a6 0x15ac2a3847505be 0x12741b6852b0a62 0xfa435a86d70dbe) (w 0x19dc36e844907ca 0x1014370845707da 0x1b9c1e686e308ca 0xfb433b884b0db2)) (q (w 0x1bac02886dd0dd2 0x28c429043cd8bfe 0x1f9423085390b22 0x10d417f830105d2) (w 0xf341c586070796 0x112436c85ff0dd6 0xf3602886dd1096 0xf2c4f782e90869)))) (q (q (q (w 0x241a202c4490db2 0x13b428682dd091a 0x127627e84c709a2 0x14342688a531429) (w 0x127422a852b0ad6 0xdb41c6838312ba 0xfb433b86d9080a 0x25dc42586e70dd2)) (q (w 0x1b7c2568a230dd6 0x14436e86b50dae 0x45437483ed0cee 0x1b941ad831308a6) (w 0x2862202c6e7079a 0x10d44ff449d8a86 0xf2c16f82e90f46 0xdc08244dd8892))) (q (q (w 0x195406e82910872 0x46c36986d50d2e 0x247436881d10242 0x246a2ffc1150132) (w 0x1e8c21a830b148e 0x1b6416f82ed05d2 0x8242b6852e8c73 0x1f404c85ff0da2)) (q (w 0x13741b6863907a6 0x1b7442584490db2 0x114c1f6867700a2 0x1b8c24e86eb06b6) (w 0xf3437286e7080a 0x19dc4bb86e90626 0x114c08a86e907da 0xf34372835b0626))))))))) (q (q (q (q (q (q (q (q (w 0x17fe06b8898880b 0x1e8c08d830b0d2e 0xf3c1e5891d05be 0xd6c22984050716) (w 0x112418983cd0dca 0x14602886dd1096 0x13d2189c993016d 0x13f451680af05ae)) (q (w 0x122c1808484815f 0x10161488268879b 0x18e62ce853704cd 0x2622425c0d904cd) (w 0x21de22f8a2d066a 0x213a444c1e904d5 0x27541e5490b8856 0x166a48dc4f709d2))) (q (q (w 0x354134492d8a66 0x25c049883892bb 0x24b6496898892ef 0x26262088069072d) (w 0x1b824e0c56d0b19 0x6ac0a347bb8f76 0x153c2a689f493ab 0x153e2c7858d0a9b)) (q (w 0xacc05c805d0175 0xd5426f850c80bb 0xb64174898a93df 0x27fe03e8a0693e3) (w 0x1042502c30b0821 0x77c10b4a238642 0x10dc21982dc945b 0x131c1a084f4886f)))) (q (q (q (w 0x29162a085769463 0xd442294a4d843e 0x5f24e5c9cb14a3 0x114a529c5c10baa) (w 0x6a44bc4a5786b6 0xb74252830511ca 0x131c2af826d062a 0x13a427b886f0b3e)) (q (w 0x223440749798db2 0xb941938a5b9492 0xe8c1ad895307b6 0x297e17583d294bb) (w 0xc6c09184bd030d 0x13dc2cf84c70992 0x91c02e412389d2 0x279c24b405d804a))) (q (q (w 0xbf42128429030f 0xac225ec50d08a6 0x10b422949e78476 0xdb4185886894c3) (w 0x872434c40f0822 0x13e44704a6383d6 0xd441ad86e511c3 0x299e123867694cb)) (q (w 0x1482534c21f0af1 0x15f42c8821f0692 0x87c15543498aea 0x1954252834894d7) (w 0x114c1a8835b0dca 0x146a1a4c051082e 0x74c3684a6d82d2 0xde441c853102be))))) (q (q (q (q (w 0x171c2d38459009e 0x2241e04a6f901e 0x29742294a7186f2 0x12b41728a01021e) (w 0x74c2d34a0186b6 0x160c368880f0a5e 0x20e4229809d07ce 0x19dc1b6838d123a)) (q (w 0xb8c52583cb07a6 0xee42954a7385be 0x171c44684591492 0xf5c1ed8583101e) (w 0xd6c25e84df08a6 0x12844834a758242 0x9241ef8676920f 0x1b6c24d8a778afa))) (q (q (w 0xb741cd8a6e94f3 0x122c24684a113de 0x1b5c36f86d90906 0x2422537c46f0d6a) (w 0xde429881c503aa 0x203c24b89ee94f7 0x29ec2d985a70c62 0xb845378455098a)) (q (w 0xc5418d87a305be 0x1b5c36f830b0812 0x11bc25685690d6a 0xb8622486db09fa) (w 0x144412281151165 0x1b7c26384d1097a 0x14aa204c5690dae 0x114c08985830776)))) (q (q (q (w 0x47c53382b68b07 0x144c0d48583022a 0x47c4a545838a1a 0x8ec12386d10cee) (w 0x160e2c1848d0afa 0xdb429582451411 0x11542c180bd0826 0x1b541eb82e10812)) (q (w 0x29e4372835b14ea 0x12b42b486d70dbe 0x13f4028846f0dd6 0x1b744a884490db6) (w 0x28044c142e18dce 0x102636e86d70dbe 0xc2c18d8a73069d 0x160e35a86d70dbe))) (q (q (w 0x161c34b8259139d 0xada459c0bd085a 0x19dc36a8983848e 0x114c08a811f0242) (w 0x104426681771166 0x27bc26881a90b06 0x228c246850d0a26 0x1b941ad86e70dd6)) (q (w 0x1b6c02889f31276 0x1b8423186dd0812 0xf5c427440985c2 0xd4c1ab82e514e2) (w 0x1ad436b86df0b07 0x22ce36e84490db6 0x29244e7c42908a5 0x22cc2d6860f128e)))))) (q (q (q (q (q (w 0x29c425686b50dae 0x1b7422486db05ca 0x13d41918a489167 0xc2c26385ad0c1e) (w 0x22cc372835b12a6 0x112436d82e514e2 0x1b8423184090b46 0x1b9c35a86d705c2)) (q (w 0xb8637586dd095a 0x126c25d83af1145 0x1294451440980a2 0x12844514a6785b2) (w 0x46c34b8433086e 0x17421b4a6f8db2 0x1a5c32a86770daa 0x45408d811f0242))) (q (q (w 0x24ec372835b08a6 0x17620b80510db2 0x1b941ad8a6f08a5 0x102620b80510812) (w 0x1b8423188b31461 0x1742d184010812 0x1b7437386eb05c2 0xb860b4857c80bb)) (q (w 0x13a424d84018a36 0x102a459c4fd0813 0x9242be49899312 0x19dc2e9848d1463) (w 0x114c1d183df07b6 0x29be2c086d70dbe 0x1b5414a82470565 0x47c09086970cee)))) (q (q (q (w 0x29bc539c1150236 0x12b44a884490db6 0x14445986e506b6 0x29e627682dc94eb) (w 0x15d2091c12312f1 0x174c246847113ca 0xdb448e845307ce 0x292c1e583d30cee)) (q (w 0xc6c1a782df05c6 0x12b436b86df0616 0x1e9c47e497986b6 0x22342fd863505fa) (w 0xb7c5108a490c1e 0x114c03e83a307a6 0x2f4539835b0226 0x280436d89790822))) (q (q (w 0x160425686d70dbe 0x14436e81230dca 0x2236123857c8f4f 0x143433b86d5091a) (w 0x13444bcc11f0242 0x254c18584c714de 0x1e9c2d184490db6 0x48c372835b095a)) (q (w 0x1b8423180510dba 0x17436e86e714ea 0x1e9e0b483048247 0x10e434b811b0691) (w 0x1740918349886a 0x255202ec6dd0db2 0x25e425e412389f2 0x11bc2b486d70dbe))))) (q (q (q (q (w 0x255613a82a6897b 0x48c372835b0979 0x103a4bcc0510dd6 0x20e41c68a0181a6) (w 0x291e2248a47062e 0x48c37284d312f1 0x1a5a4bcc0510dd6 0x11944bc4a4b948e)) (q (w 0x29b24bcc6e30db2 0xb6c1d68a2709e6 0x1b6445185750afa 0x44c02b85a6944f) (w 0x46c0018a4a94eb 0x15244078a75123a 0x1f429585310646 0x27cc1e9836d05ba))) (q (q (w 0xb8c36d84490796 0x123423a82df05ca 0x1b7c36c8a67144e 0x1bac02886b50dae) (w 0x1b9c4bc86e108ae 0x7342964a278dc6 0x17642db817b0a96 0x1622525c6b50dbe)) (q (w 0x233c2128a7b8a92 0x12d4288818d1496 0xd6c269830f11fa 0x1b5c36f86e51376) (w 0x289c4ddc6e308ae 0x1b9c37589790dc2 0xd3a4bcc05d0dba 0x24ba2c1c2e50b06)))) (q (q (q (w 0xc2c20980bd11a6 0x1504295836d0b06 0x11d4246857d0aea 0x1ad436b86df05ca) (w 0x14ac4548474925f 0xf3c1e9836d05be 0x21a405e811300fa 0x14449786db0892)) (q (w 0x91c15c492f88ae 0x1a5c33b86d5052a 0x46c08f812112f6 0x48c370892f022a) (w 0x230c153497b80a2 0x28c62518a30944f 0x1b6c1ef867700a2 0x121e0b184869497))) (q (q (w 0x1a5c0e982fd1215 0x12bc52386d10a1a 0xf1c3d182dd043a 0xb7c17682e90902) (w 0x14ac29781c5090e 0x15f42ba85a50a82 0x27cc26e836d0946 0x114c1d18a4b0892)) (q (w 0xd6c35a86d70dbe 0x11944bc897b0dca 0x1b7402e86e30db2 0x256a1e3c0510dce) (w 0x91c2cf857d09a2 0x1a5c33b86d5052a 0x120608d811f0242 0x1b941ad8051078e))))))) (q (q (q (q (q (q (w 0x1b64232897912f6 0x1b9c36e805d0dc6 0x1b84240892e878f 0x25ec372835b078e) (w 0x1b8c36c84650dce 0x1b744bc805100ba 0x120614a859e878f 0x48c37284d30979)) (q (w 0x1b64232805114ca 0xf8225ec6eb0dc6 0xf6c1eb85f70c62 0x1b7c1728583061e) (w 0x137622b86b50dae 0xb7c1e9807d14e9 0xc8c1ab8475101e 0xb742298549091a))) (q (q (w 0x46c29585311146 0x243c34b836d0756 0x1b6c2248a67086e 0x115c4dd850509ba) (w 0x1b7c36c84bd0dc2 0x1442b486b50dae 0x1bac20b86e30dce 0x1b6402e83c70692)) (q (w 0xc5447c405d8dba 0x9a403381e88693 0x13f423143c784ca 0x13761858988897b) (w 0x29c452485b50c21 0x17440bd458385ca 0x14aa485c5af11f3 0x2764536492f88ae)))) (q (q (q (w 0x12ec4adc57d0a82 0x25824bcc6eb0936 0x24ec4bdc6e506b6 0x26ee028805d0dd6) (w 0x26c4ecc1dd0439 0x14c402b88d893e7 0xdd435a846f08b2 0x1b7c18685f70c52)) (q (w 0x168c4bc4a478dae 0x174375841d1376 0xdb41e8497980a2 0x1bac4bc897a9497) (w 0x44a4bcc05100ba 0x1504456497b817a 0x1b7c1cd8a5914fb 0x29fe25680510dae))) (q (q (w 0xdcc10f8a0914b1 0xc2c36a88d70556 0x147426381a90386 0x1b6453f82dd09d6) (w 0x107425686d70dbe 0x1b9c1a9835706a2 0x258432a835b0dca 0x299c4a3805d00a2)) (q (w 0x118c4b0835b0dca 0x1444dd85a312f2 0x29ba32ac05d0dd6 0x1b941ad84ad089e) (w 0xf5c52348b39166 0x22cc1fd83f907b6 0x1b9c02e805106ea 0x142459c655095a))))) (q (q (q (q (w 0x289a204c4fd0812 0x49c17482dd09da 0x58c36a86770912 0x15f410f82450492) (w 0x1b6420b89f90946 0x29cc229494789fa 0x1b944a3897986b6 0x195445986db0812)) (q (w 0x12344a0440980a2 0x2502459c4d10a1a 0x129c20049418946 0x14b2200c4e909ee) (w 0xa9c0a381ef10c6 0x19dc36a81270356 0x15f410f8249048a 0x143436885f7091a))) (q (q (w 0x134445988fd0a22 0x1b9435a86d70dbe 0x5f412c48638802 0x1e8c31a83f70ba2) (w 0x174c28682e30f42 0x87c0d5857d091a 0x1b5c36f82a70552 0x174e1ad84190836)) (q (w 0x174a459c0230171 0x9b414a86d50242 0x218c48f859f0da6 0x150420086e506b6) (w 0x106420f8697115a 0x160425684170836 0x1b9c02e865500a2 0x1b92204c4090dc2)))) (q (q (q (w 0x1954204840112f2 0xd6c4fb440180a2 0x174e37186e50813 0x12cc17184d9109d) (w 0x126c370845708ea 0x268c1b9837b0ba6 0x14435a86d70dbe 0x107437183110dce)) (q (w 0x243a2e9c48d00ba 0x1b9453685a309f2 0x15042c484d109a6 0x228c2ba857d05b2) (w 0x268c1b683750db6 0x1b8c37380510db2 0x1bac2e9805d083a 0x128c02845d38802))) (q (q (w 0x24ac1bd85b48cab 0x106448f88cf0da6 0x1ad436b86df0836 0x5ea34bc4b309a2) (w 0xdec2d985d70196 0x64434b89a307fa 0x11d425c84b305c6 0x1b5c32a86e108ae)) (q (w 0x1b8c18886e70d6a 0x12342e9805d0802 0x143417c81868cab 0x48c372835b0f46) (w 0x15a436b86df09a2 0xd444eb418788de 0x1a5e27c85190906 0x1b943d182df090d)))))) (q (q (q (q (q (w 0x106c2be81870d2e 0x277436a44878832 0x1b44120823b0cee 0x87c296824d03a2) (w 0x1b4c2ba857d0a82 0x12cc25c84d1123e 0x1b9c24386e108ae 0x1b8c18886d908ca)) (q (w 0x1442e9805d0802 0x168c48344878caa 0x61c4b9469793e2 0x1b6c34b82dd0646) (w 0xfc44d1837506e6 0xc4436c84650dce 0x121c02e84010dc6 0x14432a85750abe))) (q (q (w 0x94c48441878ba6 0x15d42a0852d038a 0xff425c80bd02ee 0x121c0c386e108ae) (w 0xc4437380510caa 0x17602e84010dc6 0x14720c3c37313a5 0xc041e5440186a2)) (q (w 0x121e1c584490116 0x2be25089db015d 0x255a2e9c3910a7d 0x9d44e54655886a) (w 0x1b4e04081128d2f 0x218e1a083370815 0x1b92451c095137d 0x243c532849b13ee)))) (q (q (q (w 0x1b8c36c848d0602 0xb72483c3cb0dd6 0x242617488e10676 0x1eaa48fc1df04cd) (w 0x102428686e309a2 0x123424d86e506b6 0x1eae20e805d00a2 0x1b42495ca3b1345)) (q (w 0x1424a3c20f0412 0xae436a4973915a 0x114c0d482a3022a 0xa8e136835b0a26) (w 0x22c1b685331469 0xd5c4b042b989ee 0x23dc1ce805910b2 0xae437183111346))) (q (q (w 0x1b9425282dd0646 0x16242c684d10546 0x25cc2a0855b0ae6 0x148c36b86df0db2) (w 0x123420e805100ba 0x258402849738dd6 0x1e9a4b0c6eb06b6 0x17420e82b909ee)) (q (w 0xe7417b88588f4f 0x5a42904979869e 0x1644bc852186a2 0xc444d184d911ee) (w 0x258437287a70dc6 0x15f42a0858909a2 0x1b5c36f89730aea 0x1074028805d0a46))))) (q (q (q (q (w 0xc342fb49618dd6 0xdb41fc83db07ae 0x12b422e85390c52 0x233222ec4550a46) (w 0x268c300836f06ee 0x129415c436f883a 0xae415186e48573 0x15cc2c4858d09a2)) (q (w 0xdbc371845d0a82 0x1eac37082e508ea 0x1ad436b86df091a 0xa8e20e805100ba) (w 0x27d215cc57500a1 0x19dc12386d50502 0x1b941eb83db07be 0x1b5c36f857d0f4e))) (q (q (w 0x13442c680510d6a 0xa8c15c85410b12 0xee4499445d883a 0x10742c484d10a32) (w 0x13e41b786e08773 0x268c26986e50772 0x162422e86e30622 0x1b5c36f82b90a82)) (q (w 0x2584151841d0d6a 0x121c48342a38dd6 0xae6224838b0c0e 0xd4c1f38a75101d) (w 0x1b4422986770412 0x8fc48e897705ea 0x1b5c36f89c30116 0xf3c03e86070d6a)))) (q (q (q (w 0x15f410f838b0892 0x17415186dd0572 0x7144a3408b80a2 0x1b9448484610a7e) (w 0x162404586e309a6 0x15f42a0855b043e 0xf3c03e82b90aea 0x181c1c584490796)) (q (w 0x1b7437580510db2 0x2902045c05d0546 0x1b8451982e512da 0x123424d84a509ee) (w 0xb9405786e08573 0xf6c2fd860f1492 0x1b941ad89ef07ae 0x1b5c36f84ad0572))) (q (q (w 0xa8c36e86eb00a2 0x123404586db00ba 0xdbe25386e48573 0x123415c86e30812) (w 0x1eea15cc6eb00a2 0x296a1dcc2df05ca 0x15d42a0858909be 0x1b7c1ad83d707b6)) (q (w 0xa8c37580510dae 0x1b6c15c83b9095a 0x15d21dcc05d0116 0xee437284f712b6) (w 0xee615c86eb00a2 0x14426988a70b11 0xee437182b90dd6 0x19dc1238a1a8773)))))))) (q (q (q (q (q (q (q (w 0x1344290845307be 0x15d42be85410b12 0x1b6c15c83b90dca 0x22e37580510116) (w 0x1b8c0578a5d0dc1 0x1b5c36f85050812 0x105c30386db0dd6 0xa8c36e80510116)) (q (w 0x1441b7848d00ba 0x105c30386db14ee 0xa8c02886dd0116 0x14402e896300ba) (w 0x1762df85dc80a3 0x7c42ab408b835e 0xb72057c52b0a62 0x10dc20841f193fa))) (q (q (w 0xae631085a08547 0x11021b7c131056d 0x6ac2db43b985b2 0x11860f685e488bb) (w 0x154a243c12d0565 0x235a290c5f70c8a 0xe94290457386da 0x16241ae85fb83f2)) (q (w 0x26c1e746078b1e 0x156c29c460f871e 0x162235ac3850c43 0x10522fdc58f0bf6) (w 0x147a36cc39101b6 0x2343da46df82d2 0x1b8e0f1826a8dc3 0x15d2375c5e703ad)))) (q (q (q (w 0xe4450044a18942 0x1eae11785b68f4f 0x144a3ddc2db09e1 0x1f7413348a7891e) (w 0x241e122857c919b 0xc2c4a94909894e 0x24ce06283fa923b 0x251e00a8065001d)) (q (w 0x107c38282930d31 0xe9c0fa495b883a 0x3b40758195065e 0x3b6118870281d7) (w 0x163a0cac18104d5 0x5dc0d141f584fa 0x27d21d3c259065f 0x31c2da4495892a))) (q (q (w 0x8bc14082a692c3 0xa9c0fb858c92db 0x3242d949738502 0x25e619684e692ef) (w 0x9a24ddc2730551 0x12fc0d149bf81b2 0x272e149859e9387 0x68a4e9c9c30a35)) (q (w 0x60413449d78376 0x145e28b81a293b7 0x6924eec18b034d 0x54c24249f18376) (w 0x1006268840093fb 0x133c2648337063d 0x286e0de89349403 0x174a513c1e304cd))))) (q (q (q (q (w 0x28ce37988010fba 0x682305c60b11cd 0x19c1324a3582a6 0x5240d34a3b84d2) (w 0x296621a840e948f 0xf4a52ec5651159 0x9aa532c3cb128e 0x79429f4a6d8426)) (q (w 0x29ce26d858a94df 0x67a53ac38d079d 0xe2c29f4a778352 0x2a061c58a6e94ff) (w 0x68a541c17f1111 0x56c10d4a8589f6 0x2a2617482dc950f 0x16742cd83410881))) (q (q (w 0x2a360e882069517 0x2a3e160846710a1 0x15c2548c5950ac9 0x7142d44a938a86) (w 0x2a5e00b848a952b 0x296254cc3ab072d 0x228254dc2dd0712 0x222c2ba48a18292)) (q (w 0x2a76269858a9117 0x14b254fc4570edd 0xcdc2674aa188ae 0x6040284aa38992) (w 0x2a9e27f8050954b 0x47c3424aa98b4a 0x1c5c06086ac9557 0x2a8c27a84c8955b)))) (q (q (q (w 0x2abe13a82549547 0x2ac60bd85b30bad 0x2ace33681b70e5d 0x101e20383ab0731) (w 0x158a55ac159034d 0x2ade2cf859b075e 0x2ae60ac80950439 0x2aee29d89b70acd)) (q (w 0x68255ec4ff0345 0xcf42794abf89f6 0xbc219ec51b0a3e 0xb943914ac1879a) (w 0x1a429e4ac38e52 0x5a40b181a0958b 0xd0427d84f0958f 0x2b262ce859b0312))) (q (q (w 0x5a4565c1630349 0x5a40b1819e959b 0x107420f86b2959f 0x2b4e45a853a95a3) (w 0x2b5635883ed0ce5 0x2b5e3b883ed0d09 0x146a56cc41f0d35 0xc441a74adb89d2)) (q (w 0x2b7e1c783ce95bb 0x2b8620a88d10641 0x2802571c1590439 0x10b43b94ae589fe) (w 0x1e32573cad10d4a 0x13e42fa4ae98a86 0x15642cd4aeb89ee 0x2bbe22b86fa95db)))))) (q (q (q (q (q (w 0x10c025833f007d 0x2bce18688ec95e3 0x69257ac34109e1 0x6045724af782a2) (w 0x1f2627f87c895cb 0x1f2257cc181099d 0x15044e24afb802a 0x2bf60c08ac6938b)) (q (w 0x289a57fc245056d 0x2bd42ce4ac5958a 0x24dc04f4af58b36 0x5740d24b01879e) (w 0x2c1612e8ace9607 0x2c1e0d98151033d 0x168c584c0150349 0x2c2e10d8217131a))) (q (q (w 0x28a419d84350881 0xcac4d34b0d875e 0x1624286819303e6 0x10424d3c50f0b16) (w 0xdaa587c31b01ae 0xd9a1b4c36905ae 0x123c287436b85b6 0x2c4e29a84629623)) (q (w 0x26fa58ac0250165 0xa441584b178526 0x166c586859e9633 0x126c27c851a961b) (w 0x2c6e1228b188937 0xb7258ec31107f9 0x141794b1f86c6 0x1212590c3991316)))) (q (q (q (w 0x5b40d24b238946 0x2c9e0a98b25890a 0x167a594c449079d 0x191c2aa4b2b882e) (w 0x49c11382aa965b 0x2cc622b847a965f 0x2cce1ee83df0d21 0xada59ac3ed0d05)) (q (w 0x7aa59bc1b1046e 0x2cee29b8b3980d6 0x2cf65998b350ec5 0x1fba59fc3110f21) (w 0x1404415483b9076 0x2d0603483ce9057 0x243a5a1c5010b49 0x1a2a5a2c3cb0602))) (q (q (w 0xf7c3474b4787be 0x85c03181ea9693 0x5dc0cf4b4b8436 0x2d3e27f85a4969b) (w 0x2d4601080970171 0xf25a9c1830345 0x167c0158b55868a 0x6925abc1030212)) (q (w 0x2d6e0b68b5982ce 0x1b4a5aec4a70679 0xc042be4b5f822e 0x15f459e4b618796) (w 0x2d960a985f496c7 0x99c134817f1319 0x2da61ad86fe96cf 0x22d2232c2c908c9))))) (q (q (q (q (w 0xb1c4a348b58592 0x2a461d78a90928f 0x1e7a203c069080d 0x13dc520479f8892) (w 0x206e27f881a9483 0x286a5b5c1210cb5 0xf7459a4b6d825e 0x28d62808a34966b)) (q (w 0x2b8a56dc4f715b5 0x4fc5474ae3813a 0x2dbe2d183ce951f 0x236a5b8c4ff16a5) (w 0xafc42c48db81ca 0x1486236852090b3 0x27d2558c13b1561 0x11a424a49f588d6))) (q (q (w 0x1536235854c892b 0x28a4d4c4691351 0xc7a050c0a1000a 0x28e26384c90066) (w 0x2b124b2c43b12c9 0x245414ac583c6 0x21de27e88769507 0x282496c2c71259)) (q (w 0xa442b340a1825e 0x2dd60ac8a6296e7 0x11da5bbc1990f81 0x13ec2d24b7988ae) (w 0x2df60a781a496f7 0x1e225bfc18b0345 0xbcc1e94b8185ca 0x16fc2f682329707)))) (q (q (q (w 0x1e24247879c8467 0x2a6c21a89b2970b 0x17340a549b38016 0x125e4a284969537) (w 0x25163c2848f0f31 0x2e1e3c0848f0f1d 0xffa560cac10915 0x150c3b24b898622)) (q (w 0xc4425c4b8b8ec2 0x21ae27d886a971b 0x8525c7c0d104cd 0x6fc4404b91829e) (w 0x2e4e04c82189103 0x1e4a5cac3750a55 0x1dc25cbc7970a86 0x17c2211c6b10846))) (q (q (w 0x6c415845f18b86 0x15c25cdc2451733 0x6c40d14b9d891e 0x17602e81ac973f) (w 0x14e255ec1811579 0xe2c49b4ba18716 0x2e9605f85b49747 0x2e825d3c0d90821)) (q (w 0xc6c4be4ba98a82 0x275e27d89d692fb 0x12f626584bd0999 0x9aa5d5c1df04c9) (w 0x5410c4bad80c2 0x233a5d7c1df145a 0x5640d24bb188ba 0x2adc3dd85629767))))))) (q (q (q (q (q (q (w 0x5b40cf456395ea 0x2ade27f84ce8f77 0x14b254dc5bf1535 0xc2c20a4a45948a) (w 0x2ede04d8218976b 0x27161fd89c50b19 0x22625dcc4a30af9 0x86a5ddc02f0066)) (q (w 0x2efe11e8bbd829e 0x1425e0c0c10d49 0x164c4728bc389f6 0x24f649e84a70aee) (w 0x1da25e2c5590aed 0x32c5e04bc788ae 0x2f2614882649783 0x166a433c4f710cd))) (q (q (w 0x91449e4bcb8522 0x5240bb81a0927b 0x2340408682979b 0x2f461f6867a979f) (w 0xf25e9c3ed0d1d 0xf608481030056 0x1a6a5bfc00316fd 0x20c37a4bd58186)) (q (w 0x12da5e7cbcf0cf2 0x231a5ebc4d10616 0xc043cf4bd98892 0x2f7617f879e97b7) (w 0x23243cf847d1689 0x23444438bdb05ba 0x2f7e1c58449081e 0x2d7a5f0c08d0415)))) (q (q (q (w 0x60443d4be38182 0x2f9e16f801a97cb 0x13d25f4c17d04a9 0x7dc0a34beb868a) (w 0x25c0074bed88da 0x11cc5464bef8126 0x30412b4bf18ae2 0x2fd60db82b497e7)) (q (w 0xb2416382d51231 0x2fe60ef853c97ef 0x26f25fdc4250bed 0xd745bb49bd8502) (w 0x114a5bbc5130a1e 0x233c1ae8bfd8c0a 0x17da5ffc3e507d2 0x191a600c3e507d2))) (q (q (w 0x7e42aa8c0388ba 0x3016153857107ca 0x300628684d51801 0x10a421281f70a41) (w 0x134c44a858b054e 0x10a421288ce980f 0xd741d285209813 0x117460484530b12)) (q (w 0x134c47e8c070502 0x7dc6018552980f 0x303618d84ce9817 0x2d2a5fdc42917f5) (w 0x200c1534c0f8a46 0x1f9e0b687e69823 0x16da609cb030fdd 0x3443f74c15844a))))) (q (q (q (q (w 0x123c0a58476982f 0x16bc2e5814c9833 0x307619884e49837 0x27d260fcaf70fdd) (w 0x1a8a610c3e507d2 0x9b41478895085a 0x16dc60489c09847 0x30964b682a707d2)) (q (w 0xdfa613c9c1054d 0x32c12c4c29873a 0x30b60908c109857 0x200a617c12112a9) (w 0x1c8c617821f0af2 0x2c8e0a98b229863 0x2142619c4ff08be 0x28340e7858b032e))) (q (q (w 0x1afc3ac8735155e 0x30bc110812104ea 0x30c42a08177039f 0x138a618c7230dea) (w 0x9d460844e38b82 0x12d261ac7230242 0x30c43864c3789a6 0x30e609082a69863)) (q (w 0x15f261dc9a908ed 0x30fe10f8c3d894e 0x7fc5f44c41985e 0x170422a85d508ee) (w 0x162c26884e10992 0x1504246822104ea 0x30bc10f85790afa 0x1d643ad8c410ebe)))) (q (q (q (w 0x31063ae84ff0d7e 0x134445685410b15 0x1bd461a8c411042 0x20863ae872304ea) (w 0xa9461ac1a90345 0x42e0858208854b 0x9d4620c2a704ae 0x1bd43b081d10e46)) (q (w 0x17042ea8be89887 0x2abc0908a0d031a 0x175613a86bf0eb2 0x7443918c430442) (w 0x208641086f50ec2 0x28340bc8c070115 0x1d6439a8121039e 0x14ec2a0875b0d7e))) (q (q (w 0x17d461782290442 0x148c25687230dea 0x13440da849a839f 0x126e25d85410b16) (w 0x134c20488a90b15 0xa9224dc49b0ebe 0x9d424d42a58a02 0x73c15288030937)) (q (w 0xdf20e7c8210e46 0x14c42e185490c2a 0x5e406380cb0a5a 0xa9613a8aaf04ae) (w 0xa940bc80c7151d 0x1afc3ac8aaf04ae 0x884152c1d104ea 0x20840e787611886)))))) (q (q (q (w 0x1c3439186f51862 0x95c1008112839f 0x1d5c06582569043 0x2a3e2a08a9c9153) (w 0xe5629f89b70729 0x2b4c3af8a8f0eb9 0x2a3e39b84fb09fe 0x16925f4c12b1269)) (q (w 0x6dc3304a8f951e 0x4b40b182b69863 0x692622c1a50cc2 0x30c46224c4782a6) (w 0x1c3406086a3188b 0xe9a624c5a3039e 0x2a3c2d18c491862 0x51a547c70d039e))) (q (q (w 0x312626988fd17f6 0x1d742a084d30b12 0x13ec27f8ad30ebe 0x1cd45a185a50eb6) (w 0x312e39b86bf0eb2 0x73c62585a31889 0x9f413c827b0d46 0x2fa2547ca8f0e1a)) (q (w 0x5240cf4c459862 0x5dc5e7820d1897 0x3043518255188a 0x1bd43b081d104ae) (w 0x626c70d1862 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220456510832658),(19,954875284208885897),(30,66498447197151379519078544),(40,174),(46,3689637073708653051938),(66,544983387359035417),(69,4132521061064267628578),(80,7896075758342134489233),(81,8781713157805590659276),(87,112434676557185976996888658),(102,1139544311555875029),(111,107214867234971),(113,119859250954395),(114,122060556427459),(117,1115162497297452016671297745023458856212340762),(118,9150404751430072582169),(133,252231819058225179),(145,136905372786914),(163,1819509228529090594),(165,19730448423),(166,19730841639),(189,163831125213227),(190,163834346438699),(195,34760307072608531540148258),(202,1058448728716075162),(231,529896372116492808277625643094),(235,11289668611578937106450),(236,11289920813158069854226),(237,11289920815357093109778),(248,626472924366164548418442690754),(250,563009333223710749),(281,247607352773361936419642425368),(337,67103463572353292891824282),(338,4340745174951844120291105214750772),(348,76473708738656327737770163),(359,999917328065290393),(368,16712007857),(371,12027736550504988753992),(375,126458200129735),(376,117661167575174),(377,126457260597382),(386,1085498367919333552),(393,64079857647624576849592456),(398,128657491853515),(399,119860459298954),(400,128656552321162),(407,130853696299051),(414,9298244511517399384240),(420,9335124487216131956941),(436,16107839632),(437,117112015749264),(439,7121271971550816567440),(446,12470404365078758055954),(447,12470512451469814947858),(448,34457706651298202059554834),(457,1089990970954121427),(458,8966135553199758000274),(459,1089988771796639890),(460,1089990970819895442),(467,8781442908831458222106),(476,995415378108162204),(483,1089974476467519658),(486,1071983720075436198),(490,999917328870326343),(492,8892402629995448893585),(496,891353100192596835057327996998),(512,1085498363892047953),(514,1139516821147566234),(515,133055739748507),(516,68727060914280),(529,9150566931049000927325),(538,1139532216458084546),(539,995415927595483293),(545,138553297944732),(546,133603213631638),(556,194620672491619),(557,194621209362531),(558,123616834470152191827386402),(560,34458075464566542386429970),(561,16242229475),(562,16242262243),(576,1139540462862344349),(579,869298094524833937),(586,2535600816102142132265419658395682),(587,297137347494842340577020051490),(588,1621361844068098120),(589,5050891984291404054067111220748347),(590,4612231017211802509404),(592,136905574113481),(605,136905574195431),(606,1090000867967975594),(622,73148203431966121018425419),(625,277331515939669825596508438562),(626,2515288693821595292415957181939756),(627,13429788193594314162220),(651,8892402630545473134762),(656,297140974714950986839901093940),(659,4612203982967640916019),(678,309521584144435491191459954722),(679,2535600816101810032318700660949026),(681,13724918087124272185396),(682,13724936101522781667380),(683,13724936103172250435636),(689,9335169527061636006076),(697,116006866083914),(705,2332739578841431260239334627360802),(723,213859441066002),(724,563016481592983602),(725,216058464321554),(726,218257487577106),(727,1747451634491162658),(728,282280554242613596177798807570),(729,222655534088210),(730,224854557343762),(731,1842027226665943074),(732,3186967),(735,1769969632628015138),(736,1787984031137497122),(737,1805998429646979106),(738,14499591248083033849922),(739,3187043),(740,1004405532986228875),(741,3186983),(744,3186987),(745,1094498968963268755),(746,529876119657102803751001292850),(748,3350827),(753,869297544366366874),(754,34458075451054643992690706),(756,168779464327186),(757,3350835),(760,1427696060947857442),(761,3350845),(762,15705358563),(763,14942313105852063088706),(764,3187015),(765,2535598340524258100406780315631682),(766,3219821),(767,8966104026352293486731),(768,481941791085092944),(769,3219787),(770,168800160858396484364908356664655144878146),(771,20771621605576233810990805405191962690),(773,73753440677124285508771914),(774,3318099),(775,1094496769671618707),(777,3187027),(779,3318109),(783,2515266406971510306941989988876316),(784,1121529913046376658),(786,124804368777350),(787,80273610948643),(795,80273610948709),(796,76473524199153047258488986),(799,1035908187906162790),(804,1089951383434608754),(805,1080944184179867760),(806,702641815480746012),(810,76473745663678469178458306),(843,5050916750347810714688391974707232),(858,1121529913046393045),(873,30238717460505),(876,8966117539350199099539),(879,1085498367650955449),(880,409875398806396960),(881,1094477525197996179),(885,14757656497436332810258),(975,133605361377478),(976,13429788191944845393964),(977,7583907910),(978,1117024657036886086),(979,8966117539901095518355),(980,6980165699),(981,123617129618057371515715618),(982,6980165667),(983,136354878128230),(984,1035911485300023401),(985,136355549216880),(986,50031738748950),(987,9150566947541339349014),(988,102816283074587),(989,128104850079910),(990,1035947773545725979),(991,139104933011640),(992,247613398103517356856889933858),(993,100617260687510),(994,130857723322563),(995,100615380738099),(996,129205167055014),(997,307042076882518952194087419938),(998,828762948495417479),(999,1080983767806247005),(1000,8855139778499468304443),(1001,65892212958507991952719904),(1002,101167351095319),(1003,999917328065044615),(1004,544997682687975472),(1005,4464621016580431937568),(1006,8965991420966902775942),(1007,544971292731129894),(1008,563016481123033141),(1009,999917328803635350),(1010,1139543212648366288),(1011,8781690634856765464751),(1012,1139547611231568050),(1013,851266649557827642),(1014,136905574195401),(1015,963850593868234838),(1016,132504104665248),(1017,707150362641645626),(1018,981864992377716826),(1019,1134987379708313724),(1020,864771402066083904),(1021,837749804301860922),(1022,98410317701146),(1023,963870386218524806),(1024,819735405792378934),(1025,9150548936445525671993),(1026,1040432131183337622),(1027,136353804632118),(1028,9187347831406638301320),(1029,74957828291419568188260376),(1030,1121496924475826326),(1031,14315123807345938333762),(1032,16711614631),(1033,1139516821147631770),(1034,103366643826827),(1035,8781708627814328426662),(1036,122060220686486),(1037,1062978718233223343),(1038,1085473625686343855),(1039,1139547611231699122),(1040,2213875032562933694490),(1041,1071983717189550255),(1042,139104933011688),(1043,16711614641),(1044,121508719665298),(1045,127005875364010),(1046,1134992872366907451),(1047,562985690770702365),(1048,8486340029205837258813),(1049,8929061886975671803965),(1050,130857387450534),(1051,544997684231585830),(1052,95667310641286),(1053,8191029988944757440598),(1054,1071959527463968907),(1055,999917329071677587),(1056,1085498366040080551),(1057,130854837149862),(1058,130854837215407),(1059,1035930179346415643),(1060,842274297670213779),(1061,986391685037965469),(1062,130853629116465),(1063,30226244885683271100547090),(1064,3689646080907572166674),(1065,9150639008432972570679),(1066,1116976274834137143),(1067,9298244486775166140572),(1068,282280555275775397087943393298),(1069,130300517253180),(1070,563016481593065532),(1071,68727262248989),(1072,1071985919098314891),(1073,1067475172176052429),(1074,544971292731113504),(1075,1139543212648317098),(1076,626464763378944796438863634530),(1077,1085496715363352751),(1078,139102985822269),(1079,1139544862318485724),(1080,1116999922856960055),(1081,517967838720778295),(1082,8191340775256492564627),(1083,73450951463264434129682626),(1084,8191345281055680061587),(1085,15973343402),(1086,517946946456313882),(1087,1103514963975757970),(1088,132504104698039),(1089,130853629116561),(1090,1085498366039531625),(1091,122060489121946),(1092,8929066404872709161106),(1093,1121530454546858054),(1094,136904768495769),(1095,1139544860908855483),(1096,130304007086160),(1097,905332938857906342),(1098,563012083009683516),(1099,9150449786876590481433),(1100,1094495120404332698),(1101,563012083009585200),(1102,1071953480082743435),(1103,132507124990160),(1104,100615380688935),(1105,1040432681274515591),(1106,8634112159971199967296),(1107,544997684231667760),(1108,8043744233740648800306),(1109,16711614569),(1110,2040052),(1111,12282380438),(1112,684627416971264024),(1113,828750302635278481),(1114,16040878255),(1115,30225580726326077036003362),(1116,136355885326525),(1117,12953551008),(1118,1049455275437293762),(1119,1094477526070509718),(1120,1094477526070542490),(1121,139104060407869),(1122,16712106185),(1123,1094496769940316310),(1124,133605831188693),(1125,8966135555399117086874),(1126,73449401725068866288173190),(1127,15052993570294320398402),(1128,999919527894032538),(1129,47830903504921),(1130,1094498968359362743),(1131,68725584314442),(1132,30226503176130749723328530),(1133,8634076146574324023500),(1134,562985691307573277),(1135,1116972981198831736),(1136,76171514199766513923891408),(1137,34760565358550211042435099),(1138,1085498367919587521),(1139,563012083009732682),(1140,9187564047074940551344),(1141,869298094524833945),(1142,30226503189645946920697890),(1143,134698563764284),(1144,58830046847005),(1145,32437740740630),(1146,7933050323380293140618),(1147,68725584248858),(1148,213858904277035),(1149,1099011914909311159),(1150,62129655570505),(1151,16712098005),(1152,1071984819922813126),(1153,130857387704518),(1154,118211594469399),(1155,16712007873),(1156,16712081601),(1157,3689610052110553276450),(1158,7584186472),(1159,8486502191235264479426),(1160,7453250304037310570635),(1161,1139516820946133145),(1162,106115221422225),(1163,968389381893390362),(1164,9298276039463033012434),(1165,76473450479736795956920521),(1166,111608014364759),(1167,1094478076094898330),(1168,127005875183766),(1169,12282175623),(1170,869297544769020057),(1171,544997684231815238),(1172,1643868843061641250),(1173,9003105606931707560027),(1174,5132051340522759500811255714250940),(1175,522480785875066962),(1176,15905726568),(1177,414381199000559645),(1178,106114684551321),(1179,122060220809351),(1180,128106058088608),(1181,16175161566),(1182,139104932995265),(1183,109413756493959),(1184,16711999671),(1185,100617193570454),(1186,9150675058121249792105),(1187,116009685147786),(1188,1121497469198024774),(1189,47832447057946),(1190,106115154460838),(1191,950360688727310483),(1192,15772475614),(1193,62129319895114),(1194,562985691509096480),(1195,1139547611231781084),(1196,828746454143238177),(1197,6973711533054328791094),(1198,846779545692643467),(1199,136902151176352),(1200,1842008535437951003),(1201,16980582643),(1202,9335146994218279608473),(1203,7674566194725924208775),(1204,68725584298016),(1205,7584055325),(1206,563016478237302816),(1207,50583642390587),(1208,14831714336),(1209,563000535318700064),(1210,2515288693821595292415957181939761),(1211,1824007881293578267),(1212,13429788193594314203180),(1213,10402136086),(1214,8670969634171383144587),(1215,91816201085026),(1216,47832514355250),(1217,1121502421899804825),(1218,132506990764240),(1219,1049439878985752726),(1220,73148203431966121018425546),(1221,8929224050653896802502),(1222,873796744135131270),(1223,101167352135815),(1224,136905573802167),(1225,116560246309013),(1226,1053922586415644778),(1227,80274013634694),(1228,409875400350056518),(1229,9298244511517399187660),(1230,837771247530205330),(1231,37783396497502685851615297),(1232,292766415130460189),(1233,58830046847058),(1234,8892402621749313249456),(1235,20771540473460427820889873791190507554),(1236,2454431560583041301546289728946210),(1237,14161469587),(1238,981878737481195666),(1239,65893393987040003142942866),(1240,8633918497494601515146),(1241,76473524208164645364777099),(1242,1139543212849496269),(1243,133605831123122),(1244,16175128798),(1245,292766414593589277),(1246,15089999657227778498594),(1247,986391685037899933),(1248,563016480049299513),(1249,8781717661405284794543),(1250,73448811145479500027363354),(1251,1094501715594895510),(1252,97311141625888),(1253,1139540462862295197),(1254,1139540462862344379),(1255,68724846075936),(1256,999920078253408339),(1257,72846562340433964538658991),(1258,122105677195633905359003682),(1259,132502896590993),(1260,842273746773524627),(1261,1058449279075868826),(1262,8781704123664878059658),(1263,10133700634),(1264,122060220710935),(1265,103908211359776),(1266,134697892724818),(1267,1121502422705299632),(1268,247615514129584100224228671511),(1269,2271899778577775247328590166507564),(1270,2271899778577775247328590166507581),(1271,68727060889677),(1272,1085498363825406097),(1273,968376736504135827),(1274,309519165997517732023196090402),(1275,563012083009781840),(1276,16980582613),(1277,9335151511563212128460),(1278,1071984270166999215),(1279,122060219768855),(1280,8781708649257623699594),(1281,85217990074400),(1282,999920078253408331),(1283,122060220317779),(1284,16711614581),(1285,1121465032866496569),(1286,562985691509030944),(1287,517946396499173398),(1288,136904768495799),(1289,869298094457725081),(1290,9335169527061367455956),(1291,563016481593196636),(1292,563013732679901276),(1293,106113610752145),(1294,116005658132571),(1295,901257829432717505183217172523),(1296,6241755206),(1297,70730351792736861997449354),(1298,1085473625686147217),(1299,1094478076094660755),(1300,1139532215182966941),(1301,58830046847056),(1302,1094477526137757862),(1303,130307833028746),(1304,16711999641),(1305,601707171482019217629267410998),(1306,127005405601962),(1307,869298093987963025),(1308,90069585792303233000374315),(1309,103366643761299),(1310,102158511920029105136517204),(1311,110016861793428818826592332),(1312,1085496717980950733),(1313,15973703895),(1314,9187523484983694737458),(1315,130853629149223),(1316,12175328519692197920838),(1317,118210788769875),(1318,136904767873081),(1319,58830449516621),(1320,14026506272),(1321,3911160132179417456674),(1322,1040453574143393993),(1323,7584055328),(1324,76472749431397802879500442),(1325,2150183033198864495656684560629826),(1326,138555177189588),(1327,999917328266346631),(1328,68724845707293),(1329,8929061901822569136274),(1330,8191322751511597211786),(1331,1135044011537342665),(1332,16712106041),(1333,101709188038688),(1334,6899906535768877908119),(1335,8966135548799832473746),(1336,63227757641747),(1337,563013732276863021),(1338,999919528229126291),(1339,96218677297201),(1340,9335119983615564906690),(1341,563013182588420181),(1342,2039925),(1343,1094498968963571890),(1344,73450582456316567458594962),(1345,8929066404873044705419),(1346,132502963740842),(1347,1040432681274695830),(1348,8523364152535621886146),(1349,9335151499467107565724),(1350,517946396499173414),(1351,601703543487052744682235732054),(1352,134706416558269),(1353,563016481593163832),(1354,806213060897169490),(1355,8781690634855624401031),(1356,1089992620221554834),(1357,3689592037712043761698),(1358,563013732679901244),(1359,8929205975224974860378),(1360,522480785875066930),(1361,9298240007917839073450),(1362,15772115115),(1363,1958123),(1364,1925342),(1365,119856968712225),(1366,1080966175620202523),(1367,562985691509047338),(1368,297269464196800530),(1369,1089968428347703360),(1370,1071957328373563527),(1371,1058470170803429546),(1372,824256600088977543),(1373,1135043461848514738),(1374,129205167063215),(1375,1085464278964977830),(1376,8781690634858845749382),(1377,1035945574924869696),(1378,1099011912359174291),(1379,130854300278954),(1380,76473561178222231981219978),(1381,130854300287151),(1382,15973425327),(1383,12416573610),(1384,138548934844507),(1385,9003105614084372316335),(1386,136349912072220),(1387,136354072821850),(1388,837755298839748666),(1389,1139543212648366256),(1390,58829979648070),(1391,1094496769671348371),(1392,8634076146023963771018),(1393,968374537145409671),(1394,8670987648018593210506),(1395,138553096110173),(1396,8929278042715825545322),(1397,16175194339),(1398,1139547611231781052),(1399,8486321992267675230262),(1400,6493974575657780330632),(1401,30226503189645946853589026),(1402,1139544862251368636),(1403,130853696299143),(1404,8781708649256550097071),(1405,1058448728514551943),(1406,1071985916481314991),(1407,136902151110816),(1408,8191322758107861549202),(1409,1071983716719779975),(1410,851283146326827183),(1411,96218677125255),(1412,1071953480082710663),(1413,552179897212756986745675104394),(1414,9335115465721481019580),(1415,8670969634721742692491),(1416,544997684567400496),(1417,134705611301043),(1418,7416311777694326096017),(1419,1139531114798727325),(1420,1139516821147680944),(1421,1139547607875936432),(1422,58830046847002),(1423,8892285521561663324305),(1424,599232500440088165886258208968),(1425,1121527164602957999),(1426,1071983720075223206),(1427,130857387704495),(1428,120410953367702),(1429,139104060145757),(1430,15053101674829869383732),(1431,35737819283481),(1432,517972787932479526),(1433,16644243543),(1434,14362542201),(1435,106115154436256),(1436,133055068455091),(1437,134704335896755),(1438,16644751512),(1439,1135035757280059467),(1440,999917325179338899),(1441,15503966383),(1442,8597218688323167076546),(1443,128653061865559),(1444,133051108442199),(1445,1089973376754573478),(1446,96768768655403),(1447,15772401839),(1448,968375085693083783),(1449,1071985915743035531),(1450,130301792723082),(1451,76472675504782428916056208),(1452,130857521512623),(1453,15973818543),(1454,9298280541963954241712),(1455,30238516133913),(1456,9187478466036227449016),(1457,127557711626392),(1458,128658095595687),(1459,58639839069350577686372486),(1460,131953609809974),(1461,12886081569),(1462,12953264273),(1463,131406069645462),(1464,129204428857483),(1465,9150688559029829476539),(1466,73146875099735434166681735),(1467,18777455058674114434406745161263874082),(1468,517972787999858726),(1469,16175055023),(1470,130854166069423),(1471,8781704123664945242247),(1472,1135033558256771143),(1473,8486502191234592981126),(1474,9298276032309361516649),(1475,9150639029324163661929),(1476,58829979664410),(1477,9298249001915302977622),(1478,58830449500202),(1479,846779546229514387),(1480,828762948696924310),(1481,968375087236792473),(1482,522480785270988887),(1483,9298249016208954138736),(1484,106115490054319),(1485,136902151209135),(1486,544999334170386488),(1487,130854837149866),(1488,1099011914909573335),(1489,1094496769940316295),(1490,1842008533760188443),(1491,8191345281055143190685),(1492,1094498968963571829),(1493,1094478076094898346),(1494,842270998262898835),(1495,1094477526137757831),(1496,18777373889419200718953653516160606242),(1497,1071957328440713351),(1498,999919527893614667),(1499,968375087236792467),(1500,16711999672),(1501,1094495120404078731),(1502,101167352111254),(1503,100617059246230),(1504,119857236893723),(1505,1974511),(1506,1139547611231748280),(1507,8486484121854260568154),(1508,1139516821147631786),(1509,1139544861982597307),(1510,1071953480081825831),(1511,117659959230487),(1512,102264782921786),(1513,133051108499570),(1514,837755298705260571),(1515,130305751867434),(1516,133605361377430),(1517,1094502817254269129),(1518,1094495120404390089),(1519,1094502817254269082),(1520,47832514355238),(1521,32439284244505),(1522,130857655820463),(1523,747680010643497031),(1524,106114684526745),(1525,138554573168781),(1526,1819518574713471010),(1527,968380582781444234),(1528,299616552599045912916256030775),(1529,32989308665885),(1530,869298093920878737),(1531,138555110088899),(1532,1099011913835569335),(1533,14942425704639981224002),(1534,168800160858396484364908316130058938368032),(1535,8275530163993799792220036462559264),(1536,1002768005996647468200628977730),(1537,112736502093620529255030818),(1538,168800160878696225431341351199923467730976),(1539,1393959929388077113979010576061790075650064416),(1540,15053106169082238533698),(1541,19940793260981850140194676532354359330),(1542,8781708649257690808459),(1543,837770698042949747),(1544,614082944101267425730824208416),(1545,589329282061922948985994166358),(1546,123617129618052973334986786),(1547,64684431138816591129526358),(1548,10847230513025448165430),(1549,3763586179589741010978),(1550,2515288693821595332952751874785324),(1551,71938982266263735066771542),(1552,37783396483989685127249954),(1553,529896674458650665234094448726),(1554,2535600812171546618370355108266016),(1555,4612231004564197179424),(1556,1522279351986053138),(1557,50031806079018),(1558,74961296887361746305032252),(1559,68723839295544),(1560,963876435009069142),(1561,1121529913650503855),(1562,130853629149233),(1563,563012083009732650),(1564,4362567736),(1565,20106662767097666646072554816033570850),(1566,16712081592),(1567,16712081465),(1568,2398346977999235506226),(1569,599227663629842883873920737336),(1570,7896075754493575372886),(1571,130857387294895),(1572,20771479611374825089574032680566489122),(1573,96768768688167),(1574,599227663666754417761903624252)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576200,get4 s2576200 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576200 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xac4627c21f0411 0x1a8c6228bcf1862 0x744626826d04fa 0x2a3c38686f50ec2) (w 0x311434141cf839e 0x2a3e08d811f0d46 0x6ba626c0c70b4d 0x126c2ef875b180e)) (q (w 0x8a411085d50b82 0x2abc61c818d1006 0x1afc3ac8735141a 0x148c39182750dea) (w 0x48438681cf038a 0xa942ea449b8e46 0x126c3b08c430442 0x1c8c0e781c50dea))) (q (q (w 0x9f45f942a58e1a 0x17560db8a368937 0x6dc0968c4f056d 0x31145e786610dea) (w 0x73c0e2849b0d46 0xfea0e7c2a50e1a 0x4a433042a590b2 0x301e0d98660946f)) (q (w 0x73c3b289571821 0x2d645e24c438e46 0x2b4c6088c4f8492 0x9b439b8c430b26) (w 0x1c8c60381cf0eca 0x2b4c06583a69887 0x310c21c85950eae 0x1d94386873704da)))) (q (q (q (w 0x292621cc07039e 0x2dfc05c80bb00e2 0x13a416e8acd0052 0x16742cf855d09de) (w 0x1cdc0e7876509f6 0x2946528851e8053 0xa420b81a502ce 0x2e743ad402989f6)) (q (w 0x117c1e64c518a02 0x2e741e6c75b02a6 0x314e39b84ed05ba 0x59408287ff0171) (w 0x2b340d2834516fe 0x1d8c2ae8c5309e2 0x1d7c2cf85410ab2 0x31440e787650b3a))) (q (q (w 0x15042ac87631006 0x1d7c0e787650b3a 0x9bc1ae8bb0868b 0x219461c845307ca) (w 0x1cd457687631006 0x1c8c37a86bf0eb2 0x21942478c048fff 0x13c43b18803079a)) (q (w 0x1ffc2c88ad3189e 0x105c514843d05ea 0x310c014875f068a 0x1afc3ac8a37180e) (w 0x1d9437a870d0e6e 0xa62918723039e 0xa435181a91375 0x10d21a2c70d0e46))))) (q (q (q (q (w 0x3041d343cd860a 0x1c8c35182730fff 0x22d440f8c2c946f 0x1c8c3518273146e) (w 0x1c3401481cf0eca 0x278c3914029868a 0x278e2ac8b3c868b 0x167421c87b50ead)) (q (w 0x1d94386834513c6 0x1a0c1138bcf039e 0x6921a2c6f50e46 0xa41a249e396ca) (w 0xd145f186a2868b 0x1bd438680290d06 0xd1620f89328053 0x16ba51bc3a10aad))) (q (q (w 0x21c2d34aed8b96 0x1f7a616c7b516cb 0x9bc13881d11836 0x310e0c688509837) (w 0x95c11080c704aa 0x1d6439a82a91882 0x1c8c3b081d10d7e 0x306a627c70d0dea)) (q (w 0x1d643b1880317e2 0x74429687230d7e 0x30f25f8c6f50ec2 0x22ac4864c1b8492) (w 0x13441248c1b0ebe 0x16742a0859f17e2 0x1c340e7876504da 0x31025f8c029189e)))) (q (q (q (w 0x1c8c37a870d1006 0x1d946278963038a 0x2d5261ec1cf17e2 0x17c08181070252) (w 0x2cec537800900ce 0x79c2ce859f0a6a 0x30f413682730d46 0x73c3b2870d17e2)) (q (w 0xa43b04b3b8e46 0x1bd438681c503a2 0x2f3c11382088053 0x1c8c37a8b3b0d06) (w 0x10e44544b3b8052 0x22a45f986a29153 0x1cd461685ae9153 0x10e43ab86bf0eb2))) (q (q (w 0x9c4139826f0d46 0x2cec39186f51152 0x73c3b2870d0052 0x278a014c7230242) (w 0x30c401448a98b46 0x2d5627d8acc9677 0xad45f8c12d0cc1 0xa40e78765052a)) (q (w 0x13ec1d3870c985b 0x30f6136870d0182 0x15c23ffc26d0ffd 0x109c0e881c70aaa) (w 0x114c41082570c8a 0x1d74247835b1802 0x1ffc28084ff0eb6 0x1d6439a8c3d0ebe)))))) (q (q (q (q (q (w 0x1a8c06087630dea 0xa459d8a8f185a 0x1916136870d039e 0x2cf23ffc12f0cc1) (w 0x30f61588c2d8486 0x191659d86450052 0x1a0a59dc7ff15fd 0x30c437a8b3b17c6)) (q (w 0x1d9414a86a30c8a 0x73e3868029039e 0x1a8a59dc41f08a5 0x91c5e78bf111e6) (w 0x30c40e782b50562 0xa4322870d151e 0x73e255857e8053 0x1262014c0290db5))) (q (q (w 0xbe623b847b05f2 0x12662968a370a61 0x51c22c85470a59 0x10d42ce457f8c52) (w 0x28de03581e48c8b 0x13a4547c4f70a39 0x16dc1d28b2c97e3 0x107406589c4965b)) (q (w 0x1c3461787649883 0x1d740d58c48985f 0x1d6c27d84ff0ebe 0x28344e08b430b4a) (w 0x9d435f87590e6a 0x4843b1870d045e 0x31c2f581d89383 0xfa41d38aaf1812)))) (q (q (q (w 0x283461281a9031a 0x168c13a8121184e 0x1afc3ac87351382 0x1d8c117870d03fa) (w 0x30bc36d80290a46 0xfa460443a78eca 0x28342c581970b6e 0x1cd4090827510ba)) (q (w 0x1d8c38686bf0eb2 0x8bc1d38b8b0ec2 0xe9e3b28763185e 0x270606587fd1881) (w 0x14325c5c31112dd 0xa9c10f8c259156 0x1d7c3ae835b09a6 0x9d42d284fb09fe))) (q (q (w 0x4841d3870d0eca 0x31260dd851c9883 0x313e1d38c3f185d 0x31462e2861d07dd) (w 0x1cdc5b8814f1615 0x1d946208a0d0352 0x30bc10f870d0242 0x134c6124b0b8052)) (q (w 0x1d7c1ad8b0b0eba 0x1d94617821f189e 0xd8458f43a7874e 0xe9e1d386da9617) (w 0x96412a805708c1 0x2c7e13a89c888c3 0x30da612cb090fdd 0xe9c3914c2f88ae))))) (q (q (q (q (w 0x1f563ea8256874f 0x2d2a620c1b516f9 0x31040144c4f829e 0x56c2fa4c538ebe) (w 0xc145864c55834a 0x8fc0144c578a3a 0x316e0da875e98b3 0x2ffa602cc050555)) (q (w 0x31760d5826f0b6e 0x317e014823d1679 0x3062630c0910fdd 0x115c0d5826f15da) (w 0x123c60282ab054e 0x7f435f87590eb6 0x2bb638687630052 0x9bc588835d0f95))) (q (q (w 0x1d6415487db04e2 0x1f2e256870d0d7e 0x2ffa62ecc5d1871 0x1cd462e822f08ba) (w 0x1d8c25686bf0eb2 0x1c343ad87cb0eb6 0xd6c3ed47cb8ec6 0x1f2c5ffc8230352)) (q (w 0x16043b180290db6 0xd7c1f28b768f97 0x2dde24782a90fb6 0x306422b832f08c1) (w 0x6ac15085bf0b9a 0x1b6c0fe86bf0eb2 0x2ddc386822f0052 0x1d6c576822f180e)))) (q (q (q (w 0x160435f87590e6a 0x13c2197c7630db6 0x9b42ce859b087a 0x6a44dd82a90d46) (w 0x85c3f384650a6a 0x56c282870d1046 0x1f2c3ae832f0052 0x314c1d3872318be)) (q (w 0x313c014432f8db6 0xcbc230cc590f7e 0x1552197c3a70db6 0x139a2aac571074a) (w 0xca4273459b9252 0x1f9e22b84b88f97 0xcbe3918121065d 0x2752494c4ff0db5))) (q (q (w 0x123c154822f1802 0x1d7c3ad8aed06b6 0x1cd436d84fb0a02 0x27563b186bf0eb2) (w 0x2bb41ad82a10fb5 0x1b6c27d85010ebe 0x1d742c089d50ec6 0xcbc39184611252)) (q (w 0x1c8c09086db074e 0xe9e1718474865f 0x1b6a230c4171409 0x8dc197492989f6) (w 0x275619789150052 0x76a502c2290d31 0x10743b841db8bd2 0x5fc4ae45e98f3a))))))) (q (q (q (q (q (q (w 0x2bb652b879492bb 0x33e2d685bd019d 0xf022d6c4a70dfd 0x1422dec2bb057e) (w 0x6a40a48b77834a 0x4f402b81da9803 0xa2e2f8828a83b7 0x10742c645f183de)) (q (w 0x314e11085ae9833 0x15f262cc1b315ed 0x275a62ec2dd0956 0xf743374c5f8302) (w 0x31961ad866a98c7 0x99a633c4a30911 0x11a078c0fb01e2 0x3b433c4c698666))) (q (q (w 0x225c33e40ed90aa 0x6cc5be485590aa 0x53c4a181a4912f 0x8c12480b698d7) (w 0xeee1dd83fa98db 0x19a2637cb65101d 0x44a638c66b09d2 0xd7442743bb8776)) (q (w 0x167c201826698e7 0x31de632845298eb 0x31e633782290cad 0x147a63dc229054d) (w 0x13045174c7d8952 0x107433140338066 0xecc4c944c18ce2 0x1ab41438796945f)))) (q (q (q (w 0x1ab4061876c98ff 0x320e2d386349903 0x187a642c2f307a1 0x109c4674c878ece) (w 0x268c3a14c898856 0x86a645c2bf0e72 0x168c11e81c11082 0x323606583ba9083)) (q (w 0x16242c6832d13d9 0xb24161848293db 0x114c0648c728907 0x31ce1eb83db0776) (w 0x106c229832507f9 0x305e06a8c16991f 0x3246001800501c1 0x1bb2649c9bd1811))) (q (q (w 0xe40804c958196 0x1efc0b38b4a992f 0x25846044c998afa 0x22ce11e88b29937) (w 0x202a64ec5bb011d 0x7745c74c9f83da 0x32860fb858a971f 0x144a651c0370089)) (q (w 0x168c5004ca586b6 0xff40c383fa9403 0x168c27583d8830f 0x329e172847a87b3) (w 0x26ea502ca050d61 0xdd429849bb824a 0x1ce43e04ca983a2 0x1f02655c7670d82))))) (q (q (q (q (w 0x32b636487790e8e 0x32be3c8841d0ed5 0x28de29c8a370a75 0x104a658c9f918b9) (w 0x213a659c30b082e 0x14d42bb4cb586e2 0x32e608d869c996f 0x23c265dc41f0d39)) (q (w 0x3543fc4cbd883e 0x330665e869a997f 0x1e443c5893d0f1d 0x33161218b189987) (w 0x1e043c58b9d0f1d 0x1c5c5ce871a998f 0x46c3284cc98e26 0x332e2ac8af48ca3))) (q (q (w 0xc4e04c83131725 0xad2666c11b11e5 0x2440074ccf8256 0x19f24c7c219131e) (w 0x19ca668c121023e 0x4c2669c11f0236 0x335615982b10386 0x1c6a66bc2e50f05)) (q (w 0xfb43274cd987da 0xfb43ce4cdb8cde 0x336433d4cdd8d26 0x2cf42248ad699b3) (w 0x338621686b099bf 0x338e3cb842d0d59 0x1d92672c41d19b9 0x1e72673c69307be)))) (q (q (q (w 0x4b457f4ce199c2 0x4b415b4aff837a 0x1eca675c1bd19d3 0x193a676c45306b6) (w 0x8dc3f84cef823e 0x28960968a248fe3 0x2752243c295090d 0x10744d149d5825a)) (q (w 0x1c74065877299e3 0x33646668ad499e7 0x33de19d843e99eb 0x33e604d809d0c49) (w 0xd741af83e7119d 0xa3c09682ae99f7 0x2b6656c870e99fb 0x26ac11b8baf001d))) (q (q (w 0x140c26188d5058e 0x2eac0ef8267005e 0x58410d44c38522 0x127c19e49ab9632) (w 0x5941894cff837e 0x2641e7821b070a 0x19ac2698b108627 0x340e3388d018cd2)) (q (w 0x1e4c3c58b971541 0x2ba62698ae89a0b 0x1e04683c5431539 0x34263c187890f0a) (w 0x342e47987b50d49 0x1212434c45710d1 0x10b424e448582da 0x343e09789149a1b)))))) (q (q (q (q (q (w 0x1982688cc630cc1 0x4ac1574d1387ba 0xf7c3af42af851e 0x22543b64d158d1a) (w 0x2d1e5a3875c9a2f 0x2fb25d1c4491745 0x27541974bed8272 0x34662d18c6a93ab)) (q (w 0x208a5d9c5a31765 0x168c0d248238a02 0x125e23484969a37 0x27aa485c13b1215) (w 0x11ac27149eb88d6 0x30762358c1c89c7 0x321a64cc23f1931 0x11ac2cd4c878e72))) (q (q (w 0xa8e44382a28b37 0x1a5a45bc13d116d 0xb641b5469789f2 0x1e54682878286d7) (w 0xeac16d8a229a0b 0xf3a1cbcae1072e 0x8dc4d54407880e 0x86459c83ce9357)) (q (w 0x26fe14789be9447 0x1cd259cc11711e5 0x3143b445bd8b7a 0x6c40284d1d8d52) (w 0x85c12e819e9a3f 0x169428080509a43 0x53c27f88169a47 0x1c361ee870c9a4b)))) (q (q (q (w 0x15c2375c0010dd5 0x6045514d27934e 0x295a695c4ff1a53 0x2112696c79519c2) (w 0x13fc2644d2f89f6 0x34ce45a8aba9a63 0x34d62d281df00a2 0x34de02881b71a21)) (q (w 0x2cf269cc12d0cdd 0x34de69b82b10472 0x344a69dc3dd0ec9 0x338444a4d13825e) (w 0x344c3ce87950f1e 0x34dc1368b3d0256 0xada670c051169e 0x2cf411c8d138362))) (q (q (w 0xcf2670c05119c2 0x34de27d8b5996b2 0x338449d80510372 0x25fe4bf821699c3) (w 0x348269ec2c30795 0x1440d882b1029e 0xf5423c4d21846e 0x7ac0a4821300d6)) (q (w 0x53c10b41eb9696 0x34fe24781eb07ab 0x85c1cf81491875 0x115c0e281cd0a56) (w 0x21742c584d909b6 0x2e5c3c58d050e2e 0x34fc3c986c90e8e 0x25fa61dc26d1a12))))) (q (q (q (q (w 0x1e245c2845703d6 0x7ae3cd87970f22 0x11dc4bfc4910f81 0x293c0bc8b4b0292) (w 0x163c25a854b0a92 0x1e3c26984570b16 0x1df43ca87870e36 0x30ec3cc86cd0e9e)) (q (w 0x144158826d03d6 0x8dc68f8ce11a42 0x9b4573889483d7 0x2d2c09684c09697) (w 0x15045d0826d112a 0xadc158826d0b16 0x33842698b110352 0x30ee0db86709697))) (q (q (w 0x34265c981c517e5 0x2ce659c80c10fa9 0x3372684cd090d26 0x9b468486b30256) (w 0x1c7461d82b70562 0x6a40db8d009877 0x126e0e2849a9a03 0x2ce659c868b1726)) (q (w 0x2ce4355812d0cd1 0x340415b82b104da 0x14461d8b4b0e2a 0x7ac69085f519c2) (w 0x2e8420e87689673 0x9b444a858b0a82 0x1e042698d1f0562 0x17d46708b390f12)))) (q (q (q (w 0x6dc3354b3983d6 0x4bc6324b4b80a2 0x1e5c21687b308a6 0x19aa61dc6ad022a) (w 0x2d2c15b8c3b025a 0xfb43454b399672 0x2ce611b8b389697 0x7d42c58ba90845)) (q (w 0x1420fac6b104fa 0x7d411b8d391a26 0x1e3c269871b19c2 0x7ac59c879d0f2a) (w 0x7ae5548d210bea 0x102a0fac9f5134d 0x348c0f544238716 0x295652a82dc83d7))) (q (q (w 0x7ac59ccb7b00a1 0x2ea611b8c4e83d7 0x349261dc2910ac5 0x7ac0288c3b0362) (w 0x2eac0ce894c9877 0x220461d85a503be 0x7ae0f5829100a2 0x253659e812f1a21)) (q (w 0x30ee3ca83dd0ebd 0x2cda386c70d0e35 0x20da4a6c051129a 0x86c670c2df0292) (w 0x340604c823907a6 0x7ae0f58ba900a1 0xb7c29888a108f5 0x22861e783d306da)))))))) (q (q (q (q (q (q (q (w 0x135c2fb85e10359 0xd6c486851309aa 0x34043d4868b0d0e 0xa7c1f683e507d2) (w 0xc4a2f0c48f169e 0xc4e3d782390256 0x2f6c18181b102e9 0xf3c107821305e6)) (q (w 0xe2c53f8ba30f3e 0x2cec69c86b097b7 0x4542f0877106b6 0x17d40f5831317b6) (w 0x7ae028894d169e 0x1ecc04c82391779 0x8e40f58b368473 0x2de20f5c051129a))) (q (q (w 0x34bc02842398292 0xaca0f5c1eb0627 0x7aa159c291046e 0x7745db45e19a46) (w 0x2cde16f8926929b 0x199a5edc2c71a79 0x115c4504d019a06 0x34265dd81a29a07)) (q (w 0x1ecc347848f1525 0x34461f687af19ba 0x349638381270cf5 0x22fa697c1df1a65) (w 0x134c4d347c38f86 0x1ea43d686870d16 0xf943d78cdd0f66 0x34442b7856d07da)))) (q (q (q (w 0x11724d3cd351552 0x233c2278a0d12da 0x19f413a89ef0a9e 0x1ec434386750cfe) (w 0xfa466c8cdd0f66 0x17844d383ed07ca 0x19fe04c883a8a9f 0x123c2a184d31a4d)) (q (w 0x1ca4399872f0e56 0x269e38f87270d76 0x1d2c3c28bb11621 0x150c57489ef0d96) (w 0xfa41f2846d0ad6 0x267e269899e95d3 0x2c463ad875d091e 0x267e4a2899f0f19))) (q (q (w 0x331c22e8c090939 0x7145c9821f0556 0x14bc09f82c108ce 0xf3c1b6899f0a56) (w 0x25b45748b110132 0x340a4cfc3e907ba 0x1e6c69d87910132 0x2d3c4d3899f0f12)) (q (w 0x269a4cfc3e50bc2 0x267c5a783e50242 0xdb4497499f8bc2 0x2d3c04c83cf0f16) (w 0x1e0c5cb87931876 0x24be2a78051133e 0x1ac531499f9a6a 0x33c439549a7843a))))) (q (q (q (q (w 0x29aa574c7330e4a 0x524467821b08ba 0x11d441b89ef08ce 0x25b424787a90f5a) (w 0x9d420e889494d7 0x2c4638987690f02 0xf94588812114d5 0x2641e982df07d2)) (q (w 0x29ae2f083dd065e 0x1e443b9835b15b9 0x1445a78ae914d6 0xe2c1e982df06da) (w 0xf741978099079e 0x17842a7899f125e 0x2ba6257847494d7 0x235c60c856b0b1e))) (q (q (w 0x10740288b4f0f16 0x1e0c38b876d04ea 0xb7c535872d0f2e 0xf3c1e9836d0716) (w 0x24bc1ee832f0132 0x153e2f0854f133e 0xa4c4ae8b8f0ff1 0x53c5678a2c925f)) (q (w 0x34465f499f82fe 0x3a535c11b0d3a 0x3182588c26703ba 0x9b461c4b8f8132) (w 0x1c4c3da87689727 0x1c409480b098c3 0x143425786048163 0x123c1ff83fb089a)))) (q (q (q (w 0xcba65fc3e907ca 0x1a4678c3dd079e 0x2e3c4584d1180c2 0x27240cf4d2780c2) (w 0x1c944e885309a67 0x115c2298417083e 0x53c3e4872b06b6 0x714394869d0e5e)) (q (w 0x34d60bf826b03be 0x295a69cc213033d 0x1d5c3518d3d883e 0xa9c10f8bbc9a7f) (w 0x5fc15481a91a72 0x9ac13682931a6a 0x34d62f0817f04d2 0xdb41e98cbf166d))) (q (q (w 0x1f41ee8cf1065e 0x1c9c38f87b50196 0x33845314b378e0e 0x2645ec8d3987a6) (w 0xf741f6832f0cfa 0x16043948b370e4a 0x26467a4d418012 0x1ed456b4cf580fa)) (q (w 0x350e03e809919b2 0x30122aacc030aa9 0x298c10d8523043e 0x20dc493814908ce) (w 0x95a531c48f0f5a 0x1f6c029845d04de 0x203c467844d0b4e 0x31840658c8f07f6)))))) (q (q (q (q (q (w 0x1cfc3ba87130ed2 0xdb416f8a630d8a 0xcbc6a18cf107a6 0x17841ee83e507d2) (w 0x115c4714c038012 0xdb41c5868b0d1e 0x1044207830b0636 0x33d466c84390226)) (q (w 0x298a602c07d0132 0x3014531c3d305be 0xcbc1f680090b02 0x1e8a630c5e107ba) (w 0xf4c16f8a5708c2 0xcbc63087af0132 0x35042c08c0307ba 0x3032230cd350bc2))) (q (q (w 0x153a606c4ff0306 0x1daa230c05108c2 0x32fc3e488bf153e 0x20dc493814908ce) (w 0xf3c1e9836d05be 0x1ea41ee89df1a7e 0x34f43b44837891e 0x35406e88370d52)) (q (w 0x34e241bc0bd0b02 0xf74678832f0716 0x2cdc089872500fa 0x298a54fc0090e52) (w 0x298e1ee832f13be 0x20c464487ab1871 0x1f6c06b81ab0d52 0x1cfc3628c0308a6)))) (q (q (q (w 0x2f454f8a630eea 0xd6c1f485e10012 0x1442a78581106e 0xe1429e446188c2) (w 0xf744f987228f57 0x2e42418c7f9029e 0x2e3c13682a7043e 0x1cdc34181dd1622)) (q (w 0x253400748378fde 0x2c4413682a7043e 0xf741f6883717b6 0x269a418c5e11062) (w 0x183c67883d319c2 0x19fc45848378136 0xf741f6832f106e 0x33c40a789a68cff))) (q (q (w 0xcbc04c88378c1e 0x19fc31f83dd0f5e 0x118402885e11062 0x6040ee826a8cff) (w 0x22c65ed800e9063 0xf741f68d271075 0x269e65d87249077 0x44c40785b9011d)) (q (w 0xf3c3ab8759191e 0xf741f683e507d2 0x16e60fe848f0f52 0x16924f9c3dd0eb5) (w 0x36c2dc89f316de 0x1a4030804f017a 0x16e633f84611076 0x16e433f8d111075))))) (q (q (q (q (w 0x32e2230c5e108c2 0x48449745b98242 0x10e4207467f8b72 0x24be1ee832e9077) (w 0x6a402487e305e5 0x26422883d30a26 0x334433f848f125e 0x4545b585b9006e)) (q (w 0x27ce09087288cff 0x4843fc467f8cfe 0x2c4233fc67f14c7 0x20dc4974a9f8526) (w 0x2a7c2f08cd10122 0x19fc00680090b72 0x1184028854f0bc2 0x20de06a85b88cff))) (q (q (w 0x2a7e3958b890e49 0xb7c0d48c4b08f1 0x26422883d30a26 0x27cc668848f125e) (w 0x29aa41bc02f106e 0x3444531492f8242 0x178433f8837125e 0x34ca230c46100a2)) (q (w 0x19fe134826d029e 0x301461d483782fe 0x1f43da876d07da 0x12c423a492f8e2e) (w 0x9c4137817d1352 0x14c16f825704b6 0x175c2da83d307fe 0x33c42fb88cf06da)))) (q (q (q (w 0x12c61f283e91876 0x1db43da80cb191e 0x1c5c3bc87470d92 0x29ae2f0872d106e) (w 0x228422b8c0d0f15 0x30ec5ec84630f26 0x1cb441b892f14d6 0x30ea41bc7830bc2)) (q (w 0x9b461c821f129a 0x342f0872d1622 0xffa450c4610c96 0xe343b680cb11b2) (w 0x30ec5c78cf106da 0xf741f283e90f66 0x13c3bc86c90bc2 0x20dc45087170c96))) (q (q (w 0x153e23080510a9e 0x44c3c5807d1a05 0x118c3c98c3b156e 0x11843c18051133e) (w 0x153c0178031017a 0x323c03e84b0906f 0x1b242f0872d0226 0x1db438b87790e8e)) (q (w 0x14c62144b1817a 0x30e412b8259045e 0x35c35682731376 0x20dc38b81130962) (w 0x1d1c36485e10e5a 0x2f423087830ef2 0xf3c61d44b18a9e 0x9641178c42906f))))))) (q (q (q (q (q (q (w 0x228613989bb1872 0x192c0308069106d 0x4842a784610962 0x11862f084610e5a) (w 0x11842f0867f0e61 0x2e42258c05102fe 0x1d8c1ef86910122 0x9b4153821f129a)) (q (w 0x178439887511622 0x118425888df03ba 0x7b45d844b180a2 0x323c12b835f073a) (w 0x31459d8345054e 0x25fa062c2731376 0x295c289841b0832 0xaa4138826f06b6))) (q (q (w 0x1cc43be874f0d9a 0x1c6c3ca87870bc2 0x153e23087710962 0x10641ed89e912a5) (w 0xc0c023467f94ae 0xcbc1e982f30fc6 0xdc3db807d0cfe 0x1ac42a781a90cde)) (q (w 0x1d3c3668771018a 0x1c6c2f087310efa 0x11843ca87870962 0xf4c03e88f2818b) (w 0x254c1a7832f05be 0x1c6c35884110616 0xa9a2a7c41706b6 0x134c22e867f9942)))) (q (q (q (w 0x233c52d8a0d04ea 0xf6c1728a210c3e 0x1f8e52b83a306b6 0x44c34883eb1935) (w 0x1d3c366807d0132 0x2f6451148378efa 0x9d4153821f106e 0x20de38d85e10e62)) (q (w 0xe2c3c788690f31 0x1e74208840f0636 0x3a43f1832f106e 0xfc452b84170a9e) (w 0x1df43a786cd018a 0x1e543c385e10e62 0x31623084b10e36 0x1ac22a7c05510b1))) (q (q (w 0xf5c46c48378872 0x1dc41ed895310d3 0x237c027877d0d9a 0x1e543c38763018a) (w 0x7842e9492f88c2 0x95c0f6845c8ba7 0x26ec0608c891872 0xf6c3f18a5704e6)) (q (w 0x1b343b1892f07e2 0x1784398877d0e9e 0x12c438d87950f0e 0x281c1fd44b188c2) (w 0x24be17a88d88fc7 0x262c16f82f30f4a 0xe341c383a30ee2 0x26c30783cf14ae))))) (q (q (q (q (w 0x31446f804f0962 0x11843ca877d0d9a 0x1b346398762818b 0x1f8a1c3c77d0e9e) (w 0xe1c258c11300fa 0x3743588771083e 0x2f4230879501aa 0x10644274387818a)) (q (w 0x1edc64680890fc7 0x1d3c3668771191e 0x1c6c1ed80bd0efa 0x30e40d58c9e92ff) (w 0x234c13989bb04ae 0x1d8c4bf80d70d62 0xffa4bfc71b017a 0x1edc03e83cf06da))) (q (q (w 0x2f43c787710622 0x1784398838712fe 0x118406281fd0f2a 0x13fc0a781a692ff) (w 0x314017897f0dd2 0x1f43e3497f88c2 0x1f1e0898c3904ae 0x1cc438d86b104e6)) (q (w 0x25fc06b89bb8bc2 0x31405e8461070e 0xeee1dd8762870f 0x1ac43b8841f0962) (w 0x237c05e80d101b6 0x25fe0628461070e 0x323c1ed87e30775 0x1df43a786cd0ec6)))) (q (q (q (w 0xf3c3b8804f017a 0xe1c46f806900c2 0x26ea1ddc461018a 0x237c4bf83bb01a6) (w 0x31405e8461070e 0x178423087310242 0xe6416c8b82818b 0x4f409f8530870f)) (q (w 0x11860da81a28777 0x5fc02847e380a2 0x133c162800e92ff 0xf3a418c8310302) (w 0x26d416e4387870e 0x26ee59c80c4936b 0x13ec0da814f0341 0x27a627d8c408343))) (q (q (w 0x253a1e6c5970799 0xc0c05b459780d6 0x12a40138308929f 0x22c645887ee804f) (w 0x193a01ec1370079 0x4843914127824e 0x29ae22b8b8c9447 0x32d255bc8c9087d)) (q (w 0x9d44e04b1186f2 0x2dbe04d8bd8966f 0x9aa5c1c1690349 0x15743d54b9182fe) (w 0x2ec61c7853e8f57 0x26c53a4c0383c2 0xc5e18b840a94eb 0xbca01ac0d50069)))))) (q (q (q (q (q (w 0xe3443c4c058602 0xc5e18b88da98c3 0x31ce19a8341098d 0x2a2264dc2871129) (w 0x12da544c79f17b6 0x326c3b24c9f89a6 0x326e351875d0ebe 0xb24163800d14dd)) (q (w 0x27464e885a89943 0x1bba65ac4e90145 0x2c743b9485590aa 0x345c3b54cb98f22) (w 0x32fe23f81a49977 0xfea670c7b50cc5 0xdac67b4cf18196 0x33de090872a99eb))) (q (q (w 0x1db2681c1210e49 0xdb46784d1194ae 0x349e0dd80509a2f 0x19f2699c1190d49) (w 0x19ca69ac69d022e 0x94444a4d39823a 0xc4426984b7163a 0x34fe5c5876c9a7b)) (q (w 0x27126a0c12d0cc5 0x8a44aa47fd8ffa 0x1dc46a1c6f7138b 0xb5c16c843e9a8b) (w 0x352650e890e9a8f 0x351406582750ff9 0x196a6a2cb6b0cb6 0x14740d48b6b141a)))) (q (q (q (w 0x17d4464843f0682 0x105c5e18d4511c2 0x2c7c0d24d4599ea 0x14726a5cb6b02b6) (w 0x232421f8341163e 0x2dac5e18d4b0bea 0x196c6a2805119ea 0x351606587fc963f)) (q (w 0x208a6a5c275082e 0x2f0c28e4d4d8376 0x10fc19d83411a4e 0x1dc434b85f51192) (w 0x105c13a8d4b184e 0x2e2c3954697963e 0x1a5e20b86970e4a 0x1a5c20b8b8b19ed))) (q (q (w 0x2ada34bc6971a06 0x2ade43b845f0682 0xd4c1ab89730a41 0x2c7e60c8453074a) (w 0x2e2e21f83af1159 0x353e0dd8b7b07b2 0x25a46a8c34b12dd 0x96a6aac4171aa7)) (q (w 0x233c02d85d902fa 0x10fc1cd8d5790b2 0x243c02881bb07b2 0x33c41f4830d06da) (w 0xedc3fe827b12de 0x12b46a38523082e 0x1426acc0cb156e 0x2dac6ac87311a9e))))) (q (q (q (q (w 0x352c393871f1aaa 0x282c61c46978d2e 0x269619d89a49417 0x9d46138a0b0ee1) (w 0x105c34b87251a06 0xcec1a089848d2f 0x24e649c851a9a97 0x20726a7c34d08e9)) (q (w 0x1443f880fb046e 0x6fc4d242378886 0x140318c848fe3 0x33fe27c8cfe9aab) (w 0xcec1a08bc3113d 0x33fc2fa88c9087e 0x35666aa81e499ff 0xeac1d78d5b8a7a))) (q (q (w 0x357611b8d4b087e 0x1a5c67f8ab71a8e 0x354422946978496 0x1ccc09087731abf) (w 0x32e26b0c697082e 0x2adc6ae4d63882e 0x1dcc0658d471ac6 0x1a5e1258d610d2e)) (q (w 0xebc29e89911ab1 0x9d439549918756 0x105c06587fd163a 0x34f669e8d3e9abb) (w 0xf94186827b1aad 0x32c4b78cf11382 0x34f43bb878f07d2 0x105c29183b71916)))) (q (q (q (w 0x15ac4fb4d3d8d2e 0x1dac6abc35b1432 0x34f46b0c76d0ee2 0x27d269ec697082e) (w 0x123c1f4890d07ca 0x1aec38f872d0e52 0x35166a2827504f2 0x2adc6a28b370e61)) (q (w 0x351669e8697082e 0x1426b1c38f03c9 0x336a6b2c2b5036e 0x22ec6b3c12d0256) (w 0x110c20b87fd04da 0x35a61a689268ffb 0x1ff66a280cb0ff9 0x27d42c681f30ae1))) (q (q (w 0x24341f483e50a9a 0x123c3608739082e 0x1db469e8ab70ed2 0x15363fe87710d2e) (w 0xe9a3fecab71ab9 0x105c68b49f585fa 0x16c4fa88589a7b 0x32c678825b073a)) (q (w 0x132c394845502ee 0x9d41918335098e 0x163421f84d108d6 0x22b42a083af0b12) (w 0x351c69e890f0b46 0x105c1db87fd1aba 0x26723fec54d0a46 0x358c29d499d80c6))))))))) (q (q (q (q (q (q (q (q (w 0x257e122895e93eb 0x257c20b81151aa5 0x114a3fec54d0ffa 0x1db41ad84171a06) (w 0x257a69ec6970ffa 0x1ff469e84431a82 0x484229454d8a9a 0x105c39987fd86b6)) (q (w 0x34f62a686970f2e 0x47c3388b6d0d25 0x1e5c69e835b08a6 0x153620b86970a9a) (w 0x1db234bc1191a71 0x90c6894d3986b6 0x1e2a6a0c12b1a7b 0xc444734d3f9a7e))) (q (q (w 0x287650e89189a8b 0x1aaa6a9c7910bea 0x342a6aec9a31266 0x35741b683cf00fa) (w 0x1f5e17587d69ad7 0x2d2e4d18b4b0f1d 0x26d26b5c5b91ad5 0x110416b833b1786)) (q (w 0x26e44dac5f5019a 0x35ac6884d6d8a9a 0x35ae20b8d6d0b72 0x35b653780630a7d) (w 0xf3c04c8d6f879e 0x17d46b74d7186da 0xdb41e78a550132 0x105c1258ced19e2)))) (q (q (q (w 0x35ce2a6843b087a 0x10f420b8d1714a9 0x35c46684d178876 0x345c2fa824b19e2) (w 0x35ac2a684171ae6 0x340c52b4d179672 0x105c59c8d170eda 0x35ae20b8d5e9a2f)) (q (w 0x1446b8c099177d 0xdc0d980429ae7 0xf44049809714c6 0x4541748cf106da) (w 0x334401280510b72 0x6ec1824d7596d6 0x24c0594d778b46 0x2644594d7980e2))) (q (q (w 0x33c41b68d7914de 0x28a40128d750bea 0x92c2a6841719a2 0x35ac2dc8b6b022a) (w 0x44c02982569167 0x1a945e082731142 0x1b043b387391143 0xdc3fa4d758ee2)) (q (w 0x4a46bc804d16fe 0x198c02880250376 0xd441ad8ad70eda 0x28a42d1824b08a6) (w 0x22cc3928d031aea 0x22ce2a684171a2e 0xc1627484f70609 0x117c1a080cd0881))))) (q (q (q (q (w 0xb5c1dc4d1790ee 0x1dc445087248773 0x228639c87670d82 0xff252fc09d14bd) (w 0x35ac4504d758696 0x1db40dd83049143 0x114c028835b0cc6 0x10f421d82dd1ad6)) (q (w 0x22cc2a684171142 0x352c1d584409143 0x13a443b83b9121e 0x24344ba85129af7) (w 0xfa41ad848f07ca 0x1a9c34f86ad0d52 0x1c924bac9330d62 0xc8c4ba8d339a66))) (q (q (w 0x243c1b683ab0882 0x105c6bd8d170772 0x22cc45084ad0b02 0x49c32d49758a9a) (w 0x5a40b581c10176 0x246c182892d01fa 0x45427484f705ba 0x1392093c43b087a)) (q (w 0x144c4b78197061a 0xd6c24783e5121a 0x1c9c38f87310e5a 0x105c272c9f30242) (w 0x254417a84ad0b02 0x22844ba81271452 0x2284681854d1166 0x246e2748d76824f)))) (q (q (q (w 0x117c6b98591146d 0x14448d84e510ee 0xb7417a8d0319a2 0x2dac2dc843d0876) (w 0x22cc25688a1024e 0x15342c0824b082e 0xeac14b8a8a824f 0xf144ce87e88877)) (q (w 0x11f421d83d089cb 0x258c093443b946e 0x358c29c41278a9a 0x2d0c2d285f515a6) (w 0x17d243bc24b00a2 0x178443b48a194aa 0x348c4874877824e 0x1a944b5876c9167))) (q (q (w 0x22cc1b68d5d125b 0x35ba459cb39082e 0xee445948a19142 0x4546b286629167) (w 0x33c43b6835b08a6 0x105c450836d1672 0x22e42ae824b024e 0x21dc2a688b3087a)) (q (w 0x10f655481270bc2 0x7940318cbf07a1 0x269422088c90f56 0x357a43bc5a30372) (w 0x21dc02848a199a6 0x355429f48778496 0x92c43b85f514de 0x1fc422048778772)))))) (q (q (q (q (q (w 0x168c09388770756 0x1eaa43bc43d0a9a 0x22ce22083ab1ab2 0x21dc68b896b9a96) (w 0x21de1dc854d0496 0x22846af8b6d0ca1 0x334c6b548a1925a 0x21dc20b88a092eb)) (q (w 0x2d5440e4877824e 0x15340938877052a 0x2fd467748a180a2 0x2d566768a55822a) (w 0xa545aa824311d5 0x21dc20b88a100a2 0x232243bc54d024e 0x6e44d2844118aa))) (q (q (w 0x142450c0510b46 0x23ae56d81671a36 0x2614220836b0386 0x15344508d4b09d2) (w 0x21dc6b889748387 0x105c0e1892d00a2 0x70e43b843d024e 0x70c43b82951101)) (q (w 0x31da21ec54d024e 0x284c20b8a550baa 0x70c028854d052a 0x258c21e812710ee) (w 0x49435641278a9a 0x10f63e8872c8387 0x153616982d5087d 0x168c2638b1d0e89)))) (q (q (q (w 0x32c2a685910796 0xb0c162873b0a72 0x105c09382c9058e 0x1cac478869c824f) (w 0x1cb444a872a8fa3 0x1a5c69a48778e66 0x268c2a0860a8d2f 0x2d7a305c3111432)) (q (w 0x1ac438188818186 0x35243c848a18d22 0x23364ae88cc925b 0xd4c42c80c91639) (w 0x114c4d183e507d2 0xedc334866f0cca 0x2384291841712eb 0x2bdc46648e199ea))) (q (q (w 0x2c7e6138b1e9427 0x311a5aac0d1001d 0x13e44708c558376 0x238462a8b6a91c3) (w 0x315433148e189f2 0x26c2470c4f911c2 0xf9442c4c558fba 0x2386470805098ef)) (q (w 0x57e0af809d117d 0x2eac48f802f16a9 0x33d60908706997f 0x1c5269ac1b515ed) (w 0x6d44d24d499346 0x17d446484fb087e 0x238667f805111c2 0x257446680d10c49))))) (q (q (q (q (w 0x25d65b5897499ff 0x105c4ba81b3188d 0x356602885010a46 0x2fe40ab83c5117d) (w 0x17662ec817a9abb 0x12dc22d8d5f8c56 0x2254269828511ce 0x1c7438387170622)) (q (w 0x319a6b1c46f0e2a 0x35ae28082ed02ba 0xf240bf806d0c49 0x15f42448535158e) (w 0x3f40a984a3115a 0x14046b58cff01ee 0x3dc29988ac81ef 0x14040a98c6681ef))) (q (q (w 0x358c07b8b4281fb 0x122a07bc4170a46 0x122e28082ed02ba 0x2d564ae8b551199) (w 0x3dc591c5011645 0x110c6ac88e1024e 0x123448640f780a2 0x2d54176815d0912)) (q (w 0x9b465d4c678a02 0x1db43b584d318ce 0x3dc3b9870f0dba 0x23842218127082e) (w 0x116c0c78d5e81ef 0x134c44a88e7096e 0x1c5438e87170622 0x319e2378523082e)))) (q (q (q (w 0xbb40ae8b5b0911 0x1404633828f16aa 0x3dc09388e100a2 0x35843b9415d8886) (w 0x238420b815d18cf 0x9b42ea865882bb 0x1c7438b8051112a 0xa3c5cd4cbb8e2a)) (q (w 0x105c65d8cff80a2 0x110c09380f702ba 0x105c6a440f791c2 0x25d4094896682bb) (w 0x2c7a4b3c5231696 0x21dc6a98c8b0242 0x105c4b38b5504da 0x24641b6815d0a46))) (q (q (w 0xcec093844311c2 0x17d4464843f0686 0xaba1a1c05101ee 0x1440d88b4b0486) (w 0x49c20b815d0686 0x232448c836d0886 0x105c63380f70bea 0x105c305415d91c2)) (q (w 0xabe38e87170e2a 0x25a21a1c17f001d 0x1e2c67b887786b6 0x24b41b689a312cf) (w 0x238407b8d47121e 0x6cc509492d882e 0x23dc13680bd0cd6 0xc44305872d1416))))))) (q (q (q (q (q (q (w 0x1ff43cb460b92ce 0x24b42d1860b0e66 0x23840ae8127055e 0x33fc02884170886) (w 0x23842218127055e 0x12442fd42af82ba 0x134c3b3873913ee 0x105c21f832306b6)) (q (w 0x1dcc2b488c90a46 0x1da4470876d0ed6 0x3dc2fa815d055e 0xf944de88ce81ef) (w 0x114c1f48c2706a6 0x1ae420b87070242 0x1c7438d87090e22 0x8dc6ad415d824e))) (q (q (w 0x351c55b83ab075e 0x5740dc89a5087e 0x1c1a0aec0f709fe 0x57438b84170ffa) (w 0x17740d6415d824e 0x336211bc5c509c2 0x49c221815d1a82 0x30d4432415d80a2)) (q (w 0xd0419a881a855f 0x182e27f84608bbb 0x1cb437f8121055d 0x8dc28948e18f2a) (w 0xd6c24789ef121a 0x1c9c38f872907d2 0x1cc211bc7fd0e66 0x2e7c47082370ffa)))) (q (q (q (w 0xeac1d78bf90c16 0x2adc2ee843f0736 0x3dc20b818109fe 0xeac487415d82ba) (w 0x5760ae8050846f 0xeae1d583af17f1 0x17ea3fecaa901ed 0xd5c140828509c6)) (q (w 0x114c58f8a5706a6 0x1c2438e87070242 0x2e2a470c6b90e22 0x15a447080510bba) (w 0x49c07b84ad02ba 0x10fa2eec4170a46 0x2adc6a3815d1322 0x257a21fc5dd01ee))) (q (q (w 0x1c5c52b88e1822a 0x49c20b843f0fe2 0x17743fe85a302ba 0x2c4c078895e887f) (w 0xd0419a84c7115a 0x168c2ee843f1716 0x2adc0ae84430ffa 0x604305415d81ee)) (q (w 0x340c688843f8dba 0x49c38780f7082e 0x2d3c36e45dd82ba 0x350452a8a568c17) (w 0x10fc3b686dd051e 0x3dc22184170bba 0x3de0ae81270e1e 0x484229835318ed))))) (q (q (q (q (w 0x268c1f48b1d00b2 0x1c4420b83b70e36 0x24aa0aec7070e2a 0x10ea21fc7150bea) (w 0x15d40288b4309ca 0x28a221dc5590f7e 0x156421f843b0942 0x3dc291841702ba)) (q (w 0x1c3a0aec1270e1e 0x49c21dc7151982 0x110e08f867a887f 0x1964250c5d500a1) (w 0x49c21f84e5852a 0x1c5a0aec0f702ba 0x105c6a585dd94ae 0x22cc093869b024a))) (q (q (w 0x57407b83b91a2e 0x177236ec1270e0e 0x105c38381211276 0x1423f8c12702ba) (w 0x4842ee86591236 0x1c1c36e8a290fe2 0x49c0ae80f7082e 0x345c1dc896a8dbb)) (q (w 0x46c2ee815d01ee 0x139409384170d36 0x57609380f70dba 0x139635888f10f1d) (w 0xbec1f280870549 0xa962298113191e 0x1b764d281a910c9 0xa9c5c682831561)))) (q (q (q (w 0x8a44d1820900aa 0xa0c13f808a8fe3 0x1b1c3bb82ab054e 0x1eac22a81c50fe2) (w 0x141436e84411192 0x8a420b8c8b09f2 0xd4c1ab8c768dbb 0x268c15284530192)) (q (w 0xedc36e86a70d56 0x275a152c523082e 0x11043d587dd02fe 0x1b760dd8b03134a) (w 0x1f4420b82a509c9 0x3dc2dc8417024e 0x6a424f8a50854b 0x1dc439282290556))) (q (q (w 0x105c27c85b9054a 0x13960928452854b 0x114c1ad88f10d59 0x1f4652b878a8f57) (w 0x34423d5c5b90f56 0xa943d5c7ab0b72 0x1b7436842a5882e 0x1bfa36ec4f90cae)) (q (w 0x49436e87f194ae 0x105c15286990dde 0x3dc4da815d01ee 0x2aa4152c4170f56) (w 0xc7c0dd8b528dbb 0x13a44c2881b06d6 0x168c6a5844100a2 0x30d4155431f81ee)))))) (q (q (q (q (q (w 0xabe0c082ae86d7 0xabc33781b30345 0x1fc402885a30302 0x57420b86dd063e) (w 0x1cb2157c5b9054a 0x105c554831f14ae 0xa940ae82af0b72 0xabe20b8cec854b)) (q (w 0xc7e3eb8b5500a1 0xa4c5148b39055e 0xabe07b82a502ba 0x28a4157831f19a1) (w 0x3dc152815d0526 0xc7e2d18d34855f 0xf441b689a30fa1 0x34441758ced012e))) (q (q (w 0xabc5148b55063e 0x57415280f70526 0x2d5218fc051082e 0x1b7614985a318b2) (w 0x14218fc121063d 0xabc2d1831f17ca 0x1b74028431f82ba 0xa94157831f0cb6)) (q (w 0x3a152c0f702ba 0x2f24133817f1922 0x243c148838f0a6e 0xa445a182371516) (w 0xabe07b815d054a 0xc7e45d811519d9 0x2f22157c2af00a1 0xaba36ec291135e)))) (q (q (q (w 0x14dc36e42af8772 0x90c49243b9871e 0x45459c8cec8f57 0xa9414884171176) (w 0xabc3d5815d01ee 0x2dda157c15d054a 0xa4466a82ad02c6 0xc7c2d182911176)) (q (w 0x5741528291082e 0x2072157c2af01ee 0x331218fc2910486 0xa9415780510362) (w 0x336a157c0f702ba 0xa4415788bb025a 0x1eac07b815d054a 0x576152815d055e))) (q (q (w 0xa960668c730881 0x572157c181173d 0x1420aec0f712c6 0x26ea3e8c5a30346) (w 0x34923f8ca5f1372 0x26ec22982e9059e 0x1fc438b835b14be 0x2f4404c88408fe3)) (q (w 0x177438d865906c6 0x28a438387f10242 0x3dc0938417087e 0x26b45d5443f82ba) (w 0x300c47d88b9123e 0x1ff62d28aeb0fe3 0xbe48f802f1755 0x23ec57188b91162))))) (q (q (q (q (w 0xedc69185f50a06 0x10fc3fe85a503be 0x140e0ae860f02ba 0x22fc1e48cf91205) (w 0x1ff62d1815b133e 0x77c40a85951ab9 0x271c04d80e09083 0x57c3fe884118aa)) (q (w 0x57c2fa87f082bf 0x57421f80f70a06 0xbc571818882bf 0x57c1498cbf1756) (w 0x57407b843f03be 0x33620afcaa9005f 0x626093815d1ae6 0x132c0c28cf90889))) (q (q (w 0xa942208341066a 0x168c07b815d0756 0x2740aa88be854b 0x57c1528293197e) (w 0x57407b802f0312 0x17d423f83d0805f 0xee404d8c0313b2 0xeac0ef8a8b0dba)) (q (w 0x3c4159415f8522 0x77c07b802f02be 0x130a078c15d0312 0x6042d2893b12a2) (w 0x26aa0afc1df1792 0x57c1528cbf013a 0xbc0c4829101e2 0x3dc4b1815d01ee)))) (q (q (q (w 0x3c64828208805f 0x235440082c310e2 0x714003800b001a 0x3de16482c70a7e) (w 0x3c44cb821f090d 0x7142ac80f70882 0x235429f85391002 0x34169870b0a9a)) (q (w 0xb1c16182d50016 0x49c01782c9000e 0x2b8c04d800e805f 0x84c0d340f7843a) (w 0x57610c8700824f 0xf020afcb8300a1 0x37c443418985ca 0x44c3da8bd481bf))) (q (q (w 0x14440cc8496854b 0xdc08042b38a26 0xf9c1f588ce866b 0xeae20c8c1c8683) (w 0x143a1dcc82300a1 0x106c229443f9156 0x29b40cf444186a6 0x2252243c17f01ba)) (q (w 0x1fc2da44c3882e 0x140e2248a748997 0x19fa27cc4f911d1 0x143e60485b7137a) (w 0x13442c3859f0f35 0x1b9a2a6c41704da 0x1a3c3368935036e 0x4843978115023e)))))))) (q (q (q (q (q (q (q (w 0x1c2e27f8be48cff 0xa9a3f8c1930b6d 0x168c5be47fd937a 0x22ae0ee8bac9083) (w 0x2b82458c16b0035 0x130a459c0db00ca 0x150c39944c384da 0x23c606d844a91d3)) (q (w 0x57a47bc1b500a1 0xdd41ff415f8b46 0x241622b878e9207 0x1c5a48dcc8309cd) (w 0x5e448d491f83a2 0x2496432866e9237 0x24ae0cc819104b1 0x832076c0ed10a9))) (q (q (w 0x1e4059485583a2 0x259e5ed8736925b 0x12ee25d8b450ae9 0x82a1c9cb210725) (w 0x344cb496b9802 0xdd41e049758016 0x342c152870e930b 0x13a43e28b0c854b)) (q (w 0x131c19980a28f8b 0x26466008476898f 0x210a4cbc5a31649 0x47446948438b46) (w 0x2696136858a91a7 0x12e2422c5a31089 0xf024d5c13b027e 0x17524d6c3ff069a)))) (q (q (q (w 0x6d451a49af851e 0x12a4e3c181136b 0x45c34149d9803a 0x1a8a505c6a30486) (w 0x282a4eac9d50236 0x6f415a82b7051e 0x1984511811513aa 0xcbc62286da93ab)) (q (w 0x288e0d986da9417 0x294605e89d513bd 0x198402180f30165 0x5a45058c170042) (w 0x8452880b914a2 0x3ce0948a0b182e 0x282e01c83610099 0xa9c13689710205))) (q (q (w 0x87c0b4804b06a2 0x8c09489d50176 0x3cc01487ab0e46 0xb7417f801a81e7) (w 0x10c01b8039001e 0x4a4056816902c6 0x2b603880750046 0x10c0ba80391179)) (q (w 0x2e405280151446 0x8c0948737015a 0x2b6079807100ea 0x3c16e80170611) (w 0x5b401b80390172 0x2b4025804502d2 0x1cdc079807500e2 0x24b2056c0230252))))) (q (q (q (q (w 0xa3c13440f385b2 0x2d0c0a988428613 0x12d40bb8a34917b 0x24b626982a90352) (w 0x24b43b28b831789 0x128c591815308aa 0x140413689d50eba 0x34a2251c8bd0e46)) (q (w 0x1404251845f12c6 0x128e36d85050052 0x12d24b8cccb0ec9 0x24b414082851216) (w 0x11544b8805109a6 0x1446198b230eba 0x141412589d50eb2 0x24b625180290e46))) (q (q (w 0x91415881bd0cc1 0x226a251c4a3125a 0x25c63ae892d86b6 0x2d52511cc110e45) (w 0x14435185011606 0x1cdc391880311ba 0x6a4251802913aa 0x29460d484a3187a)) (q (w 0x29441368c231445 0x128c01489d512e2 0x1b6a4b8c7650eba 0x23c460948bd917a) (w 0x54c4cb853504ce 0x2bd42808b4302fe 0xa9c1b581a904da 0x1d8c28289d50fb6)))) (q (q (q (w 0x1c8c028835b0a02 0x22f440189710052 0x121451a44a38946 0x13f436d818102a6) (w 0x121601484a308be 0xabc391880306d5 0x27540c08aa312c6 0x128e2d185050052)) (q (w 0xa1c3518af716a9 0x275439b82a904da 0x13f639185a30052 0x23f4287860708a5) (w 0x1d642b484fd0356 0x148c4ea87350d7e 0x1a8a27ec72309a6 0x2374131825d1426))) (q (q (w 0x13f44018abb06d6 0xa44ea87370e46 0x210a27ec7650b46 0x22f6158860782c6) (w 0x78c41e8af7001d 0x301c2d180290e6e 0x2e6c2a089a491e3 0x13f44788abb0a76)) (q (w 0x301c3ad876509a6 0x13f624284a30eba 0x181e01486071631 0x2bd412e8ac70f7d) (w 0x2bd2478c559103e 0xa9c2b8826d0a82 0x23c43b18803091e 0x301c27e86070e46)))))) (q (q (q (q (q (w 0x1d6c28289d50946 0x128e01485a3090a 0x128c2fa81610f91 0x6040d18029090a) (w 0x121401484a30bea 0x33ec22944858b46 0x13f603581e88947 0xa04303c0530b61)) (q (w 0x6ac15382070416 0x7bc30348f18556 0x6ac15382070416 0x7bc2d846078556) (w 0x1d6410f86068b63 0x92c37a89d50d7e 0xdaa4b8c0290e46 0x181a4cbc18109fe))) (q (q (w 0x92c4ea86bf0eb2 0x1d942468408934b 0x13fc3ae87bf0afa 0x25c44d288030b4a) (w 0x1b6c37a8761090a 0x206a242c7230052 0x118a276c4ed062a 0x60427f8aa31462)) (q (w 0x200c01486db0a0a 0x1c8c37a82270d06 0x162c150843e9037 0x1d7426985790a82) (w 0x1c8c401821f1036 0x10fe24285230eca 0x1e845988a310eb5 0x144c0cb845d0c7a)))) (q (q (q (w 0x314417e82f7121a 0x1d64213842b06b6 0x88411487350d7e 0x1a0c242843f0b02) (w 0x200c39186f5044e 0x109e35189d514ae 0x1a0c21380ad0cc1 0x109e39186f5044e)) (q (w 0x64c14581ef040d 0x1d6407482a70556 0x160412589d50d7e 0x1cd435f8b64887f) (w 0x2e3429483fe890b 0x121410545298622 0xaac0c9827f0b5e 0x275435f8759054e))) (q (q (w 0x1c8c213843f0d46 0x2f3a21fc0290dea 0x1a8c330820b015a 0x109c21f876511ba) (w 0x109e37a89d50e46 0x198421fc12f17e9 0x30c458c44859846 0x12143b282430f43)) (q (w 0x1bd4014820b179e 0x12163ae84270db6 0xac23d0c21f0f41 0x1e843b28c231862) (w 0x1b6c242821f0eba 0x27da242c4270052 0x30c40d147a1891e 0x1b6c24284ff0302))))) (q (q (q (q (w 0x1b6a213c4270052 0x109c0a480290f92 0x2f3c3ff88ba890b 0x1ffe05e89d50226) (w 0x90c40dcbcf0411 0x1bd40d882b1043e 0x1b6c3ff8267038a 0x308c3b247ff8052)) (q (w 0x1ffc242875d0522 0x10b464d44858052 0x12623ffc6a30eca 0x28c43b0875b08ae) (w 0x2b43ff85810f7e 0x117434186610c8e 0x89c114822103fe 0xa9c154821f1006))) (q (q (w 0x275435f875904da 0x1c8c21385050dea 0x2a8246ec485095a 0x28c457a875b0a82) (w 0x14044414971895a 0x1d8422b875b134b 0xaac28484529427 0x25c42cf81ff082e)) (q (w 0xf1c0bb84b509a2 0x109c28286f513aa 0x1d8424280290e46 0x109c0a486db1426) (w 0x25c412487be92e3 0x32241ae845292e3 0x9fc0a385b70bee 0xa9c0d583e507d2)))) (q (q (q (w 0x1d643b1880310ca 0x1bd44ea87350d7e 0x32221aec4850e46 0x9fc2db84a307d6) (w 0x89c59782a70356 0x1d641ae89710d06 0x1bd44ea87350d7e 0xd7646e84850e46)) (q (w 0x6ac14581ef1035 0x1a0c1138b2f054e 0x1d641ae86a3015a 0x92c37a89d50d7e) (w 0x160424287230052 0xfac287435d8cc2 0x2cbc3fe81ab0946 0x19840568683044e))) (q (q (w 0xd743b287ff09a6 0x275439a86bf0eb2 0x121439185050dea 0x1f243ae40ad895a) (w 0x1b6c2138149015a 0x6d462340ad8052 0x2192213c4fb06bb 0x128e37a848593aa)) (q (w 0x2cd2287c18110cd 0x128c391831f863e 0x128e01480ad0ebe 0xa4056831f0ebd) (w 0x1d7c27d8c46863f 0x198625181a9015a 0x5dc25a84d118ad 0x115c153836b04da))))))) (q (q (w 0x1c8c40186610eb6 0x15a425181a9063e 0x13ec3b089d50e6e 0x2b43af850f0eba) (w 0x129c28d431f8052 0x13ec0bb84b509a2 0x2b43af84fb0346 0x1d743ad8457036a)) (w 0x1d8c59180ad0ebe 0xa43b0850f063e 0x18fc0ad0ebe 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220456510832658),(19,596751179678757247349002092689),(20,117660227911766),(23,133605495619799),(25,15906463915),(26,7453326872378002735243),(30,544755279586764154399802687632),(40,174),(46,3689637073708653051938),(66,544983387359035417),(69,4132521061064267628578),(80,7896075758342134489233),(81,8781713157805590659276),(86,117659958911062),(87,112434676557185976996888658),(88,55616380669045303061651592),(98,9150666050929243381894),(102,1139544311555875029),(103,27203266172774358056132626),(111,999919526887243932),(113,119859250954395),(114,122060556427459),(117,1115162497297452016671297745023458856212340762),(118,1116998272919207993),(120,7933045816472264695858),(121,60754426096384367662350472),(123,64986920965243517535568010),(126,136904701427887),(133,252231819058225179),(145,136905372786914),(147,8781474436235591499927),(163,1819509228529090594),(165,19730448423),(166,19730841639),(174,8929052891873461289014),(175,14966792358),(189,163831125213227),(190,163834346438699),(195,34760307077116529012391962),(196,56630687973398),(202,1058448728716075162),(208,132503433502890),(225,1080949679992610849),(231,136905573867704),(235,11289668611578937106450),(236,11289920813158069854226),(237,4206154918270511505435),(245,1117019166324826295),(248,626472924366164548418442690754),(250,170160459558577919978899393587050036232226),(281,247607352773361936419642425368),(283,69521425977623634031214786),(284,752164366870970471),(325,307039355139028688265558638620),(337,8191340768109532520602),(338,981886983817396246),(343,1071985916883984559),(345,2434168957717639150333346605039650),(348,76473708738656327737770163),(359,999917328065290393),(368,16712007857),(371,12027736550504988753992),(375,126458200129735),(376,117661167575174),(377,126457260597382),(380,13282196226605725794342),(386,1139543212648112304),(388,869297543829495962),(393,16174817463),(395,8634076146574324023435),(398,128657491853515),(399,76473487332688146468298838),(400,128656552321162),(407,117660630597718),(410,66496823744058005491163275),(414,9298244511517399384240),(416,1837523628649365529),(417,7158178969948368552070),(418,50033282474013),(420,9335124487216131956941),(430,132507124949167),(436,16107839632),(437,8781438402483387301920),(439,7121271971550816567440),(446,12470404365078758055954),(447,12470512451469814947858),(448,34457706651298202059554834),(451,599232500440088165882096926854),(457,73148498588877949735952584),(458,8966135553199758000274),(459,599233709365912283561411625098),(460,1089990970819895442),(467,57181517660233),(469,307042076882487435244375392300),(476,15503646896),(477,7718191139),(483,1089974476467519658),(486,626470506440679795519672262832),(490,101167352135855),(492,8892389112049741201553),(496,891353100192596835057327996998),(512,1085498363892047953),(514,1139516821147566234),(515,8929224052303163777174),(516,68727060914280),(529,8966117539901095993546),(531,16175128751),(538,1139532216458084546),(539,995415927595483293),(541,1053962172055650362),(542,8855301932278463569979),(543,869298093920821393),(544,6107537440),(545,102264782405665),(546,133603213631638),(556,194620672491619),(557,194621209362531),(558,123616834470152191827386402),(560,132507124490410),(561,16242229475),(562,16242262243),(576,1139540462862344349),(577,130857454854339),(578,7895751446385962442800),(579,66195588530440015264800907),(581,1040455773166362759),(586,2535600816102142132265419658395682),(587,36271648864101102147436578),(588,112434676557185976996626482),(589,98414679777309),(590,4612231017211802509404),(592,106115489833105),(600,8191322693230567620634),(605,75264635367608206803747010),(606,1090000867967975594),(608,138553096011869),(609,995399429887238251),(611,8781713157805590659281),(613,1842008533760155671),(622,73148203431966121018425419),(625,33853944816841031007174690),(626,50582904119325),(627,13429788193594314162220),(630,9335110967619747274927),(636,1121528813870252208),(638,133055068422323),(641,120410953146515),(651,8892402630545473134762),(656,297140974714950986839901093940),(659,4612203982967640916019),(660,4243233072144527474714),(678,1089933789302071357),(679,282280555275775397087943393303),(681,13724918087124272185396),(682,168800160878696225431341351199923669180450),(683,13724936103172250435636),(689,9335169527061636006076),(697,116006866083914),(703,8194393096125310396387571234340898),(705,2332739578841431260239334627360802),(715,116010826260627),(717,37480832969660159670714402),(723,213859441066002),(724,563016481592983602),(725,216058464321554),(726,1121524412534620214),(727,1747451634491162658),(728,282280554353321082217820340242),(729,222655534088210),(730,224854557343762),(731,1842027226665943074),(732,12886179873),(734,14361845782),(735,1769969632628015138),(736,1787984031137497122),(737,1805998429646979106),(738,14499591248083033849922),(739,3187043),(740,1004405532986228875),(741,3186983),(744,3186987),(745,1094498968963309715),(746,869298093920854161),(748,224854020554795),(750,1080966171324792864),(752,136354341593271),(753,869297544366366874),(754,34458075451054643992690706),(756,1135043460169924701),(757,3350835),(760,307039355139028687715802824732),(761,3350845),(762,15705358563),(763,14942313105852063088706),(764,3187015),(765,2535598340524258100406780315631682),(766,3219821),(767,8966104026352293486731),(768,481941791085092944),(769,3219787),(770,168800160858396484364908356664655144878146),(771,18943791099827918869356493720864964640),(773,129207516217434),(774,3318099),(775,1094496769671618707),(777,3187027),(779,3318109),(783,2515266406971510306941989988876316),(784,1121529913046376658),(786,124804368777350),(787,80273610948643),(795,80273610948709),(796,76473524199153047258488986),(799,1035908187906162790),(802,9335151500016058122428),(804,1089951383434608754),(805,1080944184179867760),(806,702641815480746012),(808,10470162465),(810,76473745663678469178458306),(831,16241279009),(843,105563586494497),(858,1121529913046393045),(873,30238717460505),(876,8966117539350199099539),(878,76472601740338977031028882),(879,1085498367650955449),(880,409875398806396960),(881,1094477525197996179),(885,19949416089176902293798930),(901,15772115119),(902,136353804664890),(975,133605361377478),(976,4612231016111888195664),(977,7583907910),(978,1117024657036886086),(979,8966117539901095518355),(980,6980165699),(981,106115422724249),(982,6980165667),(983,136354878128230),(984,1035911485300023401),(985,136355549216880),(986,50031738748950),(987,9150566947541339349014),(988,102816283074587),(989,128104850079910),(990,1035947773545725979),(991,139104933011640),(992,247613398103517356856889933858),(993,1094477526070608022),(994,76473450493254741261877436),(995,6751801097942783492122),(996,129205167055014),(997,13429788193594314154028),(998,828762948495417479),(999,1080983767806247005),(1000,14966718634),(1001,65892212958507991952719904),(1002,6789226010846232264727),(1003,999917328266371207),(1004,544997682687975472),(1005,4464621016580431937568),(1006,8965991420966902775942),(1007,544971292731129894),(1008,563016481123033141),(1009,16175186090),(1010,1139543212648366288),(1011,517972787932512298),(1012,1139547611231568050),(1013,851266649557827642),(1014,136905574195401),(1015,963850593868234838),(1016,15089887045795744981026),(1017,707150362641645626),(1018,981864992377716826),(1019,1134987379708313724),(1020,864771402066083904),(1021,837749804301860922),(1024,819735405792378934),(1025,9150548936445525671993),(1026,1040432131183337622),(1027,136353804632118),(1028,9187347831406638301320),(1029,74957828291419568188260376),(1030,1121496924475826326),(1031,14315123807345938333762),(1032,16711614631),(1033,1139516821147631770),(1034,103366643826827),(1035,8781708627814328426662),(1036,122060220686486),(1038,1085473625686343855),(1039,1139547611231699122),(1040,2213875032562933694490),(1041,127005875372207),(1042,139104933011688),(1043,16711614641),(1044,121508719665298),(1045,127005875364010),(1046,1134992872366907451),(1047,562985690770702365),(1048,4827795385798770404393713549787270),(1049,8929061886975671803965),(1050,130857387450534),(1051,9335169515515353694236),(1052,95667310641286),(1053,9335052420824926757018),(1054,1071959527463968907),(1055,999917329071677587),(1056,122607828861103),(1057,122608499941542),(1058,122608500007087),(1059,1035930179346415643),(1060,842274297670213779),(1061,986391685037965469),(1062,130853629116465),(1063,30226244885683271100547090),(1064,3689646080907572166674),(1065,9150639008432972570679),(1066,517946396431925270),(1067,9298244486775166140572),(1068,282280555275775397087943393298),(1069,130300517253180),(1070,563016481593065532),(1071,68727262248989),(1072,1071985919098314891),(1073,1067475172176052429),(1074,544971292731113504),(1075,1139543212648317098),(1076,30226503189641548605440018),(1077,1085496715363352751),(1078,139102985822269),(1079,1139544862318485724),(1080,1116999922856960055),(1081,517967838720778295),(1082,8191340775256492564627),(1083,68727060783136),(1084,8191345281055680061587),(1085,15973343402),(1086,517946946456313882),(1087,1103514963975757970),(1088,50031470288921),(1089,130853629116561),(1090,1085498366039531625),(1091,122060489121946),(1092,8929066404872709161106),(1093,1121530454546858054),(1094,136904768495769),(1095,1139544860908855483),(1096,130304007086160),(1097,905332938857906342),(1098,563012083009683516),(1099,130854166061201),(1100,1094495120404332698),(1101,563012083009585200),(1102,1071953480082743435),(1103,132507124990160),(1104,9150404801464227528795),(1105,1040432681274515591),(1106,8634112159971199967296),(1107,544997684231667760),(1108,1053967122341167279),(1109,842273747041968275),(1110,2040052),(1111,12282380438),(1112,891810044139716743),(1113,70730351788215666627207306),(1114,16040878255),(1115,3689646084756601200684),(1116,136355885326525),(1117,12953551008),(1118,1004408832393609391),(1119,1094477526070509718),(1120,1094477526070542490),(1121,139104060407869),(1122,16712106185),(1123,1094496769940316310),(1124,133605831188693),(1125,8966135555399117086874),(1126,601697498931764164178862096518),(1127,15052993570294320398402),(1128,999919527894032538),(1129,47833118097433),(1130,1094498968359362743),(1131,68725584314442),(1132,30226503176130749723328530),(1133,8634076146574324023500),(1135,1116972981198831736),(1136,16711688225),(1137,34760565358550211042435099),(1138,1085498367919587521),(1139,563012083009732682),(1140,9298023770806375309376),(1141,1139543212648292528),(1142,30226503189645946920697890),(1143,134698563764284),(1144,170160127251569059650556660209604970692640),(1145,32437740740630),(1146,7933050323380293140618),(1147,1974449),(1148,213858904277035),(1149,1099011914909311159),(1150,62129655570505),(1151,16712098005),(1152,1071984819922813126),(1153,517963990765748250),(1154,9150638968851158327395),(1155,16712007873),(1156,16712081601),(1157,450391852064276523),(1158,7584186472),(1159,8486502191235264479426),(1160,7453250304037310570635),(1161,1139516820946133145),(1162,106115221422225),(1163,968389381893390362),(1164,9298276039463033012434),(1165,20605305834445075151186452002659123218),(1166,111608014364759),(1167,8855274888140710928435),(1168,127005875183766),(1169,12282175623),(1170,9150233614644098236448),(1171,544997684231815238),(1172,132507191918678),(1173,59927343505434),(1174,68727060914224),(1175,60752212194323608551833618),(1176,15905726568),(1177,414381199000559645),(1178,106114684551321),(1179,122060220809351),(1180,8892402629994643587232),(1181,16175161566),(1182,139104932995265),(1183,109413756493959),(1184,16711999671),(1185,100617193570454),(1186,9150675058121249792105),(1187,116009685147786),(1188,1121497469198024774),(1189,47832447057946),(1190,968376736571383955),(1191,7416487435122425118868),(1192,15772475614),(1193,62129319895114),(1194,562985691509096480),(1195,1139547611231781084),(1196,828746454143238177),(1197,6973711533054328791094),(1198,846779546028187787),(1199,16711688352),(1200,1842008535437951003),(1201,16980582643),(1202,9335146994218279608473),(1203,14899765334),(1204,68725584298016),(1205,1071887501331144726),(1206,563016478237302816),(1207,50583642390587),(1209,563000535318700064),(1210,13087408262),(1211,1824007881293578267),(1212,13429788193594314203180),(1213,10402136086),(1214,8670969634171383144587),(1215,12550758539),(1216,47832514355250),(1217,1121502421899804825),(1218,517963990765715478),(1219,1049439878985752726),(1220,73148203431966121018425546),(1221,8929224050653896802502),(1222,873796744135131270),(1223,7158165463548002771082),(1224,1071913892831838257),(1225,116560246309013),(1226,1053922586415644778),(1227,8670811983985437507616),(1228,409875400350056518),(1229,9298244511517399187660),(1230,102266997989527),(1231,1094477526070583435),(1232,292766415130460189),(1233,58830046847058),(1234,127005338419345),(1235,981890282352779328),(1236,2454431560583041301546289728946210),(1237,7181254691),(1238,409875400349663254),(1239,869297544165040273),(1240,8633918497494601515146),(1241,76473524208164645364777099),(1242,132506654728362),(1243,133605831123122),(1244,16175128798),(1245,1117019166324744326),(1246,15089999657227778498594),(1247,986394433816969373),(1248,1094443435035164731),(1249,8781717661405284794543),(1250,4612230989720387510304),(1251,1085496718316232879),(1252,97311141625888),(1253,1139540462862295197),(1254,1139540462862344379),(1255,68724846075936),(1256,549711876443155174014816510002),(1257,72846562340433964538658991),(1258,14362001441),(1259,132502896590993),(1260,7674638256168789745799),(1261,1058449279075868826),(1262,8781704123664878059658),(1263,10133700634),(1264,122060220710935),(1265,1071985369409781935),(1266,134697892724818),(1267,1121502422705299632),(1268,16174735535),(1269,277331515939597768003812868140),(1270,20771540470983943131799324541116284994),(1271,68727060889677),(1272,1085498363825406097),(1273,126456722931745),(1274,73753441132043929946374326),(1275,563012083009781840),(1276,16980582613),(1277,9335151511563212128460),(1278,1071984270166999215),(1279,122060219768855),(1280,8670987650769452613770),(1281,85217990074400),(1282,9150404801458388541468),(1283,122060220317779),(1284,16711614581),(1285,72845344589573134576918664),(1286,562985691509030944),(1287,517946396499173398),(1288,136904768495799),(1290,9335169527061367455956),(1291,563016481593196636),(1292,563013732679901276),(1293,106113610752145),(1294,623996742166783315452032155739),(1295,901257829432717505183217172523),(1296,6241755206),(1298,1085473625686122641),(1299,1094478076094660755),(1300,1139532215182966941),(1301,58830046847056),(1302,1094477526137757862),(1303,134702188167317),(1304,16711999641),(1305,601707171482019217629267410998),(1306,127005405601962),(1307,1099011914909302966),(1308,90069585792303233000374315),(1309,103366643761299),(1310,102158511920029105136517204),(1311,110016861793428818826592332),(1312,1085496717980950733),(1313,15973703895),(1314,9187523484983694737458),(1315,130853629149223),(1316,12175328519692197920838),(1317,118210788769875),(1318,136904767873081),(1319,58830449516621),(1321,3911160132179417456674),(1322,869298093920813089),(1323,7584055328),(1324,76472749431397802879500442),(1325,2150183033198864495656684560629826),(1326,138555177189588),(1328,68724845707293),(1329,864771402066083873),(1330,8191322751511597211786),(1331,1135044011537342665),(1332,16712106041),(1333,517972787932651562),(1335,8966135548799832473746),(1336,63227757641747),(1337,563013732276863021),(1339,96218677297201),(1340,9335119983615564906690),(1341,563013182588420181),(1342,2039925),(1343,1094498968963571890),(1344,73450582456316567458594962),(1345,8929066404873044705419),(1346,132502963740842),(1347,1040432681274695830),(1348,73450766937270304405881036),(1350,517946396499173414),(1351,1085497268340654256),(1352,134706416558269),(1353,563016481593163832),(1354,806213060897169490),(1355,8781690634855624401031),(1356,1089992620221554834),(1357,3689592037712043761698),(1358,563013732679901244),(1359,8634058116773456642074),(1360,522480785875066930),(1361,9298240007917839073450),(1362,15772115115),(1363,1958123),(1364,1925342),(1365,119856968712225),(1366,1080966175620202523),(1367,562985691509047338),(1368,297269464196800530),(1369,1089968428347703360),(1370,1071957328373563527),(1372,824256600088977543),(1373,1135043461848514738),(1374,129205167063215),(1375,1085464278964977830),(1376,8781690634858845749382),(1377,1035945574924869696),(1378,1099011912359174291),(1379,130854300278954),(1380,76473561178222231981219978),(1381,130854300287151),(1382,15973425327),(1383,12416573610),(1384,138548934844507),(1385,9003105614084372316335),(1386,136349912072220),(1387,136354072821850),(1388,981886983817895994),(1389,1139543212648366256),(1390,58829979648070),(1391,1094496769671348371),(1392,8634076146023963771018),(1393,968374537145409671),(1394,8670987648018593210506),(1395,138553096110173),(1396,4021872150410328367174),(1398,1117024657037033504),(1399,8486321992267675230262),(1400,6493974575657780330632),(1401,30226503189645946853589026),(1402,1139544862251368636),(1403,130853696299143),(1404,8781708649256550097071),(1405,1058448728514551943),(1406,1071985916481314991),(1407,136902150955153),(1408,8191322758107861549202),(1410,851283146326827183),(1411,96218677125255),(1412,1071953480082710663),(1413,1085484072456175761),(1415,8670969634721742692491),(1416,284756435391235138336974192674),(1418,7416311777694326096017),(1419,1139531114798727325),(1420,1139516821147680944),(1421,1139547607875936432),(1422,58830046847002),(1425,136904701657263),(1426,1071983720075223206),(1427,130857387704495),(1428,120410953367702),(1429,139104060145757),(1430,37481017459632089042616354),(1431,35737819283481),(1432,517972787932479526),(1433,16644243543),(1435,1094443435035205691),(1436,1974494),(1437,50033148035101),(1438,16644751512),(1439,1135035757280059467),(1440,999917325179338899),(1441,15503966383),(1443,128657222991978),(1444,133051108442199),(1446,96768768655403),(1447,15772401839),(1448,968375085693083783),(1450,73449401725068867697614982),(1451,76472675504782428916056208),(1452,9298244511517398925487),(1453,15973818543),(1454,9298280541963954241712),(1455,30238516133913),(1456,9187478466036227449016),(1457,127557711626392),(1458,1751936542622105623),(1459,58639839069350577686372486),(1460,131953609809974),(1461,12886081569),(1462,12953264273),(1463,1094495120404177043),(1464,129204428857483),(1465,9150688559029829476539),(1466,73146875099735434166681735),(1467,15973351590),(1468,517972787999858726),(1469,16175055023),(1470,130854166069423),(1471,8781704123664945242247),(1472,1135033558256771143),(1473,130854300278950),(1474,9298276032309361516649),(1475,9150639029324163661929),(1476,58829979664410),(1478,58830449500202),(1479,6752197464743073595478),(1480,842270998598467723),(1481,12684107832),(1482,522480785270988887),(1483,9298249016208954138736),(1484,106115490054319),(1485,136902151209135),(1486,544999334170386488),(1488,1099011914909573335),(1489,133605361377415),(1490,1842008533760188443),(1491,8191345281055143190685),(1492,1089977225179488431),(1493,1094478076094898346),(1495,1094477526137757831),(1496,1094498968694833299),(1497,1004403334030155911),(1498,999919527893614667),(1499,968375087236792467),(1500,16711999672),(1501,1094495120404078731),(1502,101167352111254),(1503,100617059246230),(1504,119857236893723),(1505,1974511),(1506,1139547611231748280),(1507,8486484121854260568154),(1508,1139516821147631786),(1509,1139544861982597307),(1510,1071953480081825831),(1511,117659959230487),(1513,133051108499570),(1515,130305751867434),(1516,133605361377430),(1517,14899929283),(1518,1094495120404390089),(1519,1094502817254269082),(1520,47832514355238),(1521,32439284244505),(1523,747680010643497031),(1524,106114684526745),(1525,138554573168781),(1526,1819518574713471015),(1527,968380582781444234),(1528,1139543212648169648),(1529,32989308665885),(1531,138555110088899),(1533,14942425704639981224002),(1534,168800160858396484364908316130058938368032),(1535,589329280918220283127345455136),(1536,15972311079),(1537,1094498968694874259),(1538,128108541304966),(1540,15053106169082238533698),(1541,19940793260981850140194676532354359330),(1542,1058470171944280203),(1543,837770698042949747),(1544,614082944101267425730824208416),(1546,123617129618052973334986786),(1548,68727262109756),(1549,16712081561),(1550,307042076882487431396084695084),(1551,71938982266263735066771542),(1552,37783396483989685127249954),(1554,589324142725232520416308838486),(1555,4612231004564197179424),(1556,1522279351986053138),(1557,50031806079018),(1558,136353804722361),(1559,4612203994514123972650),(1563,563012083009732650),(1564,4362567736),(1565,136355549724784),(1566,1117010368285606064),(1567,16712081465),(1568,132507124555951),(1569,30225580694797580572573714),(1572,8892402629995650211985),(1573,96768768688167),(1574,1751936542890541083),(1575,1089973376754573487),(1576,297135835747199956538173702168),(1577,117269494144199087408644130),(1579,76473450493255290010960048),(1581,963867638781313110),(1582,1121512869139595448),(1583,1085496715363344529),(1584,8191345281056015605907),(1585,16644178007),(1586,16107307089),(1588,7564079397712027549832),(1589,130854166061206),(1590,1121480429922320529),(1591,247613398103517356857091178519),(1592,1139541007517220970),(1594,76473265958251212253388978),(1595,299615947582657213401764790290),(1596,1116992772810219577),(1597,544971293066715168),(1598,1085498366040285360),(1599,9298239962829606625341),(1600,1080983767806246939),(1602,8486470663288422318214),(1603,539779337260333621221463228444),(1604,15052993575241854238749),(1606,414381199336103968),(1607,50032946708506),(1609,309515236398254127625542279202),(1610,837769592356388891),(1611,66498483964537087903039633),(1612,139104932544695),(1614,14462634693044667080722),(1615,563012083009536042),(1616,133603750527158),(1617,7674566196924947456136),(1618,7584153648),(1619,56631426211878),(1620,4243192539750297198647),(1621,65889777961274712714018860),(1622,72539681625894416395173932),(1623,1135035763588415581),(1624,1139547608614191288),(1625,986403777450582091),(1626,76473450493254742402875596),(1627,9187573050975391776947),(1628,9298212975317508390938),(1630,7181393949),(1633,8633945489401927565418),(1635,74962256307231153843945528),(1636,74962256289192566078259256),(1638,3959660566),(1639,869298093987963033),(1640,12886147105),(1641,10470228001),(1643,1080990361923018823),(1644,136351925338170),(1645,16644243600),(1646,138555109343356),(1647,136354408366170),(1648,981863887563653142),(1649,1135039057962598493),(1650,1135043455740518491),(1651,138552827641980),(1652,869295894964707473),(1653,106115221397649),(1654,1117024659184517152),(1655,10201727009),(1656,50583642456123),(1657,1135026965348057115),(1658,105565598990369),(1659,128655746220065),(1662,7121285486749087408273),(1664,76171182126845784897822768),(1665,119859653066785),(1666,623996742129952889802278699058),(1667,4612231017211802509372),(1668,73451025178174335816687755),(1670,4612231017211802509341),(1671,106115221364881),(1673,106115221545120),(1674,131955757875312),(1676,122607828852886),(1677,122607359090854),(1678,8486484144393913065499),(1679,1581233),(1680,12953542839),(1683,16174686353),(1685,9298240006267967332527),(1686,9298276037809067196448),(1687,76171477315288311585497263),(1688,1062978719843737770),(1689,981890282352754721),(1691,1135039612953428143),(1692,131956025802833),(1693,138552827412601),(1694,106114617442457),(1695,8855491117547673845819),(1696,106114617417881),(1697,539796867865449268948152836128),(1698,563012083009732699),(1702,1085494516071653521),(1703,57181517660235),(1704,50583642447931),(1706,8486470663288422555795),(1707,563016481458970716),(1714,106115489857681),(1715,136352395174045),(1716,544997684231815243),(1718,8966135548799832473751),(1720,118209782341785),(1721,14429905049),(1722,50583642447898),(1724,7932820613957418115208)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576200 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x128e05684270ebd 0x143e27d85150345 0x14560568a850ebd 0x19862b488030ae1) (w 0x6e427d818116b1 0x1a0c0dc8a848d07 0x1a0e056875f0052 0x60419e848d0cc1)) (q (w 0x2b43af84fb0052 0x2b43af84fb0346 0x19840d484848cc3 0xc7c37a86830e46) (w 0x7fe0ff82f8890b 0xaa44de852d0c66 0x1d643ae84570556 0xbe63ad89d50d7e))) (q (q (w 0xbe422b848d1321 0x14540c0875d067a 0x1d8437a872318b6 0x2b43af84fb0052) (w 0x128c3ad831f0eca 0x6045ae42f9890a 0x6e40d181b909f6 0xa4242876305f2)) (q (w 0xc7c056875f09f6 0x16dc17188ce85f3 0x11d425a84db09b2 0x1d7419e8457091a) (w 0xa428a81770302 0x13ec39a86bf0eb2 0x152c3ad80ad0ebe 0xbe40da87650a92)))) (q (q (q (w 0x2b43af831f0946 0x271c23142f98ec2 0xbe423280ad0ebe 0x30f217cc6db0052) (w 0x24f40148291037e 0x12da18fc0ad0ebe 0x5fc60f44858622 0x13ec56281b50346)) (q (w 0xc1c09a80f28947 0xc1e31c841281e7 0x36406d8c2501e5 0x2cf42428757060e) (w 0x12a428f8b0b0642 0x1344277859105ba 0x1d740bf81770aba 0x13ec0da81a30302))) (q (q (w 0x128c0da8c570e6e 0xc7c01482f90e6e 0x258c056875f09f6 0x129c41240f385f2) (w 0x2b43af82f91822 0xc7c39189d504da 0x142079c6db01e6 0x1d7c49482f996b6)) (q (w 0x2b462d4307815a 0x13ec19e431f8db6 0x1d7c079830710d6 0xa436d831f015a) (w 0x1bf41ba8b888053 0x1f4c39240ad8dee 0x1541ce884e81e7 0x3040898c8f1266))))) (q (q (q (q (w 0x1ca2183c45305f6 0x5e4428431f924e 0xf6c46744a384b2 0xe2c0f444d987ae) (w 0x9d42c74515871a 0x16464d780508a93 0x48433586ad0e5a 0x140406246398236)) (q (w 0x4644d046618b46 0x34406a864a8d07 0x1afe2b18d048d47 0x34145de8b050ac5) (w 0x22fc63584ff0a02 0x2ef411f81c5029e 0x3da10ec14f043a 0xf8c3af819f02fe))) (q (q (w 0x87410782110e92 0x8f4346879502d2 0x84610b80f7847e 0x1b6e39681190225) (w 0x121a108c14f0421 0x32041548ae10352 0xa4c35686db0232 0x1f42988d0506da)) (q (w 0x1e0c22b826d043a 0x1cb43c984ff0f16 0x7142d1850103d6 0x69c10881df04be) (w 0x46610e82110426 0x49c28084ff0d7d 0x4641328bab038a 0x17d446a4119843a)))) (q (q (q (w 0x604516815b128e 0xf8c3af412782fe 0x25404e81eb8d1a 0x5fc3ca8217131a) (w 0x46410e80f70e92 0x2444a681ea8423 0x1e5410881590c96 0x46410e80f702fe)) (q (w 0xb9422b89488233 0x28b44a3853e83d7 0x1e0c0f5879303be 0x3dc10e8501116a) (w 0x22ac32542118232 0x3dc10e8baf024e 0x56c54b8ac0824f 0x3dc10e81eb0f06))) (q (q (w 0x1e4c23283b70232 0x49e3c58211024e 0x26e04d809d0c95 0x87404d81270ebd) (w 0x22ac55a864a824f 0x49c10e84ff0302 0x1f24550878a824f 0x85c0e287930f06)) (q (w 0x84607b8a2d0a82 0x250410887bb0aed 0x3dc08c812702fe 0x8a438340f7829e) (w 0x34cc07941198e36 0x32c38b40f38e1e 0x22e420741278eda 0x8760e8825a8423)))))) (q (q (q (q (q (w 0xaf416084b30e85 0x95c137814687c7 0x44c04388b70b66 0x95c13785ae890f) (w 0x314a2bbc11116ca 0x15dc0898209189a 0x1afe1388577916e 0x64c25146db8552)) (q (w 0x21c36d84870282 0x30435741418226 0x1bd604087b4890f 0x1f923adc1291629) (w 0x2e3a3b2cbf102da 0x13fc57c47bb812a 0x1f960ee88388fa7 0x265422b816d1489))) (q (q (w 0x18fc3f287d3034a 0x83c0e285a3106a 0x77c32486250426 0x1ff60ee800f058a) (w 0x140431f81eb12cd 0x1f943e489950b4a 0x77c3248213041e 0x7ae3fe81dd001e)) (q (w 0x2eca3f2c5011071 0x1ff610781eb104e 0x454677891519a1 0x1ff63fe80508fff) (w 0xe5a401c26d1831 0x7740ef87ff12f6 0x1ff404e809500fa 0x7ac10980510f92)))) (q (q (q (w 0x27dc657481b841e 0x67c12e859f19ce 0x143428984d10352 0x295c20b8b63091a) (w 0x169427d80f706b6 0x84c3ff80510f92 0x7ac04e8095041e 0x26120f5c81b0ffa)) (q (w 0x3dc37247fd85ca 0x206e550876a8fff 0x5fc0cf820f104d 0xe62412c21303d6) (w 0x20940284839875a 0x1cb463f82a8904b 0x20e641c857890a3 0xcd225ec3190979))) (q (q (w 0x4542dc8b6b01aa 0x4540218b6a866b 0x168c0c28aa290d7 0x23760c08d309157) (w 0x24562d18a43005d 0x3452422c84500a1 0x1074646492986b6 0x24f662681129267)) (q (w 0xf523eac7d50225 0x86a1eacbbd104a 0x5c45f4941904a 0xb1c46a40178032) (w 0x1cba4a3c00f0c4a 0x252639587291542 0x25361248b5b0af9 0x1444b3c4fb0a3d))))) (q (q (q (q (w 0xb642af864492e3 0x26160dd851e8c8b 0x29624a0c941042d 0x259a4c8c2d90706) (w 0xd6c5fe4967894e 0x55411e8214938f 0xa4c4254155812a 0x108e2248422842b)) (q (w 0x3182425c5590a71 0x14044fe4a138892 0x288e5ed8a6493fb 0x1982459c0091165) (w 0x2f6c487466189f6 0x20c627f8830921f 0x294a11bc2d9046d 0x1ac6aa4a2d8276))) (q (q (w 0x9e16c80269487 0x101a522c2bf1621 0x4ec48d44038806 0x191616a8644880f) (w 0x264248dc5691375 0xb5411b49918892 0x26ee27b8cb4846f 0x2a22013c363004d)) (q (w 0x13fc15743638892 0x294606e8b90855f 0x622010c0210035 0x9fc0ed4189811a) (w 0x294e153894b1302 0x178252cc27b14e5 0x53c02845e1908a 0x8ec3df8ba894bf)))) (q (q (q (w 0x2c64532c0510bc2 0x2502536c5e10476 0x1784536823b02c2 0xd6c5304a6594ca) (w 0x27dc2468a1094db 0x19ac63286690bc2 0x1445a78a650ce2 0x297c4a04845908a)) (q (w 0xadc096829a9423 0x178411d81b713ce 0x144690884514ca 0xccc18e423b8626) (w 0xc764ce853c8627 0x27f2199c227054d 0x168c1ae449f893e 0x17864558ae486bb))) (q (q (w 0x131e27584c7113d 0x33427a849f00a1 0x168c16d84490146 0x28c06684f4893f) (w 0x13d62d182db0892 0x168c27a8c4100a1 0x454081869689eb 0x1a1404086f68d2f)) (q (w 0x28044308268908b 0x1c2c02848ab8b46 0x290c27a8a6f13cf 0xe144db82d9093e) (w 0x13d61f68770893f 0x16244fec41d15ad 0x2e0c05b4a0199ba 0x25c1e880130032))))))) (q (q (q (q (q (q (w 0x5fc2d1887a8027 0x144009800f14cb 0x1632539ca430b46 0x29d666e826d13fa) (w 0x266a4fec9fd19b9 0x266e2298ced06a2 0x266c08a88bb19a1 0x29bc5398a7513fa)) (q (w 0x1ad416d82d50b46 0xe1429c83b30a82 0x290c0668449093e 0x337a1d9c2d9136e) (w 0x168c668899b19ca 0x6400189dc9337 0x14404c83d105e6 0xecc11d81df1336))) (q (q (w 0x1ad416d82d90b46 0x33424f8385136e 0xecc04c89208767 0x240a989dc9243) (w 0x168c028892114de 0x24861d9849f070a 0x704500840108a5 0x336c4fe8cd10b46)) (q (w 0x150435a89fd19da 0x33422483850a72 0x32e2066c92119a2 0xac084440199e6) (w 0x40a015c0e701c6 0x62c51a41038532 0x29bc00480510362 0x127c1c280cd0476)))) (q (q (q (w 0x54c2e440cd8766 0xecc16a848b0fba 0x22ea066c9b7019a 0x4546688cd3051e) (w 0x33606680508213 0x1421d9c29316a9 0x2e22245c5a3164e 0x1354655449f8196)) (q (w 0x15c4486822507ca 0x127c3b886f70eda 0x33c41d5890c844b 0x8943a1876b0f16) (w 0xe45f580a28757 0x1c5c37a868c8147 0x1e235ac6ff0eda 0xbe2490ca2f1762))) (q (q (w 0x168c56642f98b46 0xd6c35a499b8afa 0x27760b088b0936f 0x266e17c899b00a1) (w 0x159c51b85e100a1 0x27f606684491336 0x27f4152807d1a31 0x280622480510bc2)) (q (w 0x41a073c86101cd 0x28e08181370146 0x1dc05186971401 0x300c07380cd122a) (w 0x11242f082990b46 0x35c44fe823b00a2 0x14fa051c9fd00a2 0x15f2073c38f03c6))))) (q (q (q (q (w 0x159c25481039596 0x3346508a3705ba 0x131c028870b036a 0x2df42d184490146) (w 0x168c0518051036a 0x41e0b089428147 0x17862d18b7d00a1 0xae08a802b0d2d)) (q (w 0x83c2be816d0bc1 0x3341e2853f1232 0x1a5e08385e0841f 0x1e843b6420f841e) (w 0x114a3d0c41d0ed2 0x119c628494395ce 0x1ea423c847705ee 0x1dc02f8bb08f53))) (q (q (w 0x27f659f877280ef 0x1b4e34686d30dfd 0x264c07c80ef1199 0x5ac05b88b10172) (w 0x2fdc1e283c302d2 0x1440668abb1232 0x3bc0b682e081df 0x3be02885a3034a)) (q (w 0x19a42608a2b0cc5 0x6d44b38a1c81f3 0x3e41a884c10cc6 0x168c44140f98cd2) (w 0x76a170c05102d7 0x130422948b183da 0x33bc02880f918ca 0x112405180cd05c2)))) (q (q (q (w 0x20443d940ef81de 0x114c6328a5716da 0x5842d18167067a 0xac41478ae702c6) (w 0x314207cc16102c6 0x23c43d082e1844e 0x1c941ad84090922 0x1b043b387690dee)) (q (w 0x1074212842907c6 0x8a417043e389a6 0x2b7420c860705c6 0x1c14399835b0882) (w 0x1dcc3a986cf0efe 0x295c65783e30f12 0xf8e1ce885885c3 0x235c1fe82fb00b2))) (q (q (w 0xc44220841d12d2 0x1e2c3cb87790eda 0x58419e80f905c2 0x92c2d1852302ce) (w 0x58419e40f98292 0x1cc2170c5a302ce 0x1ccc2be841d1aae 0x58c15b8cf71a06)) (q (w 0x454224816702c2 0x3e417086390242 0x122c22483b701de 0x159a051c20f0146) (w 0x83c0518a371336 0xfa442740a3819a 0x1c24388871b0192 0x106c1ff89ab0196)))))) (q (q (q (q (q (w 0x3be18889a30832 0x29bc004818b0fc5 0x3be2d180ef06da 0x33dc3da83e918dd) (w 0x106420d86ab1226 0x1ddc3a18cf1068a 0x62c23040f98d8e 0xdb453781618012)) (q (w 0x1a2c0288acd01f2 0x1bf438a878f07da 0x203a077c5a301de 0xfa41d18b65061e) (w 0x4542298ce1096e 0x2e41a88b0b09a2 0x59c0b2851f0a36 0x6d45668177034a))) (q (q (w 0x58453783c50346 0xfb43428051036a 0x1dac37b870f0ee2 0x3bc36087390ece) (w 0x33465084490b46 0x3be0518a370ab2 0x168c16e8b0b18f9 0x23dc2f080ee81f3)) (q (w 0x1c1c3da872481df 0x41c677807d0552 0x1445be81b30352 0xa92083c23b0b46) (w 0x2df40d9813716ae 0xac34b807d00a2 0x24542d1810704da 0x8ec60184490146)))) (q (q (q (w 0xae0668d7300ee 0x41e08a81050b71 0x15c209bc3c51ad9 0x1bd434841618f62) (w 0x1ad40b087030ee2 0x3b4668820f9992 0x1124245854105c3 0x3bc0518a370ab2)) (q (w 0x484398433d8056 0xc44227896e87fb 0x48467b870708c3 0x13c53744919a06) (w 0x8941b685e190b2 0x11ac0cb8331183a 0x295c1ad890d0a26 0xafc1d542258a46))) (q (q (w 0x144c4868197044a 0x30043d443ab86b6 0xcc41d583e90f0e 0xe8c1ad890d0a26) (w 0x110462843ab94ae 0xbf4303c74f0ee2 0x1bb235ac4690ade 0xe8c35a41198232)) (q (w 0x1e5235aca570756 0x1ce637f872d0452 0x5023a9c1190d6a 0x1b243a3872d024e) (w 0x1e8666486ff0ef2 0x1bec39480cb0281 0x2e743b4873f0d8a 0x11a417e860708d2))))) (q (q (q (q (w 0xe8c6648cc70756 0x1d4c66387a114ae 0xedc19e80a70922 0x122c2a085810b46) (w 0x28c0158a370ab2 0x1ed20a0c44901de 0x1b1437d844118de 0x118419ec7690e7e)) (q (w 0xfa41f284690ed2 0x1782230c571173a 0xdb41cf82e30836 0x32c24f8add163a) (w 0x11843c3877d0ee2 0x12821cfc52306b6 0x34fc3e7866b052a 0xe7e6638cc9073e))) (q (q (w 0xfb43e789130d19 0x118638b87951a7e 0x14469e81150d69 0x11842c085a3014e) (w 0x15042ac839f043e 0x22441584491946e 0x15bc48644a18b3e 0x295c1d58ad88bc3)) (q (w 0x141c15b811507da 0xa542f087d90352 0x87c2c0835b0942 0x87c23089150b46) (w 0x15042ac83b7073e 0xa5445043ab8892 0x1dc41ad84910942 0x118448a83ab0e36)))) (q (q (q (w 0x5041db839f043e 0x28dc2a085590916 0x112405180ef0056 0x3be20f83068057) (w 0x13240bb8c2b0cc5 0x6c4158826d0b26 0x5062d1805116da 0x26dc66f8b3b15a9)) (q (w 0xac51b814119a6 0x2d20a0c4490146 0x50432c8cd9025e 0x28dc09b80cd1242) (w 0xa5468f82b08283 0x83a0a0c0a30282 0x83a183c44919a6 0xc1c14a88bb022a))) (q (q (w 0x15040a0821f0486 0x112424580a3146e 0xfa43ba833c8283 0x6ac2bb420f973a) (w 0x1df439882ab060f 0x83c38186cd0e9e 0xd6c66484530746 0xf946478c6e841f)) (q (w 0x1e5409387b507d2 0x1de4364876d0e8e 0x83e10787170dfe 0x123c1f483e50449) (w 0x271a112c71f0e52 0x1bc437c83e907ca 0x46411282290df6 0xc1c36d42258e72)))))))) (q (q (q (q (q (q (q (w 0x1b343a7877d0e62 0x46439c82250e06 0x15042568581041e 0x87c05c420f946e) (w 0x4843968023173a 0x2dac66883fd13e6 0xedc0a0820f022a 0x4dc01580a30892)) (q (w 0x4de51b85410916 0x1a5a0a0c4c71375 0x337c66c87b500fa 0x4dc6b9823b19a2) (w 0x1124051802b0282 0xae05189630b46 0xaa09bc9630145 0x269c4d1420f93ce))) (q (q (w 0x3b461c872b0e4a 0x8c09a42258892 0x14456380b7016a 0x97403c820f044a) (w 0x1674447826d0526 0x24542d1853b11f6 0xac07380a3019a 0x2d61e2836d026e)) (q (w 0x5fc00781510041 0xac07385a310f6 0x1441e183c5058e 0x1cc41f6867c8043) (w 0x99c13682a7026b 0x3b443d817f01c2 0x168c36e80510b72 0xac07384490146)))) (q (q (q (w 0x2e243c7420f826e 0x44c3698161108a 0x58607680510e16 0x13bc16e80270079) (w 0xf40848160807b 0xa4c13380bd0b3e 0x58c0b7801a807b 0x3c01e89dd0562)) (q (w 0x1dc1078293102a 0x122c06689150042 0xac07384490146 0xf141b682c7026e) (w 0x2d429b85410786 0xf1405a85370f86 0xbfc1b340218056 0x146c28f84ef1616))) (q (q (w 0x2b1c028403d8586 0x13c40c288aa80ef 0x2d600182f305ae 0x5862d18b0900a1) (w 0xac20afc16302bd 0x21c40b7c1b116e6 0x3343ee880101e2 0xac46a813701ce)) (q (w 0x299429c853f038a 0xac0108051012e 0x27a078c3c902be 0x8446a80f102c2) (w 0x4d20b0c02b01ce 0x3b4107ccef0556 0x6a402888430366 0x3c404f801502c2))))) (q (q (q (q (w 0xac01088d501ce 0x6cc1074015826e 0x2d43ee8af70352 0x3b42cf85a30586) (w 0xb74254803c81e3 0xf616184ef036a 0x167c01e8b9901e1 0x30e409a40f18b46)) (q (w 0x3c4136829101da 0x14fc22480a3122a 0x122c09b802b11aa 0x8400a83d102be) (w 0x1e52078c051019a 0x144437f872d10ca 0x4540d481b318ca 0x1f7400c8b51034a))) (q (q (w 0x167c268803d016a 0x168c24588d5122a 0xb0c078805102de 0x14e40af801507a2) (w 0xac09b80210a7e 0xf606684490146 0x24844a7801305e5 0x3c4028803d0526)) (q (w 0x14e40af801507a2 0x122c06685a30042 0x337a009c02b0146 0x88422e401592d2) (w 0xae4e287708043 0x2bda01ec5a3112d 0x2c2051c1b30b46 0x2e4c2ce40b18126)))) (q (q (q (w 0x3b417081350a82 0xa5c4e1859e816b 0x11242d180b50162 0xb24051800f122a) (w 0x58c5e28adb02ca 0x4c22f816b02ce 0x2af40d98b71007a 0x2cdc66c40b58366)) (q (w 0x204409a8cdd19be 0x3360b281630162 0xd92078c2d71909 0xfc02383d105fe) (w 0x2bc4099809301e2 0x2af40d28165019a 0x3c1c7845f0b46 0x2dc400982c90146))) (q (q (w 0x2a1201fc0b50366 0x245a066ca8f097e 0x35e2078c96919e6 0x45466881358046) (w 0x24c2ad80ec826f 0x1c941e883b512aa 0x4dc07887730e1e 0x1124039838f122a)) (q (w 0x6cc07c82d905e6 0x250c05180130592 0x24c0308cd1032a 0xe3c2248a4307a2) (w 0xb6417980b5001e 0x3e406683510146 0x117c01f82c907b2 0x6cc5b8803d0026)))))) (q (q (q (q (q (w 0x23fc4628a78807b 0xb2448a855912ae 0x31e4153403f8026 0x1ce2ce826d0cb6) (w 0x199c3358c791739 0x150422f865b0cde 0x4c48a803f00e6 0x1c9201fc03d16d6)) (q (w 0x2d6399807392d2 0xf45b589690ce1 0xf4224803f0cc6 0x85c0b68cb6807f) (w 0x336c0a7823f1082 0x4c632803f1ae6 0x6d4420403d807a 0x346c0b389d2807f))) (q (q (w 0x4c01e81b50b46 0x5600a8cdc807b 0x142066c5a3113d 0x5b45bb403d807a) (w 0x55c34b83c90912 0x4c01e85f50b46 0x6cc492865681e3 0x196a07cc1a50352)) (q (w 0x2daa07cc0f91106 0x54c5dc80f91106 0x17d42d18051159a 0xf60788013007a) (w 0x142078c15302d5 0x3e600985f506ba 0x1d9418282950f89 0x1dc15b4137837e)))) (q (q (q (w 0xf42d181bf022a 0x1de07c8013097e 0x33ac1a881710a3d 0x6fc2d18cdb002a) (w 0x45403b893882af 0x168c48481bf02ae 0x216c0664077807a 0x2b9c00a835119ba)) (q (w 0x2424136807719a6 0x14200ac449007a 0x5c447284bf157e 0x6fc00a82b102c6) (w 0xf42d1801301f2 0x5c4585836e802b 0x21bc56d81370aba 0x24542d180150eca))) (q (q (w 0xf40df80130592 0x23ac07c401581f2 0x215a03bc03d037e 0x90c6a080770e16) (w 0xf407c801500a2 0x3504385829a802b 0xf40d882430562 0x4c2d189e300a2)) (q (w 0x1de01e80510362 0x2b6423d8d1d04b1 0xb7c449814908a6 0x14cc2ae83d105ba) (w 0x2fbc01d8599068e 0x5dc0c184bf098a 0x115416489150892 0x31941b48d410ca2))))) (q (q (q (q (w 0x54158826d16da 0x1dc58c88a908be 0x4c02881b10486 0x1440d881a3007a) (w 0x1b201dc03d0b46 0x1574152807b00fa 0x68c25f85990a6a 0x2dc4051800f071e)) (q (w 0xa5408a813101c6 0x11242d182b1056e 0xabc0d8803b122a 0x2b2c01e80130592) (w 0x14401e85a30362 0x1440d888a880ef 0xf4009807700f7 0xf403d801280ef))) (q (q (w 0x9b44e0867a8027 0x47c0de82b50212 0xf401d811519de 0xac42a0880280f7) (w 0x114c63281bd115a 0x1ec6768245083a 0xf401d8015083a 0x1ee40881a4802b)) (q (w 0x33612280510362 0x15f40b6881700a1 0x13d2071c2451022 0x1e72066c685019a) (w 0x1bd438e83ed01c6 0x543828693023e 0xec22485a3019a 0x4c03b803d0476)))) (q (q (q (w 0x56049806c8027 0x20b434d82870e39 0x2d420e8d508077 0x14201ec7330e0e) (w 0x2b3c05b407782b2 0x104454c8414816b 0x9d40e8879a816f 0x1bea066c25904b6)) (q (w 0x8ec01440e3811a 0xd6c39640f9865e 0x4de18d85fe8263 0x14fa0abc35b0e2d) (w 0x103c4c680610c4a 0xe2c49b831b079e 0x296a0b0c0130846 0xd3c0b6c327057a))) (q (q (w 0x25cc0cb85ae82df 0x28b20b8c2a90b1e 0x3aa0d1c255031a 0x2e8c07c40eb85f6) (w 0x21943c741bf87ba 0x1cc2107c72b0dfa 0x85e3968729114e 0x8961728457124d)) (q (w 0x1c3c06180cb0d35 0x23432b429b9782 0x89c39242e18226 0x325437b43078d0a) (w 0xcf61ba8188865f 0x1dac3ab82250ed1 0xf6c64443478ee2 0x4c56f435d88a6))))))) (q (q (q (q (q (q (w 0xda617b88ce86cf 0x12ca1b7c52314cd 0xf3a1cfc325065a 0x1c4a1d5c013070a) (w 0x1bf21e1c71508ae 0x1f740ca43c595de 0x1d84469868e8793 0x1dec5ca875887b3)) (q (w 0x118623684670ece 0x285a08ec11d0d21 0x145ba447b883a 0xe5403284448913) (w 0x15221cac1df11aa 0x122e50684530a12 0x1246153856d1831 0x7d6117856f03e9))) (q (q (w 0x162c28881f30fe1 0x8ec60a86988943 0x128434e84e10953 0xfa42268c0903ea) (w 0x150c34f86950d4e 0x12a434e44a1884a 0x1a9c34d803b04f6 0xdf201dc5810d2a)) (q (w 0x1a642d4820900aa 0x1a742db823b03de 0x2a7444d89bd0326 0x184c5ce8a3d08b2) (w 0x30245fd880f0c52 0x12841ee83e9089a 0x1a9c56884250852 0x150c2c0869f0d2a)))) (q (q (q (w 0x7bc2bf44a18d62 0x150c2b88b9d092a 0x92c144449589c2 0x12540fa81f30076) (w 0x137c46785f70be6 0x1a9c42e8a1709c2 0x150c50c869f0d2a 0x128435883e507d2)) (q (w 0x79445c853c8077 0x125600985a48513 0x128625386df0af9 0x4c16c8385121d) (w 0x15644fa884a894f 0x12fe1a286aa8953 0x221218ec31d0af5 0x2e3436344c786a2))) (q (q (w 0x34da26fc13b027e 0x62c56744f58b02 0x56404e821b117e 0x198424a451b8006) (w 0x28e42e0451b8a36 0x174422d84b50276 0x6b42ed85df0b8e 0x27dc0c98469091e)) (q (w 0x12d20d6c4d31136 0x1dba29dc13b027e 0xa3c512455d997a 0x15ee06c85e28adf) (w 0xd022bfc439174d 0x1541ff45938882 0xa9a2d4c0c90226 0x3ae2168a6101d6))))) (q (q (q (q (w 0x1552216cb4f0dcd 0x15563bd86cb0542 0x8222e0c0330b3d 0x20408985c7849e) (w 0x178627d89f08bbf 0x222413588250189 0x19fc4bd45f38a02 0x14442a682a88bff)) (q (w 0x6a45598a5706b6 0x19b44eb883d0f26 0x1536373817f0cfe 0x17fc2a684fb0be5) (w 0x1b9c001800902fe 0x7ac59e454d80fa 0x18c0f4809d012a 0x44c05e826b131a))) (q (q (w 0xf8a0f5c07d0e9a 0xbec22089a311da 0x1b2c3b78969083a 0x22cc33f878d0ef6) (w 0xf8e2a68649009e 0x1e4c2298509096d 0x10541e684170616 0x6a4061876f10f2)) (q (w 0x9b414982a90d5e 0x1e6c409872f16ce 0x184032811307c6 0x1b9c3a68649131a) (w 0x7ac0bb878d00fa 0x1e4a1e6c67f0a9a 0x1b9c3368a570376 0x230c15443e38cfe)))) (q (q (q (w 0x12dc26889cd0e5e 0xf8c20b84110616 0x1e3403e8113017a 0x19fc2a681eb02ee) (w 0x1b9c1e68b090352 0xd5c1718adc8be7 0x18a425c880f08b6 0x25dc20c83f70b4e)) (q (w 0x1b2c3b780c90836 0x116e3c6877b0e96 0x1e4c15481b90e5d 0xc2c25b84d30b0e) (w 0x116c2f984110f36 0x44c1f180bd082e 0x1b9c1e68b090352 0x7ac0bb878d00fa))) (q (q (w 0x31a21e6c67f0a9a 0x104419cc3210672 0x44c05e801108b6 0x105c03e867f0cda) (w 0x1924459845a87c7 0x44c3c98a5707c6 0x5dc1e6819b09f6 0x1f433f86e703d6)) (q (w 0x1840ca41eb8a9a 0x7ac57d8649131a 0x7ae373874d0a9a 0x19221e6c4d11891) (w 0x9621f1c0d301ae 0x1754336445b84ea 0x964136827d0d5e 0x116e373845b0e5e)))))) (q (q (q (q (q (w 0x19b2182c3050f89 0x161e373854d8376 0x71403e820102b9 0x1d3462b415d843e) (w 0x1042100c6e709f6 0x12143b7843907c6 0x13ec5bf878d09a2 0x19b22f9c6e709d2)) (q (w 0xb7403880650eb6 0x104c1ec83ad10fe 0x10e41f184490b3a 0x17cc3a684850ede) (w 0x1b9c27d8b7f09de 0x13a43c684b70616 0x92c419820109a2 0x1e6c12c826d0b0e))) (q (q (w 0x177c347406588b6 0x1c0410f82430403 0x194397823b103a 0x196373825904da) (w 0x96c155815d0225 0x144a0aec1a90e5e 0xa7c55943ad928a 0x8020aec6e702ba)) (q (w 0x9b4158821f048e 0x1afc397420182ba 0x1dec3a586cb0402 0xf664ef880c8403) (w 0x1dec089807f0bc9 0x1cbc13883d90d1e 0x7bc10087010476 0x80612d8259038a)))) (q (q (q (w 0x7bc2aa835b0759 0x1e4c3cc894504b2 0x116c032820104b6 0xbf449842018e5e) (w 0xddc04489ac875b 0x8ec0ad820086ef 0x1b9c4a58701034a 0x57638c85a302ba)) (q (w 0x16d42cf83ad119d 0x323c22983a3082e 0x1dbc1ad805304da 0x1124089825b04b2) (w 0x1e6c3c9815d0ec2 0x1b2c38c845b00ca 0x1e6a032c77b0e96 0x105c20e84d11396))) (q (q (w 0x157458e84850d5e 0x1c020aec4490ede 0x20c046868f177e 0x44c03e815d0ec2) (w 0x5dc03281810f1a 0x6cc33640658dce 0x19437387d102bb 0x8a4408879880cb)) (q (w 0x1b9c0d281490416 0x4a449a872f0b46 0x80444b87008403 0x19408885a30dce) (w 0x168c3738acb0cfe 0x76c10642018cda 0x294c0ba82210292 0x2124380808d05f2))))) (q (q (q (q (w 0x1d2c05180230c92 0x1d842d186e7107a 0x1cbc061876f0892 0x194060871916da) (w 0x804357815f0cfe 0xaac397415f8cda 0x8062be888d043e 0x8043cc87db1565)) (q (w 0x6a43738513091a 0x15343c942018cfe 0x8060af86e70402 0x6ec1d6c35b0f25) (w 0x8040af86e70cda 0x5760ae86e682bf 0xbec1f3832d0a41 0x114c5e9858d0b1e))) (q (q (w 0x1d82100c68f0e96 0xf663b784491692 0x80633f8201083a 0x1b9a1f1c4870e31) (w 0x89c4b5445b917a 0x21043808081165e 0x168c373845b0e5e 0x121e0ae815f0d1e)) (q (w 0x1b9c42083330e01 0x5740af868f0cfe 0xf8a277c48704da 0x13bc3978291052a) (w 0xf8e33f8065090e 0x8040e382230411 0x2041f1879b0e32 0xf620e3c15f0d1e)))) (q (q (q (w 0x71c14786af0186 0x1c0433f806504da 0x57422d815f0476 0x194277872e80cb) (w 0xc442d485b480cb 0x10b20aecadd06d2 0x1b2c0ae415f80ca 0x106c1d1877b0e96)) (q (w 0x57c3c6867f08a6 0x57e265834082bb 0x314417e8ae911f9 0x104405e811302be) (w 0xb7c3d18a210616 0x105c3bd874b0d96 0x19433f84530746 0x1e142b4815d0ede))) (q (q (w 0x293c238890c838f 0x203a100c4d51442 0x1d2c36582f7127a 0x1f41d1867f0ef6) (w 0x88e03281eb0e32 0x1e8c185897b0821 0x71c1e9807d0446 0x1e1410084170ec2)) (q (w 0x5743b785a50a02 0x19fc229878d0dce 0x13744a941c780ca 0x1e144fc81c7076e) (w 0x105c37385a50a02 0x1dbc032867f08a6 0x12bc6a7415d82ba 0x7ac49e8718838f))))))))) (q (q (q (q (q (q (q (q (w 0x1e8c16f83d300fa 0x804486880f038e 0x1d2c3658785128a 0xfa422983a30ef6) (w 0x19fc3cc83dd0ec2 0x1e343738b4300ca 0xa9a0aec06502ba 0x11744de8a9d03ee)) (q (w 0x1cbc2468906838f 0x114c17e8c09038e 0x1e6c44d89f70e96 0x1dec33f878d02ba) (w 0x6b454e41eb8d96 0x71c0f587990ad6 0x27dc44d82fd1812 0x1b2c3c6815d0f36))) (q (q (w 0x19fc229877b0e96 0x16920aec065085a 0x1e4c37384fb00ca 0x26f463d415d82ba) (w 0x1b9c5bd83ac835b 0x1f02032c15d00ca 0x64c17d83e503f2 0x246a0aec2a70ae2)) (q (w 0x6940f5c15902b6 0x8061828bf083ef 0x88e08985c7054d 0x196a182cd2f0b49) (w 0x6cc36a43698476 0x1b5441183690476 0xc2c47143698476 0x10442618268875b)))) (q (q (q (w 0x239c25a830b02ee 0x115c6a243d989a6 0x22d45d0802e87c7 0x21f41fa852e885b) (w 0xfd62a181d110ba 0xf6c2288af3069d 0x203a22dc2e50782 0x192243c4190836)) (q (w 0xa546b244af94fe 0x4546b244c3822a 0xe143d38b0089bb 0x8ec57f85670ac2) (w 0x48433e84490986 0x137457f88b88987 0x130e090867d0986 0x48433e81151175))) (q (q (w 0x744085887c89bb 0x14f44ce83ce8217 0x87c08580650716 0xa3c33d826d0892) (w 0x6f415b823b0cf2 0x19f408a84c309ba 0x42e6698cef0242 0x21f434989c100c9)) (q (w 0x32c52a826d052a 0x19e4669810b0d0a 0x19dc090867d0476 0xa4456582b08217) (w 0x2bd42ac8c2c837b 0x13ec55e82910562 0x1f4a0dec1b1037a 0x2b2a15bc2c9058a))))) (q (q (q (q (w 0xf1c0c0856309f6 0x8ec0d882b11636 0x6f602881bd0522 0x192164cabb00c9) (w 0x22dc12a44c38a7e 0x9dc0e6825689bb 0x13be3f4806484ef 0x19229fc7bf00c9)) (q (w 0x5245a6454d946e 0x2e8428a82108aab 0x14562d183ca8423 0x14541b684871345) (w 0x2b7416f82e30b4e 0x1e1c366877d0e9e 0x1dc43c783110b52 0x168c108835b09fe))) (q (q (w 0x84627d8795116a 0x26641ac835511d9 0x1df43b883110c02 0xd56172878f0d9a) (w 0x24641acc36d0781 0x1a4401280b48a2b 0x26cc4c983df0cde 0xd544658515162e)) (q (w 0x1d8c052808d05ca 0x9ac37187870422 0xc13488c10e06 0x1e5427f88b50b46) (w 0xff205ac87b09f6 0x1ac2108c1151a7a 0x47408b8731051e 0x9a405a82110d22)))) (q (q (q (w 0x1f74583866e816b 0x2d63a8826b016a 0x9b415489230239 0x8ec398815914ee) (w 0x9a400280b503d2 0x45c51d88de822f 0xf8c2a5808a823b 0x1cc41fe879d0552)) (q (w 0x32f435883090526 0x64413686cd0efa 0x115c5c683110966 0x4743c380b500ca) (w 0x1943c384570a5a 0x2cc208ec1c5016a 0x11243b182e5148e 0x4743b88ae10b46))) (q (q (w 0x2d403287870f1e 0x1c2c08b88df00d6 0x6441bd8ab0823b 0xc445c685310966) (w 0x53c3e4878f08ae 0x2a0c125874f0ee2 0x2d43c38065038a 0x27240d24211823a)) (q (w 0x1ac40a78661024a 0x1cc4134826d162e 0x32cc47341258476 0x275c337414f912a) (w 0x4943ce814f0f2a 0x1e3c22b853106da 0x2a0c1368211181a 0x71408b811d04d2)))))) (q (q (q (q (q (w 0x2d423180650f0e 0x1b8c03240b584d6 0x4761b38064822f 0x1ccc3958d070e59) (w 0x10f40e182a8824b 0xfea0a7c7170e5a 0x2daa0e1c2570a4e 0x2bfc67742118366)) (q (w 0x6dc4c1435599a6 0x14560cb84e286cf 0x1e2a01dc03b0d59 0xe540144527970e) (w 0xca42c4455d81f2 0x16d43088a491442 0x3241bb4561869e 0xc7e18f872c86ef))) (q (q (w 0x161e0e882210345 0x1921c5c38b00c9 0x14f403245398a72 0x117e22f80648a7b) (w 0x1922b2c5230ac9 0x148c23245898fba 0x14d629a806488cb 0x7a2299c53300c9)) (q (w 0x148c1cc41e98a46 0x15662ac80648733 0x1921c2c38500c9 0xe4403243898712) (w 0xe3e1c780648723 0x19229bc53700c9 0x148c0f341df83be 0x156e2ad806483cf)))) (q (q (q (w 0x1920f1c1e300c9 0x226403241e183c2 0x118e29184628b1f 0x1922e3c8cb00c9) (w 0x148c50a45df9232 0x17fe291898a8be7 0x192303c96500c9 0x1e7c03246139192)) (q (w 0x192629189888c53 0x192307c60f00c9 0x2a0403246618db2 0x19de2918a5c8cdb) (w 0x19233fc5231505 0x148c548468f9466 0x1a6e51380648d2f 0x19234fc81f00c9))) (q (q (w 0x2e8c03246af95a6 0x1afe5d080648d6b 0x158a365c523172d 0x29bc03245638a46) (w 0x1b565dd80648da7 0x19232ac65500c9 0x2f7403246d997be 0x1b7e5ec80648dbb)) (q (w 0x34121e3c523078d 0x148c62746e38a46 0x174e2e980648dcf 0x1921c3c523070d) (w 0x34240324701933e 0x1c7e5b780648e33 0x192017c02f00c9 0xd8c03244238846))))) (q (q (q (q (w 0xe5e291839686c7 0x1921c9c5230725 0x148c41c472f9096 0x1d3629189488e97) (w 0x1923a7c94700c9 0x148c25e4445888a 0x1d4e2918888897b 0x192201c5230805)) (q (w 0x18840324017802e 0x2de29180b68c43 0x1923abc96300c9 0x58403243b38766) (w 0x33629180cc82c3 0x192009c01300c9 0x4dc03241bf837e 0x39e0738064826f))) (q (q (w 0x19224ac49500c9 0xa2403244a98952 0x146e28d80648513 0x1222230c52308c1) (w 0xc7403244898a46 0xf261e48064863b 0x1923acc8c700c9 0x148c27e43ab8756)) (q (w 0x129e253806489fb 0x1921cac39500c9 0x10b40324305860a 0x1962ae8064885b) (w 0x1c5a100c4f70401 0x29ac392443d887a 0xd0c13445238e52 0xe2c570455d8d36)))) (q (q (q (w 0x1d8e2808b248ec3 0x12d23b2c4570969 0x1bf23b7c485178e 0xdb424f477b890a) (w 0x1e362478b788f0b 0x1e4e37781d10e99 0x1a3437f8227141d 0x265c02847998e5a)) (q (w 0x1e7e0a989a48f37 0x1bba3d0c11f0cf1 0x45469e47a78242 0x1e8402887a70f53) (w 0x1e844aa87048f43 0x139435047a78dda 0xf2a272c417086a 0x3453146a18892))) (q (q (w 0x12623d8c0070016 0x16dc321863303fe 0x1c1a0ffc2210b86 0x53410345c3854e) (w 0x1c0058a628c67 0x1efe08d864c8c87 0x334414a8a5500a1 0x343df47c199a6)) (q (w 0x16e23e1c0070016 0x194632887c116da 0x19b425780630dbd 0x195c0e080468cdb) (w 0x1e84229835b0dfe 0x18a44008303005a 0xb7420b86dd0d6a 0x171c207858f11a2))))))) (q (q (q (q (q (q (w 0x78c1c580130de6 0x25f42fa866d095e 0x234435a83631002 0x12bc0f1838b0026) (w 0x1ad434740478cda 0x1f0633685c781ba 0x11e3e08613008d 0x19b402385c7081d)) (q (w 0x1d62023c38b0026 0xc435a880100c2 0xe2c0098423081e 0x1bb447986988063) (w 0x184400897d026e 0x1d6403e86b50f42 0x27b2211c38b0026 0x171e2298a5707ce))) (q (q (w 0x23cc34c84390e0a 0x1be436883c90dda 0xc420b87a10de2 0xbcc17a84ad00fa) (w 0x24c33c862908be 0x14f42a080470c4a 0x108c2c7831b131a 0x1ad400987590de6)) (q (w 0x105c2c643c98716 0x1c1421b869904fa 0x11c2fa82e9086a 0x9f637980310c52) (w 0x9f42a0849b0a79 0x10dc34c838b0dda 0x17d417484350e0a 0x1bcc0188629008e)))) (q (q (q (w 0x69c36840318792 0xc445988010daa 0x11c1e485f508fe 0x4c3ac86290d6a) (w 0x9f645a80508063 0x1b42018c0470062 0x288452d404789fe 0x1be41eb83db08a6)) (q (w 0xa41f887a10de2 0xf26256835b0062 0xc422f8123100d 0x108e01888068247) (w 0x18842ad84551115 0x195a23fc3890846 0x11d4246851906c2 0xd8652084eb08aa))) (q (q (w 0x15f4377821f12a9 0x108c25287a1111a 0x1c1423f836105ba 0x48c37d8bcf0de6) (w 0xc402383c90dfe 0x15643f640478dda 0x11c40384e90caa 0xc437983c90dfe)) (q (w 0xc41de8028808f 0xf6c46c4047808e 0x2a345e682548247 0x60c232425583a2) (w 0x60e41a800f1582 0x1cc21b0c01d0171 0xc443b843c9824a 0x11fe185834e8847))))) (q (q (q (q (w 0xa9c05e821f0fa9 0x129604e84888937 0x105c52b44eb818a 0x1956090872c8a33) (w 0x328a368cd3b0f39 0x79429e40ab8156 0x41407f83b10ace 0x4ac69e80508763)) (q (w 0x8ec001809f0f83 0x15c42a186d08f8b 0xe7402c83808fab 0x16608982e50782) (w 0xa9c15483a91815 0xaaa1c0ca9d112a 0x109c36b42038406 0x25542c38a0c873b))) (q (q (w 0x9b410043a984ea 0x8a41558c7b0352 0xafc16088728403 0x109e4c2865c857f) (w 0x125439a808d0b79 0x16f615f849589ee 0x60446e850f084d 0x118c27b85bd0e12)) (q (w 0x2372213c39d092a 0xafc38481810a2e 0xe7424a846309ee 0x12ca15fc6d7084e) (w 0xaec23a834f098e 0xe7439f82c1057a 0x1b5c27d82bf0e86 0xb0621c8650857f)))) (q (q (q (w 0x1d1c15e82bb0f45 0x15d215ec2bf0577 0x10c40f842bf8a66 0xe7659c82ba83e3) (w 0x1b5c15e803f0de1 0x2fca15dc2bb073a 0x23d420742bd84e6 0x21341554315862a)) (q (w 0x20c406d800e873b 0x5660ac8c0d056e 0x132a213c44711b5 0x3242da44318576) (w 0x33442c984310226 0xaec35d87270cfa 0x131e0d987d0892b 0x132e25688a50971))) (q (q (w 0x112a28bcb0b0a39 0xb7c52545338026 0x1f222bac4750a62 0xd4c229415982b2) (w 0xe0c11b840e8b7b 0x1b5e1ce80508cbb 0x252c10688b117c1 0x168c57e46f18576)) (q (w 0x1cd600989508e13 0xe9a39fc53f0f2d 0x151c65643a78926 0x2d6c28f44938a8a) (w 0xfe4226834e8a8b 0x1d1e19182dc8e87 0x4e409f8ca70d89 0x1442d1894c8f93)))))) (q (q (q (q (q (w 0x1f6663180f88fa3 0x121a1b3c12f06cd 0xbdc56e47dd96ca 0x1f8e15d844d090e) (w 0x1b923f4c23f1421 0x6dc39647ed832a 0x36c06e864a8fe3 0x205608d86ac9023)) (q (w 0x19e0338061115d 0x9640a781cd1885 0x1c5c3bc86c904ae 0x1d7a0a7c2bb087a) (w 0x2f440a894b1652 0x1bfc069806900c2 0x252c3af406780ce 0x10f607b89b081a7))) (q (q (w 0x1ecc27785c70f2d 0xbd457084ad023e 0x14f42a083af05ba 0x1b7c04980630d1a) (w 0x23443bc8009001a 0xe44033840f082e 0xebe68a80638576 0x9402581690175)) (q (w 0x10dc038866b0252 0x114c0898351155a 0xebc046800d082e 0x1d7c1c88067081e) (w 0x20221d7c6ff00c6 0x484335872d004a 0x47c21b868d00e2 0x341d78115102a)))) (q (q (q (w 0xebe1c88067081e 0x23ba031c0631875 0x784396853d04ea 0x171e3cb83910476) (w 0x1c5a031c3af00c5 0x13bc61d43af8b8e 0x1c7c2078417075e 0xe4403181e100ce)) (q (w 0x142c487ec80c7 0x240338063001a 0x17d45a189b0875f 0x142c483af0986) (w 0x19c1c88063001a 0x12e43c540638012 0xebe209830b098a 0x5dc22a858d082e))) (q (q (w 0x130c08b84ef0f2e 0x1504033869b04da 0x1400485890a7a 0xeba262c391001a) (w 0x11540bb84c51172 0x130c08b869b0a7a 0x2400680050b12 0x30ea1d7c39100ce)) (q (w 0xd2c22944c58892 0x1441b3872c8b8f 0x16343358d1504ea 0x3f4028469b8892) (w 0x104c19082d705e2 0x13bc3cb869b082e 0x11240338009000a 0x14f42a083af0e2e))))) (q (q (q (q (w 0xe4403184c30bea 0x28fa07ec063098a 0x18bc31885fd17f6 0x15841a9835707c2) (w 0x30ec2b484ef0f2e 0x12b422f878319ae 0x14f422a854101fa 0x1de4364804f0986)) (q (w 0x11243af839107e2 0x345207ec2bb00c6 0x2b043c1805912b2 0x82410f820d0292) (w 0xaec3af808d0d92 0x11242d183f10a6a 0x263402f81c500c6 0x1bfc0028009001a))) (q (q (w 0x82202fc0fd03c2 0x2340e2805f14d2 0x1d7c07e81e10dfe 0x1ab202fc0630892) (w 0x333416bc0511a82 0x214104868d0e72 0x11243af86ff011a 0x7140f0805f0f2a)) (q (w 0xebc38b806301fa 0x11244c0875e80bf 0x18e0e284c514d2 0x3454042cbbf00a1) (w 0x112403186ff01fb 0x14004800d131a 0x79e0f3805e80c7 0x260410685b317d9)))) (q (q (q (w 0x1b92178c2bb011a 0x1ac0048ae1169e 0x30ea031c06300ce 0x10f21d7c449115a) (w 0x53a0eec00903ba 0x24c1e7414f955a 0x2c8c5508782887b 0x1e2c2328ae1098a)) (q (w 0x18c2a086e513b6 0x2402f81c500d6 0x1156033826700ce 0x2e941eb8323119d) (w 0xf6c20980cf0642 0x18e43af86971296 0x1bfc5708449075e 0x2402880f7032a))) (q (q (w 0xfc43bc86c9009e 0x19c22a824b00be 0x19c3f640f78576 0x1443cf866a832b) (w 0x1bfc04683c119ae 0x1d7c1b6819503ba 0x3de03380f7071a 0x103c02884c70cd5)) (q (w 0x1ac031825d0d2e 0x17c033845501ee 0x344c680fc80c7 0x79c28180050012) (w 0x115c3c5406b80c6 0xb94510845281ef 0x173c26c814d06a6 0x3f615d85b30b6a)))))))) (q (q (q (q (q (q (w 0x3f409087c10e59 0x13c666820d0d5a 0x74468a87790d92 0x23402f80630e2e) (w 0x203406241958ebe 0x1bfc04886e5100a 0x1ac0028d15032a 0x87c6688954832b)) (q (w 0x20ec5db80710f2e 0x26c396814f00da 0x19c02780090476 0x17c0ca838d00d6) (w 0x33aa036c0630e2e 0x1e64356866b043e 0x1a340408be30412 0x10fa04dc6ff03a2))) (q (q (w 0x95c335805104da 0x540388aad029e 0x1b437f81d10136 0x18c38b8067009e) (w 0x6541c6806b00be 0x263c1208c3a80cf 0x34540358009001a 0x3f2035c0670892)) (q (w 0x33343568d410caa 0x1bfc0e8808d041a 0x1d7c68a805100d6 0x1b2402780670892) (w 0x17c03187170ef2 0x19e13a873e80bf 0x1ae1888a1f1719 0x8f404881e10431)))) (q (q (q (w 0x26e009860e80db 0x1a32036c06d1a2a 0x47c08d872d05ae 0x1b437f80d30242) (w 0x34e15d87dc80db 0x24c346811f0225 0xe3c00983cf00fa 0xe3c00a406d80da)) (q (w 0x615d8000802b 0x16d20cac2bb0b65 0xaec30241dd8576 0x79e15d861e83c3) (w 0x203a16bc2bb0bed 0xaec46743218576 0x10fe15d85c4875f 0x16aa22ac2bb0b4d))) (q (q (w 0xaec2fd445f8576 0x131e15d8520898b 0x2582277c2bb0b05 0xaec55845218576) (w 0x14f615d89a88a6b 0x27aa2b0c2bb1749 0xaec5fd45838576 0x16ae15d8c088b4f)) (q (w 0x31322d9c2bb16c9 0xaec60e45b58576 0x17de15d8c888b8b 0x76a2fdc2bb13d9) (w 0xaec06741db8576 0xd0615d8340819f 0x128a203c2bb080d 0xaec2bb44a38576))))) (q (q (q (q (w 0x17f615d86da8aef 0x1362302c2bb18a1 0xaec07744d98576 0xd7615d835c81df) (w 0x164a0fac2bb03e9 0xaec61045938576 0x187e15d86ea8c1f 0x572075c2bb01d5)) (q (w 0xaec649415d8576 0x137615d84dc8c5f 0x57a243c2bb090d 0xaec02c415f8576) (w 0x1e5c40182b080b3 0x22b43ab82450a82 0x257c15688268577 0x6c441e42ad8576))) (q (q (w 0xbb400780510a02 0x1b54135874903c6 0xaee1c586a11022 0xbb6640811b0225) (w 0x243e286ad0576 0x178c64042bb80fa 0x1624030805f00da 0xaec030c7490c96)) (q (w 0x204436a826a80db 0x1f14356807d05da 0x1ab215dc0610012 0x18400487c505da) (w 0x8dc22342ed80fa 0x1b5420788d1080a 0x78c3e2838b1022 0x1b415d806105da)))) (q (q (q (w 0x1f3c1fd40618026 0x1b6503876d1902 0x1b7c00981e38f56 0x1574028423780c2) (w 0x2204356828f0577 0x1bfc3a482370d1a 0x8ec03086df0eda 0x8dc351806c846f)) (q (w 0x18603086df0026 0x78a036c2ad0f65 0x78e0308013012e 0x1ad40f1806d0ed9) (w 0x15f445c406180c2 0x6cc38c8acf085a 0x1b5433580510aba 0x2044325840f0db2))) (q (q (w 0xe2c00987490d6a 0xa1429e406d80be 0x1e5c1d986e483c7 0xc444d188d70f9e) (w 0x1d2417987350f16 0xf4c1b6806d0eda 0x268a11bc013079e 0x9b43c5895d0f9e)) (q (w 0x1ce463d879b00a2 0x1cb43ca80c50dfe 0xafc26642ad8eda 0x1e2c262818509a2) (w 0x235c4d1830b061a 0x10742b4836d0ef2 0xc0415687570f2e 0x192c11b82f505d2)))))) (q (q (q (q (q (w 0xe3c03086550eda 0x4c1e983cf06da 0xd2c4b4423780da 0x1db43ab87430f2e) (w 0xab603680610caa 0x1e6c3c583110e85 0x8dc00b82ad0e72 0xf4c1e782df06da)) (q (w 0x1b43b6872d0026 0x1952009c0610caa 0x1ee4153401780c2 0x8240e280170226) (w 0x1843968739046f 0xab637f801300fa 0x1f403082370e59 0x9b40b842378026))) (q (q (w 0x3242ae8455083a 0x1b243bc8113017a 0x1db4030872d0e92 0x1b43ab879700fa) (w 0x1a32009c013012e 0x1cb411b8013044e 0xab437f801700c2 0x3e2009c7ff0dca)) (q (w 0x8ec05040178496 0x1b6224887480c3 0x1972050c4490ec1 0x46c07741718892) (w 0x1c1c43e86ee81df 0x303c2468238846f 0xf5c0f342398afa 0xab62298a2107b6)))) (q (q (q (w 0x1cca15fc1490bc1 0x484338869316da 0xe2c20742e9823e 0xc0622a832085db) (w 0x177a186c0e70cd9 0x484399438f8bea 0xfee0c885348767 0x10b61888b8d0966)) (q (w 0x33a262ca2109b1 0x13363fe82e514e2 0x154403781cb03f5 0x10fc2df826f045e) (w 0x1be0a585cd08be 0x9bc0a5c5b30b5d 0x1b243bc87170397 0x115c13881fe83f7))) (q (q (w 0x219450682a90556 0x140636487790f16 0x95c10e82711459 0x15da2a8c22103a2) (w 0x1c5a2aec6c90ef2 0x44a2dfc12710fa 0x16bc09386c90b66 0x121a2e6c7790d92)) (q (w 0x11542d745e388aa 0x18e60dd87f08c63 0x298a32ec2490175 0x45402489d9006e) (w 0x1265b585b919a2 0x120a242c4d30909 0x18943f282c31202 0x121432542c3801e))))) (q (q (q (q (w 0x14415b84fb132a 0x120e2d188870fea 0xbc2b881bd10e1 0x192c278848f0b3e) (w 0x97416982b716f6 0x168c44385390a82 0x120c3aa872f0ea2 0x1d3c40084c304c6)) (q (w 0xb1c0bb82c30c7e 0x120e028800f0c4a 0x39406c86510a31 0x1d54188873b110e) (w 0x192c22b8c2f0972 0x14415b84fb132a 0x18fc00781770906 0x62a241c5a30586))) (q (q (w 0x62e028848309fe 0x2664241c3db10d1 0xdde172837506ee 0x16ec1bb8593011d) (w 0x96c0ea845f03ba 0x1fec06587b5043a 0x5dc53587450302 0x14400786370c4e)) (q (w 0x23e3fa82c30c7e 0x7745ed84d90fdd 0xadc4ca83110b52 0x14422086370c4e) (w 0x1fba1bbc7f5001e 0x179c0ec86e11032 0x1f402981ef0002 0x32c3da825b04b2)))) (q (q (q (w 0x189c0bb83770ff6 0x23c299800f0fea 0x47c6a08680811f 0x1440ecc7c30c86) (w 0xaa2047c08f001e 0x1d92075c28701d6 0x98c63a84c309a2 0x5dc072841304c2)) (q (w 0x12da143c2c5058e 0xd441a58749079a 0xa1c20b84e514ae 0xb440bb80eb0eaa) (w 0x189431b86270c9a 0x197c0ec82b7132a 0x18fc047818b00a2 0xc02143c00f0586))) (q (w 0x2241eb83db06a6 0x112420b87ef08a6 0xa1c3f988870826 0xb1c31b86270226) (w 0x1fe412583f1058a 0x3c047805103b2 0x50f 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,26910933010),(9,1080982120619196528),(10,64986330538815023928729714),(11,14362001467),(16,1012669107979486758199131250722),(19,8892249488366195196049),(20,14362787926),(21,614084150554808991771926126624),(23,121510666362994),(24,986406528108871734),(25,15906463915),(26,7453326872378002735243),(29,9150666010240803037212),(30,76170370280931164514943008),(31,132506117922991),(35,71032472414033342697488407),(36,936854287421685793),(40,174),(44,34458186293667913147875350),(46,3689637073708653051938),(47,131956093378672),(48,963876433935130769),(49,1080984319642722416),(50,1017933376915390550),(51,616566681902211545709895196731),(53,110016824881923523582058572),(54,986406529451647123),(55,20106601865395866779185813271704035362),(57,8043645175990665609248),(59,12282290311),(61,1121527161448431791),(66,12282175638),(69,4132521061064267628578),(71,981878736809967750),(77,118209782112370),(80,8634062633022300176498),(81,122607291736199),(85,515031419168469552435939123339),(86,70730204047590304023756826),(87,112434676557185976996888658),(88,64986551913254707258335368),(90,74961887160650264221007992),(91,67103463626397585247453299),(98,9150666050929243381894),(102,76166569679625006266794010),(103,3320675160739683721234),(105,30226576994630591544836119),(111,999919526887243932),(113,1035927976699158551),(114,122060556427459),(115,1017931725836279922),(117,37782621504524573244366874),(118,1116998272919207993),(119,450409994475814941),(120,127008559718545),(121,8043645209530870743096),(123,8855491060922825105507),(124,14362820694),(126,3689740649352250261522),(129,1121527164669657263),(131,8117432186925086769185),(132,12550602785),(133,968357486728060952),(139,842266599142613106),(140,9150449853955188408377),(142,118207567519858),(145,30226503189646496609091602),(146,623994323982949520452337795132),(147,1080983769819512859),(152,131954280898624),(154,7932820613957418115217),(155,8670956121169920614514),(160,9335137999664885547226),(163,1819509228529090594),(165,3689596541311671091223),(166,19730841639),(167,72542633564357355266506770),(170,100617260572807),(171,131953878245434),(172,8670987648568349089967),(174,20106683054458123760515287490731720736),(175,450401746460811287),(176,8670960626972464005234),(181,122607291908241),(182,2150183034105780239313138690359366),(183,262473514905490751869279600710),(184,1035948325248606362),(189,163831125213227),(190,163834346438699),(193,4827785478651235886601713935761523),(195,34760307077116529012391962),(196,56630687973431),(197,1076454328984748166),(202,27179368466),(208,132503433502890),(209,32040223838850831765356593),(214,1012672735531866483567460892704),(222,139102583791803),(223,986390582036209778),(225,37783175028475312430604314),(227,8295815047059457006203898740097056),(229,247607655152413312314016808983),(231,136905573867704),(235,11289668611578937106450),(236,107214128955425),(237,513442246847520795),(238,27447803922),(239,102816619585650),(240,20605488386034727095325727131915911240),(241,20771641865699893555423531057457561634),(243,307039356319764441765379637276),(244,100067571810419),(245,999899734335611001),(248,5132066196407619976145230966096066),(250,20771641892937597324582776682458849314),(251,8781650078820149354617),(253,594267438039958052233718104087),(255,1382809556954945009567326466928780366997454882),(256,76473450479681260552118304),(257,2398324453952643661847),(263,74962034757124696029134880),(264,105564995969057),(266,1139531114798792861),(267,74962256289195862197272624),(270,517946396431958042),(273,2398342472750273396758),(274,4464630041924447559767),(281,247607352773361936419642425368),(283,58035302350015978734583834),(284,75262495288569030547169383),(285,1581239),(298,589312657892782427280469590071),(315,517946396297633818),(318,1958115),(323,58035339193981577649504282),(324,614085060385566118166249226354),(325,307039355139028688265558638620),(333,119859250954267),(337,8191340768109532520602),(338,981886983817396246),(342,307039356209070464324813979676),(343,129205569806511),(345,2434168957717639150333346605039650),(347,129205704024239),(348,76473708738656327737770163),(349,7158183480143924740210),(350,35738087735325),(351,132502896386087),(352,139103053766689),(353,127003392032902),(356,1135043460707270770),(359,999917328065290393),(363,1824012830304206920),(368,819734302857363482),(371,12027736550504988753992),(372,16912449569),(374,8191345281056015335538),(375,126458200129735),(376,35364290204922199071277074),(377,126457260597382),(380,1908959),(384,3689727158896883417106),(386,76171477220684131839893618),(387,8043645190834743615543),(388,869297543829495962),(390,8338914727844826472562),(393,128657491894475),(394,4766915968734585979564082393727114),(395,8634076146574324023435),(398,75264635327069211141005426),(399,72544035543909312361971776),(400,1747451636638908488),(407,981886985562406939),(409,292766964819165209),(410,8117432186374928293921),(412,8633990553987181527176),(414,517970588104056887),(416,224307083575321),(417,7158178969948368552070),(418,50033282474013),(419,614088990132480248437309055066),(420,9335124487216131956941),(426,136902150914081),(428,116004315774998),(430,15052993571943855947805),(432,6789122479188201316487),(433,8523382168583935721586),(435,1121502421832638609),(436,15503646784),(437,8781438402483387301920),(439,1135044011469906035),(446,12470404365078758055954),(447,12470512451469814947858),(448,20771621605576233774097302412956287008),(450,118211795902578),(451,569519521498012310903213572211),(452,120410819158130),(453,120410953375858),(455,76171477274750968814780530),(456,120410684416114),(457,69521425964111185747443827),(458,8338910223695779127410),(459,579423041849184339849221587059),(460,981901281160478835),(462,8781438400284364046368),(463,58830449418317),(467,66527366496329),(468,309519770349819128640803627040),(469,118211795402866),(470,61357228578518425515024411),(471,1837523629186318408),(472,2810231490018892529717490990348084570091520114),(473,138551351017505),(476,15503646896),(477,7718191139),(481,8634112156672665083962),(482,8634112154473641828406),(483,846779546498056307),(484,623996742056138868812214173756),(490,1121499123901980847),(492,549711573031108649639574593634),(496,891353100192596835057327996998),(497,4612203994514123972699),(506,37783396492986988374745143),(509,59927276380178),(510,136352327729185),(512,9298212975321669402716),(513,8154447287105919041651),(514,1139516821147566234),(515,307042983687595652806087106578),(516,68727060914280),(529,1117012562409250891),(531,623992510151619887963641053340),(534,481939042305785874),(536,224852409786391),(538,1139532216458084546),(539,995415927595483293),(541,1053962172055650362),(542,999917328870350995),(543,1769969634775760968),(544,6107537440),(545,102264782405665),(546,102816619348082),(554,26105626642),(556,194620672491619),(557,31133529613766840287502358),(558,123616834470152191827386402),(559,26374062098),(560,119861129666661),(561,15436898419),(562,15705333875),(573,563016481593196635),(575,13623754822),(576,1139540462862344349),(577,3689758690141790289938),(579,1747451637243011144),(580,6863013050369096867955),(581,4612194975767178207264),(584,4612231004014441365536),(585,594247793180081963267049193516),(586,105563317559360),(587,36271648864101102147436578),(588,112434676557185976996626482),(589,6752206424658093236256),(590,4612231017211802509404),(591,58829979664443),(592,136905372844240),(593,264949393766436774370525528082),(594,7932937721842857205875),(595,126458267345010),(596,76473745587105728426328178),(599,1017933926738837618),(600,8191322693230567620634),(605,75264635367608206803747010),(606,8707921661414691922035),(607,8633778846318163804219),(608,138553096011869),(609,124258908258418),(610,1837523629790388294),(611,36272091640008665385730100),(613,69520318695538267999698986),(614,284757342085487236225473667094),(620,224307083665484),(622,3689619063158836920362),(623,15704219683),(625,33853944816841031007174690),(627,13429788193594314162220),(629,5030631862445897198256961233477747),(630,9335110967619747274927),(631,284758249370291901884684402722),(634,1085496164869333117),(636,1121528813870252208),(638,116010692010099),(640,39881586242154793436902133908132724768),(641,120410953146515),(647,1085497817961980074),(650,33853944816841031007215650),(651,72846562344926566835159185),(652,14831984672),(653,9150639021082524639346),(656,224854087581723),(657,69521278273011672465014826),(659,9150666053128802877545),(660,4243233072144527474714),(665,14967062642),(666,31888790347794),(667,134704335839346),(669,7248633891),(670,299613227610234533879222730786),(671,139104932528242),(674,1085498366040080559),(676,563009333223759931),(678,1099002566376079474),(679,282280555275775397087943393303),(680,284758249259498832057036365850),(681,13724918087124272185396),(682,96768767647783),(683,13724936103172250435636),(684,139104933027954),(685,136905641074802),(686,72539681540316676485382176),(688,224852409819163),(689,9335169525961721348211),(690,138554908508275),(695,1085473625619013777),(697,116006866083914),(698,64985297345479569671209010),(699,30225543832837929147056160),(701,986394433817034909),(703,9335052420824390131869),(705,33853944816845430664527916),(707,2332739577933814436715941182496817),(708,7158178972145177116786),(711,986406529451376754),(712,106115422724241),(713,1837523629655719961),(715,116010826260627),(717,37480832969660159670714402),(723,1824026575273435208),(724,50032745381907),(725,1837537374155546696),(726,1121524412534620214),(727,1747451634491162658),(728,282280554353321082217820340242),(729,213858702868503),(730,213858971303963),(731,1842027226665943074),(732,12886179873),(734,6174646304),(735,72543592795026647973068855),(736,1139531665628430507),(737,7084387426824400338976),(738,37480722275694266527842348),(739,6174629920),(740,1004405532986228875),(741,3186983),(742,594277112176844758059879596064),(744,3186987),(745,1017933924591100018),(746,869298093920854161),(748,224854020554795),(750,1080966171324792864),(751,9298276030116244635762),(752,132502896558225),(753,3689767699539866959890),(754,34458075451054643992690706),(756,1135043460169924701),(757,3350835),(760,307039355139028687715802824732),(761,9335169523761758765171),(762,15705358563),(763,1837523629790265373),(764,3187015),(765,2535588436399407120580972234022984),(766,30225543832837929415491616),(767,8191336271657536372851),(768,481941791085092944),(769,3219787),(770,36271464324609369694601240),(771,9335020892325443477618),(773,129207516217434),(774,3318099),(775,4612231016112021995554),(777,124259646742642),(779,3318109),(783,2140065535520911147026),(784,1121520566325100658),(786,124804368777350),(787,80273610948643),(788,120410953269362),(791,37782621630646255746523170),(792,450388552992440338),(793,1324114369298489394),(795,80273610948709),(796,797233351043711040),(799,1035908187906162790),(802,1139547609620979900),(804,67103500542410331765948531),(805,1080944184179867760),(806,702641815480746012),(810,131954281152545),(814,1121484278414344328),(816,8191340768108660023410),(822,8338914727845095194738),(827,138555176943731),(831,6899902034917157068915),(833,35738087784477),(839,559615093345517799776568885302),(843,134705007009907),(847,1139547610090455154),(855,9003087574945777442930),(858,120410952753266),(863,1099002568590942322),(869,9298239943588489093232),(872,138555109851260),(873,8338874179505261527154),(875,1071947975141818400),(878,986406529921523826),(879,120410952876146),(880,409875398806396960),(881,623996742056138889702935494706),(883,837770698043023475),(888,34457595853724774448758806),(890,409860005374984217),(896,842273747377414258),(900,1058468520529436847),(901,15772115119),(902,136353804664890),(911,986406528176250994),(919,1139547610090717298),(924,9150666030035837517881),(931,116561655906381),(933,9187460449436949430387),(934,70730646814484620961644594),(935,6899906522572792053874),(937,6899902032168378056819),(939,16980582514),(940,999919528229126258),(941,7416298266895443984529),(945,127008761045158),(946,517973337956999210),(951,8486484121854327742506),(957,8633895941007986835498),(962,116005658124347),(966,4464630041924447559718),(969,579425458704555253046377447483),(976,12214255649),(977,7583907910),(978,1117024657036886086),(979,9297996782740225589302),(980,106114617384993),(982,6980165667),(983,136354878128230),(984,13087801377),(986,50031738748950),(987,9150566947541339349014),(989,824242854582894678),(990,1035947773545725979),(991,702641815480746017),(992,12953297049),(995,6751801097942783492122),(996,15435751459),(997,13429788193594314154028),(998,828762948495417479),(1000,16711934105),(1001,1058470170803527855),(1002,76171477184619046373228600),(1003,999917328266371207),(1004,136353804664976),(1005,4464621016580431937568),(1007,544971292731129894),(1008,563016481123033141),(1009,1747455486003486811),(1011,517972787932512298),(1012,16711639223),(1013,851266649557827642),(1015,963850593868234838),(1019,1134987379708313724),(1021,837749804301860922),(1022,517970588104056854),(1023,131953946189936),(1024,819735405792378934),(1027,136353804632118),(1029,74957828291419568188260376),(1033,1139516821147631770),(1036,122060220686486),(1037,70730203750352729691340850),(1040,2213875032562933694490),(1044,121508719665298),(1045,127005875364010),(1047,562985690770702365),(1051,9335169515515353694236),(1053,9335052420824926757018),(1054,1071959527463968907),(1055,999917329071677587),(1058,981884784526180375),(1059,1035930179346415643),(1060,842274297670213779),(1064,76171181937653916469952544),(1065,9150639008432972570679),(1066,517946396431925270),(1070,563016481593065532),(1071,68727262248989),(1072,1071985919098314891),(1073,1067475172176052429),(1074,544971292731113504),(1075,1139543212648317098),(1077,864787894874734625),(1078,139102985822269),(1083,68727060783136),(1086,517946946456313882),(1088,50031470288921),(1091,122060489121946),(1095,1139544860908855483),(1098,563012083009683516),(1099,130854166061201),(1101,563012083009585200),(1102,1071953480082743435),(1103,132507124990160),(1105,1040432681274515591),(1106,8634112159971199967296),(1110,2040052),(1117,12953551008),(1122,16712106185),(1128,999919527894032538),(1131,68725584314442),(1135,1116972981198831736),(1136,16711688225),(1138,1085498367919587521),(1139,563012083009732682),(1140,9298023770806375309376),(1142,30226503189645946920697890),(1147,1974449),(1148,213858904277035),(1150,62129655570505),(1153,517963990765748250),(1154,9150638968851158327395),(1157,450391852064276523),(1158,7584186472),(1159,1035949974516023496),(1160,7453250304037310570635),(1165,1035949972367917177),(1166,111608014364759),(1167,8855274888140710928435),(1171,544997684231815238),(1172,131955757875281),(1173,59927343505434),(1174,68727060914224),(1175,60752212194323608551833618),(1177,562999987039330336),(1179,122060220809351),(1181,16175161566),(1183,109413756493959),(1184,1121499123901980838),(1189,47832447057946),(1190,136905171001497),(1192,15772475614),(1193,62129319895114),(1194,562985691509096480),(1197,6973711533054328791094),(1199,16711688352),(1204,68725584298016),(1206,563016478237302816),(1207,50583642390587),(1208,132506722107568),(1209,563000535318700064),(1210,13087408262),(1212,13429788193594314203180),(1213,10402136086),(1215,12550758539),(1216,47832514355250),(1217,1121502421899804825),(1219,1049439878985752726),(1224,9335038907827223019674),(1226,1053922586415644778),(1227,8670811983985437507616),(1229,2040031),(1230,102266997989527),(1232,292766415130460189),(1233,58830046847058),(1235,981890282352779328),(1237,7181254691),(1239,869297544165040273),(1242,132506654728362),(1244,16175128798),(1246,15089999657227778498594),(1247,986394433816969373),(1250,4612230989720387510304),(1254,1139540462862344379),(1255,68724846075936),(1256,549711876443155174014816510002),(1258,14362001441),(1259,132502896590993),(1264,122060220710935),(1266,134697892724818),(1267,1925307),(1268,16174735535),(1271,68727060889677),(1273,126456722931745),(1275,563012083009781840),(1276,16980582613),(1277,9335151511563212128460),(1278,1135035763588563019),(1279,122060219768855),(1281,85217990074400),(1282,9150404801458388541468),(1284,16711614581),(1285,72845344589573134576918664),(1286,562985691509030944),(1287,517946396499173398),(1289,990912328974688403),(1291,563016481593196636),(1292,563013732679901276),(1293,106113610752145),(1296,6241755206),(1297,999917328065159306),(1300,1139532215182966941),(1302,477436539572682795),(1304,16711999641),(1309,103366643761299),(1310,102158511920029105136517204),(1314,34760307054594133097775138),(1316,12175328519692197920838),(1317,118210788769875),(1318,136904767873081),(1319,58830449516621),(1320,986391134678147211),(1322,869298093920813089),(1323,7584055328),(1324,563013732276854829),(1327,1499303),(1328,68724845707293),(1329,864771402066083873),(1333,517972787932651562),(1334,68727060299805),(1336,63227757641747),(1341,563013182588420181),(1342,2039925),(1347,1040432681274695830),(1350,517946396499173414),(1353,563016481593163832),(1354,806213060897169490),(1357,3689592037712043761698),(1358,563013732679901244),(1359,8634058116773456642074),(1362,15772115115),(1363,1958123),(1364,1925342),(1365,119856968712225),(1366,1080966175620202523),(1367,562985691509047338),(1372,824256600088977543),(1377,1035945574924869696),(1380,76473561178222231981219978),(1382,15973425327),(1387,136354072821850),(1390,58829979648070),(1392,8634076146023963771018),(1393,968374537145409671),(1394,8670987648018593210506),(1395,138553096110173),(1398,1117024657037033504),(1400,6493974575657780330632),(1402,1139544862251368636),(1403,130853696299143),(1411,96218677125255),(1412,1071953480082710663),(1415,8670969634721742692491),(1419,1139531114798727325),(1420,1139516821147680944),(1422,58830046847002),(1425,136904701657263),(1429,139104060145757),(1430,37481017459632089042616354),(1432,517972787932479526),(1433,16644243543),(1438,16644751512),(1440,999917325179338899),(1441,15503966383),(1443,128657222991978),(1446,96768768655403),(1447,15772401839),(1453,15973818543),(1455,30238516133913),(1456,9187478466036227449016),(1457,127557711626392),(1460,131953609809974),(1461,12886081569),(1462,12953264273),(1467,15973351590),(1469,16175055023),(1472,1135033558256771143),(1474,9298276032309361516649),(1476,58829979664410),(1485,136902151209135),(1486,544999334170386488),(1491,8191345281055143190685),(1498,999919527893614667),(1503,100617059246230),(1505,1974511),(1508,1139516821147631786),(1509,1139544861982597307),(1511,117659959230487),(1515,130305751867434),(1523,747680010643497031),(1524,106114684526745),(1526,1819518574713471015),(1527,968380582781444234),(1528,1139543212648169648),(1535,589329280918220283127345455136),(1536,15972311079),(1538,128108541304966),(1542,1058470171944280203),(1543,837770698042949747),(1546,123617129618052973334986786),(1548,68727262109756),(1549,16712081561),(1555,4612231004564197179424),(1556,1522279351986053138),(1559,4612203994514123972650),(1563,563012083009732650),(1565,136355549724784),(1567,16712081465),(1573,96768768688167),(1582,1121512869139595448),(1583,1085496715363344529),(1585,16644178007),(1586,16107307089),(1590,1121480429922320529),(1592,1139541007517220970),(1595,299615947582657213401764790290),(1596,1116992772810219577),(1597,544971293066715168),(1599,9298239962829606625341),(1603,539779337260333621221463228444),(1606,414381199336103968),(1607,50032946708506),(1611,66498483964537087903039633),(1612,139104932544695),(1614,14462634693044667080722),(1615,563012083009536042),(1617,7674566196924947456136),(1618,7584153648),(1620,4243192539750297198647),(1622,72539681625894416395173932),(1623,1135035763588415581),(1624,1139547608614191288),(1628,9298212975317508390938),(1630,7181393949),(1633,8633945489401927565418),(1636,74962256289192566078259256),(1639,869298093987963033),(1640,12886147105),(1641,10470228001),(1643,1080990361923018823),(1644,136351925338170),(1645,16644243600),(1646,138555109343356),(1649,1135039057962598493),(1652,869295894964707473),(1653,106115221397649),(1654,1117024659184517152),(1655,10201727009),(1657,1135026965348057115),(1658,105565598990369),(1659,128655746220065),(1662,7121285486749087408273),(1664,76171182126845784897822768),(1665,119859653066785),(1667,4612231017211802509372),(1670,4612231017211802509341),(1671,106115221364881),(1673,106115221545120),(1677,122607359090854),(1679,1581233),(1683,16174686353),(1685,9298240006267967332527),(1686,9298276037809067196448),(1692,131956025802833),(1694,106114617442457),(1695,8855491117547673845819),(1696,106114617417881),(1697,539796867865449268948152836128),(1702,1085494516071653521),(1714,106115489857681),(1715,136352395174045),(1716,544997684231815243),(1721,14429905049),(1722,50583642447898),(1724,7932820613957418115208)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576200 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x114c02c834b0fcd 0x104c22484170fde 0xa1c05e8111110e 0xfc416282c70c4e) (w 0xadc4ca817703b2 0xb0c31f8051011e 0x23944944287801e 0x19340978a610892)) (q (w 0x2bc43fb842709e6 0x58c0b28b1919fa 0xa1c0db81a502ce 0xb4c16a82c7056e) (w 0x144047865f03b2 0x96a0b1c00f0316 0x130c02c81c50222 0x252c44b86f282cb))) (q (q (w 0x59e028818b001e 0x104c20b85bd09b1 0x29c40ee8167017a 0x189431b862702ca) (w 0x7641f882c5058e 0x3c028808f0cbe 0xb940b187fb02ee 0x20620b1c2c30c7e)) (q (w 0x221c05e811300fa 0x7640b187ef0892 0x23e0078051011e 0x37e072843901bd) (w 0x125a0b1c91f0dfd 0xaa415581f305fa 0x18cc239852c82cb 0x59e0e48221040e)))) (q (q (q (w 0x34a0c5c295199d 0x1074367877f07d2 0xdcc1f4830083b3 0x25bc1a28453064a) (w 0x26d42314287883e 0x164a161c18110ce 0x3240ee42d183ba 0x1be42c984310226)) (q (w 0x194c16842d38d6e 0x6dc67442d58cca 0x44c24a80c905aa 0x1441698081044e) (w 0x198a113c21f014e 0x89c37b830719d6 0x1ea113c21f014e 0x1443318771036e))) (q (q (w 0x29c37b822b060e 0x324168407b843e 0x220408986a70d2a 0x89c03d82d30102) (w 0x6dc24a407b8b46 0x74c0d2839d05aa 0x20410582090292 0x89e05382d300a2)) (q (w 0x6941ce81b70e49 0x82c02886630292 0x1ec11388450dee 0x198a03dc0a70b46) (w 0x1ec02885a3112e 0x303a113c4490a66 0x32422a422b9282 0x14b2168c4310226))))) (q (q (q (q (w 0x4f409f86cd14fa 0x11042c9832105a2 0xb561f583e707da 0x6ba183c7b50c3d) (w 0x2a422a82ab0bb6 0x14b4295837b060e 0x50c0a286c3121a 0x11b4234846708d6)) (q (w 0x89c24a81fd05aa 0x1124299807b0476 0x6640b2407b814e 0x652054c5130a22) (w 0x56c115407f80fe 0x8fc02884490a66 0xd44250868c82cb 0x168c20e896914ae))) (q (q (w 0x16a422a8634844f 0x1a2c188845700d6 0x1a1433a868d0282 0x1fa464c422b8d26) (w 0x89e34282270d26 0x30141e885970e95 0x26412087cd0afa 0x14cc0b2822700a2)) (q (w 0x1c1a0b2c07b0892 0x227a113c7250196 0x285c4b484d106a2 0x168c346822b083a) (w 0x118c34286910882 0x8bc5ce42d58d12 0xd6c3ed845d0a8e 0x1a241f283af05aa)))) (q (q (q (w 0xfa422086750d0e 0x193a16ac6910d0a 0xb545ff868d1a9a 0x19f422485330b46) (w 0x5946b986910476 0x5720b2c05100f6 0x21940d4851f091a 0x29ea16ac3510452)) (q (w 0x13441158605089a 0x13e428e84630d12 0xd4434284410d0e 0x1a441ad868d06ae) (w 0x15bc33e82d51a4e 0x32c061867b0ce6 0x19e422086750d0e 0x193c1ad868d0d0a))) (q (q (w 0x44c06981868187 0x19d434383570186 0x40a061c6850cf2 0xfa434881b316b6) (w 0x16cc028864f0642 0x19d434385a30226 0x178a069c3a30882 0x3241fb834f05ee)) (q (w 0x30c22980d30207 0x19e434286870cea 0x8a410540c38b46 0x62c0d287250292) (w 0x10ac3b986a50366 0x186c19083ef0852 0xd82069c3a30b46 0xd0c10f812917de)))))) (q (q (q (q (q (w 0x1d4c10486a50cfe 0x13c0e980bf0e1e 0x198c06984550b6a 0x59406180510222) (w 0x2f41db853300f6 0x114c08184490e76 0x17f4600820c817f 0x25343b840d383a2)) (q (w 0x168c08180bf07d2 0x1ec0b280c300a2 0x114c1db84490a66 0x1dac3b282e6817f) (w 0x265c193833102ee 0xfa411483af06d6 0x1442d187d10ee2 0x14cc03d81650186))) (q (q (w 0x182422983a3076e 0x2db4392418b8892 0x1ec0b280c30316 0x62e1db84490a66) (w 0x16142a0859d0ee5 0x74443e852f04da 0x198c1be818b0e1e 0x105c2248533076e)) (q (w 0x44c04384530746 0x2f2c32d418b8c32 0x8742608c710cb2 0x14bc0bb86390a82) (w 0x6940d385130406 0x11e40a48c01040a 0xd3c1f980af08b2 0x1f8c1f482f705fa)))) (q (q (q (w 0x191c0c58969090e 0x21c0ee84550c56 0x1442d180bf0226 0x114c1d184490a66) (w 0x604268877a817f 0x256c1e3859f02ee 0x117c64e4181882e 0x95c436852e8317)) (q (w 0x1bb40c5805306f6 0x40c38281130302 0x14405f86f712d2 0x1124299807b02ca) (w 0x2fe2298417076e 0x15b42a085790d99 0x1adc103852d043e 0x14cc09e8139027e))) (q (q (w 0xb0c3bb41818892 0x32b43bf84b30e22 0x24344b483f303a2 0x1be43b3852b0a5a) (w 0xb340a181450596 0x11b4234846708d6 0x114c1d18181017e 0x1124299816500a2)) (q (w 0x50e0c587b4817f 0x1bfc2d185ad0a3d 0x1dec0bb850e828b 0x1c0c23d870517e2) (w 0x134428f86f7028a 0x14cc02881bb0a3a 0xd442d186570892 0x59405f835b0dfe))))) (q (q (q (q (w 0x176c2e58166828b 0x22c0d7815d0926 0x1ce463d88650326 0x1de43648b6d0e5a) (w 0x15120b3c79518ca 0x59c1a885a3036a 0xd6c1a9835700a2 0x16cc1f2832082cf)) (q (w 0x5940b380c28303 0x51405f83b700f6 0x30c3e884490a66 0x14cc1db807b02ca) (w 0x9c4045407b8892 0x31ec43280bf84de 0x2dac0518a628187 0x1ea4108414580a2))) (q (q (w 0x4d20b2c07b00a2 0x5145b585b9022a 0x59e03d80510f52 0xcec012807505b9) (w 0x12443580ff020e 0x2c0048037113a 0x16e45b5816502ce 0x1ec08a85a30f52)) (q (w 0x8c435404980a2 0x6cc2dc8b6b006e 0x34f4028807b16d6 0x41e028807b022a) (w 0x1420b3c7a900a1 0x8c05841a58366 0x2dac2dc8107028a 0x1e82058c07b02ce)))) (q (q (q (w 0xa4c67a82551ae6 0x16e413680510b46 0x1ec224853302ce 0x124058821f02ca) (w 0xba420e885c820f 0x59c681826d020e 0x112403d85330092 0x12412483fc8093)) (q (w 0x12603d81670162 0xba2058c11f0d21 0x9b414a867b07ea 0x334c2998a55135e) (w 0x1e8467784491556 0x33441aa80b10476 0x47c028807b0092 0x47c085404980f6))) (q (q (w 0x1ee08f81090cf6 0x138a01dc03b0d65 0x59c03d41078322 0x12c19f804280f7) (w 0x42603d8b6a8097 0x1ec084801d19a1 0x42e0b480b88213 0x1d43eb82dd0096)) (q (w 0x334408480970166 0x2dac02480070b72 0x341a025c11500f6 0x35c67b810504da) (w 0x16e408a8037161e 0x1241e740b396d6 0x4264eb805081af 0x1420a2c049059d))))))) (q (q (q (q (q (q (w 0x67c02841658bc2 0x6cc011804282cf 0x16e401b8cd1022a 0x10e531805116d6) (w 0xb7419d8b410201 0x1246bc875b0082 0x33440388093022a 0x1ec3d88b6b0b72)) (q (w 0x10603d804b0086 0x334401181c110d5 0x16e40258a63006e 0x12441f807b16d6) (w 0xb6c1b2807b19a2 0xeba020c04105b2 0x4d453140438b6e 0x4d601180448203))) (q (q (w 0xf3c16e8069192d 0x1240498071107e 0x1a414c80fe833f 0x24c08a8049079e) (w 0xb7401c807b00e2 0x12441f800d1452 0x3408a875b033e 0x1ec5b580710126)) (q (w 0x4d201cc07b0b72 0x298c01b8041022a 0x2dac2dc804b0072 0x42c026403980f6) (w 0xe466840418046 0x1b74651403980f6 0x10f421b8a63004a 0x12406c838b05da)))) (q (q (q (w 0x16e4668804b022a 0xe403d87b116d6 0xdc0178104804b 0x13601c811501aa) (w 0x162406880710029 0x334401c804b14c6 0x5603d87b10b72 0x1a65b589110b71)) (q (w 0x11417f85730795 0x1a4185831905ba 0x13414983b30046 0x1ec466881150092) (w 0x2dac01b80251a06 0x16e400a80d5030a 0xcd2026c03900f6 0x33440268075005e))) (q (q (w 0x16e400a8039004a 0xd401c404d80f6 0x2dac2dc8015006e 0x25fc00a403580f6) (w 0xc4c02240698072 0x13403480350046 0x4540128015006e 0x1ec5b585b919a2)) (q (w 0x961348038802b 0x162a01ac1c11415 0x341c67b84bd09a2 0x22b41fe40458a86) (w 0xd432a8015008a 0x16e45b58cd10046 0xb6c2b2807b022a 0xd603d80150766))))) (q (q (q (q (w 0x1a5c2b280750669 0x1162dc829319a2 0x45405d816910d5 0x1365b58cd10046) (w 0xb7417f80ab0081 0xa4c01a804d00ea 0x3545b5802504da 0x45401c8cd10b72)) (q (w 0x340a020c07b0f62 0x124059885d083a 0x1a603d8655002a 0x1a41fe8249039d) (w 0x20a416e8041004e 0xd4022804d00ea 0x9413682930766 0x2400a87b116d6))) (q (q (w 0x1ec66885b901aa 0x40401c897f0072 0x16e4668804b022a 0x402004c07b16d6) (w 0x16e45b58009006e 0x12c03d811519a2 0x5610f857c8013 0x25cc1ab83a5098d)) (q (w 0x25a460c81c30922 0x966478275083a 0x9e67b81151435 0x19a4013811f0d15) (w 0xd602484b0804f 0xf941ad81e114ad 0x11040c0403787d2 0x60408940398f6a)))) (q (q (q (w 0x114c20d81030083 0x1ddc363835b07d2 0x1163b5878b004e 0x1362025c36700a1) (w 0x2db4334404d8852 0xc008833880d3 0x1e8c16f83d3013e 0x1044207830b071a)) (q (w 0x44c33480bd036e 0xd6c22984170102 0x1bf40138b7b0f16 0x1a43458b470476) (w 0x442248b468023 0x13d4661401180d2 0x121a038c5050372 0xd6c2c9845305a2))) (q (q (w 0x1dac01387770d8e 0xfb4038878b07d6 0x14400880690d16 0x150c2ce87908023) (w 0x1162034c4170a82 0xa2c51e8a8d08e6 0xb5c31585f70836 0x1c60a385b70c1a)) (q (w 0x72410489ff0a5d 0x1a42b8862f00e2 0xf941f487770d8e 0x1d7402480110e56) (w 0x1a60c9826d07ba 0x123428589710f15 0x1c61a881a90ae2 0x1c42b5835302b9)))))) (q (q (q (q (q (w 0x83c153806908a6 0x1ddc36380110e56 0x772034c56903fa 0x2b345b140718112) (w 0x1242d182f900a2 0x13b43848c5c80eb 0x2ae024844a80f7 0x2ce36080590ed1)) (q (w 0x188205dc2af00a1 0x52410540d18712 0x18bc19940d5873a 0x406424800e81ff) (w 0x168c1ce821f0b92 0x228c080410580ea 0x6a4155821f0b92 0x1cdc391815b1a36))) (q (q (w 0x1d4024802901f2 0x2a1c04881828203 0xe7410f882b1146 0x56c03a80490b46) (w 0x1d8a085c05106d2 0x1c34385846502a6 0x1df4366873101a6 0x201c04685a307ba)) (q (w 0x14402481010216 0x42e51880748203 0x47e0a681950b9d 0x161a080c10b0201) (w 0x4d6507810b8542 0x2dac078c0f100a1 0x1eec5df41018202 0x536024802900ea)))) (q (q (q (w 0x133a0a9c70b0cb1 0x56e00682c5011e 0x5a0a9c15300a1 0x54e024815318c6) (w 0x21520aec0490e19 0x5244038169811a 0x53402480510bc2 0x317c01f815d181a)) (q (w 0x118c024844b02a6 0x1c3201fc0510202 0x54e02480510e16 0xd6c1728a2109dd) (w 0x30ec3c3815d94ae 0x5c0c1c7c907ba 0x12b4080803f02a6 0x5e024844b07e2))) (q (q (w 0x34a01fcc1b00e9 0x1ca43ba86fb01c6 0x56a069c7c90b46 0x5a0a9c5a3000e) (w 0x904373415b807e 0xf6c0b6418580ea 0xb9452b835b07ae 0x1c5c389871112a6)) (q (w 0x260408585fc82db 0x1cb43bc81630dfe 0x3e406987c902ba 0x12b40b680490202) (w 0x56c0c280f907e2 0x404024844b002e 0x27e403d40d380a2 0x54c0ad80d31a56))))) (q (q (q (q (w 0x1242258c0d002e 0x5e080846300a2 0x1ee03a823d0dcd 0x27a402840d380a2) (w 0x5fc06e80b48217 0x9041ea415391be 0x25422583dd02a6 0x1d40288bbf0122)) (q (w 0xafc59840958092 0x1e1c3c782e518c6 0x306c024802900a2 0x124014807507ba) (w 0x42e08580170202 0xc52882130209 0x3e403a814d177e 0x12439180490e6e))) (q (q (w 0xf045108a44820b 0x1b343be8a5705ca 0x5361ed83dd1876 0x56e03884c514ad) (w 0x534366877d077a 0x34a0a6c3dd1876 0x1442258105012a 0xc8204ac1010092)) (q (w 0x115c23a845508d2 0xb940ae8a2114e2 0x1e1a069c7c914ae 0x18b2082c0750fa2) (w 0x1de422b83e108aa 0xb940698a710f16 0xf741eb83db020a 0x42c3e480ab07e2)))) (q (q (q (w 0x12404a8029002e 0x56403d40178202 0x40423180510896 0x5240b5407b8092) (w 0x27cc5b582e51662 0x1244ea810100a2 0x1ec00b809599ee 0x4161ee83fc80f7)) (q (w 0x5c02489d5007e 0x42e086821c807f 0x5dc08587d319e9 0x19544a9830b099e) (w 0x118c02885a3007e 0x12403d87a113aa 0x25400b810113e6 0x1b8438e4017802e))) (q (q (w 0x2b201fc7730e0a 0x266c631407b9296 0xa403a82431a1e 0x5e02480170476) (w 0xe0204ac5a301a9 0xd6c30040ad84ea 0x1e543c3878f01ab 0x6ec28b41018ee2)) (q (w 0x1a6453686fe8217 0x3c402487d8821b 0x11a078c0751462 0x1643c34047811a) (w 0x5c0acc3dd0d9a 0x12407c816387e2 0x1f4042416b8156 0x21603a80f102d6)))))))) (q (q (q (q (q (q (q (w 0xff40b5c3dd01f1 0x201a042c0850092 0x5fe0ac816d811a 0x2ac07c83f1002e) (w 0x41404280f10092 0x2164cd804901f2 0x1d3a078c5590a99 0x2442224185802e)) (q (w 0x77c5288ab9030a 0x2ac03a8051002e 0x1e541ad82b28123 0x2542f082a90442) (w 0x1b3439881491802 0x201c1ee866f0de2 0x14400b85a307b6 0x24402480290496))) (q (q (w 0xa4237816d010a 0x266c04280910092 0x5b603884d8812b 0x6cc051883d0d1d) (w 0x168c32b89e70bea 0x2440558051002e 0x2aa00bc095010a 0x5c046809502c6)) (q (w 0x12404280910052 0xf7401440179336 0xff404280490122 0x1d200bc99b002e) (w 0xa4631801716da 0x266c00b823b0092 0x12608887c6802f 0x1bb434c80ef0ded)))) (q (q (q (w 0x114a03ac6f90d6e 0x5c4dc40859aea 0x2561f481808123 0x1104388871b0dda) (w 0x2ae2d987e28147 0x58e3be87030f1e 0x5c37e8785079d 0x119c0358776830b)) (q (w 0x764382419f8c6a 0x44c04285e9083a 0x6be00b8b4e834f 0xc440d9c5a908a9) (w 0x6d637c86fd0642 0x6d401c85b3033d 0x2140b1841907d2 0x58e08984df0882))) (q (q (w 0x1440cfc01716f5 0xfa463b89a2836b 0x1c4438d871507ba 0x3246798441083a) (w 0x9d443e41b98196 0x70e00b893a8383 0x95c3da82710395 0x1df4366870303a2)) (q (w 0xfa401c41cb8196 0x14400b8b428073 0x321c16f8a20839f 0x1f413a827307a6) (w 0xa9c1f483e501f2 0x1c3c1ee84530446 0x273a101c0170452 0x16dc1a0420b86a6))))) (q (q (q (q (w 0x202c107c20b045a 0x21943824211839a 0xc541514213941a 0x142115c017161e) (w 0x5c2d2422d835e 0x148410584d884ab 0x15da150c1130533 0x2bb2157c5fd0356)) (q (w 0x74415e42b387ba 0xaf638d87030d62 0xafe2fb827f08b9 0xb0e234846b1219) (w 0xb2e21281970b05 0x82c1f483e5075d 0x4f455786ce859b 0x9cc4108682859f))) (q (q (w 0xcb426342738182 0x9d422985490b1a 0x131c52c85b685a3 0xf5c1688429009a) (w 0x234111822107b6 0xb462908112809b 0xb56168808703b9 0x502174c2ed01f1)) (q (w 0x12fc3b5414189ee 0x3ce24f80f285f3 0x1442448597070d 0xdb417c80f3043e) (w 0x10ec152807d079e 0x129448d40f3802e 0x1a943538038854b 0xaf410e82730276)))) (q (q (q (w 0xaf60fe829b0876 0x29ac104818d0be1 0x1c4c051886518f6 0x1ae438d87150232) (w 0x73c0fe870f0e22 0x58a15ec2bd01d2 0x30c3b842f98196 0x7f417c86c10ece)) (q (w 0x17dc2de42ff857a 0x9fc0a385b705ae 0x8745a68050860f 0x20dc20843138196) (w 0xc5600b80bd0182 0x14218cc36d0759 0xc9e0d483259896 0x10643ed81970b89))) (q (q (w 0x177448683e906b6 0x1c3c24787170e36 0x73c38d87170e26 0xcb625681b50b02) (w 0x14403e84890189 0xcce00b87b70e06 0x1bfa152c0170549 0xa9437d86f9006e)) (q (w 0x1604199805102d6 0x1dc219ac1cf036a 0xb0c2d741cb8396 0x87219cc1270b6a) (w 0x52409c8339169a 0x1f7c0d4826f04e2 0x1440e5886518f6 0x6d419a81fd03a2)))))) (q (q (q (q (q (w 0x16d43b385ae866b 0x12b419a43398196 0x5c275432d865a 0xcec15787028677) (w 0x1df40ae805101f2 0x1e5438d87870d9a 0xd061f884ad067f 0x17741f283e903c1)) (q (w 0x160438b835b0e22 0x6d41968341095a 0x3e20f0c1cf0e26 0xa9402841838306) (w 0xd1406186fe868b 0x73c36487790306 0x60e15281828187 0x1dd436282af0df5))) (q (q (w 0xde161803686a3 0x30c028818306a2 0xd041f884ad0b02 0x73c0f081b5065a) (w 0x7861a2816a8187 0x6d40e781fd0666 0x72e0e5871a865b 0x30c2c082bd0dd9)) (q (w 0x160417f86fe857b 0xb4217fc0c3036a 0xc841d7806f0b66 0x115c09c81ab149e) (w 0xd443c687db07ca 0xbfc161835b14ae 0x72c1f482bd066a 0x3e20e5c1cf065a)))) (q (q (q (w 0x1e1c028833b029a 0x7860da81cf03c2 0xf940d5830703cd 0xfa4527886518f6) (w 0x1c5c1e185dd0dda 0x1c4435c871b0e2a 0x10bc16a8622857b 0x295c1d18273149e)) (q (w 0x1e3c3ca870308ae 0x7ea17fc6cd0f0e 0x1bfc11182a704e2 0x6ac03741fb8e72) (w 0xd6c52b8513149e 0x1be41e2878d07d2 0x1be24787ad0dfa 0x1f403484570ae9))) (q (q (w 0x8a41ee820901f2 0xd44247806f03a2 0x78415e82ff03f6 0x73c0da80c30b02) (w 0x2d32034c1cb07e2 0xf942fd406f8352 0x150c20e896907d2 0x1c4438d871d0e1e)) (q (w 0x1e7406580248187 0x6ec0fb41cb8ee2 0x32c012867100a2 0x41c12c41bb802e) (w 0x9d44b6858b0a42 0x1dcc2a1820b059a 0x14140dd86c10ece 0x41e28280c30396))))) (q (q (q (q (w 0x1dca0d3c0cb034d 0x41c0e581a71a86 0x30e03485050186 0xb341a281ad0dd9) (w 0x1ae438d871d0e1a 0x41e0e780690e22 0xa8446f850301f1 0x1b343be807d1612)) (q (w 0x14b42a581a2834f 0x162a0d6c219038a 0x68c29281bb8a2a 0x2abc0bb81a08347) (w 0x69c0d681a3039a 0x14142568463181a 0x82c366877d09ee 0x6a44aa821f04ea))) (q (q (w 0x68e3ce8051141a 0x5c0f585e10ce1 0xb2c2c541a780a2 0x82c13a8a0d0b1a) (w 0x12b41f481a70a86 0x1c0a0d1c1a30a0a 0x6b63be879d0752 0x1dfc36780bf18f5)) (q (w 0x1adc28a40bf8e0a 0x82c13a896d0b16 0x84c05f8543138a 0x141408381a3035a) (w 0x12b427b80c300d2 0x16d42d740bf839e 0x6344b68a2c8187 0xaa40e082590df2)))) (q (q (q (w 0x15c2083c2750196 0x150c1f283e903ea 0x1c5c38e8713091e 0x68e38886b90e36) (w 0x1e243ce80370f2d 0x107419f41ad895a 0x1420e0c7950916 0x7860e781cb8676)) (q (w 0x41c3b383a90ded 0x7041ee80f903c2 0x60c0284107839e 0x6b408383f10382) (w 0x12b405f81cf0346 0xfa40fa410780d2 0x1ce411486f90d6e 0x9d461382a7084a))) (q (q (w 0x6b40e081070a86 0x12b403481cf0346 0x17ac16640bf817e 0x14f41cf8452820f) (w 0x15c4142862f07ca 0x41c0eb822918f6 0x25b41d3852d00b6 0x1c4c1e185430a56)) (q (w 0x1ae438d87150e3a 0x18641be405b8e22 0x21c1d085b70626 0x14b413782710292) (w 0x6a410489810a62 0x7441148c7b151a 0x115c0d387050426 0x1e743bf86cf0f22))))))) (q (q (q (q (q (q (w 0x1a405f805b0f12 0x8442964107839e 0x60e366877d14b2 0x68e0bc84db0969) (w 0x60c107854b1015 0xa9c0fe86cd0efa 0x884045418384ea 0xa9c0d181830e06)) (q (w 0x1e1c3c78457141a 0x9d4282877d0d9a 0x1a405f805b020e 0x8bc0dd4183839e) (w 0x283461382a70852 0x7da0d3c6c704ea 0x6a4028801709f6 0xe9c02141ad941a))) (q (q (w 0xf1437d86f90d6e 0x1094114822f14b2 0x309c15381a70852 0x60c0d6854304ea) (w 0x2fc02d8505020e 0x3372021c1cf00d2 0x292a083c6d1028a 0x82429887d500fa)) (q (w 0x41c38281d10452 0x115c5c2892705be 0x1e243ce87910f2e 0x51647e85aa820f) (w 0x1e5444a81c709a6 0x1df436687870f1e 0x1e2c363860e8307 0x32b422b83a6834f)))) (q (q (q (w 0x65c0d38d070f06 0x309c2c58429084a 0x28340c1854312da 0x16c021810704ea) (w 0x10e05f8069039e 0x93425a87cb0971 0x16dc31e86470932 0x12d202dc26f04e2)) (q (w 0xa9a034c179032e 0x143202dc45700b6 0x8ca05fc39f09aa 0x9440c781130296) (w 0x1e4a083c1f30eca 0xf742b680f9054a 0x1044113414b8e0e 0x1420c1c017017a))) (q (q (w 0xc2c0c1414b8296 0x1c1c0c8892b0996 0x1cc40e1814a834f 0x51a0a5c1cf0086) (w 0x9440c7811300fe 0x1fe0f98765020e 0x14c42a380550c61 0x63c12681130e9a)) (q (w 0x1c9c35d876504a2 0x1cac45287290e0e 0xf9416b863a820f 0x114c1cf82fb12f2) (w 0x13440cc8b2b035b 0x1414393826d020e 0x41e39588a50e66 0xa9437785b3141d))))) (q (q (q (q (w 0xbec1f280f90642 0x1aec22983dd073e 0x66638380510e4e 0x44c48d807d0911) (w 0x66420b8183046e 0x229425980510616 0x1a720ccc0170e56 0x69c11380c10872)) (q (w 0x17ca0d3c7071256 0x32c060842f0736 0x6ee20b87330e0e 0x96412b81d5080d) (w 0x139c31d86170376 0x13440d381ad149e 0x1c1c39381070332 0x22940a585050e62))) (q (q (w 0x1ccc0e1872b039e 0xdc39641078086 0x73c08387290e62 0x60a0a5c043095a) (w 0x1a7421c883b0632 0x1c1c05e82270182 0xa943774183802e 0x2b0c1f4818100a2)) (q (w 0x1cac05f87270d76 0xc7c394848f114a 0x1cac0c181130e5a 0x41c0a58733114a) (w 0x2fe0e780430e62 0x162c20b824f13a1 0x5c05e8543142e 0x52e0ee82cc820f)))) (q (q (q (w 0x1c1c39386bb018e 0x60602180bf0e62 0x9ec1f485a7028d 0x1aec50b858b0fc2) (w 0x51e2a187070e4e 0x96c16681d503b9 0x51c26884c902ee 0x1c9c35d84630302)) (q (w 0x10c39880bf0e0e 0x1bba0c0c4f7039e 0x13841d78c150396 0x27bc1f283e901f2) (w 0x1c9c35d83dd028e 0x1ca43968b9d091e 0x1cc405f8543039e 0x225a0a3c1810086))) (q (q (w 0x1e4c028865b09f6 0x1cc405f8543028e 0x6060e780430e0e 0xf245ce84d300fd) (w 0x51c39581810e5a 0x1ca438387270d76 0x2fc2a18581039e 0x295a021c0430e62)) (q (w 0x49c03fc35b0206 0x1c3c35c8711036a 0x64c1378338817f 0x32c360886518f6) (w 0xeac3eb8746828f 0x2b5c07c87bb0642 0x16d41ee83e507d2 0x1b0439d891b0006)))))) (q (q (q (q (q (w 0x1dc40a3832f0ece 0x73c05f80170196 0x146417640bf8086 0x6d438b80170e1a) (w 0x24743ca41478086 0x10e417680f9036a 0x1e1c3ce83150d62 0x60600b80c1017a)) (q (w 0x64e00b81bf1235 0xc433682010be9 0x10c0e7819302d6 0x66609b800e8327) (w 0x33740df85f5087a 0xe2c17684330bbe 0x2f43688017110e 0x60406081930d66))) (q (q (w 0x10c05f80bd028e 0x295c3564193839e 0xe2c176883b082e 0x7ac10d41a7802e) (w 0x69c0b541ad802e 0x2f40a381810182 0x64c0e78043017e 0xa2401683b0834f)) (q (w 0x24c06287f70252 0xe2c17686df0b1e 0x1b4466e81bf0ce2 0x44402c402d802e) (w 0x69c01686b28253 0x51c06081810326 0x2f402181cf017e 0x5c04e891a805b)))) (q (q (q (w 0x2b720a3c6df017f 0xdc0f5801d17ce 0x1c6c48d835b19b2 0x14432c80170e26) (w 0x6d438b811300fa 0x7e4596401d8e1e 0x21942e18cc90356 0x1c5c00e86ed0232)) (q (w 0x1c440168043036a 0x760e7871b0d72 0x5c0288b4f0a35 0xb9424187a48303) (w 0x2243b886cd0efa 0x6d40c080f90226 0x13a408541818f0e 0x1ba4337816309f6))) (q (q (w 0x1bd434886070ea2 0x141404680f90ee2 0x44c38182730d62 0x1e52085c79d0302) (w 0x604381810b055e 0x10c0e7877d0d9a 0x1bf2085c01d005a 0x96a0b1c6f71712)) (q (w 0x87c0e282ab00de 0x246c0d681eb15c6 0x144089807d002e 0xb400e810b039e) (w 0x1bfa037c10b02d6 0x1b243bc876d0072 0x1bec01c87688303 0x60401b82c30d8a))))) (q (q (q (q (w 0x127c1ad82028073 0x1b4c1b681630302 0x17d4089807d023a 0x252c4034181895a) (w 0x1bc01c818101f2 0x42c0da8043039e 0x186200ec02d003a 0x1be1bf803983ba)) (q (w 0x1d62085c6df02d5 0x60600b811300fa 0x254a0c9c07d0dbd 0x1e540ee84d9061e) (w 0x1df436687870f1e 0x5c18b800e834f 0x31600b80c48377 0x22411681a7037e))) (q (q (w 0x44c0da818101f2 0x44c03e810a834f 0x10c0e781a6837f 0x3e20d3c01d005a) (w 0x1f4381808d0dbe 0x1f4021801d0216 0x7601681a70226 0xb652b841702c1)) (q (w 0x31c36087670295 0x76c4c0410b8196 0x10c37681191296 0x1c3c2c081b882c3) (w 0xffc210806e834f 0x69c1888b1d0b52 0x7435c870f0e2a 0x1be1db8043045a)))) (q (q (q (w 0x2640d3c1ad00a1 0xa9c10f82310d0a 0x1f1c13a80cb0ee2 0x26600e806f04ea) (w 0x1f1c065810b0ee1 0x7404c870d04ea 0x42e20e80348133 0xae19780cb0055)) (q (w 0x4f402981430ded 0xac08982571042 0x9d44aa80ed014e 0x26400e83b700de) (w 0x1c6c4b6816080df 0x252c49986f6814f 0x1bc07c80a70056 0x1c6a015c01d0132))) (q (q (w 0xfc4094406f828e 0x10c015806f01f2 0x1be0e787130d72 0x22435c87110295) (w 0x44c03e86df01f2 0xac021801d00de 0xc6c1c7406f8e36 0x51c35888df0866)) (q (w 0x1b7c2c782ed013a 0x5c05e838b0e3e 0x1b3409487868133 0x30404c80f907e2) (w 0x1f40d340a78b02 0x9d4153821f02b2 0x26405380f907e2 0x162a04cc5810182))))))))) (q (q (q (q (q (q (q (q (w 0x262053c46d08d6 0x1bc0158043039e 0x29c2f24099803a 0x96404481ed031a) (w 0x2834153811304ae 0x9d404c818101f2 0x7402181fd00de 0x15c067406f8056)) (q (w 0x111c07480998412 0x1f437686b90b02 0x1b7c17688d102e2 0xfc400e81cf0716) (w 0x1bc08c80430056 0x16c2067c017017a 0xa9c104828500ae 0x7406780f9011a))) (q (q (w 0x1bb435c87110086 0x44c02bc06f0232 0x33e01580430326 0x15c067894b01f1) (w 0x237a02bc06f0dda 0x4dc36f80970126 0x9cc4e285f5140a 0x9d415380310cda)) (q (w 0x25e04680588127 0xfc436687870e06 0xa9c076809301f2 0x74037805704ea) (w 0x33e021802b039e 0x24c06789c5100d 0x15c13a82a701da 0x10c00e802b00de)))) (q (q (q (w 0x1542f1401d839e 0x1aec54f808507d2 0x1cc439287b50e4e 0x741168707044e) (w 0x15e0a587328057 0x5c21c82ed02d5 0x304063869d00ae 0x1c1c39386bb017a)) (q (w 0x10c0158731037e 0xcac286401d803a 0x48400e402b89aa 0x27541ee87308087) (w 0x7402180578012 0x10e4b4871c803b 0xabc3b6406f8e1e 0x24e36087670dee))) (q (q (w 0xbdc17e89f71491 0xaba067c603087e 0x18d2076c6cf0efe 0x12cc035819111f2) (w 0x1c5418884b90882 0x15cc487406b8786 0x25a43fe80f90696 0x61c1b78111002e)) (q (w 0x1c7420e896906ae 0x46638886b90e26 0x1f8a094c0170c15 0x114c18881378366) (w 0x1c4435c81570e2a 0xbcc4fc85fe828f 0x1ddc2c9414b85ea 0xdb40a181dd093e))))) (q (q (q (q (w 0x137c1c383cf009e 0x5c1db87b500fa 0x144252814703fa 0x5660da81cf045a) (w 0x5b20b0c1dd09b1 0x51c06587b5191e 0xdd423083bb045a 0x5660da815901f2)) (q (w 0x1d9c3b9814b03cd 0x1234526414b802e 0x9d44fb8a9d12aa 0x3cc074814a82d7) (w 0x34a079c01d094a 0x5ac07980f907b6 0x8b43b58457149e 0x1db422983a300a2))) (q (q (w 0x56438787691a72 0x3ce0da801d039e 0x1dfc367816d0f69 0x52e646841b1266) (w 0x10e0ab87570085 0x1ed42d4815f0285 0x1dfc367896f0836 0x34fa0a1c3b713fa)) (q (w 0x1d5c0a1841d14ae 0x52a0a1c04303fa 0x10c0a180f90eae 0x3cc0da801d045a) (w 0x16d447e83208287 0xbd449f82f28297 0xf4c34286050482 0x52c089807d02be)))) (q (q (q (w 0x114c2698429084a 0x15a41db87570ee6 0x1d9c69c876d0e1e 0x4a43b587690d82) (w 0x17da0a5c017003a 0x22415683db03ba 0x2cc1728453015a 0x4a43b5814b01f2)) (q (w 0x1b043b38d390eda 0x3cc0a1870f0ed2 0x73c00e8569036a 0x46608c870e81e7) (w 0x33410381a90aa9 0x1440e885510bfa 0x42c382877f0d9e 0xea43b940cd8196))) (q (q (w 0x3e2094c7670dee 0x32c012803f019a 0x12b40a081190252 0xbd41c9412988c6) (w 0x2041e7860513f2 0x1bc08980f900fa 0x110452b894b0746 0x1c5c376815700fe)) (q (w 0x15a438886b90e1e 0x9c42e6406f802e 0x50637f85bf04de 0xd3c1dd804f125d) (w 0xb7c1b683990726 0xb0c4fc83d3079e 0x21420c814106b6 0x12b406680cb0252)))))) (q (q (q (q (q (w 0x5c3da807d003a 0x2241dd8122809f 0x11841ba890307ae 0x1ed4065804f01f2) (w 0x74094806f0126 0x1c3a027c0f3039e 0x3b43cb40438086 0x9606580250e0a)) (q (w 0x1d5c01f40cd8eae 0x10a01fc0f91266 0x70c0218093019a 0x13e079801d009e) (w 0x1c3c03585810231 0x1f8a035c505003a 0x175c24c817d08ce 0x65413782710c8e))) (q (q (w 0x21f404382d50b66 0x137c04281d1043a 0x1f407c810b030a 0x15a406587b500f6) (w 0x12ea066c06b003a 0x46600b836d0e76 0x46407c837905e1 0x1a440d85310a82)) (q (w 0x1dac2fe81d108ae 0x1da436087670dee 0x1ae00e806b019a 0x1574066c2c3055d) (w 0x61426f887d04e2 0x3e43da807d0196 0x1bc04980cb00f6 0x3cc0e7801d00d6)))) (q (q (q (w 0x30a446b406b809e 0x1be1db87570e3a 0x185403784d901f1 0x16a4220800103ba) (w 0x1c4435c87150622 0x1b3c055840080df 0x42c3c887050efe 0x32c2fa84a90f6a)) (q (w 0x1be037803f00de 0x1d5c3b98c3f12a9 0x92037c06f0e1e 0x1bc02185f50952) (w 0x24c0378043007e 0x13c035806f0086 0x9607981cf003a 0x1e5a01fc4170819))) (q (q (w 0x13e36487790532 0x1ae00b8383121d 0x1e2413a80490541 0x1b9a024c7c90eea) (w 0x1be028801d047e 0x136407483530559 0xb945388779029e 0xb0c1ae82ac8127)) (q (w 0x24e172809306b6 0x9d410580a709b1 0xb9453881dd0126 0x1cbc0d785f48127) (w 0x3ce27f889681d3 0x2d8208cc6b50375 0x6642fa84af133a 0x23442238437013a))))) (q (q (q (q (w 0x129c04d840f0dbe 0x48e00b838b01d2 0x295c01684170231 0x126c091402d8716) (w 0xb438b879704ea 0x73c1c5809b01d2 0x74012806f033e 0x48e510816c8233)) (q (w 0x1c5c172815b00b1 0x4a63e487110e26 0x1f1c346824100cd 0x1e0c02c81110106) (w 0x162033c01d0f92 0x1d5c02482e50246 0x4a40338a570586 0xfc408c80f90f92))) (q (q (w 0x94037819f039e 0x14643a44049803a 0x940cf804901ca 0x44a024c051002e) (w 0x1a40ff40678132 0xd7202dc45700b6 0x13340ee8a4506a6 0x252c1ed8a710782)) (q (w 0x1c4c37682e5011a 0x1262034c7110d72 0x88432380fd08ce 0x5a44c082d1018e) (w 0x1be0e8808d1296 0x1bc13a80a70541 0x29c40ee406f811a 0x1c14172820b09b2)))) (q (q (q (w 0x1f2403786fb0df2 0xaa2041c0f900d2 0x27e416e40998152 0x3d414b40a98692) (w 0x19144c88383076a 0x3d621a82dd0abe 0x3f600b895108c9 0x1be0b4813900dd)) (q (w 0x186448684711479 0x79c22e85c51442 0xaac4d0826f04e2 0xbd410f8541054e) (w 0xd2416e8cb1115a 0x16041f884ad09fe 0x1be437d83b708c6 0x1bfc52b89f90d6e))) (q (q (w 0x22b41b689e48223 0xb4208cc017121e 0xebc091c6050862 0xf14527811905ea) (w 0x1441d181110dfa 0x1bb435b86ff14ae 0xedc06f85690df2 0x2040334111802e)) (q (w 0xa9c155867b057e 0xbd4658821f0492 0xfc427f80a90692 0x295c35c871101be) (w 0x2a600b801d0e2e 0x79c302856116bd 0x293c08c82f5075e 0xe8c05487150786))))))) (q (q (q (q (q (q (w 0x1ae438b8a5700a2 0x16041f885690e22 0x73c2318111076e 0x740128049036a) (w 0x4d417589e08153 0x1de402f85fd0c96 0x5202fc0cd002e 0x1b145468477091a)) (q (w 0x3d200ac139027e 0x13fc606834900be 0x5c256801d01be 0x1e2c02d850080bf) (w 0x17c06687830ef2 0x118c2c0856900a2 0x218c2cc405b803a 0x14c42a0836d13f6))) (q (q (w 0x5402d405f8a5a 0x940da81110152 0x5600e81cf0092 0x1bc37d86b70125) (w 0x73c00a80f900d2 0x941f8801d0ad2 0x2c8a00ac1b50092 0x16e00e805101fa)) (q (w 0x21f4110818d0185 0x1a613a8955155e 0x4fc3638c370d9d 0x82c0b6406f8276) (w 0x1adc38282a10127 0x1362054c6f90dda 0x82c04c80670042 0x1c7438b815714da)))) (q (q (q (w 0x8604687110d72 0xbd412b80bd0455 0x1bf411a83ef039a 0x6ac2f6861d041e) (w 0x33c0b58699082e 0x122c506820b084a 0x1bfc5b4827514da 0x1bb435b87050f4e)) (q (w 0xedc1f885690df2 0xe8c07f86048133 0xbd403586768187 0x1c5c1058a570186) (w 0x15a438886b90e3a 0x17f2035c099076e 0x1b243bc879700d2 0x5ac1d4406983a2))) (q (q (w 0x1a41ad82c301da 0x16c041809900d6 0x742b481b5002a 0x234200ac049004a) (w 0xc742ad836312f6 0x1b7c314807d08fa 0x9400b866d0716 0x16e00e80150092)) (q (w 0x1a607c87570151 0xb0c157813b059d 0x2340898021009e 0x3e404880690eae) (w 0xfc42b4846f00b6 0x7400a8049004a 0x1a7c1c881e48043 0x24c382405b8e5e))))) (q (q (q (q (w 0x3e435b86f900b6 0x16402385f50062 0x1bec35b803101f2 0x4e408f403187e2) (w 0x11e0e880c7041a 0x1962034c1151a25 0x1202035c44316da 0x2a407c40838872)) (q (w 0x16c38140918cda 0x2f5c208405b87ba 0x24e00b84390106 0x2663cb810b0ed9) (w 0x14c444a836d007d 0x239c12982510616 0x2f437d83c5185e 0x1bfc0088091002e))) (q (q (w 0x8ec38281cf0bea 0x19e44c18702807f 0x57c0db812d091e 0x195c08684090416) (w 0x1be437d80510022 0x73c11d86ff0d6e 0x8ec382803f0226 0xa542ea8656807f)) (q (w 0x8ec06086990123 0x1f9c19481608153 0x249c2ab40cd8eca 0x14b41b883bf03f2) (w 0x16ba067c2570a62 0x115432080cf039a 0x160404480cd02f2 0x57c0c540898226)))) (q (q (q (w 0x12e41948053019b 0x1adc37c876504b6 0x18c2067c1130476 0x14c4296805503f2) (w 0x93425140df84ae 0x5e406f8053039a 0x1bec1e28089019e 0x8ec35b86f9039e)) (q (w 0x16c07c40898226 0xfc05480890cda 0x73c02880110bea 0x3e201fc23b0dfe) (w 0x1c14499841d006a 0x8ec01f86f7065e 0xfc02880750122 0x261c2be40358476))) (q (q (w 0x41c3c3803f848e 0x211c34484d30256 0xdf202dc1cf0f12 0x1d6298852d0742) (w 0x148430c805b08ae 0x32c03e808d0102 0x16e03781d1018e 0x2fb426b81790ec9)) (q (w 0x65402384570a5a 0x1bc02d8a0f041a 0xdf2023c1d1018e 0x14b417883a10072) (w 0x1e5c22b81a30a62 0x74402387830d92 0xe606380cb039e 0x1e1c09581b11305)))))) (q (q (q (q (q (w 0x11e0e788470d12 0x234065806f00b1 0xf741ef8047009e 0x8ec01c866d01f2) (w 0xd402880110bea 0x16ac52b4039839e 0x23f42908767008f 0x49c67986c109a6)) (q (w 0x4406580390f7a 0x9e42d74039839e 0x1d422b87750f12 0x4ec22a80010c2a) (w 0x21f40e8821d031e 0x3e411d83f10cda 0x1da40858788809f 0x11e0ee804680b7))) (q (q (w 0x134c08588fd0ece 0xfe03e803e8113 0x4ac01f80950f39 0x1a4c64780ef0d66) (w 0x1bc04487730efe 0x44c04080870022 0x21c027805b0132 0xe44a5811301f2)) (q (w 0x73c01a80110bea 0x104419b84f08073 0x211c01fc4390106 0x13e00b80bd039e) (w 0x14c41b68519081d 0x20e00b81d108ae 0x1a5202cc0cb00b1 0x162048c13b0126)))) (q (q (q (w 0x20c33680f9011a 0x2f406080910476 0x16401f8aac80b3 0x2f40e785f5009e) (w 0x1754331403f802e 0x32c01f829b052a 0x1aa413b85ae807f 0x119c22b86891a82)) (q (w 0x1154000861500ea 0x74410e818f0276 0x8ec1f8866d10fa 0x3504354404f81f2) (w 0x1b143b4868901de 0xa1c03a40598eea 0x190430a8499051a 0x423681f90bde))) (q (q (w 0x63c09d852d0b66 0x21f40e8821d08ae 0x1d608980871296 0xac0ee85f7190d) (w 0x295c1f4848f07ca 0x127c36087670ee2 0xac17c876c8057 0x47425486d306da)) (q (w 0x204027805900ea 0x44c07c807d010e 0xe42c0803f1296 0x17d411d829f006a) (w 0xae0288011039e 0x1a201ac30b0fcd 0x34f40584039848a 0x244ea803907ba))))) (q (q (q (q (w 0x6bc028802b022a 0xf744ea402b80a2 0x2dec01540398012 0xfea015c051002e) (w 0x14c425c84b303a6 0x103c208836d0616 0x51c52b870f082e 0x8ec1e187170dda)) (q (w 0x5c0e7802b0e2a 0x10c051403f817a 0xba2021c70f0d72 0x1fc20b870f0252) (w 0x1c5c35c871114ae 0x73c01f8017017a 0xfa438d403f8056 0x293c2d983670642))) (q (q (w 0x1c4452b86590746 0x19ec38b87150d72 0x1bb401f81130102 0xac0e783c30476) (w 0x13c3368042809f 0xfc089894b01f2 0x73c11d85f50dda 0xac03580510056)) (q (w 0xae00b8aa9036a 0x295c17282c302dd 0xfe1ed83d706b6 0x10e15983dd0bd1) (w 0x13e3f185f905cd 0x17a02cc9690ded 0x19b407c405f802e 0xdb45da84b880d3)))) (q (q (q (w 0xf4a035c0170a62 0x5c2084083802e 0x24e00b84148123 0x39204ac0170815) (w 0x5c4684099802e 0x2a600b89368147 0x288a058c0170cc1 0x5c57040c1802e)) (q (w 0x32e00b82a2818f 0x20ea067c0171235 0x5c18b40df802e 0x3b600b87d681cb) (w 0xe5a077c017174d 0x5c1c940f5802e 0x2de00b80b681fb 0xf6207fc0170c91))) (q (q (w 0x5c1824107802e 0x44600b81ea821b 0x15fa08ec017084d 0x5c176411f802e) (w 0x4a60a88050802f 0x142095c19d00a1 0x19fc02841358336 0x5065838050827f)) (q (w 0x1420a1cae500a1 0x2b8c02841478d5e 0x53e5cd80508297 0x1420a8caf700a1) (w 0x34ac02841578342 0x2d605a805082b3 0x1420adc2b700a1 0x1c04028410d821a)))))))) (q (q (q (q (q (w 0x446088805082c3 0x1420b5c34300a1 0x3cc028415382a6 0x146074805081e7) (w 0x14b2074c00913a9 0x1c1a0b6c46d08ce 0x1ca0b7c02b002a 0x116a039c7330262)) (q (w 0x5c60748727011a 0x1e2201ec03d0e49 0x33d204bc7c9012e 0x33d40b741798056) (w 0xbdc524417d8056 0x720c0c611075e 0xb640f841858056 0x22940c18074830f))) (q (q (w 0x8b401587290e56 0x5f401580150b02 0xb540a28a5680eb 0x1ccc396872b09a6) (w 0x520a2c6bb0e52 0x5b403a81450056 0x8b4015817d03a2 0x5a409c82f080eb)) (q (w 0x14b40d181d101d2 0x74422b853106f2 0xb0402f414581d2 0x32a468181450766) (w 0x27cc0bc845703a2 0xac03a80e919ee 0xdc3c04075845a 0x1e0a01bc78b0f1e)))) (q (q (q (w 0xf8c39540f781ee 0x1ca4399872d0e4a 0x1d60e78074828b 0x3c603a81fd01e1) (w 0x614078827d04a9 0x28641d2855281e3 0xd7c17e89f682d3 0x26f432381690c5e)) (q (w 0x6142b483810502 0xac38387110d72 0x1c5c116871500ea 0x5a60bc80f10e3a) (w 0xeba0bcc02b0041 0x82c16a842505fa 0x1aec0b48a570812 0x1ccc395872d0e4e))) (q (q (w 0x5f6015822d01e2 0x225413c827b00b9 0x176228844f1136 0x1cb439386bb02d2) (w 0x3c40be87330e56 0xa20bec02b045a 0x941f8866d012e 0x3c403a81fd0056)) (q (w 0x25e11685f502fa 0x6ac0568a2d09b9 0x9d40538a0d00de 0x1a2037c9550442) (w 0x1b243c58127009a 0x2554053882100de 0x1d40fe809704ea 0x5f40c2856902d2))))) (q (q (q (q (w 0x5e411680f10bea 0x4840be404d82fa 0x1d32026c1b5009a 0xf2034c73111d2) (w 0xb6c0c3403d8056 0x1d626d8cac80df 0x13401580150ddd 0x940108030802b)) (q (w 0x13401586ef003a 0x19f412082388043 0x1aec0c1811302be 0xda4394801d0e4e) (w 0x48c2d540258056 0x134c4b488fd01a6 0x293c1d180250e66 0xda439488a508a6))) (q (q (w 0x1cac39687270d76 0xac00e85690262 0x124116816f002a 0xb4200ac02b002a) (w 0xb42d580f900e2 0xf44fb85d305fa 0x1c9c35d870708a6 0x4c4395872d0e42)) (q (w 0x8b402487330bea 0x1d5c00a80210056 0xac00e804906d2 0x1c1200ac0150042) (w 0xc2c07f401d80b2 0x96079872a8043 0x1e840748a45061e 0xc60158727009a)))) (q (q (w 0x1441d9805d0049 0xf041ed836d0062 0x1e843938953021e 0x1f241728cf5009a) (w 0x96074802b13e6 0x33dc5988149181d 0xb946688241045a 0x614074802b13e6)) (w 0xc602680150f42 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,26910933010),(4,1761313),(8,15705055338),(9,1080982120619196528),(10,16107651104),(11,990912328974418034),(14,9298140897929308061728),(16,8117553798412569043019),(18,75264118611033825386954785),(19,15704342561),(20,14362787926),(21,1581242),(22,66196621597631242132398112),(23,121510666362994),(24,131956831895667),(25,15906463915),(26,914293953456300074),(27,74962256307231154380816416),(28,991265),(29,9298276037809067155484),(31,4169441598849749278752),(32,299611715456781780870829965338),(33,9298276037813227675680),(34,8855491117548277940279),(35,37783101277517367505846290),(37,136902150922385),(38,1523767),(39,2170470397585319947576725113225288),(43,136352327270433),(45,76170813119898467512352794),(47,626470204061646435667772457010),(48,963876433935130769),(49,1080984319642722416),(50,1017933376915390550),(51,222846738562035914533696143382),(52,623996741834759925529190072370),(53,66194370739048437453832234),(54,986406529451647123),(55,76473745650166570784825538),(57,9298239996919835787296),(58,4868087823740167068165095381598260),(59,12282290311),(61,70730204047590304023576602),(63,4169414570651156742171),(65,14430027926),(66,50583642046490),(68,36225823912722908569586194279940964370),(69,4132521061064267628578),(71,94018043199622),(72,120960977551514),(73,120410617757850),(74,120960977617098),(76,14765744323),(77,118209782112370),(80,8634062633022300176498),(81,120410617782426),(84,14430126215),(85,32342455442390869149499415),(87,112434676557185976996888658),(88,986399381619105906),(89,69521277921717156292329494),(90,9150620991289979781240),(91,8080637785666051260531),(93,15772164283),(95,1035946124077359225),(96,118210788909194),(97,170161123908877248676964335056286774476832),(98,1117024664419754118),(99,1053962723422060682),(101,986399382491603098),(102,30226318672649668186529810),(103,126456119214201),(104,1121520566727778418),(105,4665238969204874673735353804324896),(106,508965588677910615),(107,14430126230),(111,1139531116342124698),(113,1035927976699158551),(114,1053963273782313099),(115,1017931725836279922),(116,704545),(117,37782621504524573244366874),(118,118210990121095),(119,990912328102273181),(122,70730241085215083955568755),(123,8855491124144945102947),(126,8486484175187554664563),(127,8117553798412569755763),(128,74962256307231160689164375),(129,3689767699540403830811),(130,136352327458849),(131,66195588399807584363438178),(132,16174629009),(133,968342645468561434),(134,1135043458090066034),(136,12282290297),(139,842266599142613106),(140,9187514494832574619746),(142,76170960698353014797861020),(143,1139531115805499549),(146,623994323982949520452337795132),(148,1368199),(149,16040419495),(152,131954280898624),(154,16040468651),(155,32342455442390870424567840),(159,842273196212314227),(160,11409694855),(161,1058470171877269642),(162,623994323983120710569659621440),(163,1099009713738498162),(165,118209782366343),(166,74962256217095938505367584),(167,16711688380),(168,15973351559),(169,74961887304772047755853944),(170,100617260572807),(171,16174735530),(172,1135039063265132731),(173,15772180667),(174,284760365101215240372890124320),(176,102816619257970),(177,8634058111275898421274),(178,16174596241),(179,11812552870),(181,873801143523885190),(182,7718346802),(184,58032239780644138707599393),(189,163831125213227),(191,614087780616202638885584035872),(192,123314344760845248643072076),(194,2031802),(196,56630687973431),(210,1450129),(218,241),(222,139102583791803),(231,231),(236,9297703999837923893271),(238,27447803922),(239,102816619585650),(241,20771641865699893555423531057457561634),(243,307039356319764441765379637276),(244,100067571810419),(261,8389238816),(266,1139531114798792861),(267,74962256289195862197272624),(274,4464630041924447559767),(278,235),(285,1581239),(298,238),(325,307039355139028688265558638620),(348,76473708738656327737770163),(349,7158183480143924740210),(351,2292159901330677763915275879858205),(353,925797),(356,1135043460707270770),(361,819705163584634905),(368,819734302857363482),(375,126458200129735),(384,3689727158896883417106),(387,2028448956054830090817584375267357),(388,869297543829495962),(390,8338914727844826472562),(399,72544035543909312361971776),(400,1747451636638908488),(402,11812552743),(403,11408908327),(414,517970588104056887),(419,614088990132480248437309055066),(428,116004315774998),(446,12470404365078758055954),(448,20771621605576233774097302412956287008),(450,118211795902578),(453,120410953375858),(456,120410684416114),(458,8338910223695779127410),(463,58830449418317),(471,1837523629186318408),(473,138551351017505),(476,15503646896),(477,7718191139),(482,8634112154473641828406),(483,846779546498056307),(510,136352327729185),(513,8154447287105919041651),(514,1139516821147566234),(529,1117012562409250891),(534,481939042305785874),(538,1139532216458084546),(544,6107537440),(554,26105626642),(558,123616834470152191827386402),(560,119861129666661),(561,15436898419),(575,13623754822),(579,1747451637243011144),(590,4612231017211802509404),(599,1017933926738837618),(609,124258908258418),(613,69520318695538267999698986),(620,224307083665484),(623,15704219683),(638,116010692010099),(652,14831984672),(657,69521278273011672465014826),(659,9150666053128802877545),(660,4243233072144527474714),(666,31888790347794),(667,134704335839346),(669,7248633891),(671,139104932528242),(679,282280555275775397087943393303),(684,139104933027954),(688,224852409819163),(689,9335169525961721348211),(698,64985297345479569671209010),(701,986394433817034909),(708,7158178972145177116786),(712,106115422724241),(717,37480832969660159670714402),(724,50032745381907),(729,213858702868503),(732,12886179873),(736,1139531665628430507),(739,6174629920),(744,3186987),(748,224854020554795),(756,1135043460169924701),(761,9335169523761758765171),(762,15705358563),(763,1837523629790265373),(768,481941791085092944),(770,36271464324609369694601240),(777,124259646742642),(788,120410953269362),(791,37782621630646255746523170),(799,1035908187906162790),(805,1080944184179867760),(810,131954281152545),(814,1121484278414344328),(847,1139547610090455154),(858,120410952753266),(863,1099002568590942322),(869,9298239943588489093232),(872,138555109851260),(875,1071947975141818400),(879,120410952876146),(881,623996742056138889702935494706),(924,9150666030035837517881),(937,6899902032168378056819),(939,16980582514),(946,517973337956999210),(951,8486484121854327742506),(966,4464630041924447559718),(976,12214255649),(982,6980165667),(983,136354878128230),(991,702641815480746017),(992,12953297049),(1005,4464621016580431937568),(1007,544971292731129894),(1009,1747455486003486811),(1011,517972787932512298),(1013,851266649557827642),(1023,131953946189936),(1024,819735405792378934),(1027,136353804632118),(1033,1139516821147631770),(1044,121508719665298),(1047,562985690770702365),(1058,981884784526180375),(1064,76171181937653916469952544),(1065,9150639008432972570679),(1071,68727262248989),(1072,1071985919098314891),(1074,544971292731113504),(1083,68727060783136),(1095,1139544860908855483),(1106,8634112159971199967296),(1117,12953551008),(1122,16712106185),(1135,1116972981198831736),(1136,16711688225),(1142,30226503189645946920697890),(1147,1974449),(1150,62129655570505),(1154,9150638968851158327395),(1157,450391852064276523),(1158,7584186472),(1174,68727060914224),(1184,1121499123901980838),(1189,47832447057946),(1197,6973711533054328791094),(1199,16711688352),(1204,68725584298016),(1209,563000535318700064),(1210,13087408262),(1215,12550758539),(1224,9335038907827223019674),(1233,58830046847058),(1235,981890282352779328),(1237,7181254691),(1247,986394433816969373),(1254,1139540462862344379),(1273,126456722931745),(1275,563012083009781840),(1276,16980582613),(1278,1135035763588563019),(1281,85217990074400),(1282,9150404801458388541468),(1284,16711614581),(1289,990912328974688403),(1291,563016481593196636),(1309,103366643761299),(1319,58830449516621),(1323,7584055328),(1327,1499303),(1328,68724845707293),(1333,517972787932651562),(1334,68727060299805),(1353,563016481593163832),(1354,806213060897169490),(1357,3689592037712043761698),(1358,563013732679901244),(1362,15772115115),(1363,1958123),(1380,76473561178222231981219978),(1395,138553096110173),(1400,6493974575657780330632),(1402,1139544862251368636),(1419,1139531114798727325),(1432,517972787932479526),(1433,16644243543),(1438,16644751512),(1455,30238516133913),(1460,131953609809974),(1461,12886081569),(1462,12953264273),(1467,15973351590),(1472,1135033558256771143),(1505,1974511),(1508,1139516821147631786),(1511,117659959230487),(1524,106114684526745),(1527,968380582781444234),(1559,4612203994514123972650),(1586,16107307089),(1590,1121480429922320529),(1596,1116992772810219577),(1597,544971293066715168),(1599,9298239962829606625341),(1607,50032946708506),(1615,563012083009536042),(1618,7584153648),(1623,1135035763588415581),(1628,9298212975317508390938),(1630,7181393949),(1640,12886147105),(1643,1080990361923018823),(1645,16644243600),(1649,1135039057962598493),(1654,1117024659184517152),(1658,105565598990369),(1659,128655746220065),(1664,76171182126845784897822768),(1665,119859653066785),(1667,4612231017211802509372),(1670,4612231017211802509341),(1679,1581233),(1686,9298276037809067196448),(1714,106115489857681),(1715,136352395174045),(1716,544997684231815243)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576200 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x543d082410a7d 0x282454e403d809a 0x33d401e83b304ea 0x8b467b8cd10482) (w 0xac00a804d0f42 0x61400a80250062 0x540158b6a804b 0x940d283b88063)) (q (w 0x1e8401580310caa 0x59200ac04d002a 0x6d400a40258222 0x158a015c24b002b) (w 0x158a018c0150522 0x166a01ec0150526 0xa0c25c832904fe 0x1e2c07b876518f6))) (q (q (w 0x1b243c187950d5a 0xd3418f40498dfe 0x13639888a50996 0x1d9426885190be5) (w 0x16615f8a5680a3 0x1aa44328c7b07d2 0x14437d87870eea 0x31c4c8836d0776)) (q (w 0x144130856280a3 0x16040bb803d0092 0x5343c3403d802a 0x13401e802907ba) (w 0xf62c0803702ee 0x10e406f80330571 0x364149811f042a 0x1644324033802a)))) (q (q (q (w 0x8b4018803c80a3 0x16e201ec01512fe 0x8b4018803d0066 0x17dc0cb85d88067) (w 0x123c52b82170a1a 0x4c4026869d07d2 0x1cc4393872d0e52 0x2a6a01ec02b0b72)) (q (w 0x9b41538c7b045e 0x5423584d7078e 0x123c3c687ad121a 0x54c0a0866e809b) (w 0x16600a80b501b6 0x1dd4354805118f5 0xfa402686fb0d8a 0x13600a8b1700b2))) (q (q (w 0xfa414183e5060d 0x1de43ca86ad18f6 0xf402686ff0d92 0x2c5c2dc8581006e) (w 0x1adc22e404d802a 0x8a411787db0bee 0xcc026405187d2 0x3ba019c22d0062)) (q (w 0x285c25b84170616 0x115c3c3878909a6 0x15ec0e286e300d6 0x1e72026c01501b2) (w 0x2a4a02cc787185e 0x1e3c3c8852710a6 0x35a425c405d8dfa 0x29b43c4407188ae))))) (q (q (q (q (w 0x12e2038c071012f 0x3dc053ca610696 0x1e52038c0710f2e 0x46c03840ad80b2) (w 0x44026803b015a 0x814035404d82ee 0x8a422b878d00ce 0xfc438287330f12)) (q (w 0x1dd431740678056 0x30bc24e8d070e52 0x14aa033c3e900ce 0xeec03380f70d96) (w 0xec06c80c706da 0x5402e80ad00e2 0x27cc112865480cf 0x174056806701d2))) (q (q (w 0x540bb897f009a 0x19e4df8014809b 0x123c3c683271949 0xf9403a4097812e) (w 0x82c1f481c910be 0x1bfc3cb86e30d96 0x46c6968075812e 0x13400880670076)) (q (w 0x1c1204bc22d0066 0x37e683812518f6 0x13406f826d078d 0x27ca078c01500ba) (w 0x17407880e9044a 0x364536803a81e3 0x3c405a83fd0f3a 0x31fa078c015009a)))) (q (q (q (w 0x195463d875301b2 0x1bfc031872d0f2a 0xcc026809701e2 0x1aa019c015045a) (w 0x16440e2866708ae 0x13600a80d90af6 0x1ae00a8291029d 0x1360bb804d0021)) (q (w 0x22ec338812f0d25 0x24405e826116be 0x115c20b84b90616 0x1c143c486b314ae) (w 0x1aa204bc01502ee 0x25c078cc2f14da 0x29c356409782ee 0x13404b879701ee))) (q (q (w 0x2384008817700d6 0x1902026c033045a 0xdb408980af0b66 0xc2c0488095017a) (w 0x115c20b83a30972 0x1c14367878914ae 0x31a04bc0f1012b 0x54135813f09fa)) (q (w 0x19c40258692814f 0x11a078c7050102 0x29b434c86a7010e 0xd7c53086a8808f) (w 0x4ec269804711fa 0x12c3354047812e 0x11c37f80810d1a 0x29c05e811301e2)))))) (q (q (q (q (q (w 0x2384026806700d6 0xcc2b4822d0022 0x252c2b084d8808f 0x1bec3ba86a909aa) (w 0xa43f384b71356 0x1e0c01a80b6809b 0x5201ac01500c6 0x162400a4063954a)) (q (w 0x2de06e801480d7 0x5206dc0db0029 0x98c00a40d981b2 0x3c612f801481bb) (w 0x52079c28f0029 0x9a400a40f984ca 0x4461338014821f 0x52091c2930029))) (q (q (w 0xac0bd412584d6 0x4be0ef8014824f 0x5209dc97f0029 0x97400a41498522) (w 0x54e1308014829b 0x520afc02b0fd5 0x256c00a40b18162 0x45e08b801482cb)) (q (w 0x520b4ca3b0029 0x4fc00a416f939a 0x5e62028014827f 0x520bdc02b0a69) (w 0x2c5c00a41438286 0x60e015890a82fb 0xa2a0c2cbc90029 0x3bc00a41878056)))) (q (q (q (w 0x62e447801481df 0x520c8c5910029 0x1ffc00a41938612 0x65e5098014832b) (w 0x520ccc2150029 0x39c00a419b9282 0x676409801481cf 0x520acc1590029)) (q (w 0xe5400a40bb8176 0x6860de8014833f 0x52083c1070029 0x56c00a40b5816a) (w 0x436086801482b7 0x520b0c1610029 0xaec00a416b82d6 0x1b603680148347))) (q (q (w 0x5208fc11f0029 0xac21640138026 0x4cc5f78c6c802b 0x4d400f807915e2) (w 0xe0c0f482550332 0x4ec0cb808f0152 0x3bc171847e803f 0x298410586ab0186)) (q (w 0x105c334801f0f22 0x57452b835b0eba 0x1e2c36387810eee 0x8b41f8872b0dfa) (w 0xae02380330ad2 0x48c08f84390b81 0x10d42ca88c480f3 0x100a048c0910222))))) (q (q (q (q (w 0x54c089859f00fa 0x1b40f48091017a 0x1b428c80fe80db 0x1d9425c84d10616) (w 0x132048c17708ae 0x105c333801f0042 0x5dc023809114ae 0x1e4116806f0056)) (q (w 0x280c01a401f8066 0x1344185806d0052 0x1e0c07b87650972 0x8b400f81770dfe) (w 0x3ba00fc02b0066 0x12dc52b830b082e 0x8604b809509a6 0xc2c07784170b8d))) (q (q (w 0x25cc04540358972 0x136c01a8ce310a2 0x1e0c3cb80f70eca 0x8436487790e5a) (w 0x15a4116802b003e 0x7e0bb80470066 0x30bc185811f0765 0x9c2dc89f30fce)) (q (w 0x8b40bb801f0caa 0x7740c0401f808e 0x44c1d1842b010e 0x29c05e8a5706b6) (w 0x1e2c36387770d56 0xae0be83f10dfa 0x105c598820500bd 0x115c25c8a57069a)))) (q (q (q (w 0xd605380bd0226 0xd431f81410ccd 0xd605380db016e 0x200404182eb0231) (w 0x36c05b8035078a 0x29c05e811300fa 0xf6c1eb80d2806b 0x4c2026c11301c6)) (q (w 0x6340c785110552 0xf14298405f89ae 0x14e043805300aa 0xd402ac05f02f5) (w 0xac1f8804d0052 0x29c05e811300a6 0x462015c17d0b72 0x204014868d01da))) (q (q (w 0x1bfc07b864b1296 0x2dc05e81130056 0x5f42dc80a701b6 0x1e4453686aa8057) (w 0xd402a8020806b 0x14c06c802b0ad2 0x8605380bd0226 0x1cb43cb80eb0d59)) (q (w 0x36401086c90ef2 0x7c01580a7017a 0x861168033008e 0xecc06c8457020d) (w 0x195401385b913e6 0x11c00f802b0042 0x1e7200fc22d0066 0x282010c78f193e))))))) (q (q (q (q (q (q (w 0x5fa015c4af01ba 0x542019c02907e2 0xac0194047834a 0x8b42fa801f0276) (w 0x1a7c0a68af4809b 0x27dc5c0405f8ab2 0x1841e08c6519ae 0x5cc177801b00fa)) (q (w 0x23c2be848d0956 0x534261836d0722 0x9140a7895f0256 0x17c01482550022) (w 0x6e2fa813b0056 0x12da01fc03f0f01 0x2e0401f84d3069a 0x31c1b683c119ae))) (q (q (w 0xfc4046894b017a 0x295c1ed862e807f 0x1bfc38286fd0702 0xfc37786b70df2) (w 0xac01481770036 0x17d402f85690276 0x6e00f822d009a 0xe2c18680a9001d)) (q (w 0x4c186802c801f 0x1d5c019402d8bea 0xb600f822d005a 0x3c2b3861301c9) (w 0x1972007c6bf0716 0xb7407d86290606 0xc04f8829023a 0x28436f80170146)))) (q (q (q (w 0x1aa00bc38b021e 0x34400b80b70d6a 0x17d418684af001e 0xb400d801f045a) (w 0x280c1ee80b4801f 0x83200bc029100e 0x1a62019c08d064a 0xcc37f870514da)) (q (w 0xfe0e280671a3e 0x57c395892d0e59 0x9b40d4829d0552 0x1bf41c086ee809b) (w 0x1adc37c86ff0e0a 0x71401f804d0066 0x15a4087812504da 0xb840258bce8067))) (q (q (w 0x1a6201fc0290226 0x1be438286ef01d6 0x36401f894b0d6e 0x5c0148033017a) (w 0x8b400d802d001e 0x2fa4358400f803e 0x3a468f8b3307ba 0xd6200bc00f0236)) (q (w 0x36417280c7011a 0x4ec00b85b913e6 0x3c11687a101d2 0x46c01c86b0802f) (w 0x8a4104401b80ce 0x49404681c500ae 0x6c1fe85b901b2 0x3c3d080e9002e))))) (q (q (q (q (w 0x12ac0948174802f 0xc2c05880cb011e 0x69401184d3096e 0x2dac32a80d90492) (w 0x257c1d985b919a2 0x4540bb813b00be 0x29405c401b804e 0x45c12480230282)) (q (w 0x16e46688b6b01b2 0x2400b801b11c2 0x17d400f800f022a 0x115c3d74009845a) (w 0x86c0e28531047a 0x31c0a5809d06da 0x1dc002813b01ea 0x54c2b1400f818a))) (q (q (w 0x5e2c08037001e 0xdb401b8a950f1d 0x3d4063800f0296 0x3e06280050276) (w 0xd43688d0d00b1 0x37406c814b0076 0x5dc0ca8017001e 0x55459e400f818a)) (q (w 0x3c097802b002f 0x8b409d85f5018a 0x52c00b400f8012 0xa9c452401b818a) (w 0xdb410d8531043e 0x3d4063826d017e 0x7e11d80b5021e 0x158c0d482ab00d1)))) (q (q (q (w 0x20bc368402382ce 0x6a401d8069013a 0x87c0b385630436 0x7c06c80f10046) (w 0x1403b801b038a 0x1611d80c50006 0x4bc25780170189 0x242fa800f000a)) (q (w 0x297c0cd4005845a 0x24002800f847e 0x9b4683810c800b 0x6540cc81110766) (w 0x8ec1fe85b901b2 0x5c112812e802f 0x3a4013819507fa 0x2411d800513e6))) (q (q (w 0x6d4004800f045a 0xf740c48786800b 0x1e1a004c029100e 0x33c46f4017920a) (w 0x295c02887708037 0x281465e82c306b6 0x9b409182a70092 0x7e2c080370a46)) (q (w 0x50c01881770ac6 0x8e002813f08c6 0x665bb80190181 0x9c4f98a6b1a05) (w 0x50c01881770046 0x8e002813f08c6 0xa9c0c6822f0305 0xdc00f803d0552)))))) (q (q (q (q (q (w 0x48c0e285b902da 0x2d4087812504da 0x4fc0a180310046 0x7e23180050b02) (w 0x8e06f8c7b0dfd 0x15c41f2839f03c5 0x3dc3cb89690392 0x1bfc36587390dc6)) (q (w 0x8c36487830eda 0x29ac3c4402b80ba 0xf9419884d303ce 0x5b452b83e90ede) (w 0x336a016c0ad0dc6 0x1c401d87c10322 0xe4056846302b2 0x118c0ac8011015a))) (q (q (w 0x134c26b81868067 0xac01681ef027a 0x2b40a280710046 0xae02e876f08d6) (w 0x5dc01981450242 0x14231801f02b2 0x35940d48d008067 0xec0798d67056a)) (q (w 0x118c0ac803580ea 0x5640088039016a 0x43a01dc0b508c6 0x51405a802304da) (w 0x484231815900ba 0x118c0ac803b028a 0x7e002801f0066 0x68c57a85370151)))) (q (q (q (w 0x18c0a4819d0342 0x31ec0b286f68047 0x9b40918a57134e 0x1fc22080408067) (w 0x1bbc39387250d76 0x31e436b403b87d2 0x19201ec129008e 0x2b2429b83dd0152)) (q (w 0x68c088803b007a 0x18c2fa813b0066 0x23b4004403d8046 0x4c22083e900ca) (w 0xf436487790eda 0x18c2fa801f000a 0x295c05581128013 0x1c0c3b8807f007b))) (q (q (w 0x243be86cd0f2a 0x18c2c08005006e 0x340c06a86548013 0x24074802713e6) (w 0x18c00f80050046 0x1bfc63d872c8013 0x2d4011c26d0066 0x1409181790b72)) (q (w 0x33b2004c009021e 0xac46b3824315ce 0x347c164814d056a 0x51a019c0630bea) (w 0xc0201fc14d0ace 0x20c17582dd0646 0x4e41f2807d010e 0xb0c11487df0412))))) (q (q (q (q (w 0x2da400e404187d2 0x84211878e803b 0x4440e2801d0082 0xcc0398255007e) (w 0x39c0b580a9070a 0x7c02180290026 0x2403185f502ee 0xf74080401f800a)) (q (w 0x18c00f80e90043 0x2db4632401f800a 0x64c5738ced08a6 0xce00f8009000a) (w 0x740198c7b00e5 0x9b405a8009000a 0x2d401c801f021e 0x252c0324009803e))) (q (q (w 0x1db200fc6ff0026 0x16c10285290f1a 0x44c0388029005a 0x44056801d0086) (w 0x1400480bd0062 0x1bda016c06302ee 0x1682019c6fb14d6 0x15c42298541082e)) (q (w 0xe626885070a12 0xfe3c18a6b0ed9 0xe643282290071 0xe43c38a6b0ee1) (w 0x1dbc2918033007e 0xb40158581006e 0x240bb806302a6 0x21840a1402d800a)))) (q (q (q (w 0x17a452b4033954e 0x4401880350f2a 0x242318033005a 0x7a407c4031800a) (w 0x5201ac02302d2 0x5c3b8811300a6 0x2f42c08037006a 0x242318033005a)) (q (w 0xaa2016c031000a 0x14c0bd818d031e 0xb401581450226 0x1423180330062) (w 0x2112015c009017a 0x195c2d98ced0fc6 0x22ec070812d0f82 0x44c29d81490276))) (q (q (w 0x14dc06b402d817a 0x44c03e802d030a 0x39c0088009017a 0x4c11682c30bea) (w 0xbc0b784d10316 0x4601580050342 0xf942d9830f0641 0xfa401c853b096e)) (q (w 0xb40d5817a805b 0x153a016c865010e 0x58c1ee83e5191e 0xb0c089802d0dee) (w 0xdc011803b07d2 0x8e2fa801f0b02 0x1b34381803d0ee1 0xdc00f82c30046)))))))) (q (q (q (q (q (w 0xac00885810bea 0x1400480bd045a 0x1dcc0ec8cb88023 0x21c24787ad0112) (w 0x2243ce40238226 0x44c04380230d9a 0x8c022878e8047 0x74021802900b6)) (q (w 0x8b42fa801f0022 0x2405e80050056 0x2ec08280e88013 0x1400480e90042) (w 0xebc2b081e68013 0xe8c527811905ea 0x1da43b58a5708ae 0x4636087670eda))) (q (q (w 0xd6c52b84df0205 0x543c5401f8586 0x32400f802181ee 0x4611685810022) (w 0x18541d1837d015d 0x452b84570c82 0x1db43b4876b0b66 0x602986f70d82)) (q (w 0x27e406b82f501f9 0x15a404284190c0a 0x323c089807d076e 0x20416940238586) (w 0xac01180208057 0x4408980530002 0x8b42c08569076e 0x1db406987688003)))) (q (q (q (w 0x1e0c19e86fe8023 0x441ba83bb00fe 0x118403d83db07ae 0x1d5c11680010052) (w 0x52000c0050012 0x27f422b80118b52 0x5643b987890f22 0x1744093401588c6)) (q (w 0x109447e818d0642 0x295c61784d3125a 0x1db43b4876b0416 0x56400f40238ece) (w 0x42c064802108c6 0xfe2010c46302b2 0x8401483750696 0x540118969083a))) (q (q (w 0x1ca00ac46302b2 0x1a9447e80c30322 0x295c10584d30cc6 0x1da43b5877314da) (w 0xb0c1db85690d82 0x27f409b8a568043 0x21dc16186cf0f22 0x268a009c0130042)) (q (w 0x1e2c220841d11da 0x7c36487790f2e 0x252c04683db0166 0x8b400e80130052) (w 0x240028001002a 0x340c35d81708003 0x1e84470812113e6 0x6d400480050002))))) (q (q (q (q (w 0x52c0e285748003 0xd1c22b848f017e 0x3140ca87710ed2 0x29ac2d480548013) (w 0x4e0ca823b0622 0x295c1ad83dd009d 0xb0c1f480130622 0xc440084013832a)) (q (w 0x260048013002e 0x295a008c581006e 0x6540088009195e 0x27cc11283fc8013) (w 0x65400480e9004e 0xdcc4d140098476 0x77422a83af090e 0x137c22083e90b52))) (q (q (w 0x118433486630622 0x2f0c47b80188023 0x33c01280110006 0x29ac0bb81568007) (w 0x463c387710f1e 0x440128b6b0005 0x411d80050012 0x58400d4003845a)) (q (w 0x4bc0cf814b0136 0x1411685f50006 0x73c000800f0002 0x2001c0070003) (w 0x2c0004005858e 0x260068000800f 0x2005c2c50001 0x1cf4000400d8d7a)))) (q (q (w 0xc004808e801f 0x1efc2294011800e 0x24c04c80d9082e 0x400380090006) (w 0x332002c0050016 0x44c2d487e30b66 0x3a42298441003e 0x1439d83110c02)) (q (w 0x73c3a0864b06b6 0x3c006815b0e8a 0x2400180070002 0x140848974800b) (w 0x180010022 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h7 h15 h31 h39 h44 h48 h55 h59 h61 h64 h79 h84 h86 h90 h95 h103 h112 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u8 := (R u39 (R u15 (R u7 Z309 7) 15) 39)
  have u5 := (R u39 (R u15 (R u7 Z315 7) 15) 39)
  have u3 := (R u39 (R u15 (R u7 Z318 7) 15) 39)
  have u23 := (R u39 (R u15 (R u7 Z320 7) 15) 39)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u108 := (R u44 Z2223 44)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2576200 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1344,Z2304,Z3641⟩,⟨(R u15 Z518 15),Z1513,Z2639,Z3927⟩,⟨Z719,(R u98 Z1828 98),(R u127 Z2850 127),Z4047⟩,⟨Z1064,Z2089,Z3177,Z4153⟩⟩,⟨⟨(R u84 Z175 84),Z1395,Z2335,Z3747⟩,⟨(R Z561 u79 79),Z1617,Z2681,Z3948⟩,⟨(R u48 (R u15 Z787 15) 48),(R Z1901 u103 103),(R Z2911 u128 128),Z4066⟩,⟨(R Z1177 u95 95),(R u34 Z2125 34),(R Z3228 u125 125),(R Z1177 u95 95)⟩⟩,⟨⟨Z392,Z1430,(R Z2377 u112 112),Z3842⟩,⟨(R u15 Z621 15),(R u34 (R u1 Z1669 1) 34),Z2736,Z3997⟩,⟨(R u18 Z894 18),(R u98 Z1948 98),Z2965,Z4092⟩,⟨(R u84 Z1227 84),(R (R (R Z2196 u47 47) u59 59) u171 171),Z3489,(R u84 Z1227 84)⟩⟩,⟨⟨(R u65 Z443 65),Z1481,(R (R Z2537 u81 81) u114 114),(R Z3907 u8 8)⟩,⟨(R Z666 u79 79),(R u39 Z1751 39),Z2768,(R Z4028 u23 23)⟩,⟨(R u84 (R u82 Z997 82) 84),Z2053,(R (R Z3013 u90 90) u114 114),Z4121⟩,⟨Z1277,(R u44 Z2231 44),Z3550,Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z1364 u31 31) u59 59) u155 155),Z2317,Z3651⟩,⟨(R u15 Z525 15),Z1521,(R Z2645 u123 123),Z3934⟩,⟨Z723,(R Z1850 u108 108),Z2875,Z4051⟩,⟨(R (R Z1072 u81 81) u86 86),Z2096,(R (R (R Z3198 u61 61) u64 64) u190 190),Z4157⟩⟩,⟨⟨(R u84 Z187 84),Z1401,(R u48 Z2343 48),Z3773⟩,⟨(R u44 Z575 44),(R (R (R Z1630 u31 31) u64 64) u160 160),(R u84 Z2692 84),Z3955⟩,⟨Z814,(R u34 Z1911 34),Z2932,Z4073⟩,⟨Z1182,(R u34 Z2134 34),Z3318,Z1182⟩⟩,⟨⟨(R Z403 u71 71),(R u84 Z1440 84),(R u127 Z2420 127),Z3854⟩,⟨(R u15 Z631 15),(R u98 (R u65 Z1695 65) 98),(R Z2748 u125 125),Z4009⟩,⟨Z917,(R u39 Z1959 39),Z2971,Z4096⟩,⟨Z1239,Z2214,Z3496,Z1239⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z1497 u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),(R Z3913 u8 8)⟩,⟨Z671,Z1780,Z2781,(R Z4032 u23 23)⟩,⟨(R u84 (R u82 Z1007 82) 84),(R (R Z2061 u103 103) u112 112),Z3071,Z4127⟩,⟨(R (R Z1285 u81 81) u90 90),(R u48 (R u44 Z2240 44) 48),Z3560,(R (R Z1285 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1375,(R Z2326 u125 125),Z3670⟩,⟨Z541,Z1530,Z2653,Z3938⟩,⟨(R u15 (R u7 Z735 7) 15),(R u39 Z1866 39),(R (R (R Z2883 u55 55) u64 64) u184 184),Z4057⟩,⟨(R u18 Z1083 18),Z2109,Z3220,Z4161⟩⟩,⟨⟨(R u65 Z238 65),Z1413,Z2361,Z3799⟩,⟨Z612,(R (R Z1654 u95 95) u128 128),Z2719,Z3959⟩,⟨(R (R Z825 u79 79) u112 112),(R u34 Z1922 34),(R (R (R Z2938 u59 59) u61 61) u185 185),Z4077⟩,⟨(R u84 Z1213 84),(R u98 Z2161 98),Z3324,(R u84 Z1213 84)⟩⟩,⟨⟨(R u1 Z417 1),Z1455,(R u48 (R u44 Z2453 44) 48),(R Z3896 u8 8)⟩,⟨Z650,(R u98 Z1730 98),Z2753,(R Z4017 u23 23)⟩,⟨(R u84 Z949 84),Z2011,Z2981,Z4100⟩,⟨Z1248,(R (R Z2220 u108 108) u123 123),Z3517,Z1248⟩⟩,⟨⟨Z486,Z1502,Z2597,(R Z3917 u8 8)⟩,⟨Z701,(R Z1794 u103 103),(R (R Z2802 u86 86) u114 114),Z4036⟩,⟨(R u84 (R u82 Z1011 82) 84),Z2067,(R (R (R Z3093 u59 59) u64 64) u188 188),Z4131⟩,⟨(R u18 Z1297 18),Z2276,Z3602,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z1390 u95 95) u123 123),(R u48 Z2330 48),Z3706⟩,⟨Z548,(R (R Z1548 u86 86) u90 90),(R Z2673 u20 20),Z3944⟩,⟨(R u15 Z780 15),Z1888,(R Z2906 u128 128),Z4062⟩,⟨(R u18 Z1094 18),Z2115,(R (R Z3224 u125 125) u128 128),Z4165⟩⟩,⟨⟨Z288,Z1426,Z2365,Z3813⟩,⟨(R Z616 u108 108),(R Z1658 u128 128),(R (R (R Z2726 u55 55) u61 61) u181 181),Z3985⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1938 98),(R (R Z2959 u123 123) u125 125),Z4083⟩,⟨Z1217,(R u44 Z2172 44),Z3422,Z1217⟩⟩,⟨⟨(R u1 Z424 1),(R (R (R Z1471 u31 31) u61 61) u157 157),Z2511,(R Z3902 u8 8)⟩,⟨Z654,(R u98 Z1736 98),Z2761,(R Z4021 u23 23)⟩,⟨Z960,(R u39 Z2017 39),Z2992,Z4116⟩,⟨Z1259,(R u44 Z2226 44),Z3525,Z1259⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),Z1507,(R (R (R Z2619 u55 55) u59 59) u179 179),Z3923⟩,⟨Z709,(R u34 Z1802 34),(R u127 Z2837 127),Z4042⟩,⟨Z1032,Z2080,(R (R (R Z3120 u108 108) u123 123) u128 128),Z4145⟩,⟨(R u18 Z1306 18),(R (R (R Z2297 u47 47) u61 61) u173 173),Z3633,(R u18 Z1306 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1349,Z2306,Z3642⟩,⟨(R u15 Z519 15),Z1514,(R Z2641 u123 123),Z3929⟩,⟨Z720,(R u98 Z1829 98),(R Z2855 u103 103),Z4048⟩,⟨Z1065,Z2091,Z3194,Z4154⟩⟩,⟨⟨(R u84 Z184 84),Z1397,Z2339,Z3749⟩,⟨(R Z563 u79 79),Z1620,(R u84 Z2682 84),Z3950⟩,⟨(R u48 Z790 48),Z1905,Z2912,Z4068⟩,⟨(R (R Z1179 u71 71) u95 95),(R u44 (R u34 Z2128 34) 44),(R u127 Z3260 127),(R (R Z1179 u71 71) u95 95)⟩⟩,⟨⟨(R Z400 u71 71),(R u84 Z1437 84),(R Z2378 u112 112),Z3847⟩,⟨(R u15 Z622 15),(R u98 (R u65 Z1689 65) 98),Z2739,Z4001⟩,⟨(R u18 Z896 18),(R u98 Z1949 98),Z2966,Z4093⟩,⟨Z1228,Z2207,Z3491,Z1228⟩⟩,⟨⟨(R u65 Z446 65),Z1490,(R (R Z2538 u81 81) u114 114),(R Z3908 u8 8)⟩,⟨(R Z667 u79 79),(R u39 Z1752 39),Z2776,(R Z4029 u23 23)⟩,⟨(R u84 (R u82 Z998 82) 84),Z2056,(R (R Z3015 u90 90) u114 114),Z4122⟩,⟨Z1280,(R u44 Z2233 44),Z3551,Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z1366 u31 31) u59 59) u155 155),(R Z2323 u125 125),Z3661⟩,⟨Z528,Z1525,(R Z2646 u123 123),Z3935⟩,⟨(R u15 Z725 15),Z1852,Z2878,Z4052⟩,⟨(R (R Z1074 u81 81) u86 86),Z2102,(R (R (R Z3199 u61 61) u64 64) u190 190),Z4158⟩⟩,⟨⟨(R u65 Z225 65),Z1404,(R u48 Z2344 48),Z3774⟩,⟨Z593,(R (R (R Z1631 u31 31) u64 64) u160 160),(R u84 Z2693 84),Z3956⟩,⟨Z815,(R u34 Z1916 34),(R (R (R Z2933 u59 59) u61 61) u185 185),Z4074⟩,⟨Z1197,(R u98 Z2148 98),Z3319,Z1197⟩⟩,⟨⟨(R Z404 u71 71),Z1447,(R (R (R Z2430 u79 79) u103 103) u112 112),Z3866⟩,⟨(R u15 Z634 15),(R u34 Z1721 34),(R Z2750 u125 125),Z4011⟩,⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R u39 (R u7 Z1962 7) 39),Z2972,Z4097⟩,⟨Z1241,(R (R Z2217 u108 108) u123 123),Z3498,Z1241⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2560 18) 34),(R Z3914 u8 8)⟩,⟨(R Z694 u142 142),Z1781,Z2782,(R Z4033 u23 23)⟩,⟨(R u84 (R u82 Z1008 82) 84),(R (R Z2062 u103 103) u112 112),(R u44 Z3085 44),Z4128⟩,⟨(R (R Z1286 u81 81) u90 90),(R u48 (R u44 Z2241 44) 48),Z3561,(R (R Z1286 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1381,(R Z2327 u125 125),Z3697⟩,⟨Z542,Z1536,Z2655,Z3939⟩,⟨(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),(R Z1877 u5 5),(R (R (R Z2884 u55 55) u64 64) u184 184),Z4059⟩,⟨(R u18 Z1087 18),Z2111,Z3221,Z4162⟩⟩,⟨⟨(R u65 Z239 65),(R Z1415 u20 20),Z2362,Z3800⟩,⟨(R Z613 u108 108),(R (R Z1655 u95 95) u128 128),(R (R (R Z2721 u55 55) u61 61) u181 181),Z3960⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1932 98),Z2946,Z4078⟩,⟨(R u84 Z1214 84),(R u98 Z2163 98),Z3325,(R u84 Z1214 84)⟩⟩,⟨⟨(R u1 Z420 1),Z1464,(R (R (R u48 (R Z2459 u47 47) 48) u64 64) u176 176),(R Z3898 u8 8)⟩,⟨Z651,(R u98 Z1731 98),Z2755,(R Z4018 u23 23)⟩,⟨(R u84 Z950 84),(R u48 (R u39 Z2013 39) 48),Z2989,Z4101⟩,⟨Z1251,(R (R Z2221 u108 108) u123 123),Z3519,Z1251⟩⟩,⟨⟨Z492,Z1503,Z2598,Z3918⟩,⟨Z702,(R Z1795 u103 103),(R (R Z2804 u86 86) u114 114),Z4037⟩,⟨(R u84 (R u82 Z1012 82) 84),Z2070,Z3112,Z4132⟩,⟨(R u18 Z1299 18),Z2281,Z3604,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),(R (R Z1392 u95 95) u123 123),(R u48 Z2331 48),Z3725⟩,⟨Z554,(R (R Z1551 u86 86) u90 90),Z2678,Z3945⟩,⟨(R u48 (R u15 Z781 15) 48),Z1898,(R Z2907 u128 128),Z4063⟩,⟨Z1159,Z2117,(R (R Z3225 u125 125) u128 128),Z4166⟩⟩,⟨⟨(R (R Z294 u66 66) u86 86),Z1427,Z2374,Z3816⟩,⟨(R Z617 u108 108),(R u34 (R u1 Z1663 1) 34),Z2727,Z3987⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1942 98),(R (R Z2960 u123 123) u125 125),Z4084⟩,⟨Z1218,(R u44 Z2174 44),Z3424,Z1218⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z1473 u31 31) u61 61) u157 157),Z2512,(R Z3903 u8 8)⟩,⟨Z663,(R u98 Z1739 98),Z2762,(R Z4023 u23 23)⟩,⟨Z961,(R u48 (R u39 Z2019 39) 48),Z2994,Z4118⟩,⟨Z1260,(R u48 (R u44 Z2228 44) 48),Z3545,Z1260⟩⟩,⟨⟨(R (R Z511 u66 66) u90 90),Z1509,(R (R (R Z2620 u55 55) u59 59) u179 179),Z3924⟩,⟨Z713,(R u44 (R u34 Z1810 34) 44),(R u127 Z2841 127),Z4044⟩,⟨(R (R Z1044 u5 5) u23 23),Z2083,(R (R Z3121 u108 108) u123 123),Z4147⟩,⟨(R Z1311 u154 154),(R (R (R Z2299 u47 47) u61 61) u173 173),Z3635,(R Z1311 u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1355,Z2307,Z3644⟩,⟨Z522,Z1515,(R Z2642 u123 123),Z3930⟩,⟨Z721,(R u98 Z1837 98),Z2859,Z4049⟩,⟨Z1069,Z2093,Z3196,Z4155⟩⟩,⟨⟨Z185,Z1398,(R u48 Z2341 48),Z3756⟩,⟨(R Z564 u79 79),(R (R (R Z1628 u31 31) u64 64) u160 160),Z2690,Z3951⟩,⟨(R u48 Z793 48),(R u34 Z1906 34),Z2921,Z4069⟩,⟨(R (R Z1180 u71 71) u95 95),(R u44 (R u34 Z2131 34) 44),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R (R Z1180 u71 71) u95 95)⟩⟩,⟨⟨(R Z401 u71 71),(R u84 Z1438 84),(R Z2379 u112 112),Z3848⟩,⟨Z628,(R u98 (R u65 Z1692 65) 98),Z2745,Z4005⟩,⟨(R u18 Z898 18),(R u98 Z1950 98),Z2968,Z4094⟩,⟨Z1235,Z2209,Z3493,Z1235⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z1495 u95 95) u125 125),(R (R Z2539 u81 81) u114 114),(R Z3910 u8 8)⟩,⟨(R Z668 u79 79),(R u39 Z1763 39),Z2778,(R Z4030 u23 23)⟩,⟨(R u84 (R u82 Z999 82) 84),(R (R Z2058 u103 103) u112 112),(R (R Z3016 u90 90) u114 114),Z4123⟩,⟨(R (R Z1282 u81 81) u90 90),(R u48 (R u44 Z2235 44) 48),Z3553,(R (R Z1282 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z1367 u31 31) u59 59) u155 155),Z2324,Z3663⟩,⟨(R u15 Z531 15),Z1526,Z2647,Z3936⟩,⟨(R u15 (R u7 Z726 7) 15),(R u39 Z1854 39),(R (R (R Z2880 u55 55) u64 64) u184 184),Z4054⟩,⟨(R u18 Z1077 18),Z2103,(R (R (R Z3200 u61 61) u64 64) u190 190),Z4159⟩⟩,⟨⟨(R u65 Z227 65),Z1406,(R u48 Z2345 48),Z3793⟩,⟨Z594,Z1649,Z2700,Z3957⟩,⟨Z817,(R u34 Z1917 34),(R (R (R Z2934 u59 59) u61 61) u185 185),Z4075⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),(R u98 Z2151 98),Z3321,(R (R (R Z1203 u8 8) u20 20) u23 23)⟩⟩,⟨⟨Z405,Z1452,(R u48 (R u44 Z2446 44) 48),Z3868⟩,⟨Z637,(R u34 Z1724 34),(R Z2751 u125 125),Z4013⟩,⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R u39 (R u7 Z1971 7) 39),Z2977,Z4098⟩,⟨Z1242,(R Z2218 u108 108),Z3500,Z1242⟩⟩,⟨⟨Z455,Z1500,(R u34 (R u18 Z2561 18) 34),(R Z3915 u8 8)⟩,⟨(R Z695 u142 142),Z1792,Z2787,Z4034⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2064,(R u44 Z3087 44),Z4129⟩,⟨(R u18 Z1290 18),(R u48 (R u44 Z2242 44) 48),Z3582,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z1388 u95 95),(R Z2328 u125 125),Z3703⟩,⟨Z546,Z1542,Z2664,Z3941⟩,⟨Z777,Z1886,Z2898,Z4060⟩,⟨(R u18 Z1088 18),Z2112,Z3222,Z4163⟩⟩,⟨⟨(R Z244 u71 71),(R Z1418 u20 20),Z2363,Z3810⟩,⟨(R Z614 u108 108),(R (R Z1656 u95 95) u128 128),(R (R (R Z2722 u55 55) u61 61) u181 181),(R Z3981 u23 23)⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z1936 98),Z2947,Z4081⟩,⟨(R u84 Z1215 84),(R Z2166 u108 108),Z3327,(R u84 Z1215 84)⟩⟩,⟨⟨(R u1 Z421 1),(R (R (R Z1469 u31 31) u61 61) u157 157),Z2488,(R (R Z3900 u8 8) u23 23)⟩,⟨Z652,(R u98 Z1732 98),Z2756,(R Z4019 u23 23)⟩,⟨(R u84 Z951 84),(R u39 Z2014 39),Z2990,Z4102⟩,⟨Z1254,(R Z2222 u123 123),Z3521,Z1254⟩⟩,⟨⟨Z498,Z1504,(R (R (R Z2615 u55 55) u59 59) u179 179),Z3920⟩,⟨Z703,Z1799,(R (R Z2805 u86 86) u114 114),Z4039⟩,⟨(R u84 Z1021 84),Z2076,(R (R (R Z3118 u108 108) u123 123) u128 128),Z4141⟩,⟨(R u18 Z1302 18),Z2283,Z3613,(R u18 Z1302 18)⟩⟩⟩,⟨⟨⟨Z172,(R (R Z1393 u95 95) u123 123),(R u48 Z2332 48),Z3726⟩,⟨Z558,(R (R Z1552 u86 86) u90 90),Z2679,Z3946⟩,⟨(R u15 Z783 15),(R Z1899 u103 103),(R Z2909 u128 128),Z4064⟩,⟨Z1168,(R u44 (R u34 Z2119 34) 44),(R (R Z3226 u125 125) u128 128),Z4167⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u84 Z1428 84),Z2375,Z3817⟩,⟨Z618,(R u34 (R u1 Z1666 1) 34),Z2732,Z3990⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1943 98),(R (R Z2961 u123 123) u125 125),Z4089⟩,⟨(R u84 Z1225 84),(R u44 Z2179 44),Z3445,(R u84 Z1225 84)⟩⟩,⟨⟨(R u65 Z434 65),Z1478,Z2513,(R Z3904 u8 8)⟩,⟨Z664,(R (R u98 (R Z1745 u66 66) 98) u114 114),Z2763,(R Z4024 u23 23)⟩,⟨Z962,(R u48 Z2025 48),Z2997,Z4119⟩,⟨Z1273,(R u48 (R u44 Z2229 44) 48),Z3546,Z1273⟩⟩,⟨⟨Z512,Z1510,Z2623,Z3925⟩,⟨Z716,(R u44 (R u34 Z1813 34) 44),(R u127 Z2843 127),Z4045⟩,⟨(R (R Z1046 u5 5) u23 23),Z2086,(R (R (R Z3122 u108 108) u123 123) u128 128),Z4149⟩,⟨Z1341,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3637,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z1363 u31 31) u59 59) u155 155),Z2309,Z3649⟩,⟨(R u15 Z524 15),Z1516,(R Z2644 u123 123),Z3932⟩,⟨Z722,(R u98 Z1838 98),Z2872,Z4050⟩,⟨(R (R Z1070 u81 81) u86 86),Z2094,Z3197,Z4156⟩⟩,⟨⟨(R u84 Z186 84),Z1400,(R u48 Z2342 48),Z3765⟩,⟨Z565,(R (R (R Z1629 u31 31) u64 64) u160 160),(R u84 Z2691 84),Z3953⟩,⟨(R u48 Z796 48),(R u34 Z1910 34),Z2922,Z4071⟩,⟨(R (R Z1181 u71 71) u95 95),(R u44 (R u34 Z2132 34) 44),Z3317,(R (R Z1181 u71 71) u95 95)⟩⟩,⟨⟨(R Z402 u71 71),Z1439,(R Z2381 u112 112),Z3849⟩,⟨(R u15 Z630 15),(R u98 (R u65 Z1694 65) 98),(R Z2747 u125 125),Z4007⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),Z1955,Z2969,Z4095⟩,⟨Z1236,Z2211,Z3495,Z1236⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z1496 u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),(R Z3912 u8 8)⟩,⟨(R Z670 u79 79),(R Z1770 u3 3),Z2779,(R Z4031 u23 23)⟩,⟨(R u84 (R u82 Z1000 82) 84),(R (R Z2059 u103 103) u112 112),(R (R Z3017 u90 90) u114 114),Z4125⟩,⟨(R (R Z1283 u81 81) u90 90),(R u48 (R u44 Z2236 44) 48),Z3559,(R (R Z1283 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1370,(R Z2325 u125 125),Z3665⟩,⟨(R Z536 u3 3),Z1529,Z2652,Z3937⟩,⟨(R u15 (R u7 Z729 7) 15),(R u39 Z1855 39),(R (R (R Z2881 u55 55) u64 64) u184 184),Z4055⟩,⟨(R u18 Z1081 18),Z2106,(R (R (R Z3201 u61 61) u64 64) u190 190),Z4160⟩⟩,⟨⟨(R u65 Z237 65),Z1407,Z2354,Z3794⟩,⟨Z597,(R Z1653 u95 95),Z2706,Z3958⟩,⟨Z820,(R u34 Z1918 34),(R (R (R Z2935 u59 59) u61 61) u185 185),Z4076⟩,⟨(R (R (R Z1205 u8 8) u20 20) u23 23),(R u98 Z2160 98),Z3323,(R (R (R Z1205 u8 8) u20 20) u23 23)⟩⟩,⟨⟨Z406,Z1453,(R u48 (R u44 Z2448 44) 48),(R Z3895 u8 8)⟩,⟨(R Z643 u5 5),(R u34 (R Z1729 u2 2) 34),(R Z2752 u125 125),Z4015⟩,⟨(R u84 Z948 84),(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),Z2978,Z4099⟩,⟨Z1247,(R (R Z2219 u108 108) u123 123),Z3505,Z1247⟩⟩,⟨⟨Z469,Z1501,Z2594,(R Z3916 u8 8)⟩,⟨Z698,(R Z1793 u103 103),Z2793,Z4035⟩,⟨(R u84 (R u82 Z1010 82) 84),Z2065,(R u44 Z3091 44),Z4130⟩,⟨(R u18 Z1293 18),(R u44 Z2247 44),Z3598,(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z1389 u95 95) u123 123),Z2329,Z3704⟩,⟨Z547,(R (R Z1547 u86 86) u90 90),(R Z2671 u20 20),(R Z3943 u23 23)⟩,⟨(R u15 Z778 15),Z1887,Z2901,Z4061⟩,⟨(R u18 Z1089 18),Z2114,Z3223,Z4164⟩⟩,⟨⟨Z275,(R u84 Z1425 84),Z2364,Z3811⟩,⟨(R Z615 u108 108),(R (R Z1657 u95 95) u128 128),(R (R (R Z2724 u55 55) u61 61) u181 181),Z3983⟩,⟨(R (R Z828 u79 79) u112 112),(R u98 Z1937 98),Z2948,Z4082⟩,⟨Z1216,Z2170,Z3328,Z1216⟩⟩,⟨⟨(R u1 Z423 1),(R (R (R Z1470 u31 31) u61 61) u157 157),Z2499,(R Z3901 u8 8)⟩,⟨Z653,(R u98 Z1735 98),Z2757,(R Z4020 u23 23)⟩,⟨(R u84 Z952 84),(R u48 (R u39 Z2016 39) 48),Z2991,Z4114⟩,⟨Z1256,(R u48 (R u44 Z2224 44) 48),Z3524,Z1256⟩⟩,⟨⟨(R (R Z509 u66 66) u90 90),Z1506,(R (R (R Z2616 u55 55) u59 59) u179 179),(R Z3922 u23 23)⟩,⟨Z707,(R u44 (R u34 Z1801 34) 44),(R u127 Z2834 127),Z4040⟩,⟨Z1023,Z2077,(R (R Z3119 u123 123) u128 128),Z4143⟩,⟨(R u18 Z1303 18),Z2285,Z3632,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z1394,(R u48 Z2333 48),Z3745⟩,⟨(R Z559 u79 79),Z1606,(R u84 Z2680 84),Z3947⟩,⟨(R u48 (R u15 Z784 15) 48),(R Z1900 u103 103),(R Z2910 u128 128),Z4065⟩,⟨(R (R Z1176 u71 71) u95 95),(R u34 Z2122 34),(R (R Z3227 u125 125) u128 128),(R (R Z1176 u71 71) u95 95)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u84 Z1429 84),(R Z2376 u112 112),Z3823⟩,⟨(R u15 Z619 15),(R u34 (R u1 Z1668 1) 34),Z2733,Z3995⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1944 98),(R (R Z2964 u123 123) u125 125),Z4091⟩,⟨(R u84 Z1226 84),Z2185,Z3488,(R u84 Z1226 84)⟩⟩,⟨⟨(R u65 Z440 65),Z1479,Z2525,(R Z3905 u8 8)⟩,⟨(R Z665 u79 79),Z1746,Z2767,(R Z4026 u23 23)⟩,⟨Z963,(R u48 Z2028 48),Z3003,Z4120⟩,⟨Z1274,(R u48 (R u44 Z2230 44) 48),Z3547,Z1274⟩⟩,⟨⟨(R u15 Z513 15),Z1512,Z2636,Z3926⟩,⟨Z718,(R u98 Z1826 98),(R u127 Z2847 127),Z4046⟩,⟨Z1063,Z2088,(R (R Z3123 u108 108) u128 128),Z4151⟩,⟨Z1343,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3639,Z1343⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
