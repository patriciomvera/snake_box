import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s2576200 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 101717107859607) (lf 14967087265) (lf 3522875)) (node (lf 86321931657363) (lf 106115557187741) (lf 130307900334283) (lf 3424627)) (node (lf 8117414157133615890572) (lf 14027399305) (lf 1666395641519685682) (lf 126454307012636)) (node (lf 1548465) (lf 7852466261) (lf 139104597278908) (lf 737347))) (node (node (lf 110511187435657) (lf 66524279136281) (lf 106994141370980030466244642) (lf 3457359)) (node (lf 100615582834823) (lf 11806492703664571285536) (lf 139104396091627) (lf 3359103)) (node (lf 12953329821) (lf 7315497035) (lf 68727329415253) (lf 16643981347)) (node (lf 12953460911) (lf 5973270551) (lf 3285391) (lf 15435874394))) (node (node (lf 112710479126669) (lf 136351858475160) (lf 1071984270166999238) (lf 3178845)) (node (lf 6789122479188201341064) (lf 1663171) (lf 16040911023) (lf 1179738)) (node (lf 100617059360903) (lf 663627) (lf 2039929) (lf 105565330604086)) (node (lf 63225878470707) (lf 136903762026649) (lf 3522845) (lf 138553901154406))) (node (node (lf 3422773267) (lf 103366643826842) (lf 132506789404873) (lf 3342697)) (node (lf 85772310036618) (lf 126457260597442) (lf 132507057856721) (lf 10201374744)) (node (lf 163834346430498) (lf 6107603027) (lf 136904768684216) (lf 126456320278586)) (node (lf 7852171315) (lf 68725718605901) (lf 3162411) (lf 7852171315)))) (node (node (node (lf 1204363) (lf 101167352135830) (lf 14832836817) (lf 3408193)) (node (lf 85772108734610) (lf 139100906021021) (lf 1071986469458690218) (lf 3277173)) (node (lf 221207) (lf 8560262142083443769480) (lf 134706483585203) (lf 136349911810076)) (node (lf 1941693) (lf 14832804051) (lf 1958111) (lf 15436636262))) (node (node (lf 10403029131) (lf 35737953443865) (lf 133056612294850) (lf 3408215)) (node (lf 31338296188951) (lf 106115288670369) (lf 16980484331) (lf 3473791)) (node (lf 12953329809) (lf 7315628109) (lf 112434528969722038816768052) (lf 12886327360)) (node (lf 132504104607919) (lf 188022394503190) (lf 3449251) (lf 16643981402))) (node (node (lf 114910844559497) (lf 33539064487963) (lf 1071983720075411622) (lf 3162467)) (node (lf 7969822190145161560200) (lf 11953940565911115726914) (lf 62129722695729) (lf 16107307120)) (node (lf 100067236438150) (lf 1712209) (lf 66527500640313) (lf 12214640694)) (node (lf 92487031319405306755432466) (lf 136903761928345) (lf 3490079) (lf 138554169589866))) (node (node (lf 10403094675) (lf 35738222026805) (lf 131957033582792) (lf 3457387)) (node (lf 1286173) (lf 5436416071) (lf 1085498367919587536) (lf 133051108442136)) (node (lf 12550758539) (lf 6107586579) (lf 68727329366109) (lf 136351925076026)) (node (lf 7852236853) (lf 12839352759550854397980) (lf 3162419) (lf 7852236853)))) (node (node (node (lf 10134560903) (lf 1515577) (lf 122060556402848) (lf 3547567)) (node (lf 1677910035) (lf 16980091037) (lf 1941613) (lf 3424633)) (node (lf 4362346525) (lf 7181393995) (lf 134156727763122) (lf 12482723875)) (node (lf 96768768688294) (lf 16443449557) (lf 8658067521) (lf 16107724912))) (node (node (lf 13624369291) (lf 94298575369917379513745432) (lf 958565) (lf 3539287)) (node (lf 84628054252200188107210772) (lf 106115489988768) (lf 16175177933) (lf 10470162460)) (node (lf 417827) (lf 15906480331) (lf 136905641320661) (lf 1425509)) (node (lf 16174686353) (lf 5973385241) (lf 3383707) (lf 16107044965))) (node (node (lf 936845490254913676) (lf 1414163272303001626) (lf 62129454243881) (lf 3359079)) (node (lf 6107144219) (lf 1679561) (lf 13577380161132188991568) (lf 85772107743256)) (node (lf 3825541159) (lf 14027432081) (lf 13872528070709319761976) (lf 133053121708086)) (node (lf 133603213598867) (lf 50033349713947) (lf 3227941) (lf 136355683172466))) (node (node (lf 12013723795) (lf 68723570860085) (lf 59930565173291) (lf 3342701)) (node (lf 121506840682651) (lf 7047094345) (lf 1085497268139327664) (lf 11678220316)) (node (lf 129205167055019) (lf 133604958691475) (lf 14020102025498824900668) (lf 12885639232)) (node (lf 31339772796951) (lf 16980353229) (lf 3424567) (lf 31339772796951)))) (node (node (node (lf 13356032135) (lf 35737953558569) (lf 1859683) (lf 3342661)) (node (lf 3691175955) (lf 35738221944865) (lf 68727060930637) (lf 3219847)) (node (lf 106113677893785) (lf 128656485138570) (lf 2007157) (lf 15435874339)) (node (lf 130853629149350) (lf 16443416725) (lf 3162371) (lf 16644595832))) (node (node (lf 9731940491) (lf 136901614297241) (lf 1612345848116068390) (lf 3440987)) (node (lf 119309428007063) (lf 614467) (lf 16175194343) (lf 12483428410)) (node (lf 1315106070263562274) (lf 14027432077) (lf 138555110105330) (lf 16241770610)) (node (lf 32439284441139) (lf 66526426767385) (lf 3375385) (lf 128658296356966))) (node (node (lf 1812111379) (lf 103916399648923) (lf 66528037642281) (lf 3506535)) (node (lf 6107389979) (lf 1630279) (lf 132507192107217) (lf 102264782405656)) (node (lf 7046832169) (lf 132505178546321) (lf 136904835801273) (lf 12482797626)) (node (lf 133053390676114) (lf 1558295504352788506) (lf 3162407) (lf 133053390676114))) (node (node (lf 14161436819) (lf 68723839311901) (lf 1630362445917470762) (lf 3441009)) (node (lf 8117288054694580748428) (lf 15638012103) (lf 64329148424243) (lf 10469531676)) (node (lf 1450155) (lf 5973385299) (lf 139104664527037) (lf 131954281152576)) (node (lf 1396146674501730326) (lf 139103053652125) (lf 3211577) (lf 1396146674501730326))))) (node (node (node (node (lf 1138823) (lf 100617327796375) (lf 14967054545) (lf 3326269)) (node (lf 117108257235091) (lf 139101174472891) (lf 130307900334251) (lf 3506547)) (node (lf 2214813719) (lf 15638143177) (lf 1666395090623021106) (lf 128653330300956)) (node (lf 1450125) (lf 7852499029) (lf 139104060407996) (lf 1597530))) (node (node (lf 83572548509830) (lf 35737953542169) (lf 133606435250403) (lf 3490127)) (node (lf 83573018345606) (lf 11806492703664302850080) (lf 132507057873101) (lf 3383707)) (node (lf 106113677861009) (lf 5167996941) (lf 68727329415221) (lf 16912449571)) (node (lf 11879702673) (lf 5570617367) (lf 3293443) (lf 15704342618))) (node (node (lf 13758505101) (lf 136352328261784) (lf 1071984270166999206) (lf 3244381)) (node (lf 7969714099905612644488) (lf 1728707) (lf 1080995317913796782) (lf 1179749)) (node (lf 127005875364007) (lf 663623) (lf 70926621122665) (lf 12214362166)) (node (lf 63225878437907) (lf 16711885001) (lf 3359007) (lf 131957099724906))) (node (node (lf 5570256915) (lf 103366643761306) (lf 136904835915977) (lf 3359083)) (node (lf 102265051635858) (lf 109964519030918) (lf 132507057856689) (lf 126454038577176)) (node (lf 12550791339) (lf 7718215763) (lf 2072701) (lf 128655343566906)) (node (lf 4094107701) (lf 68725718605853) (lf 3244331) (lf 4094107701)))) (node (node (node (lf 1597579) (lf 828762948696850582) (lf 14832836769) (lf 3440961)) (node (lf 116558434312338) (lf 12953559197) (lf 1071986469458493610) (lf 3342709)) (node (lf 157232310468630) (lf 1663051) (lf 133605898215603) (lf 138548935098396)) (node (lf 1941645) (lf 16443416787) (lf 1949918) (lf 15704342595))) (node (node (lf 11476770955) (lf 66524816023593) (lf 827491) (lf 3424599)) (node (lf 48930482233367) (lf 869298094524989600) (lf 15906726093) (lf 3506559)) (node (lf 864779649611399312) (lf 7315496973) (lf 112434676543674628493180980) (lf 1425475)) (node (lf 132503030849681) (lf 188021991850006) (lf 3482023) (lf 16912449626))) (node (node (lf 792721505079361672) (lf 33539064422427) (lf 1908841) (lf 3260771)) (node (lf 1269787) (lf 1646787) (lf 70926084186193) (lf 16241524850)) (node (lf 126455515504774) (lf 7583965261) (lf 13872528070710125199448) (lf 126456051843126)) (node (lf 102816619585683) (lf 1117012018828214424) (lf 3522847) (lf 133057014022256))) (node (node (lf 12013707411) (lf 35738222026781) (lf 136355080093896) (lf 3539307)) (node (lf 51131384602653) (lf 5973286983) (lf 1085498367919587504) (lf 136349643374616)) (node (lf 15772115115) (lf 7718199315) (lf 68727329366077) (lf 138550948364346)) (node (lf 7852171285) (lf 12839492372788570325020) (lf 3277107) (lf 7852171285)))) (node (node (node (lf 11208302727) (lf 35737953558581) (lf 122060556337312) (lf 3178821)) (node (lf 3691192343) (lf 1581121) (lf 68727060930667) (lf 3449251)) (node (lf 4362346521) (lf 129206375243915) (lf 1099011914909499570) (lf 12885426211)) (node (lf 1071953480082866342) (lf 14564368533) (lf 8658034801) (lf 16241279043))) (node (node (lf 13624500363) (lf 94300641405253634983526424) (lf 1892455) (lf 3178841)) (node (lf 84628054252200188107210760) (lf 106115221553312) (lf 16980484301) (lf 1179683)) (node (lf 811043) (lf 13758980237) (lf 139104664576213) (lf 15436464230)) (node (lf 132504104607889) (lf 8120901705) (lf 3244301) (lf 16241279077))) (node (node (lf 936845490254913672) (lf 1414163272302936090) (lf 66527500755017) (lf 3408231)) (node (lf 50031738724379) (lf 1745097) (lf 13577380161132188991536) (lf 10200834072)) (node (lf 7046766631) (lf 132505178579089) (lf 136905641238745) (lf 136351656640566)) (node (lf 102266796662930) (lf 1558296054712647754) (lf 3260709) (lf 138554706460786))) (node (node (lf 14161207443) (lf 68723570860061) (lf 59930564976683) (lf 3285391)) (node (lf 121508719763613) (lf 7047159881) (lf 1990771) (lf 100066027552796)) (node (lf 129204361715851) (lf 116562394103954) (lf 14020102025498824769596) (lf 12885729344)) (node (lf 30239992635415) (lf 14832738461) (lf 3473719) (lf 30239992635415)))) (node (node (node (lf 891803995751907463) (lf 35737953558553) (lf 63229100089443) (lf 3359055)) (node (lf 188435) (lf 35737953509409) (lf 13429734148749317144652) (lf 3375485)) (node (lf 10805813401) (lf 1679437) (lf 68727597867123) (lf 15704342563)) (node (lf 1450033) (lf 9003002018649834406036) (lf 3187075) (lf 16912449603))) (node (node (lf 10537246859) (lf 136902151184537) (lf 1612345298024710182) (lf 3473755)) (node (lf 119307280490633) (lf 680003) (lf 16175194287) (lf 12886081600)) (node (lf 1368103) (lf 15906611405) (lf 136355885498580) (lf 16644423800)) (node (lf 63225610018867) (lf 12691900403601361141784) (lf 3490073) (lf 131956831289446))) (node (node (lf 3422724115) (lf 103916399583387) (lf 108807751456828358694338600) (lf 3539303)) (node (lf 50031738707987) (lf 598087) (lf 132507192074449) (lf 105563317338136)) (node (lf 7046897705) (lf 16174948497) (lf 136905574121688) (lf 13087752250)) (node (lf 3825639475) (lf 1810525) (lf 3211559) (lf 3825639475))) (node (node (lf 7748434236364146507923) (lf 68723570810909) (lf 1630362445917274154) (lf 3457393)) (node (lf 8117414157133615939732) (lf 13490512009) (lf 63228563054643) (lf 13087506460)) (node (lf 1548459) (lf 6241820755) (lf 139104664395965) (lf 133053792796736)) (node (lf 1396146124410372118) (lf 1135028616360984732) (lf 3359035) (lf 1396146124410372118))))) (node (node (node (node (lf 1204359) (lf 828762948696850582) (lf 14967054497) (lf 3350935)) (node (lf 117108525670547) (lf 12685107357) (lf 130307900137643) (lf 3539315)) (node (lf 270363) (lf 14564270217) (lf 134706483716307) (lf 131951865233436)) (node (lf 1941681) (lf 7852433429) (lf 1139544861982818492) (lf 1597541))) (node (node (lf 109960827576454) (lf 66524816023605) (lf 128658297348290) (lf 3342675)) (node (lf 100065692762246) (lf 106115557171361) (lf 16175177963) (lf 3408255)) (node (lf 10805780625) (lf 6241787981) (lf 68727597867093) (lf 12215238710)) (node (lf 16174686383) (lf 188022394601542) (lf 3326211) (lf 16107044954))) (node (node (lf 13758603405) (lf 1531963) (lf 1044962122311188646) (lf 3318163)) (node (lf 7969822190145161576596) (lf 1859779) (lf 1974385) (lf 15436218470)) (node (lf 127005338427527) (lf 614471) (lf 66528306077785) (lf 13087719478)) (node (lf 92484965266054652776169490) (lf 14564270233) (lf 3408159) (lf 133056611369066))) (node (node (lf 5570453523) (lf 102816283967642) (lf 136905372803273) (lf 3391851)) (node (lf 102265051635850) (lf 126457193447558) (lf 132507057660081) (lf 128653061865496)) (node (lf 11745452171) (lf 63228026200147) (lf 70926889558125) (lf 131953878499386)) (node (lf 7852204085) (lf 68725718556701) (lf 3309867) (lf 7852204085)))) (node (node (node (lf 1597587) (lf 101167352037526) (lf 14832771233) (lf 3506497)) (node (lf 116558702747794) (lf 16980123837) (lf 1062978719843958954) (lf 3252619)) (node (lf 1318945) (lf 6107537483) (lf 134156727894226) (lf 1425443)) (node (lf 1062952877965000844) (lf 14295916693) (lf 8658067577) (lf 15705071722))) (node (node (lf 13624254603) (lf 66524816023577) (lf 860261) (lf 3473751)) (node (lf 48932092846103) (lf 106115490054320) (lf 139104396091597) (lf 3539327)) (node (lf 319523) (lf 14027432139) (lf 112434676557187076642734132) (lf 1597614)) (node (lf 12953460881) (lf 1777753) (lf 3514795) (lf 15435874405))) (node (node (lf 936836693155217544) (lf 32439015923739) (lf 66528037642343) (lf 3309923)) (node (lf 1946378259) (lf 1679555) (lf 62129722499121) (lf 16644178040)) (node (lf 126456052375686) (lf 7583965257) (lf 13872528070710125199416) (lf 128655075131446)) (node (lf 133603213631667) (lf 51133398278219) (lf 3178789) (lf 136355548954736))) (node (node (lf 14161191059) (lf 68723839311931) (lf 136355549880520) (lf 3178861)) (node (lf 85837127663781805736280084) (lf 7047028807) (lf 1085498367919390896) (lf 138548666662936)) (node (lf 15771984011) (lf 63228026183699) (lf 68726792364093) (lf 12885450816)) (node (lf 1499191) (lf 16980353237) (lf 3309875) (lf 1499191)))) (node (node (node (lf 11208417415) (lf 31339772813337) (lf 122060287901856) (lf 3227973)) (node (lf 204823) (lf 35738222010417) (lf 62129722712141) (lf 3539321)) (node (lf 35736342732825) (lf 128656552321218) (lf 1099011914909499570) (lf 1597475)) (node (lf 130853696299178) (lf 16443482325) (lf 8658034753) (lf 16241942642))) (node (node (lf 909820593553113227) (lf 106115288719513) (lf 1612345848116297798) (lf 3359067)) (node (lf 101715094462613) (lf 1597507) (lf 1135039063399416012) (lf 1425552)) (node (lf 434211) (lf 14832771277) (lf 139104933028053) (lf 15704899690)) (node (lf 1080969475564880016) (lf 5973286937) (lf 3227925) (lf 16643981413))) (node (node (lf 7674638256168252833928) (lf 1414162721943142426) (lf 66527500754985) (lf 3424615)) (node (lf 3959644179) (lf 1745101) (lf 13577380161132188794928) (lf 11678187544)) (node (lf 3825606697) (lf 16174948553) (lf 136905641238713) (lf 138550679928886)) (node (lf 133053390700723) (lf 1558296054712647706) (lf 3309861) (lf 138555109113976))) (node (node (lf 12013756563) (lf 35738221977629) (lf 58830516477995) (lf 3375473)) (node (lf 121506572181645) (lf 14027399367) (lf 64329148555347) (lf 102265050841116)) (node (lf 129205167022219) (lf 133055068520594) (lf 14020102025498287898684) (lf 126456722931776)) (node (lf 1396146674501828646) (lf 16980353181) (lf 3506487) (lf 1396146674501828646)))) (node (node (node (lf 84122371432583) (lf 66524816023607) (lf 106993846205060452603936802) (lf 3408207)) (node (lf 450583) (lf 11806492703664571351088) (lf 13429788191944845590604) (lf 3391869)) (node (lf 106113677893777) (lf 5436448843) (lf 66528306159701) (lf 16107044899)) (node (lf 62126769446953) (lf 5973368903) (lf 3195139) (lf 16913031292))) (node (node (lf 112710479093899) (lf 105565532897432) (lf 128108608643239) (lf 3490139)) (node (lf 119309428007061) (lf 811075) (lf 16040943847) (lf 1179715)) (node (lf 1324087979945549858) (lf 15906480269) (lf 138554908754132) (lf 16912859260)) (node (lf 63225878454323) (lf 16711885013) (lf 3522841) (lf 133056342933606))) (node (node (lf 3422740499) (lf 102816351084699) (lf 108807751488355205353373736) (lf 3228009)) (node (lf 102814874558611) (lf 6912811079) (lf 132507192074417) (lf 13087473688)) (node (lf 1400875) (lf 1080978823225868432) (lf 136905574121656) (lf 12482986042)) (node (lf 4094074931) (lf 68725718605909) (lf 3309863) (lf 4094074931))) (node (node (lf 10182981059645284720658) (lf 11658630518499585720348) (lf 1630361895557480490) (lf 3482023)) (node (lf 8117414157133615939724) (lf 14564335817) (lf 1666395641519816786) (lf 10469720092)) (node (lf 1400973) (lf 7852433491) (lf 139104597410012) (lf 136352327729216)) (node (lf 101717107957927) (lf 14967087321) (lf 3391803) (lf 101717107957927))))) (node (node (node (node (lf 1597575) (lf 101167352135846) (lf 14966988961) (lf 3375425)) (node (lf 117108525703317) (lf 16980091067) (lf 1071986469458690250) (lf 3178869)) (node (lf 270359) (lf 15638012041) (lf 134706483716275) (lf 133051376877596)) (node (lf 1548429) (lf 14564368595) (lf 3129472) (lf 15435874371))) (node (node (lf 109961364447366) (lf 66524279119897) (lf 133056343859394) (lf 3359063)) (node (lf 1253401) (lf 106115557105825) (lf 139104127639757) (lf 3441023)) (node (lf 12953329817) (lf 7315529805) (lf 68727597867061) (lf 12483674170)) (node (lf 106114751783057) (lf 188022394601494) (lf 3350935) (lf 16241279066))) (node (node (lf 114908697043081) (lf 33539064487979) (lf 1071984270166769830) (lf 3514795)) (node (lf 7969822190145161576584) (lf 630857) (lf 62129722695761) (lf 15704653930)) (node (lf 127005875298439) (lf 183623811153990) (lf 66528306077753) (lf 12214550582)) (node (lf 92487031301390908245950482) (lf 16711884953) (lf 3440927) (lf 136355146301546))) (node (node (lf 10134659219) (lf 1548349) (lf 136355549880550) (lf 3441003)) (node (lf 102264984453258) (lf 1646665) (lf 132506789224625) (lf 131951596797976)) (node (lf 15772016811) (lf 7718264915) (lf 70926889492573) (lf 133053390143546)) (node (lf 4094074901) (lf 68725718491165) (lf 3211569) (lf 4094074901)))) (node (node (node (lf 106662426919046) (lf 100617260679318) (lf 122060556402896) (lf 3522881)) (node (lf 1237015) (lf 139101174472861) (lf 1071985919098699946) (lf 3375481)) (node (lf 2214830105) (lf 7181279307) (lf 134156727894194) (lf 12214255651)) (node (lf 97318524510375) (lf 14832836821) (lf 8658067569) (lf 16107044931))) (node (node (lf 11476885643) (lf 66524279021593) (lf 893029) (lf 3490135)) (node (lf 48932092911641) (lf 106115490054304) (lf 16980517101) (lf 10201727000)) (node (lf 352291) (lf 14832738507) (lf 139104933028083) (lf 1425498)) (node (lf 16174817457) (lf 8120901717) (lf 3547567) (lf 15704342629))) (node (node (lf 936845489248239752) (lf 1414163272303001642) (lf 62129454243913) (lf 3342691)) (node (lf 3959660571) (lf 1745091) (lf 62129454063665) (lf 16912613500)) (node (lf 3288670247) (lf 16174948557) (lf 13872528070710125068344) (lf 131953610063926)) (node (lf 133602945163411) (lf 51133398278171) (lf 3195173) (lf 138554572243056))) (node (node (lf 10403111059) (lf 33539064504349) (lf 1925227) (lf 3244397)) (node (lf 85837127663781805736280076) (lf 5973352521) (lf 1085498367650955440) (lf 10469269532)) (node (lf 102816082649227) (lf 102158438020455122562727954) (lf 14020102025498824900700) (lf 13087801408)) (node (lf 31339772796967) (lf 14832803997) (lf 3408183) (lf 31339772796967)))) (node (node (node (lf 13355901063) (lf 66524279136309) (lf 120960776274080) (lf 3293509)) (node (lf 3691192343) (lf 35738222010401) (lf 68726792478797) (lf 3187075)) (node (lf 88521223381137) (lf 112163810721930) (lf 133605831098546) (lf 737315)) (node (lf 130853696299174) (lf 14832803989) (lf 8657969217) (lf 16643981379))) (node (node (lf 17985798157) (lf 136902151184567) (lf 1612345848116297766) (lf 3391835)) (node (lf 101715094462601) (lf 581699) (lf 16175194347) (lf 12214992950)) (node (lf 827445) (lf 15906513101) (lf 1135043461982863572) (lf 16107552880)) (node (lf 1466419) (lf 8120901657) (lf 3277077) (lf 16912449637))) (node (node (lf 1204243) (lf 103916399648939) (lf 66528037642313) (lf 3457383)) (node (lf 6107127827) (lf 116561924391106) (lf 13577380161131920359472) (lf 100065759117336)) (node (lf 3288670217) (lf 14027399313) (lf 136905641107641) (lf 105565599039546)) (node (lf 133053122240658) (lf 1558296054712582170) (lf 3326245) (lf 133053122240658))) (node (node (lf 14161240211) (lf 68723839311925) (lf 1630362445917470794) (lf 3408241)) (node (lf 6936696433977169445004) (lf 14564270279) (lf 64329148555315) (lf 105563585773596)) (node (lf 1053944579064422538) (lf 1744981) (lf 139104664527069) (lf 128655746220096)) (node (lf 1396146674501828630) (lf 139103053717661) (lf 3522871) (lf 1396146674501828630)))) (node (node (node (lf 110511187370119) (lf 66524279136297) (lf 106994141352965631956762658) (lf 3440975)) (node (lf 100615582834835) (lf 11806492703664571351072) (lf 13429788193594314358860) (lf 3416479)) (node (lf 10805813393) (lf 6241755211) (lf 66528306159669) (lf 16241279011)) (node (lf 167133284016168) (lf 5973368855) (lf 3260675) (lf 827482))) (node (node (lf 10537279629) (lf 136352328261814) (lf 131407143526567) (lf 3539291)) (node (lf 119309428007049) (lf 1630403) (lf 16040943791) (lf 1597584)) (node (lf 1324114368224616482) (lf 8707854109071898132620) (lf 138555110105300) (lf 102266795671606)) (node (lf 32439284424723) (lf 14564368537) (lf 3375389) (lf 136354877866086))) (node (node (lf 5570224147) (lf 103366643826858) (lf 136905372803303) (lf 3309929)) (node (lf 102814874558603) (lf 843847) (lf 132507191877809) (lf 10201284632)) (node (lf 163831125205026) (lf 1728595) (lf 136905573990584) (lf 12483076154)) (node (lf 3557187605) (lf 51133398294557) (lf 3326247) (lf 3557187605))) (node (node (lf 10182981059645553156114) (lf 12953559227) (lf 131407546245347) (lf 3391859)) (node (lf 8117414155484147122316) (lf 15638077641) (lf 1666395641519816754) (lf 10469810204)) (node (lf 1941675) (lf 6241853525) (lf 139104597409980) (lf 138551351017536)) (node (lf 101717107957911) (lf 14967087313) (lf 3506491) (lf 101717107957911))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10da3ebc42f0939 0xb5a3ecc12d0266 0x1a8c2e147db85fa 0x181a3eec6070b87) (w 0x36408547df8d46 0x183e2d7860e8fc3 0x172415185ad0c19 0x1f9606582608fc7)) (q (w 0x182c3f3c6930d21 0x19e634986788fd3 0x108c22046918d22 0x1fb622687328fd7) (w 0x161a3f7c44d0a95 0x1a822d8c5b10d42 0x1a8c2fd47f18d46 0x185c32285d48bf7))) (q (q (w 0x195a3f9c2c90272 0x1fde21d87f58b56 0x161c3f8c7f10d1d 0x121a3fdc7ef0ff3) (w 0x8223fec2c1058a 0xcb43ed47ff8422 0x200e35186749003 0x20162c384d70d42)) (q (w 0x19ba403c5af0b95 0x4e424e85d10d1a 0x20260b88198893b 0x202e05081410419) (w 0x1ab2406c6ab0b0d 0x172c407c5870b5e 0x204e13587049023 0x205614f826b0df9)))) (q (q (q (w 0x82240bc09f0411 0x5142234819811e 0x20760e8800e9037 0x71c2e686970bd1) (w 0x9b414e45e98272 0x20860098026903f 0x194626888030ca1 0x59c411c1a50329)) (q (w 0x1f9613387e4904b 0x209e0bd817f0afd 0x16d2414c4a109d1 0x18522d9c5b30d1a) (w 0x16d616486430d1a 0x14bc28843e987d2 0x1dfc140876a9057 0xa3c1448756905b))) (q (q (w 0x19f4310482d905a 0x20c61aa8414905f 0x17c2419c6470c45 0x1a7c30445a98b52) (w 0x1a8c31a45f18d3a 0x20d62d685fe8c13 0x171441bc69f0bf9 0x20d641a863c9073)) (q (w 0x1a6a41dc783001d 0x1e74007483d8c12 0x21063b7800e907f 0xaca421c75b001d) (w 0x161a422c2af0302 0x203c2fb48478d4e 0xfc41f682d6901f 0x212e0c282b09093))))) (q (q (q (q (w 0x213e146884d8b06 0x38e072800901c5 0x17d2072c7e90a9d 0x1fa62e481f90b5a) (w 0x171c428c6930c55 0x189a42ac3a910a7 0x216634788578d46 0x16a42e3485b8752)) (q (w 0x217e3a2800e90bb 0x652430c8510c3d 0x684158486382ca 0x50c1074865851a) (w 0x21a634f869c90cf 0x173a2d6c5ad0b91 0x21ae09c85f90d32 0x17aa436c2390411))) (q (q (w 0x16862e981c90b42 0x175a437c6130591 0x6622d3c1390b4e 0x7f40cc45d782de) (w 0x157a438c16304be 0x5e412f48738a5e 0x97a43ac27f055a 0x122a43bc261005e)) (q (w 0x14bc287487982e2 0x21f6211848890f7 0x6a443fc143032d 0x220e34f86369103) (w 0x16343be48858c52 0x117c3e748878b22 0x14bc2ad48898f82 0x164c2cb877c9117)))) (q (q (q (w 0x223e3fa862c911b 0xa34448c1af0561 0x225609388449127 0x225e0a184c1088d) (w 0x1c2a44cc1430331 0x1a8244dc26d04d6 0x22762c382a10fbe 0x9ac380489f84f2)) (q (w 0x9ac3b348a18ec2 0xd9c3bd48a38e0e 0x9e439e48a58ee2 0xb1422448a78de2) (w 0x113421c48a9857e 0x1ed443582329157 0x175e2c485d68467 0x11aa435c72d001d))) (q (q (w 0x22b627684eb05fe 0x1aaa457c0cf0e01 0xc0c27748b18c8e 0x16ac33d48b385fa) (w 0x5ec0c4848a8b57 0x198e3518662916b 0x1a0245bc19b032d 0x17c414f48b98d26)) (q (w 0x1a7c2f745f18ae6 0x6dc12f45ef8cfe 0x22f60b181949177 0x166245fc607053d) (w 0x42e688c18d2e 0x1a7c33f48c38272 0x19fc34f8652918b 0x19fe30382a08ca7)))))) (q (q (q (q (q (w 0x231e3e3821d0eed 0x2102c1b70409 0x19da2ccc59b0b32 0x146c280459b90d2) (w 0x232600981968cef 0x232e10d821d0dd5 0x2336392821d0e51 0x15ca2d7c5af0c01)) (q (w 0x106424348cf8a36 0x234e2fd869a91a3 0x23560178031091d 0x186a46bc4a10911) (w 0x5c40ca48039006 0x1464133858091b3 0x2376250857c91b7 0x237e3b7821d0f31))) (q (q (w 0x19a2470c3910a75 0x6040ca48e38cfa 0x942473c17b11cb 0x1a7c33248e98382) (w 0x1a0434986668ccb 0x93a340c4fd08ee 0x118427448eb8b5e 0x23be24884e891db)) (q (w 0x10d2478c3950b05 0x66c26a48f38896 0x23de249857491eb 0x135247cc2210ef9) (w 0x1a4c32a48fb8926 0x23fe13986f691fb 0x1df2480c38f05ad 0x240e28c851b0ab6)))) (q (q (q (w 0xb5a482c46b09d1 0xf0c16b49078722 0x242e29e855a9213 0x1dda486c3b70a9d) (w 0x24463ba890f8836 0x156a489c44b0ac1 0x238c23d491588d2 0x24660c4884a922f)) (q (w 0x3a48dc14b041d 0x66c159491d8dba 0x44608612923f 0x12fc21248c18592) (w 0x6fc46149218982 0x15ec29f49238372 0xa0c14083fa924b 0x24a61aa82d6924f))) (q (q (w 0x83a495c4190a1d 0xcd4208492d839a 0x2004208492f882a 0x73413248018826) (w 0x24ce13f82629263 0x24d620982fd0821 0xb5c49bc3910af9 0xb8a49cc34f09b2)) (q (w 0xe54286493b85ee 0x16862d08138927b 0x1fca43ec4bd10f9 0x89411583850656) (w 0x3b407785730aea 0x181c2df869b053e 0x24fe04a810a8657 0x17124a0c1cd0a2d))))) (q (q (q (q (w 0xd4420949438d3e 0x1fc42a749458252 0x251e28d87f18b0e 0xf4c4a4c8830d49) (w 0xc34460494b8b0e 0x9e4068832a929b 0x14324a7c5950222 0x20e412949518846)) (q (w 0x15f241cc0cf127e 0x9e414f49538312 0x39414f49558b22 0x47c1ae40e58b2a) (w 0xb54169840f0822 0x11f4126850292af 0x112c28c854a849b 0x256e249847692b3))) (q (q (w 0x25762c4845f09dd 0x18da4afc119055d 0xf5c3f089439286 0x1624400496181b2) (w 0x258e1b088c09003 0x25961d483a50136 0x4f24b1c36912c5 0x259e21d843508a2)) (q (w 0x19f44b4c6a90b0d 0x259c32bc65712d7 0x42d186450bba 0x258c1d5809b05be) (w 0x18ac32a8435089e 0xc3416f86a70d26 0xf141df82d692cf 0x66c22584ee92db)))) (q (q (q (w 0x25be11682a30aa2 0x24a2484c3bd1211 0x3441eb4929869e 0xaa411e49718622) (w 0x13a226ec4dd0ac2 0x18ea4b9c4ef030a 0x3a334c6690cfa 0x25de0a2897582ca)) (q (w 0x1a0a4bcc0cf0215 0x25ee31e84fd0c8e 0x15844bec4a90a7d 0x143428b814903fa) (w 0xb4c17c83730886 0x162424482e31276 0x1294236493b8846 0x25fa4c0c53112ff))) (q (q (w 0x143c1c381fd0abe 0x25fe16b89810a1a 0x14324c1c72d06e5 0xb4c231898312fa) (w 0x1104224814912fe 0x24ec21185890e5a 0x1cb424784890626 0xc4e00484230b12)) (q (w 0xc4c28b817503a5 0x144249dc0090846 0x203c0fb497d836e 0x11c0b68034901f) (w 0x4940628397082e 0x22d4425497f877e 0x260e11f884b8b12 0x153c0fb851912f9))))))) (q (q (q (q (q (q (w 0x1a8c323868f0bea 0xedc1d486270c5e 0x24ec399809305be 0x25f639286d50442) (w 0x42a4c2c2610e4d 0x49435a49879022 0x4944c1897e9313 0x21740fb497f8d6a)) (q (w 0x4440db885d8216 0x1ca4378851101a2 0x84442580870732 0x1cf2425c0c70186) (w 0x262442549838942 0x29404e83bf12fe 0x25f439285410012 0x129448a484b8e5e))) (q (q (w 0x25fe10881f692fb 0x196421a844b0aba 0xea431786470bea 0x262e0db87250beb) (w 0x262c1e080970da9 0x10644be83ad05be 0x1c94298850d0a22 0x260c39b498b8e66)) (q (w 0x212c4c1c5930b1a 0x212e49d898b0e76 0xf0436a80970be9 0x14440db897d075a) (w 0x17d639287330a62 0xf5a42ac8550215 0x258c4a68347064a 0xeac1d983691317)))) (q (q (q (w 0x18bc31e898d8752 0x27440686470c46 0xb7c2fa873b0e5e 0xddc398870d0e56) (w 0x123c20c80cb0e4a 0x1ccc2c4884b005e 0xb7c2fa498f9276 0x10644c789830e76)) (q (w 0x1ccc425802f091e 0x24c22fac5891276 0x5b4189484b82ea 0x14c4484897c82db) (w 0x263e39682d51277 0x115409e499182da 0x177421084350876 0x42d186450c9a))) (q (q (w 0x172c32a810b0136 0x1ab435386110d26 0x1cac397858701b2 0x11bc27987310e1a) (w 0x264e39d82df0e4e 0x18ac31081071319 0x1a7c349867d0c6e 0x36435286a70d52)) (q (w 0x1cec4c9872f0b0e 0x212c39382df1322 0xddc398870d0e56 0x17d40b6873303da) (w 0x264e45a825e931b 0x17724cac589039a 0x54c09e85a30c8a 0x26c21d84350002))))) (q (q (q (q (w 0x172434987e10caa 0x20342c386470d4e 0x1cac39789950e4e 0x123c20c81ed0e1a) (w 0x1ccc16f8589005e 0xd6c35a45c982da 0xeb44ccc417132f 0x41c22683a90e6e)) (q (w 0x18bc3498655086a 0x161c1f786470d4e 0x4344ca80e3101a 0xb7c4c8873b0b92) (w 0x2634017848f0832 0x17d40b687330b12 0x260c49d873a8b93 0x1cb40b685c90beb))) (q (q (w 0x1a942c3416d85aa 0x24ee34e869f0b93 0x99c4c6c0ff0de1 0x26462b7857107c6) (w 0x161c35086a30d36 0xe5439d873d1306 0x146429885330732 0xc4240872f0a1a)) (q (w 0x5b6248816d005a 0x12062c388b10c5d 0x265616f88b18752 0xf0436a899b812e) (w 0x108c4be8733075a 0x9924cec5310a1a 0x267e40e85170906 0x262a4d0c8110fc1)))) (q (q (q (w 0x18841d483ab0766 0x1a4c33e86370c56 0x1a9435386a90d3e 0x1cbc2c3809d01b2) (w 0x1cac4cf872705be 0x15c1bb87310e1a 0x1ccc39d872d001e 0x15bc1f089629317)) (q (w 0xea41d5869b0766 0x191c350862f0d46 0x1cbc04e880d0b0e 0x1464299873d05be) (w 0x1ccc4c580750a22 0x1244398870d0e56 0x1cec396816d001e 0x5fc247498b933a))) (q (q (w 0x17d24cfc589133b 0xea22fac2d50e5a 0x1b5432383b70c5e 0x1ec047809f101a) (w 0x268e396800f039e 0xb7c4d1806f1235 0x144429883990e76 0x17d44c58725039e)) (q (w 0x3c4cf84230e66 0xc5a4c5c72d02da 0xb544c5899f8e5a 0xa24378416d82da) (w 0x268e49d856e9317 0x1a924afc28112bd 0x264a34ec69d0d3e 0x26964a081cd0906)))))) (q (q (q (q (q (w 0x1cda30cc6190591 0x1a3c3f789a7894a 0x14642c386a10d46 0x26ae04e88b09353) (w 0x269e21a844d134d 0x62c2b882731319 0xe641ca873d116a 0x263624885190a66)) (q (w 0x26342868419134d 0x1a8c349869b0caa 0x39c2c386a10d4e 0x1400189a50e4e) (w 0x740c5804c931b 0xd1c1a486b5024a 0xedc1b486d5129a 0x18bc1d483ab0766))) (q (q (w 0x27440686470c46 0xb7c397898d0e4a 0x1c34395898f0e76 0x5b42c483770e62) (w 0xb544cf46238e66 0x14c44d4873a931b 0x2634311498f8a1a 0x110a311c16d0006)) (q (w 0x2604220898d8032 0x188a4c0c4230a1a 0x16240b689810bea 0x17d632b843482db) (w 0x103a311c737089a 0x194421a46578692 0x2606270855a8ca3 0x143423fc47f0b15)))) (q (q (q (w 0x269e1de897c934b 0x15d24d4c6470c5d 0x1bc234ec5870d3a 0x4941ae49ad87c6) (w 0x26be25b840f0822 0x26c616a83950b16 0x1ab24d9c1250829 0x161c12a89b58b5e)) (q (w 0x17de30885f6936f 0x26e604b8221101d 0x263e3998507131d 0x5b44c7847f0a2d) (w 0x1b5223fc16d134a 0x14c439d83b71362 0x11fc0b689a5075a 0x263e139825088ff))) (q (q (w 0x1c9a4d2c127055d 0x43420949b184be 0x171c268810b0692 0x18ac35186930cea) (w 0x5b42c549bb8c4e 0x24520b6c47f097a 0x269a23fc72d1212 0x1cec298850d0846)) (q (w 0x19ea0b6c16d1306 0x269e268867b92d6 0x81c10480150295 0x42c1e783aa937b) (w 0x1a6c2e5862b0ade 0x1a8c3088693021a 0x1a8435686a7082e 0x2744d58587075a))))) (q (q (q (q (w 0x270625582d6937f 0x26c20b6c72d02da 0x24524d8c26704da 0x12dc2c549c38716) (w 0x271e04e810a938b 0x1aae355858f0b0d 0x27261d2862f0c8e 0xeb44e449cb86be)) (q (w 0xcec19b873d081e 0x270a4e4c35f094e 0x27224e1c2d71212 0x5b439b89c305be) (w 0x103a4e4c7330e5a 0x24241c583891302 0x1cb44e484a305ae 0x1fe42a849c982da))) (q (q (w 0x273e3928221139b 0x104c20789890795 0x274619b833b05aa 0x8b44e9c1250da9) (w 0x1ca434785510d6a 0x192434b861293ab 0xd3429284210592 0x196426887ef086a)) (q (w 0x1a8c32386750d1e 0x11341d286270c5e 0x27244e8461385be 0x3444dd83a48c4f) (w 0x1bc416f83b7012a 0x11344d789570daa 0x18be39682d70e6e 0xe1c1c4872f0b16)))) (q (q (q (w 0x1244396862705ae 0x1cec4c1816d06be 0x189e4e287331392 0x10644ddc44d0869) (w 0x2454287873b1393 0x26441d28519075a 0x1a4c34d862b0caa 0x161c35086a70d46)) (q (w 0x1cf403b807900da 0x129c19d833d06e6 0xd7c248872d05aa 0xb7c397873702da) (w 0x19e426849918e66 0x184c1d2834b0c56 0x105a309c44d05be 0xd1a33cc3491312))) (q (q (w 0x1a8c247861b0616 0x134432886750832 0x184c1db86d50cf2 0x1cc4386872b02fe) (w 0xb7c2c4849108de 0x1cf2309c737089a 0xe2439d86130952 0x264416b89c3070e)) (q (w 0x5b41af84f30e5a 0x270a309c7330c4e 0x163c39d873d094e 0x1cb439b86131306) (w 0x21441d3461382da 0x189e24083a48c37 0x26c4a6810907b1 0x1a4c31b862b0756)))))))) (q (q (q (q (q (q (q (w 0x194635286a70d3e 0x1cec31383b30b0e 0x1c3439582df12fa 0xe1c1bb835f0e62) (w 0x128c16b872f0716 0x1ccc0b6872d0c26 0x260c4be873a8cf3 0xb5c1c3838b0cf2)) (q (w 0x5b439686130946 0x19e6185848e8c27 0x184c4bec4bd0b15 0x26461c589c09307) (w 0xb224a9c9530b01 0x264428746158c2a 0xc4a4c8c42300f2 0x5fc24783170006))) (q (q (w 0x108c4c8837305aa 0x1cb40b68613097a 0x166c2b7416d9306 0x64171431389a2) (w 0x112c2cdc4410886 0x260e23684408c27 0x156a4c8c46d0b35 0x8dc10649c188be)) (q (w 0x275e297857c93a3 0x8324ecc0d904a9 0x21244eb49db8472 0x2776396858f0e7a) (w 0x4a42b988a70e51 0x245420a83f30a32 0x26ac4efc3ad081e 0x1a6c39982df0ac6)))) (q (q (q (w 0x1ad41a486a10d46 0xcfc02086f093c3 0x1ad44f083db07c6 0x43420a49e38692) (w 0x1ad41e883510216 0x26ac1d6809d0756 0x18442e582df068e 0x1a9c349862b0d5a)) (q (w 0x161c354867d0c42 0x47c37843d18e66 0x1ad41ed83e31002 0x161c1e889e113c6) (w 0x162c1e8c72d05ae 0x5b439b89dd0e4a 0xfc44eb45cb8e5e 0xb5c2e589e18e7a))) (q (q (w 0x15822e5c16d0e5a 0x18ac4b249e388d2 0x1ad44ef86a70d26 0x1c343958349069a) (w 0x158c39b831b0e62 0x1a8c34d873305be 0x5744ec49658d42 0x250424681b70e4e)) (q (w 0xc2c4b384190a2e 0x1c343958965068e 0x180416f81ed0e62 0x19f431086ad0c22) (w 0x277439985870d52 0x1ad2300c16d0e6e 0xd242098965823e 0x277e1a886b493b3))))) (q (q (q (q (w 0xe941d689e5881e 0x1bc44ec8347079a 0x188430083db07c6 0x1aa4349867d0c56) (w 0x1cdc4ee85870d4e 0xb5c39982df02da 0x2784397872d0b96 0x172e0b6872d05ae)) (q (w 0x131c48a85190add 0x1a6c4d58435075a 0x1a4c32a86a10d46 0x10d2300c5870d4e) (w 0x253424382f30832 0x26fa4ecc3470616 0x180421a83db098e 0x185c322864d0842))) (q (q (w 0x27641a4834d0592 0x18841d5836906c2 0x19f428c862b0caa 0x1a9c35489150d26) (w 0x2744d58587075a 0x1b52300c2df08de 0x27661d489bf812a 0xf5a4f3c3ad078e)) (q (w 0xc2c39389e981b2 0x27ae2c484871282 0x10d42638967068d 0x1cac2b789eb0832) (w 0x1c9416f87310e1a 0x18dc35086a30d36 0x1a4c32a86a50d3e 0x1aa433e86210d4e)))) (q (q (q (w 0x1a964b284168c6f 0x23444b349eb8692 0x1bc44f583470616 0x146431b83db07c6) (w 0x18ac31089e7122a 0x1a9c35486930cfa 0x1cac16f86010b0e 0xc6c27987310e1a)) (q (w 0x1cdc4ee872d05ae 0x172c2c4873302da 0xb5c0b689e10e5e 0x185c16445cb8e5a) (w 0x18de11686d48c03 0x146433ec4190a19 0x1a3c32a87ef086a 0x1a8435386a30d26))) (q (q (w 0x1432350c44d0b26 0x1a842c346a98a7e 0xb7c2fa46a18b26 0x8b408a829e91a3) (w 0x27863fc854a92cf 0x191432684210be9 0xecc1d782c90c2e 0x1c3439582df0d42)) (q (w 0xc6c23784f30e62 0x1cdc39d844d0b26 0x1cb416b85cb0e66 0x172e1a984ec8593) (w 0x10d421d815308b9 0x185e1a789048beb 0x275c2bf832f1169 0x1222350c4b70a5e)))))) (q (q (q (q (q (w 0x10d420c89ed82f2 0x1a9c349865513df 0x6bc39485910b0e 0x13a427682df0896) (w 0x5b4350873d069e 0x12dc39682d70e66 0x262c39346a18592 0x1ad24c5c0d901a2)) (q (w 0x5b4350890506a6 0xb2425b872d05ae 0x1a8615087288593 0x18f24f8c3c10abd) (w 0x271448a463d8c8e 0x14c416a872d1212 0x26d42c349f38592 0x156c22588d0936b))) (q (q (w 0x106416a872d1212 0x1ccc16485310a1a 0x1f7e3ef863491a3 0xac4035828b0111) (w 0x13b41ff84070736 0x24242af81af0476 0xb5439685910e52 0x2262c485310a22)) (q (w 0x22439e83ed13ad 0x22629882d508fe 0x23424fac09d03ed 0xb240b689f30112) (w 0x1ccc3fd87368113 0x27ce25b890491a3 0xedc04a885b0a95 0x1cdc36a82df089a)))) (q (q (q (w 0x39242dc4b7135e 0x1ca41db822d114e 0xd7409281290daa 0x43420782d512ae) (w 0x216c2c549f78822 0x22439d82d513f3 0xe541c885190e66 0xb7c31149fb8592)) (q (w 0x106439d86238e66 0x27ec04484b70a1a 0x27f6043839a93f7 0xc5a4fdc9fb0b15) (w 0x27fe24484870066 0x1cda4dac9b504a1 0x15f2500c7331376 0x28162998a0387da))) (q (q (w 0x2412503c58d0e7a 0x27fc20c8623132e 0x27ec2c4873b0e5a 0xb2416a873b140e) (w 0xab2044c08902da 0x25ac31042c984ce 0xf524b5c3470c43 0x34c4a4c5871292)) (q (w 0x104c1c7841493f7 0x282e424857c9413 0x267a506c2df068d 0x1ad24cfc2d50066) (w 0x171449f8a0f93a6 0x36412a85fd0d3e 0x105c0b5810d0e4e 0x160c354859b0aa6))))) (q (q (q (q (w 0xb5c197832d0e5e 0x6dc0ae872d133e 0x12f4243817b0a1a 0x22443e84230a2e) (w 0x117c274408982da 0x163c20c86228bfb 0x2242828a0b0e7a 0x12dc39b872d02da)) (q (w 0x267e10487248d3f 0x24541d682df0c4d 0x1cf42c7869f0e76 0x5b439685051416) (w 0x1cdc399808906be 0xd244b54627896e 0x2241c38389081e 0xeb44e5469f8b12))) (q (q (w 0xb5c197832d081e 0x1624044872d0d3e 0xc2c16f84b70e6e 0x234234fc16d091a) (w 0xcb4207896b875a 0x14641c5873b05ae 0x1cf44248a0b13ae 0x5b4396848d0d3e)) (q (w 0x12dc2c487330112 0x20e4393469f8c4e 0xedc4e7856b039a 0x434226885b0c5e) (w 0x143c378873b0daa 0x255c4e189af0822 0xb541c3838b0712 0x1624044835f0e5a)))) (q (q (q (w 0x1ccc31384b70e6e 0x5b41e8853e8c5f 0x18bc2b184b70b12 0x1c94313850f02ba) (w 0x1403980791236 0x224396862f06e6 0xf4634f815d0e5e 0x2124313c17b0b05)) (q (w 0x1cb434f83d10e7a 0x4a435a43d182da 0x229c34fc7290c5f 0x18d4351869b0ae6) (w 0x1cf437880d107aa 0x82400a82068c6b 0x27742c9873a8d47 0x12dc39b83d11073))) (q (q (w 0xc418b43d182da 0x157a42dc48b04ca 0x142c4ff49af846e 0x22439683d102da) (w 0xe9417984349397 0x1a9c349862b0caa 0x106416f85870ca2 0xddc1c589cb0a1e)) (q (w 0x1cc4386872b05ae 0x1ccc044835f0e5a 0xb14213462b8e5e 0x1946035808c884f) (w 0xb921b9c2c306e5 0xafc17042e5857e 0xb8e15f82e285c3 0xdd218bc2c1062d))))))) (q (q (q (q (q (q (w 0xb0418a43758586 0xc661608318862b 0x58232ac3951249 0x164c3f74161825e) (w 0x14ae218852a8d27 0x117222dc42d08b5 0x10c4296445d885a 0x14a621885288a5b)) (q (w 0x71a0e4c1310391 0x4c40e241c78262 0x4f6096813c838b 0x126a24fc42f093d) (w 0xaec1b7449b885e 0x57e097815e86df 0x107a09fc12d027d 0x4cc20e441f8266))) (q (q (w 0x10860998420883b 0x2002353c4bb1049 0x4c42f447ef8582 0x8ce39082328bd3) (w 0x2532400c3ef12ad 0x102449c48258572 0x249615d89628813 0x244fc591113d)) (q (w 0x169400045a38b46 0x16762ce80008b4b 0x4e2000c59f0001 0x173c09c459f8b9a) (w 0x173e2e881388b9b 0x4e22e8c5d30271 0x1ab42c341398baa 0x16ee32385ba8b0f)))) (q (q (q (w 0x17022dec6110b79 0x1a5c32445c18c22 0x175634b85d88ba7 0x16722ecc6970bc1) (w 0x1a642e6459d8d32 0x1786346865c8b9b 0x18522e7c68d0b9d 0x19cc32546118d1a)) (q (w 0x633980008c2b 0x168a2e8c6730ba1 0x191430045a38c8a 0x177e30285de8c03) (w 0x1692301c6050c05 0xaf420f45a58c0a 0x107615e841c883f 0x107a210c2bd0841))) (q (q (w 0x10ac20e441f8856 0x10862158420883b 0x3a302c2c50849 0x1c540074645858a) (w 0xad615a800e8c8f 0x3a324c785001d 0x1e54007464b8f12 0x19ce3c8800e8cbb)) (q (w 0x3a346c6fb001d 0x1e3400746978f32 0x1ab635f800e8d33 0x102240fc591103d) (w 0x223c21a440986aa 0x106404b83ab111f 0x27fc36a872505be 0x157c225823b046e))))) (q (q (q (q (w 0x164439d87290ab6 0xd7c1e8862b0b1a 0x282c39e8733070e 0x5b404482d70716) (w 0x185c500462b8e5a 0xeb4225855b0e76 0x214447e83a5086a 0x5b42878419108e)) (q (w 0x22431583d106be 0xebc30046178e66 0x25361d289398766 0xeaa105c20b0e49) (w 0x272e1ec89578212 0x1724423888310a2 0x1414243830b139f 0xf441af816d0c2e))) (q (q (w 0xb541b980790e5e 0x1ccc16f80890c56 0x18b43fa89ee8a0b 0x83c392809d0756) (w 0x13b4274844b0296 0x141441c8737069e 0x14039807905be 0x2241af816d06e6)) (q (w 0xf4431582d50e66 0x141603c837287a3 0x8242aa86270a7d 0xb8c28784490292) (w 0xdcc002807300f2 0x166c18b82d5065e 0x21f425e84870066 0x5b404483d10846)))) (q (q (q (w 0xc44506416d8e5a 0x185e4b4882f07a3 0x1ccc1a487350e5e 0x103c39e873b0b1a) (w 0xe442998531072a 0x5b439684250a1a 0x5b430b87348c57 0x136439b49dd8e66)) (q (w 0x156a26cca070b26 0x136439d89c309b6 0xe2c207834913ba 0xb5c3158389070e) (w 0xf4226cc72f0e5a 0x34c4c7462b8692 0x270e0ff81d2931f 0x5b439684250a19))) (q (q (w 0x136626c858a93bb 0x15c44f7c2950a99 0x16ac434868f09a6 0x28064b485c90b62) (w 0x46c36a80d9127d 0xc441ec4a07821a 0xa7a509c0d91423 0x14142874a1584d6)) (q (w 0x5b439684250a0b 0x27764ee84d905aa 0x285e378822d12a9 0xfcc503862b0825) (w 0x16b441b898f0de2 0x25a440685c9105e 0x286644185c88c57 0x13b24a5c3111295)))))) (q (q (q (q (q (w 0xfc44f24a1b8676 0x287616a86a913cb 0x287250fc2ef0fe5 0x5b426c872d084a) (w 0x28861a788d0943b 0x13c40cd82a70d41 0x183c347854b0896 0x160c13385870b62)) (q (w 0x104c086896b095a 0x109435483f11442 0x5b426c82d50e5a 0x28741d6873b0a32) (w 0x11543f946a193ba 0x1554156496b88a6 0x7342c584dd09e2 0x1cdc3948727024e))) (q (q (w 0x124c133827904e6 0x1bc449d856f0ae6 0xf6c19d83f3066a 0x14bc39e85190e6a) (w 0x109428b89dd0d42 0x1364497816d0e5a 0x103c1a4861689bb 0x1cd4397873309ba)) (q (w 0xb743f944dd82da 0xea41b08151042a 0x25c1d3880f03f6 0x26a42fb81cd0e4a) (w 0x18ac40685870e4e 0x13741d683c70daa 0x1cac3988517036e 0x1ccc39684250e1a)))) (q (q (q (w 0x1cd439784d90636 0x1a84297873d02da 0x1cc48d42dd93ba 0x34437844dd800a) (w 0x9940bd82608c57 0x181a48dc0770d43 0x1f941ea4a1d8b62 0x1a6c4418a218ae6)) (q (w 0x1352511c5b10b92 0x92c23d4a258cf6 0x289e48d83728497 0x277416e850905aa) (w 0x220c5094a2989b2 0x28a4393835f0b92 0xb740b687350e5e 0x25164a286b485bb))) (q (q (w 0x165439e872907e2 0x28a626c873b0b1a 0x3444b88943127d 0x4340938a2b8daa) (w 0xfcc37883db125e 0x155c2058844945b 0x5b439a8945145a 0x1cf42c8872909b2)) (q (w 0x17b226cca290a5e 0x136416e49458b46 0x83216ec72f13ba 0x21641d344d98276) (w 0x12041d349dd8a9e 0xd3c41c87369453 0x3444e34a2d866e 0x1cdc2568904945f))))) (q (q (q (q (w 0x24f61c4893c9463 0xe2e287838b0a2d 0x47c3948a170da9 0x1ad40868129024a) (w 0xd2420b873d0e76 0xf441c885330a62 0xd7c303882f0a1a 0x24f44e785b112d2)) (q (w 0x1bc250bc2df0622 0x1cbc1ed83f312e2 0x1cec4ed86d49467 0x1c9404780950276) (w 0x26ac1d484390a96 0x146449282ef05e2 0x1fd44d4850d07a2 0x20341af868f105e))) (q (q (w 0xc6c4e785b112d2 0x1c343988a1705ae 0xb7c188872d084a 0x5b439a872f0e66) (w 0x1cf42c6873a93b7 0x94250bc5330a62 0x262c39383d9106a 0x1ca42c082670506)) (q (w 0x28d62c685950e7a 0x164439e84af1405 0x265c20b862f0e52 0xe1c51a873b08fe) (w 0x6dc50b850d06be 0x109416b893d0716 0x1cd439783110e5a 0x1ad223fc9db02da)))) (q (q (q (w 0x13b43948a358366 0x20e439e87370b22 0x1624396833b1092 0x276c23f8a2d05ba) (w 0x164c51886a8946f 0x13ba518c2d50a82 0x18bc20b8553146a 0x163c2c887370e52)) (q (w 0x28c439d852f0e7a 0x162439684250a1a 0x11fc51682dd02da 0xf6216eca3713b6) (w 0x3641d589db910a 0x246c3928727013a 0xd7c1b9807909ba 0xb7c23f82d505ba))) (q (q (w 0x1cd4399872f0622 0x18f44b842dd82da 0x12e42c5447f901a 0x256c518c73709bb) (w 0xc444b488e3146f 0x1cd439784190e7a 0x57a51cc3ed127a 0x28dc39e40db81b6)) (q (w 0x238c23b84911406 0x28de188841912d2 0x27de16e84dd13ed 0xe4429985310e76) (w 0x1cd43978a370a32 0xb7439682d71472 0x238c4b44a3782da 0x28ee39a873712b6))))))))) (q (q (q (q (q (q (q (q (w 0x14c439d851913ed 0x14342998a390722 0x1cb416b82dd146e 0x36c2cc49f782da) (w 0xca4300886f0bca 0x11f41e983d905b6 0x238c31e834708ee 0x1cc44b4880d105e)) (q (w 0x36e188870d0e56 0x280c437c1890b01 0x28f606b85a2946f 0x107c1ec8a3f8c9a) (w 0x1cac40680db0c7a 0x1cd427983110e1a 0x103c1a483770866 0xd7c1c3872f1472))) (q (q (w 0xb7439682d713ee 0xac07c49f782da 0x15d441e83d69473 0x290613983e301a6) (w 0x10641a382d91305 0x290e4068a3b1066 0x2302522c5311381 0xa2c1584a4785b6)) (q (w 0x25c4334895a9493 0xfbc49e86f10832 0x269a334c31107b6 0x290c298855b0896) (w 0x290e39a87370926 0x43409283e31455 0x27ac20b86b50de2 0x1cdc3348a430692)))) (q (q (q (w 0x162439682d705ba 0x1cd44fb872f0622 0x11fc378466982da 0x25c2515c3db07de) (w 0xedc4b74a4387c6 0x46c39486d51497 0x43452186f10242 0x181c3478997082e)) (q (w 0x28ac2e485b11106 0xb743348a450e76 0x1cbc2c4872d05ae 0x19a60b6873513ee) (w 0xf6423b835f0cf9 0x172444186650cfb 0x1604501898b0922 0x19a439e88490a66))) (q (q (w 0x1cbc188872d05ae 0xf5a334c16d0e6a 0x364128873d0ada 0x73424887271406) (w 0x220c332872508ee 0x6dc2e489b9106e 0x144436a873b0832 0xefc48483910a1a)) (q (w 0x1cbc1888669070e 0x5b439a872d05ae 0x27de4f586f08cd3 0x11fa501ca191465) (w 0x10643094a2b87c6 0xd4408f84168c27 0x280c51586f10d6a 0x280e0b687350cd2))))) (q (q (q (q (w 0x168a519c1470419 0x1aa4326837300ae 0x1cac51d8419083e 0x158c16a84f30e1a) (w 0x193a526c7350622 0x24420f8a4f8b4a 0x201c471810b12b6 0x25c4087863f0c76)) (q (w 0x294618883e301a2 0xfcc1a8811f0825 0x294437886b514a7 0x1cac52683c70daa) (w 0x1cd439b84f30e1a 0xabc1338574949b 0x203c2e4821110d2 0x6dc0e68725012e))) (q (q (w 0xb742198a4c94a3 0x29360b68a030cd2 0x3f252aca1d0545 0x273a52bc2670196) (w 0x1aa44c1835f05b2 0xc442b18a3b0832 0x106451d4a598e6a 0x296e39685590b36)) (q (w 0x19d44f3834309a9 0x279e40685b11352 0x279a52ec34d1249 0x101452d82b30336) (w 0x1cd439b84930622 0x19a416a858914b2 0x2934501816d05ba 0x107c51f893e93cf)))) (q (q (q (w 0x1cac4068a3b0b5a 0x28fe39a83110e1a 0x14452dc19b0541 0x29860aa85e894bf) (w 0x279c3948113147d 0x162452c83c70daa 0xb7421984f3149a 0x280c0b6866905aa)) (q (w 0x28fe2d2862493cf 0x29364f384dd05b9 0x6dc52cc35f0a21 0x14fc06c825107b2) (w 0x224413382810e4e 0x298e2e488371106 0x10145318a3512b9 0x280c51586f10622))) (q (q (w 0x19a41a782d50ac6 0x1cd416e89e7149a 0x4ec2234a3582da 0x15440fc82d90896) (w 0x1c94466809d1356 0xea416d8924919b 0x14fc2884a63874e 0x289e0e68a2714cb)) (q (w 0xf640db835f14c9 0x1c9c06c826d04a2 0x1a3c2d488cd144e 0x16c442388371106) (w 0x1ca42b1873b0b92 0xa8452b893e919b 0x11dc335860f100e 0x124419e84190226)))))) (q (q (q (q (q (w 0x13a42cd819b0daa 0x233422f895d078e 0x28ac3788a350e52 0x293420283fd0622) (w 0xeb44f384b9069e 0xb5416e872d1406 0x23360b687350cd2 0xf2c4ef89890825)) (q (w 0x19a41f882d513ca 0x261a4aec8cd0e7a 0x1b5408680951316 0xcdc2078413078e) (w 0x257429789d70b02 0x19a4466873d07e2 0x1824331867c92bb 0x99c2bc829f0c0e))) (q (q (w 0x76c3f945798922 0x56c22b825106f6 0x152c39383d707b2 0x99c141898b0fe2) (w 0x1cb450585830a32 0xc6c386872b0e62 0x20dc39d831107e2 0x16c434785c91106)) (q (w 0x1cd433488cd0e7a 0x10644c8467d82da 0x19f44c8c49108ee 0x162416e872d075a) (w 0x25742e486650622 0x19f639b816d0e6a 0x1bc44f2c0d1127d 0x43409381210daa)))) (q (q (q (w 0x282c4ac84e893cf 0x105c1d6867d095a 0x16241f8872d13ce 0x16c434785ad0e76) (w 0x233439e880d13be 0x1fca33ec66912ba 0x8ac112845706f6 0x1fc42a583d707b2)) (q (w 0x282c2c185191316 0x1c3439587310e5a 0x1cec18883f10636 0x16c434785c91106) (w 0x1cd433488cd0e7a 0x256633e872902da 0xb7439683ad1322 0x172433283110b12))) (q (q (w 0x1cdc0b6895d0e6a 0xf641cf810a9323 0x220c2c189591316 0x43439b85ad0b92) (w 0x277c1f88991082e 0xc44466873d101a 0xe7e334816d0e6a 0x1934225893913a9)) (q (w 0x11dc20c841f0b36 0x264420b839f0922 0x13cc39587310e5a 0xfc418d82dd0866) (w 0x19942d8873b0b12 0x233439e89df0b92 0x25740b687350622 0x13b21cfc67d0cd2))))) (q (q (q (q (w 0x25662c1867d8302 0xfc44ef839f095a 0x233439e895d0b12 0x6dc495439f8cd2) (w 0x20dc332825108ee 0x1bc4087893f0b8a 0x99c141828f0e4e 0x1ad43038a5e9257)) (q (w 0x1ca4089893f0b86 0x105c1e386d51256 0x12440b687350622 0x262c1338337067a) (w 0xe7c4eb852f0b02 0x233439e866907e2 0xa942bc87289257 0x434202855f0422))) (q (q (w 0x275c2c0898b1256 0x2574188839f0a5e 0x1cd4466873d07e2 0x1a72152c66902da) (w 0xe7e39a87370926 0x25ca2bcc43d040d 0x6dc3ff466988be 0x233624987368fff)) (q (w 0x186e2e383b70c35 0xb22495c66508ed 0x124c51242c98422 0x2646408893e92bb) (w 0x1cea152c2a50e5d 0x163c2c68737148a 0x27561c783ed0e7a 0x1cec501c3bd1489)))) (q (q (q (w 0x282e2c7858d0e6e 0x1cf450b89d5146d 0xa9439682d71416 0x19a439d49d585ba) (w 0x1cf439b858d0972 0x1cb419d88491072 0xa944ea8a2d05ba 0x20e4259873c9417)) (q (w 0x20e615289d50b1e 0x160a50bc2dd1462 0x1ca439b84ad051a 0x16342ca85930e7a) (w 0x289650582a513aa 0x298a513c127082d 0xf1c36a8a31812a 0x21444f38417075a))) (q (q (w 0x19ac3338729100e 0x106439e84770b22 0x13a42cd8491095a 0x1cec41c873708be) (w 0x16243978311144a 0x1c34398872d142e 0xc6c16e816d0e6a 0x282c15289d5145a)) (q (w 0x66c13382b082db 0x13f445c861e854b 0x199e1b688248c3f 0xf52335c4910add) (w 0x22141d34839907a 0x282e24889fe93ab 0x1a6c27e856f0832 0xf5431c86091172))))))) (q (q (q (q (q (q (w 0x277604b89dc942f 0x2522512c3ff0b15 0xf6c516c36701a2 0xb5c39783ef0de2) (w 0x28d60b687390e5a 0xf44188892b0c39 0x27fc39a841b0926 0x264230ec72f0e5a)) (q (w 0x1962495c6d501a2 0xb7c21a83d30c7a 0x287414f4a458622 0x295e4a183d4949b) (w 0x49c36a80d1127e 0x12442764a5f821a 0x21a40cd857514cf 0x15ca534c5c9113e))) (q (q (w 0x20e613980d31072 0x15cc4c784f907a9 0x1344401834694d7 0x146c4fc87329007) (w 0x25f451a816d0e72 0x23140db850093f3 0x1c9c511c5c91446 0x162450b80d914db)) (q (w 0x146c1b3872d13f2 0x200a4fcc16d0e72 0x19e6248817f0cf2 0x109c22682df13fe) (w 0x200e39b872d0e66 0x260c32682d91299 0x26a427e8419083a 0x10cc2e4880d118a)))) (q (q (q (w 0x105c2c483491006 0xf8437889650822 0x1cf428d89f907c6 0x1cec51a872b0e62) (w 0x5b439c836708de 0xd74092892a9007 0x2594495c6f1021a 0x253651a840f0822)) (q (w 0x3ea4fcc3671291 0x3442c086f10732 0x23d2537c0cb1316 0xa0c2c182b10922) (w 0x20941d983a494e3 0x26a44c3809b068a 0x172444183d9101a 0x8d448f84d494e7))) (q (q (w 0x70424587250922 0x1c9c129825102ba 0x43c39486d514e2 0xe92075c0eb0222) (w 0x190c30883b305b6 0x29cc075830d07d6 0x220c4d483d90616 0x17244068675106e)) (q (w 0xd2453789f90b62 0x1c343958731082e 0x3ae2b1836706ee 0x259437880d114e5) (w 0x1624075810d0c23 0x1c343988803129a 0x28d439682d706ee 0x1ce41b387370e76))))) (q (q (q (q (w 0x26c42b840eb82da 0x10644ff849102fe 0x1cb428084fd036e 0x260c39946438e7a) (w 0x273c20d82d91007 0xd241b3831101b6 0xddc20884170b12 0x1cd439c8a3505ae)) (q (w 0x3ac396816d0852 0x4341b3861081d7 0xddc386873101d6 0x1ce439d872d05ae) (w 0x25430d40eb82da 0x49c36a836713ce 0x186e0db88188c23 0x28a240cc22d128d))) (q (q (w 0x25361d6891f812a 0xd9c1df89b18daa 0x5b439c872d05ae 0x8844ee40eb81d6) (w 0x16041338a4c93bb 0x29c616d88249453 0x266232fc6010cbd 0x13f2075c0eb146a)) (q (w 0x184c2a54a75918a 0xd9c4a6461389fa 0x1cf24a6c16d0e72 0x253436a4a299452) (w 0x1cb416b80eb077e 0x25361db8a0e81d7 0x153a53bc095074d 0x183c347829f11b6)))) (q (q (q (w 0x1cf453b863110ae 0x262436a822d1032 0xd9c3088729129a 0x293c20e494d821a) (w 0x1ce451a894c9313 0x238c316494d82da 0xb7c20d83a508ee 0x28a2527c3670622)) (q (w 0x3aa40cc22d1032 0x30a075c73b129a 0xb7c401494d8142 0x43c4c3480385b2) (w 0x18bc2094a29812a 0x3ae075872e94f3 0x1fca41cc3e31071 0x5ac42d4a7b8932))) (q (q (w 0x106445c8503036e 0x1cb448c89ff108e 0x29f613f82b090b7 0x26bc3924a7f835e) (w 0x140c27e81c10a32 0x27fc42384191172 0x216c393872d1232 0x1ce439783670b12)) (q (w 0xef451a841102da 0x216e39682d701d6 0x186408182db0755 0x15ac2d383d5053e) (w 0x13440ce84990ad2 0x156c108844b09ae 0x190c28c85230abe 0x1a6c42888b90c7a)))))) (q (q (q (q (q (w 0x211c40686070cea 0x1cac39887370b62 0x2a062b183670e1a 0xddc42d8729132e) (w 0x1cbc20b83490b12 0x28d4208816d0e72 0x1cb416b80eb077a 0x112c24889a690b7)) (q (w 0x23742ad857d0e6e 0xd2442d873d0a6a 0x3ac1de8a35082e 0x134242dc72d05ae) (w 0x29bc225873d0926 0xb6439983d90882 0x106c33a863d0e6e 0x16c44068997139e))) (q (q (w 0x1cd4214831101b6 0xd24397836710b6 0x1ce420884170b12 0xef451a837702da) (w 0x36e39682d701d6 0x103c2c584b706b9 0x12dc08f892a90b7 0x103c06d858b10b6)) (q (w 0x1cb416b83bd146a 0x15f242dc72f01d6 0x255246ec5350952 0x1464378855f0422) (w 0x1ca4540864313d6 0x1a6c40388b913ce 0x16c42c388470c0e 0x190e1b3873d021a)))) (q (q (q (w 0x48437883e314bd 0x229c1f18a689257 0x1ca44b2873d0de2 0x101c1b386431256) (w 0x237439e885b0b12 0x3ac1de8a3506ee 0x36c086872d05ae 0x3ae0b687390e5e)) (q (w 0x1bc2321c53512a5 0xf64068885b92ca 0xc441b3880d0c7a 0x1cbc06d80eb0e6a) (w 0x157a06dc16d0e72 0x3ae2b982110a32 0x29aa46ec26d1139 0x10d2495c3e301a6))) (q (q (w 0x22444664a3585be 0x229c24387290e6a 0x15bc2b9841904ce 0x182445c869b09fa) (w 0x34428d83d50c72 0xfcc42486f10e7a 0x1cb41ed833b065e 0x5b439c836701b6)) (q (w 0x3441f183d4919b 0x23344ef841694d3 0x1cec06d892f0b12 0x29ae4418970919b) (w 0x18d2537c5c90e6a 0x1bc42b1851b07c6 0x220c1ef83d48c6b 0x1bc406885c914e6))))) (q (q (q (q (w 0x29ce1b383df92ca 0x1ce439d870d0e62 0x1cbc466810d02da 0x32c0db8260919b) (w 0x2a0e45c86389503 0x22a4bdc97b07a5 0x2a1608080fd00d2 0xf6c28d883914d9)) (q (w 0x29b61b383f30de2 0x29b420989df01b5 0x29b60b6873901b6 0x211c45c87e70c25) (w 0x2782468c72d11a2 0x146c25184e90896 0xb7c309873293c3 0x211c4e788b90fce))) (q (q (w 0x23444f087350622 0x29b42c4840306ce 0x146c1d680db0e5a 0x184e39d816d0e72) (w 0x162442888030749 0xcdc2148413108e 0x5b439684a7095a 0x15f2401c0db07e2)) (q (w 0xd9c40148d18a76 0xb54468816d0e72 0x1cf406d83f102da 0x23341d6872f0c26) (w 0xfdc1fc82d68c27 0x3444c586f10b06 0xd7c1e943f78e5a 0x121c18583d29007)))) (q (q (q (w 0x22421184bd06be 0x24de1c789369317 0x29b606580d31309 0x15ba543c93711a1) (w 0x19bc24d4a898926 0x2a2e20c84fe8937 0x13aa546c2d113fd 0x1faa547c4ed05fe)) (q (w 0x2a344c547eb897a 0x262e39684bd0846 0x1aa20d9c1b309dd 0x108c2434a8d8846) (w 0x15440f2852a9523 0xc7c1a34a938a96 0x11844b94a95864a 0x2a4a54cc4b9152f))) (q (q (w 0x174c22086870896 0x1a1e20c8733083e 0x17c54dca3f06dd 0xac254ec3a50752) (w 0x7c44cf4a9f823a 0x8440478501036e 0x2a86326841c933f 0x11da414c4b71051)) (q (w 0x19ba551c329063e 0x267c1d345e18bc2 0x267e2d386608cdf 0x22654682d30111) (w 0x2a96211899d1521 0xbe42214aa7897a 0xa0c1314aa98892 0x2a4419789fe9557)))))))) (q (q (q (q (q (q (w 0x75c1324a918846 0xbf41818828955b 0x2abe06f82629053 0xeb44f04ab182ea) (w 0x1cec25b834f119a 0x259430949e181b6 0x2ad649484129567 0x2ace4b289351565)) (q (w 0xeb41e2891f0da9 0xf640e18824923f 0x172445c88830a02 0x36450b83dd108e) (w 0x162430982d105ce 0x1c34398872d1566 0x146c41c86f112ca 0x1cec39783670e7a))) (q (q (w 0xf541248572942f 0x22e444188690a02 0x285c1ed88470b92 0x1ce428d872f06ce) (w 0x284a50bc73b0e7a 0x220c3978ab386ce 0x1ce450b87350b92 0x23d647a82b0942f)) (q (w 0x207a50bca170e4d 0xa7a55bc19d0456 0x1ca41e2826d0c6e 0x24a4086862f081e) (w 0xb4c39d872d156a 0x2aee4b284149573 0x1cb421184a513fd 0x224255ec4b705a2)))) (q (q (q (w 0x9b43788729140e 0x276255fc26704e6 0xcaa4ecc3ad078a 0x18bc378872907c6) (w 0x2afc20b810d140e 0x1cec386872b0e62 0xc34492432b81b2 0x2afe1eb83d5140f)) (q (w 0x220c4ec832b07b6 0x17242d8880710a2 0x1ccc16f8587108e 0x1c3439880d9157a) (w 0x1cbc17387270e7a 0x5b4169872d1252 0x1094354432b942e 0xf6c4a5835f1532))) (q (q (w 0x1cbc393873d1572 0x5b4169872d1252 0x1cd42c3860f142e 0xd7c3544ab98656) (w 0x36421283d9157b 0x2ae42c4897308c2 0x1cd418885c91106 0x1c9c39689290656)) (q (w 0x1cbc50b816d05a6 0x22418588028657 0xc3449c4803954e 0x1aa41af83a507a6) (w 0xb7c20c84210c9a 0x11bc40187330c46 0x13cc39d872b0e62 0x1cbc50b816d05a6))))) (q (q (q (q (w 0x1724441884710a2 0x92c1eb4ab98656 0x1cd41cf83110926 0x1cbc393873d1572) (w 0x1cdc2e486651106 0x241b9424b8656 0x188c5538089062e 0x13cc39d846f0842)) (q (w 0x193419582d305a2 0x1cac39883dd0c02 0x1cbc39e824b07c2 0x22650b816d05ce) (w 0xf64125c4191579 0x1cd406c831112b6 0x172444186650112 0xb4c397832b0e6e))) (q (q (w 0x1cf43938a1702da 0xcae4f087388113 0x66c2b8849109e1 0x1bc4394889f052a) (w 0x1fc408d81270896 0x4341d683cb0a96 0x146c3968ab5081e 0x36c1a782d50e76)) (q (w 0x172443488470fce 0x1cbc1b3894a93c3 0xcac39a89e107b6 0x206436a432b8e72) (w 0x18441d683c50e52 0x1cb455a840f021a 0x18461aa82d30e76 0x184240cc3db1445)))) (q (q (q (w 0x1cbc1b3894b07b6 0xb4c29b89c50e6a 0xcae39c873d0656 0x14de30984051199) (w 0xd9c39d89650c69 0x184440c84168c23 0xd9c29b8355123e 0x1ce428d832b0e5e)) (q (w 0xcae044873d0e76 0xe9231ac2df0749 0xb7c354881986be 0xeb454c8733084a) (w 0x229a466c2d30e5a 0x1b54116829f12ca 0x4344f383c50e52 0x1cec3968ab5081e))) (q (q (w 0x247e0b6835505a6 0x247c1fd88cd1575 0x211c307880710a2 0xb4439789c50b0e) (w 0xcac0b6835505a6 0x247e1f1894e919b 0x292c36a811b0de2 0x1cc408689e70e52)) (q (w 0x29924a7c70d0e56 0x1c941af89c5839a 0x20924f0c9ab074a 0x285e1ea83d301ae) (w 0x112c2a2866b09d1 0xd7c3548419086a 0xf6c4f083af142e 0x21a44ec894f082e)))))) (q (q (q (q (q (w 0x214447e87e71106 0x17242d8860f100e 0x1ccc16f8587108e 0x1cf439d870d0e62) (w 0xd5417382d30112 0x1cbc2c4832b02da 0x23342c48a97119a 0xcae195816d06aa)) (q (w 0x1cf439786110c25 0x1e448d46138e72 0xeb433789468cd7 0x146c42388b910a2) (w 0x24d41ed8a208cdf 0xd9c28081b70c22 0x22e404486130e5e 0x17244348883108e))) (q (q (w 0x1cec39e87390a36 0xf1431b89468c23 0xd5c35a4613875a 0x8b44aa885a8c6f) (w 0x161c307873b0e52 0xf1436a862f021a 0x216c31b840e90b7 0x18440b6873d126a)) (q (w 0x1bc4453896690b7 0x23360bc82b0914f 0x99c528891b84be 0x1cdc39a839f0926) (w 0x124c13388f4929f 0x16ac39b8735073e 0x229c4e9439f92d2 0x107a453c7290d6a)))) (q (q (q (w 0xc442cf8a3b0ba6 0x149c39988030e6a 0x15443f8844d08b2 0xeb41e286d5045a) (w 0x1cf439d870d0e62 0x172444188470fce 0x23d60b684f30e6e 0x1ca447a86370829)) (q (w 0x1fac399496782da 0x1b54226894f13a7 0xf1417b83030aa2 0x211c3f38737075a) (w 0x262c3f6494f82da 0xd2448c839f09ae 0x66c108894f082a 0x259c14082b1055e))) (q (q (w 0x220c044873d0e76 0x1cdc4b485ab0b92 0x216c1fd83db0656 0x18440b682d105a6) (w 0x216c1fd89650e5e 0x18440b682d305a2 0x184631b816c873f 0x29ec115819d0539)) (q (w 0x15d42b985270a4a 0x252c125895a8fdb 0x92e2e486650622 0x106442dc16b091d) (w 0x200c5588623062e 0x229a4a7c24b0e6a 0x18dc20b48a792ca 0x1ca439e86130c6f))))) (q (q (q (q (w 0x1b541f08a308c27 0x105c1d683c511ea 0x1cc430987390c22 0x214439e873b0e1a) (w 0x1cbc29b832b108e 0x288a309c729073e 0x1ce247ac51b06ce 0x1fb413388f5129e)) (q (w 0x1ca430983db07f6 0x1cec386872b0e62 0x161c30780890e7a 0x1cdc2e488691106) (w 0xb4439785890656 0xe7c29b82e705a6 0x110430e87328c27 0xd2417f82f51232))) (q (q (w 0x13f43378419082e 0x1cdc39e851b06ce 0xb4439788471172 0x1064412895a8c3b) (w 0x11041b083690e6a 0x25439983a70fd6 0xc0c4ec86d505be 0x1cc41d683c505ee)) (q (w 0x1ce431b82e70e1a 0x214439e873b0c3a 0x1cdc2e48665108e 0x1cbc29b85890656) (w 0x134a30ec613073e 0x188c22684191416 0x92c39a88030e66 0x23d415887390336)))) (q (q (q (w 0x184c30e83db124e 0x22439e873b0e5a 0x25a42d585c91106 0x1cbc2c4832b0e6e) (w 0xe7c29b82d305a2 0x2244f388a68113 0x161c30788070e5e 0x5ac13140898e76)) (q (w 0x1342195c27f0497 0x36a1cfc34b0932 0x184e2078355069e 0x36c19b82d511a1) (w 0x20c230ec9350826 0x28b4397466f9052 0x18741ed83f50de2 0x1cba30ec7390112))) (w 0x1ce4386873114e6 0x187630e810d0e76 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220456510832658),(68,138555109523584),(109,112163609231488),(113,12483526811),(114,36574286084320138514333728),(117,940909693458729988909940834361),(156,1819509228529057826),(158,161631833489447),(159,161635054714919),(175,19998916651),(176,19999309867),(182,16309092526),(217,8892402627796627103889),(226,11289668611578937106450),(227,11289920813158069854226),(228,11289920815357093109778),(258,828762947891413043),(261,6789203555527439859766),(281,74957828291419568188227608),(293,129205234262170),(294,7505387856700126030729720984199195),(338,106113609998385),(346,80273610948675),(356,106114683740217),(366,133606099452078),(368,15436677319),(369,13423403142),(370,15436669062),(393,316950433269073898775002185808),(394,15705145547),(395,13691871370),(396,15705137290),(405,129205569806490),(439,12470512453668838203410),(441,14228807826),(442,16242073746),(453,133605831123122),(463,13577380167729594302541),(488,1504261106326790224),(495,3529537926418131336359306563174432),(500,247616118703174372530829410332),(507,9335115460771933020187),(516,9335138000213433262274),(526,194620672491619),(527,194621209362531),(528,194621209395299),(531,16242229475),(557,13282196222757367775272),(558,13282196226605859799080),(575,576519582350270493),(576,2809984),(589,1783487032405606476),(590,307042076882518952194087387170),(591,1639378441600868428),(620,101167351906343),(622,16175128798),(642,1099011914909515987),(660,13724918087124272185396),(661,13724936101522781667380),(662,13724936103172250435636),(667,1117015316557578368),(700,8597223194669492920498),(707,3539072),(716,213859441066002),(717,8781695141208057774274),(718,216058464321554),(719,1747451634491129890),(720,282280554242613596177530372114),(721,222655534088210),(722,224854557343762),(723,1842027226665910306),(724,3449143),(725,3481969),(726,3514655),(727,3547451),(728,3383424),(729,2269453),(730,12876277769596593307714),(733,3514649),(734,3547417),(736,3547421),(737,3383583),(740,3408000),(741,8892402629995448893585),(742,1769969632627982370),(743,1787984031137464354),(744,1805998429646946338),(745,3187043),(746,3186983),(747,1004405532986228875),(748,3186987),(751,3350823),(752,2990441),(756,34458075451054643992657938),(759,3039543),(760,316950433268979299540374323232),(762,7302553858654636807934968194465862),(763,3547447),(765,3383611),(766,9187564047075276284112),(768,14942313105852063088706),(769,3350845),(770,15705358563),(772,3383643),(775,3547457),(776,16309166254),(777,8892330563606056124544),(778,3285347),(779,576519583088468048),(780,15052993570294320398402),(781,101167351095319),(782,1117025763394437248),(783,1508769654561849426),(784,2744448),(785,8855473078960982532194),(787,139104060407979),(789,95667981344795),(791,12953436321),(794,188023401283666),(795,990910678767616160),(798,3514715),(801,139104932823253),(802,124804368777350),(803,80273610948643),(804,80273610948709),(805,1035908187906162790),(808,116560246309013),(809,3039591),(810,136355885326525),(811,122060556402769),(814,1089951383434608754),(815,13318999627365622546498),(817,3383659),(818,3416427),(819,284756435538813598374770049058),(820,1121528814340202704),(821,14161502355),(823,9335137998014745485472),(825,1080944184179867760),(827,13651153631026661179442),(828,4827800340280449238353410412642374),(829,3022976),(830,1085498367919390909),(831,15200693613227128782880),(832,35063092006408789468790858),(835,4192864079038988235923766634998094725684854868),(838,702641815480746012),(840,3088753),(841,13872496542763753201752),(843,1116972981198831736),(844,1053922586415644778),(846,576529479028670524),(847,11678261312),(848,12550815898),(849,101167352135815),(850,990910679237378205),(851,16175161519),(852,9298276039463033012434),(853,28723617905),(854,80274013634694),(1003,1639378441399517260),(1004,196819561537571),(1005,977397681399365826),(1006,2629919),(1007,2842945),(1008,1288079525166710806),(1009,10589007594799472443424),(1010,102816283074587),(1011,3449209),(1012,1292563883072208918),(1013,1094503917638443206),(1014,34714232180086052712446159812967899255549509206050),(1015,1076481271449346208),(1016,576527280542253112),(1017,247613398103517356856889901090),(1018,3481959),(1019,1914086473058533414),(1020,3088512),(1021,4722911482203815600216),(1022,130857723322563),(1023,100615380738099),(1024,1080985970856861853),(1026,576522881690370096),(1027,3547423),(1028,1071985916481233062),(1029,828762948495417479),(1030,3506304),(1031,576491542320398358),(1032,2351232),(1033,8855139778499468304443),(1034,792328777972380189047449387040),(1035,828762948696744083),(1036,188030649040966),(1037,8781695141206178521223),(1038,8965991420966902775942),(1039,11806479192865622130736),(1040,109962371203209),(1041,132507124490410),(1042,30226503176130749723328530),(1043,16980541611),(1044,1139543212648243401),(1045,1139547611231568050),(1046,851266649557827642),(1047,3481935),(1048,1085489570484134048),(1049,3514703),(1050,2842939),(1051,3416379),(1052,38690238436154151035953181),(1053,80273610948698),(1054,3121499),(1055,1134987379708313724),(1056,864771402066083904),(1057,837749804301860922),(1058,12953518240),(1059,3440768),(1060,139103053611202),(1061,8966176068551893532811),(1062,1139531664957341856),(1063,139102986444960),(1064,3449175),(1065,2810143),(1066,396355252263272470),(1067,3383639),(1068,3088727),(1069,1071985919098699963),(1070,2066283061724913549334),(1071,819735405792378934),(1072,2810191),(1073,130853696299147),(1074,139101174358176),(1075,1040432131183337622),(1076,3416445),(1077,95667310641286),(1078,1121496924475826326),(1079,139104597418204),(1080,8781496958632446058671),(1081,1139547611231617208),(1082,106115422945458),(1083,103366643826827),(1084,8781713157803979792559),(1085,1139547611231699122),(1086,1094504467595583658),(1087,1071983717189550255),(1088,8892402627245864575151),(1089,3416411),(1090,2842967),(1091,136352327803005),(1092,9298280537558256320614),(1093,1139547611231748312),(1094,136352327802993),(1095,1544791853705740358),(1096,132504104698016),(1097,139104395731104),(1098,12953518233),(1099,1044962120432017583),(1100,1071983717189542058),(1101,1134992872366907451),(1102,576496490458251296),(1103,562985690770702365),(1104,8486340029205837258813),(1105,8929061886975671803965),(1106,133053792542784),(1108,130857387450534),(1109,13208413754460270542886),(1110,9150670558927857172656),(1111,1035913683047768091),(1112,70374650331158),(1113,1085498366644265136),(1114,130857655943357),(1115,130853629116465),(1116,3449203),(1117,103366643761203),(1118,130854434504879),(1119,15200693613227128848416),(1120,30226244885683271100547090),(1121,3689646080907303731218),(1122,3416435),(1123,9150639008432972570679),(1124,1071953480082595975),(1125,1116976274834137143),(1126,106115489947808),(1127,114852675792889122835365948),(1128,9335169527061367455956),(1129,3121467),(1130,1071985919098314891),(1131,9335137999664885547178),(1132,1071985916481241263),(1133,139102985822269),(1134,4722929468561154244640),(1135,1116999922856960055),(1136,136355885498585),(1137,3481963),(1138,130854568714410),(1139,15973458095),(1140,11585073225236054728730),(1141,1950091627960090666),(1142,8892402629997193986249),(1143,1085498367650955373),(1144,1139545411738575036),(1145,1612416766616289350),(1147,114852675792884724251983932),(1148,9150449786876590481433),(1149,111225898334040836727767088),(1150,3449191),(1151,7084252354570109820987),(1152,995414828352340162),(1153,70125667395848190443806784),(1154,74962293218737005958660296),(1155,1103501219409232066),(1156,136903761952962),(1157,9298280542513307254996),(1158,13872528070710124806169),(1159,8633940980853356912704),(1160,8634112159971199967296),(1161,136903694680169),(1162,9187577558973267247304),(1163,1914089222441615402),(1165,869298094726332576),(1166,684627416971264024),(1167,68457777383735339923533166142359355421),(1168,131406874820783),(1169,30225580726326077035970594),(1170,3689758687942834454562),(1172,132505379938498),(1173,63145348290971402350547984298843529245),(1174,1094477526070509718),(1175,122060287877280),(1176,1094477526070542490),(1177,106115422830746),(1178,122060556279968),(1179,139104060383445),(1180,14942407690241203339330),(1181,3121280),(1182,133605831188693),(1183,157232310468633),(1184,1094498968359362743),(1185,2842911),(1186,168779464327186),(1187,4722929499351238246456),(1188,576511335945879578),(1189,576519582350270546),(1190,65288746488181016082055303),(1192,1099011915513651410),(1193,16980541660),(1194,11806479192865420607517),(1195,188021991850011),(1196,9335137999664952606928),(1197,13356005721448725102666),(1198,4722929494952654798896),(1199,869297544769020057),(1200,3394610777814538125334),(1201,30226503171627699852034082),(1202,11678261405),(1204,3473536),(1205,2454431560583631633390943951290402),(1206,119310703411353),(1207,511837853857572882491449506469454662598681),(1208,1558304301117038621),(1209,132507124957392),(1210,873794546454118534),(1211,8523269556600267137170),(1212,1288061931168702486),(1213,35063091961364546388115530),(1214,15772475614),(1215,1396217593001820182),(1216,9187577559523492823249),(1217,74962256325246109491986630),(1218,846774598158729274),(1219,70370891874326),(1220,3911169165218671771666),(1222,8781695141208057766023),(1223,11585118278274758623261),(1224,70370891874329),(1225,8781708636061403857066),(1226,70375657111574),(1227,16174948526),(1228,1085488470972285088),(1229,576517383058284569),(1230,1071987019214504138),(1231,1625854444552126498),(1232,576510784042172438),(1233,576529479565672540),(1234,106115490054297),(1235,576522881959002192),(1236,3514711),(1237,70374650331191),(1238,783712105458802779),(1239,1121530462130938039),(1240,977376786852610130),(1241,999917878491947153),(1242,576493741612089370),(1243,576493191252230170),(1244,576527276448301081),(1245,13208413754460270772294),(1246,1035929081647349934),(1247,11678187543),(1248,1121530463808970968),(1249,837771247530205330),(1250,76171477315273469722058935),(1251,157233854021658),(1252,13208891140419489685574),(1253,12766687180112853024838),(1254,576527279736946744),(1255,576510785586020422),(1256,1121502422369616022),(1257,8966176093291911954534),(1258,190771173670934),(1259,1139547611231781084),(1260,1540350383062630470),(1261,1544784705470677018),(1262,38690090862199912092065817),(1263,14027432110),(1265,9187559539076259971256),(1266,1288079523354746905),(1267,1288135607978303579),(1268,1558296054712582203),(1269,990910676955537489),(1270,1071986469458690225),(1271,930969599633468175431185702961),(1272,1121530461929537689),(1273,74962293209729256948105416),(1274,170428060852274),(1275,990910676954914844),(1276,576523980396781594),(1277,4722780864068645773341),(1278,73752592536779443454320793),(1279,8781713157805590544578),(1280,316950433453554853060027416641),(1281,1121529914053157077),(1282,139104530301141),(1283,3689758687942767345698),(1284,122060086575264),(1286,183625354707018),(1287,11678261272),(1288,1558304301049856026),(1289,1558304301049856059),(1290,96718788228419618752167965),(1291,856684733725584299273201713186),(1292,2842752),(1293,8892402621749313249456),(1294,2629760),(1295,2028461339082590766840669842767906),(1298,15973720273),(1299,990910679237533849),(1300,70370690547737),(1301,576529478961553437),(1302,576523980396781597),(1303,1288079524898275357),(1305,1040432681274491015),(1306,196819561537634),(1307,139104597278933),(1308,66497229585940075653529739),(1309,72544183036800958848581706),(1310,1824007881293578267),(1311,186371650371602),(1312,38690238400125353480118301),(1313,1558314197728321565),(1314,32342603061383305873809490),(1315,30226244885682721344733202),(1316,106114684551325),(1318,576496490458316832),(1319,4243237584543737929816),(1321,122059549286545),(1322,576496490189815840),(1323,1292583676697788442),(1324,134156727500883),(1325,11806713414681264357408),(1326,34155844162801217355481122),(1327,58337090988473632252641309),(1328,282280554205729115779860144146),(1329,103366847335741486050590742),(1331,1085498366040080493),(1332,1558314196654506013),(1333,1878059874660343837),(1334,6936777508112082116635),(1335,8633859923206151561245),(1336,30226503176130749656219666),(1338,1878064824006230098),(1339,188022394601497),(1340,999920077515530414),(1341,20771479616325677961960456857401491490),(1342,106115422879904),(1343,132504104689824),(1344,103366642786331),(1345,3039579),(1346,66498742345056558871937164),(1347,9335169527061367455961),(1348,114852675792886373922201692),(1349,1666456664482406450),(1350,76171477315286115515269330),(1351,1085498367919333552),(1352,73451025254746528289628354),(1353,7627107077052457967525339046019156),(1354,183624683593798),(1356,132506654998729),(1357,34457706651298202059554834),(1358,846785444577869421181594517538),(1359,869298093987963025),(1360,222108463186019),(1361,1630361895557636173),(1362,1094505567107211466),(1363,133606435250378),(1364,1071983720075436198),(1365,1139516821147566234),(1366,8929066404872709161106),(1367,846779545692643467),(1368,1058449279075721355),(1369,1558308700170182715),(1370,8892330563605787852960),(1371,96718677800186443045756969),(1375,104575773159861363851673626)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576200,get4 s2576200 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576200 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeb41e289bf074d 0xfd431583d49007 0x18f4401863707b6 0x22429b880d1352) (w 0x1ce430e872f06ce 0x14dc08683de8a6f 0x1cc439c872f06ce 0x29ba1efc73b0e1a)) (q (w 0xfd437883db0cde 0xf7c0b689350e5e 0x19b43eb45378112 0x10841a385d3061a) (w 0x158c39d862305be 0x1ccc1ef84f30112 0x1fac399844d09a2 0xbfc17a847f0e6a))) (q (q (w 0xf6c39d84150692 0x24d439783f50de2 0x20bc04483df02da 0x14dc39b89690b56) (w 0x8842ef813c88ff 0x154421c864f045e 0x188c22682df0842 0x1cec23787eb0e66)) (q (w 0x1f9c47e83df09e6 0x29bc117c737108e 0xf1417b83030daa 0x1bc41ed847f075a) (w 0x5b449a872f07ea 0x11fe29b808907be 0x2afa29bc1cd040d 0xf6c1fa86f101a2)))) (q (q (q (w 0xb9c38687310ba7 0x11da2efc16d0e5e 0xb7c24883110d0e 0x2764274873506c2) (w 0xbdc18188291006 0x19942ef8417075a 0x172442887e71106 0x13cc2b1873b108e)) (q (w 0xd5423f872f0b12 0x177e04483df02da 0x1cd423b84951249 0xb7c1178687104a) (w 0x276436a836106d2 0xf1417b83031006 0x1cec3868731075a 0xb9c27980890ac6))) (q (q (w 0x1cbc2c483df02da 0x199442387e710a2 0x11fc2ef87370b92 0x8bc2e98416845f) (w 0x1cc42e488830c22 0x5b417380890e1a 0x232044c72f07be 0x19e06380c900ce)) (q (w 0x8be3f888db053d 0x1cbc0688a29141d 0x22604489650de2 0x121a1efc5a70d15) (w 0x178c0b0447f933a 0x8dc15645d38b9e 0x110400c81488bbf 0x12e433445e38886))))) (q (q (q (q (w 0x188e23282d68c3b 0x1c9419581c10e4d 0xbdc2cd432b846e 0x8ec15946378882) (w 0x19be1ca890a8cd3 0x1a1e1c783350fb5 0x1f5e16984651215 0x242a3edc4a309d1)) (q (w 0x22d42c1480388c6 0x8ec2b048a78952 0x23d6136829e91b7 0x81248cc26d0541) (w 0x168c2ee42058422 0xa1c2c14927827a 0x1d40eb494f8952 0x109a4b2c25f04c6))) (q (q (w 0xbfc4854967897a 0x13342ba498b85a6 0x4a43948279113e 0x4342d8869b0d6a) (w 0x167c2ec815e899b 0x211c45c84fc8bb3 0xb7c20d88f2933b 0x27660e5820e937f)) (q (w 0x278625482910b05 0x1224196817909d9 0x128425b848713fe 0x27b42764a0b8e5a) (w 0x242c22f8427096e 0x36c16a84a3069e 0x36a4f6c0890fae 0x1692507c2d305aa)))) (q (q (q (w 0x180416d83ab00ba 0x249a510c64d0c9e 0x10e402e814f03e6 0x288420e82df0756) (w 0x13442b484fd0a02 0xf8c37889eb09ae 0x1cac39883db07ba 0x249e1cf83670e1a)) (q (w 0x105c4f584cd0de1 0x124419d833709a2 0x285a266c5b10cea 0xd9c3868731069a) (w 0x135c0ce88c2942f 0x157c1958729142e 0x1464290852300c2 0x121c20c84fd0a06))) (q (q (w 0x32c386872b0e62 0xd9c1e9830b07aa 0x200c06d84cd097a 0x23f445c89270c7a) (w 0x19d440689a9108e 0x283c485844b0b62 0x22439e89ed0e6e 0xcae39c872f08de)) (q (w 0xcac39982df12ad 0x23f445c892707aa 0x211c33a89a90c7a 0x1cdc22585b1101a) (w 0x22423789ed1216 0x1ce41b3873d141e 0x1064244432b8e5e 0x15f428c84fd02f6)))))) (q (q (q (q (q (w 0x36c42484a70b06 0x27fa266c4bd0e5a 0x146427e84a90832 0x133416884630ab6) (w 0x1cb425e88471172 0x1ce41b3832b0112 0x7cc10544cd8e5e 0x14642aa8501036e)) (q (w 0x12320f9c13b011e 0xf6c1e988270616 0xd9c25481f30afa 0xf620f9c44b0872) (w 0x1c9c24680d30616 0x27844a7817b0de2 0x1bc2105c4a90b06 0xfd42bd83d514da))) (q (q (w 0x14040db820b07b6 0x7cc1b3855b0a32 0x18f447e88b90756 0xb7c40688471352) (w 0xd9c2668733084e 0xcac04487390e5e 0xf6c1f189f683e7 0x252c27a856e8417)) (q (w 0x19d434d84d10416 0xc4439c85b11476 0x1cd439b84930e5e 0x242c225845f03e6) (w 0x82e39e8a0f0112 0xb7c21a844b1215 0x1ccc20d884711fa 0x7cc39a87390416)))) (q (q (q (w 0x18aa105ca0f0112 0xfdc1ec432b93d6 0x1cd4188873906ce 0x12cc105872f03e6) (w 0x82c06d880d0c7a 0x26121fbc08908c6 0x1ca414f82670492 0x1624208810d13ce)) (q (w 0xcac1a382d90882 0x14041ed80cb036e 0x14641b3894b07b2 0x181c2b082110ab6) (w 0x22e431e85ad0b62 0x1ce44068833108e 0x1cd4397831107ee 0x22439681f30852))) (q (q (w 0x17d42f0849e8657 0x11dc1788327098e 0x23f43328347086a 0x203442385c91066) (w 0xcac399841b05be 0x1cd4188820b0ac6 0x2242a0873103e6 0x199a0f9c7390e5e)) (q (w 0xd9c31a420b86ca 0xd9649487da8657 0x2241b383c71361 0x7ce397873903e6) (w 0x97a1fbc4810655 0x42a240c1cd02d6 0x28451944c78126 0x6040c18100899b))))) (q (q (q (q (w 0x17860e6826089eb 0x274a2fac8190a19 0x15fa315c2d905be 0x14142864667895e) (w 0xb7c21a84190a0b 0x112c507884711fa 0x5b4395c4630e66 0xfea3edc08903e6)) (q (w 0x162420a840f023e 0x124c20c873513fe 0x23f42b784350922 0xb7c2d888470d36) (w 0xb44507872d0d6a 0xbfc225873d0786 0x7cc0b684630e66 0x1f6e3ed85190112))) (q (q (w 0xf52401c27f0559 0x18ac49283ab0212 0x15bc24c84930e6a 0x203434d89a90c7a) (w 0x1c34398872f0b62 0x156c28c873d05ce 0x7cc0b683c30fb6 0x24c407462b8112)) (q (w 0x9840db81cd0e4a 0x1ca42f8826d0e4e 0x3c409080f30daa 0x3c608681f30236) (w 0x1ca424882a909e1 0x181c34d89550ade 0x43407886f10b62 0x25cc2c486131062)))) (q (q (q (w 0x156c2b085190422 0x18ac39b892908ca 0x5b41e18a0f0e5a 0x3c639e808903e6) (w 0xf8c37886110d49 0x3c41ed873d0e5e 0x2240f9816d0786 0x14bc395855a81e3)) (q (w 0x7cc0b683c301e2 0x9cc49540898112 0x7ce20d843481e3 0x67e0cf85cd0bcd) (w 0x179e16985351229 0x13b22f8c4a90afd 0xb5a308c4a50362 0xbfc2ad46138c86))) (q (q (w 0x190e0ce85a68c57 0xaba352c4f903ed 0x6b4158470d846e 0xf7e1ef85288e4f) (w 0x1284414893705ad 0x1cc604e87e08e57 0xac23edc0130049 0x6bc27688198312)) (q (w 0x7460e882649053 0x1a0a493c5eb0389 0x12b446846839352 0xd9c1d348d185aa) (w 0x24de1b383a49257 0x9824abc44d09ad 0x22141d54985903a 0x20d412949b187a6))))))) (q (q (q (q (q (q (w 0x274e3178414906b 0x1cd24f3c36714bd 0xeb448484a3149e 0x1cec2c787370e5a) (w 0x1a7a4f5c4910b1a 0x21224f6c0890b2e 0x27de20a84130786 0x10424ffc4a70af9)) (q (w 0x159c4bd4a0f93da 0xd9c527841b0aca 0xeb41e1816d0e72 0x274c188858d0e76) (w 0x12e425b87330e6a 0x163c2c887370e52 0x29d431445658112 0x15f4195841b0a32))) (q (q (w 0x12dc25687330e6a 0x1ca42cb87370972 0x5b439c83670c5e 0x27dc1e189090816) (w 0x159439e80890e5a 0x29e43944567875a 0x18be044873b0b2a 0xd9c522854312f5)) (q (w 0x13c22a1c3110836 0x1ce42828577035e 0xfb442483030a86 0x1cd4212862f07b6) (w 0x1cdc25c84b70e66 0x1cec2ca85930e52 0x159439e872d0ace 0x109639780890b16)))) (q (q (q (w 0x150e21289ed0829 0x1ce420d836712f5 0x156c18885190a5e 0x12dc23287330e6a) (w 0xf6c2a187370972 0x1094207872d1092 0x1cbc2c585650e7a 0x1cec2ca869e8a87)) (q (w 0x109420a85430acb 0x265c39b44258112 0x159e044858f0a87 0x2422317c5af04a5) (w 0x1cdc2c9873b13be 0x1cf4044872d0812 0x14bc31544098ace 0x283c39b462b82da))) (q (q (w 0x162c2128409132e 0x123418589b08d3f 0x12f4399842705be 0x25ee397873906ce) (w 0x4ec31f85f703f1 0x130c188844507a6 0x25c4bd87350852 0xd9c158872502f2)) (q (w 0x15ec10882370daa 0x156c2b088db0aee 0x212420682f505fe 0x18ac39c869f07b6) (w 0x265c39b85970e52 0x10242b3873d0e5a 0x1cbc044858b084a 0x1cec2c985428813))))) (q (q (q (q (w 0x102604484250812 0x109609089e70de1 0x12b427485530af9 0x1cf442787288a87) (w 0x18ae2c785970acf 0x15662ac81af0565 0x27ac21486370e65 0x1ca42ac84e906ca)) (q (w 0x1cb448484030b22 0x1ce43158737077a 0xff420283c302da 0x156604484090b12) (w 0x1cdc2ac85430e79 0xff439689090c56 0x2242c48403080a 0x16542b345438812))) (q (q (w 0x10142a1873b0b1a 0x1cbc204808907fa 0x1cf44f6884e8a87 0x2242cb87290b1e) (w 0x159e0c2857e8ab3 0xa3415882af0aaa 0xd9c52b89c68c57 0x1b5439c8725021e)) (q (w 0x158446d852f046e 0x1bc4068862b0ab6 0x15641ed840107ea 0x165c39e87290e5e) (w 0x150c20480890b1e 0x4844d684248ab3 0x119416e87391332 0x156439b854308be)))) (q (q (q (w 0x22439785910e52 0x13ac2038818884b 0x18ae2c481af09de 0x1a7e2af83950a79) (w 0x10941ff84011051 0x1cf42c887290c56 0x1cdc20485890112 0x18f44e544258ab2)) (q (w 0x106c21a86591352 0x282c1b387350622 0xb7421382df0e72 0x112c22f84650e66) (w 0x156439b84250e5e 0x24a425784e885bb 0x109416e855b0a6a 0x162439685590e6e))) (q (q (w 0x159416ec5430812 0x1cf4204c8930112 0x1cdc2ca87290b1a 0x22416e873b0b26) (w 0xb761c8853c8113 0x1096293852514f5 0x260a2a1c0d307a9 0x1cc00745598846)) (q (w 0x5bc1314565802a 0x196611687528c57 0x65a36ac423091d 0x9cc2ba46f1834e) (w 0x115c22c8a7a8e4b 0x1cee06a85a48e67 0x20661128277053d 0x9dc14f81e50ae5)))))) (q (q (q (q (q (w 0xfcc1f782d69053 0xa7a4bdc40f109f 0x19fa4cbc2690446 0x143233fc5b104d6) (w 0x6524ccc391070e 0x5e40cc49ad8356 0xd9448449b1832e 0x6ac0cb49cb877a)) (q (w 0xd9c4ed832a93a7 0x1224198831693b7 0x6b452449df891e 0x3f4034810093cf) (w 0x6040c2858293d7 0x98c03a825e93db 0x19be337855a9417 0x13f2507c4691215))) (q (q (w 0x17bc0fc46538ca6 0x158428c821109fa 0x5fc0ca45ef8ab6 0x28860d288ac942f) (w 0x145a511c071001d 0x66c0c84a2983a6 0x28ce0b78aac9463 0x83251dc4bb0329)) (q (w 0x5242244a4b8286 0x297e181844694a3 0x1402532c1c10a01 0x7040fa4a6d918a) (w 0x15ee2bd853c94df 0x93a539c0170891 0x160a138c1b904e2 0x106c3d14a758966)))) (q (q (q (w 0x2a5e249857094f3 0x13fa55cc3950abd 0x11942744abb8836 0x2b062978504957b) (w 0x2b0e2448331091d 0x1c12562c09d074d 0x1412563c765019e 0x12942444ac99332)) (q (w 0xc418b4acb896e 0x12240c4848f04c6 0x1e40e9816b1586 0x1f3a566c50d0a1e) (w 0xb4c2824acf8b2e 0x2b4e2c784d095a3 0x2b3425e8ad11229 0x2b240e9816b1596))) (q (q (w 0x2b26287850d00f2 0x23ae13688eb0b0d 0x2b360af85a30bc9 0x2b4636581a70ef5) (w 0x6540c884c10299 0x2b5e0a0819895ab 0x2b662bf83950a75 0x12ec4114adb8b06)) (q (w 0x504050820e95bb 0x143c1c5853e95bf 0x2b8e25f819495c3 0x65a572c4bb0325) (w 0x239c1314ae78976 0x2bae0fe823e95d3 0x1122576caa905c5 0xb7c3ba4aef8846))))) (q (q (q (q (w 0x2bce211844295e3 0xa1c2548ad9129d 0x2bd6143896495b3 0x14ea57bc38906e5) (w 0x12ec51048f191e2 0x12a42444a21895e 0x2ba257cc4bf02ce 0x23c429c4ae982c6)) (q (w 0x29061888a4091e3 0x107a57dc92909dd 0xd1a57ec5a70c9e 0x12fc4ef4aff8622) (w 0x2c0e25e84469603 0x1b2a582c51b0f89 0x1e9a583c6cf0a36 0x12e43024b098a36))) (q (q (w 0x24bc1fd4b0b896e 0x14bc2bf4b0d8822 0x2c460a28198961f 0x2022580c1711601) (w 0x5c42474809897e 0x296628c8a589627 0x2c5616882d307f5 0xb5a58bc145032d)) (q (w 0x65a58cc35106ae 0x239412f4b1b802a 0x2c760b38aca91cb 0x15742af830308d1) (w 0xe4416989e2963f 0x287a590cb1f0a7a 0x13440aa81e3064a 0x163c26985710ade)))) (q (q (q (w 0x5fc0c28192943f 0x11342694b238b12 0x2c9e2838426964b 0xd1a594c0210185) (w 0xab2430c3a510c2 0x24a454c4b2b8506 0x23b2596c2d30596 0x119427848ed8972)) (q (w 0x2cc64248582965f 0x2cce22f84b909d5 0x11aa59ac30b1169 0x2cde27684f10972) (w 0xf5a59cc929081d 0xd6416b4b3b8622 0x194e3298434967b 0x269e2c78493134d))) (q (q (w 0xdca59fc30308d9 0xb8a5a0c2e3000a 0x27725a1c3170006 0x8340e949dd876e) (w 0x2aa40fe8560968b 0xf6c2c14b4788c6 0x2d2e01880e69693 0x1fde20d87f712d1)) (q (w 0x1b625a6c1a10329 0x1b5a5a7c769076e 0x150a5a8c753076e 0xbfc236454386ce) (w 0x11a42738a3a96a7 0xb541ae4b5585fe 0x285c2754b5785a6 0xc443e44b59834a)))))))) (q (q (q (q (q (q (q (w 0x2266260889896b7 0x145a5aec4c10b15 0xa341564b5f8c0a 0x1c40ec4b618342) (w 0x162a0ecc20d040e 0xc040124b63897e 0x2d9e0b3819496cb 0x20c25b4c1730329)) (q (w 0x140a5b5c2d112da 0x1a0e1b3892b0d06 0x2692263c10f098d 0xb1421449a58476) (w 0x248616289208853 0x15ea2b2c2c30ac9 0x12fc43c457b872a 0x17f625c85fc90f3))) (q (q (w 0x23ea48cc5911231 0x163446748fb8b1e 0x23de2c788f6919f 0x20624f2c10f13c9) (w 0x12fc5b448198b1a 0x272e25b89ca96d3 0x1fea566c12f1599 0x16344a347fb8b26)) (q (w 0xc4e2c78312928f 0x29ea1b2c4b706c9 0x10b43994a7b885e 0x20a62c888288e67) (w 0x25aa212c42f0849 0x1634500496b885a 0x25be2ca896e9403 0x121c2448033062d)))) (q (q (q (w 0xe7e2c7839e96db 0x2a42519c0091465 0x12f42ac4a91897a 0x23762c888dc8ab3) (w 0xb8a475c59111d5 0x26363f58423131a 0x162a5b7c41b086d 0x344204b718976)) (q (w 0xb7c21c4b738016 0x2dde09d819696eb 0x1f025bcc32d062d 0x50c4564b7b85be) (w 0x2dfe0cb8b7d8976 0x2c7a5c0c4070b15 0x1dc28b4b1f8286 0x2dcc0e789749707))) (q (q (w 0x2dce1e887aa92eb 0x2e162218aa908d9 0x2e1e2e685f90461 0x1f525c4c8e70561) (w 0x14125c5c7c1089a 0xfc0284b8d927a 0x2e462ed813c971f 0x22a22dc99f08b5)) (q (w 0x9cc467499f8732 0x1ef422687d09727 0x1ee422687c6972b 0xf6c2a18770972f) (w 0x2bb657684488a87 0x2b725ccc31108f9 0x2e042764b9b82c6 0x2e76200858a9703))))) (q (q (q (q (w 0x2e7e534883d0ae5 0x2b825d0c06f04c1 0x12bc2c14ba3839a 0x2e9e1b384fc974b) (w 0x2ea625788f10ccd 0x97a5d5c17f04bd 0x58c5d6c19103fa 0x2ec60d08802975f)) (q (w 0x2ece3e7851b0f95 0x1ea25dac4951181 0x1e9a5dbc70907c6 0x1d4a5dcc70707c6) (w 0x2d743024bbb8a36 0x98c01880e0977b 0x2544954bbf9416 0x2f0e1ca8a0e9783))) (q (q (w 0x2b8a5e2c44d0a99 0x3342d24ae382e2 0x26b625d89ac978f 0x12325e4c28504c5) (w 0x97a4b3c48b12ce 0x1bc1324bcb839a 0x14dc00a8208979b 0x58c0cc4bcf839a)) (q (w 0x2f4e0a0819697a3 0x3825eac3b71255 0xbf42b04bd787ea 0x73429e4bd985fe) (w 0x2f76037820897b7 0x2b6a247c4bf091d 0x6142444bdf830a 0x2e462e68b9097c3)))) (q (q (q (w 0x81a522c3671489 0x95c1564be38286 0x163449d88ce97cb 0xf5452c857297cf) (w 0x20342d8863d0d36 0x2a7616f8a9c94b3 0xb762ae82dd0ac1 0x29ec39983b30a95)) (q (w 0x7040fb455d8b1a 0x2fae2c48b1697d3 0x1bf25f6c1631415 0x106c5224bef819e) (w 0xa340d782ac97e3 0x197e32f845c97e7 0x2fba5fac41b0f41 0x15542bf4bef81b2))) (q (q (w 0x289651284e897ef 0x162415484df0829 0xac420684f089bf 0x155c2c18a2509be) (w 0x2fcc1468bf70afe 0x12e42f1440d895e 0x235e25b88d689bf 0x64a512c45f09bd)) (q (w 0x34437a4bf782ba 0x2fee04a86d897f3 0x2ff604e80950dad 0x7e25ffc58f12d1) (w 0x33c2634c01813a 0x86c089829e9807 0x301e5f08194980b 0x10c40a881e50271)))))) (q (q (q (q (q (w 0x29961b38a649813 0x302e2cb85950f99 0x1b8a606c00903a5 0x87452a4c0f8226) (w 0x304e0d382b09823 0xb3c3544c158252 0x2e7a60bc2c50586 0x2e7e13c83e30b22)) (q (w 0xf5a60cc1cd0a21 0x50c5914835906a 0x62c0c280509647 0x307613b85a69837) (w 0x79429486430d15 0x76627981d8983f 0x2bf628d852715f9 0x85e10f82170b4d))) (q (q (w 0x27a2472c16f11c9 0x151c2b84c218616 0x15ac269454789a6 0x238c23c4c238a9a) (w 0x309e1838052984b 0x126a614c3c70abd 0x30945ff449b8b9e 0xd6c27645cf8926)) (q (w 0x18be31785869857 0x105a616c93b0ae1 0xfbc58c4c2f87b6 0x25b4618c4150822) (w 0xe2c1b94c3394a6 0x4ec0fd4c358a2e 0x15d423983d6986f 0x30ee50189289873)))) (q (q (q (w 0x292260ac8e71829 0x4ec0c941198232 0x4660d08118987b 0x7ec61fc13b0321) (w 0x310e4908ae09883 0x2a7a622cb190829 0x2040524a9f834e 0x3042623c0c70192)) (q (w 0x840294c118b2a 0xdf61be852c9893 0x16022eac5d50b3d 0xd6c20b4c4b8522) (w 0x14bc43789d6989b 0x314625789d6989f 0x105a232c46515f5 0x12fc0cb4c539632))) (q (q (w 0x2ad41de841098ab 0x31661c9810098af 0x104420983bf1631 0x3176297858098b7) (w 0x2f1262fc1c11369 0xbb422e4c618b26 0xb5a22ec4370876 0x13b44598c638676)) (q (w 0x35606a859898cb 0x2642cc4c678b3e 0x10541f989088133 0xdf42814c698826) (w 0xe0c295437d89fe 0x107428f84fe8a57 0x74a635c64d0272 0x12dc2764c6d80f2))))) (q (q (q (q (w 0x31c61fa858298df 0x1042632c38f18c9 0x8ec6144c739092 0x2c0c214844498eb) (w 0x31de18889e89607 0x31e60bc81850915 0x13b427784b10c45 0x188c1a98b3c8c47)) (q (w 0x2cf60d2819686a7 0x17ec3f0861b04a1 0x36415086070b86 0x186e5be8ae48bf7) (w 0x2cc25bec41b0a05 0xc8424f4c7b951e 0x11841ac84ee8643 0x118c1e4856086b3))) (q (q (w 0x199423e43c98472 0x31fe20d8c7d8b92 0x165422689ef1649 0x32060d284ec93df) (w 0x832641c9090821 0xd444844c85811e 0x316e0928c5a990f 0x32261f7892918d1)) (q (w 0x322e02081a300a1 0x1c9a646c28b055d 0x146c3854c8f851a 0x8743794c918e0e) (w 0x32561b386769927 0x14020e4c9450391 0x5bc557494586ce 0x325e0d188bc955f)))) (q (q (q (w 0x62464cc17f04c5 0x296e52d804e9937 0xeaa2dbc0010b6d 0x22264ec2b70576) (w 0x328609d8c9f832e 0x1840e44ca38336 0x27442e41c98262 0x32960d1819490bb)) (q (w 0x167a653c021009d 0x142c5644ca98426 0x60459945098a12 0x5e4499450b8312) (w 0xd9c53448039006 0x15ee2bd855e9957 0x196646586590dad 0x232e46588f90db5))) (q (q (w 0x24aa47cc16b1595 0xa1c43b485390a6 0x2b2e1438baa90ef 0x3262125c2870495) (w 0xa1c5d24bab850e 0x1b3410e86b6974b 0x7345d58ada995b 0x2325d5c28704c2)) (q (w 0x1942034c0690732 0x9e43e74caf8732 0x3443d24cb18e0a 0x16643364cb38e0a) (w 0x32d610885608cdb 0x26d265bc0cf130d 0x10b42a54cb9836e 0x8441064cbb8862))))))) (q (q (q (q (q (q (w 0x2743a34cbd8276 0x330606b88c0997f 0x330e16282bf0881 0x7345e786451869) (w 0x331e0b48262998b 0x3326001800501c1 0x162464d816b0911 0x3041c986509997)) (q (w 0x5f407b4393818e 0x331a666c28504c6 0x2940624cc7850a 0x984558881c999f) (w 0x834009839299a3 0x1cfa009c0a10d46 0x84026439381b2 0x335602080f899a7))) (q (q (w 0x2d2e19f89eb1695 0x3e240bc075102d 0xfe453a4cd7810e 0x9ac35843f98522) (w 0x18462c4861099b3 0x336e104809f1869 0x3f25edcbdb0abd 0x16244ef4b4b9696)) (q (w 0x337616f89ba93bf 0x172e2c484a30b95 0xe3e1c783970185 0x192a21dc2df0875) (w 0x158266fc00b001a 0x324c3844ce191e6 0x338e16f87609927 0xf061e080870189)))) (q (q (q (w 0x1fca672c3670a05 0x339e38e87b10f1e 0x3e2674c18909d5 0x5ec2444ceb830e) (w 0x31b42874ced8b12 0x20b437b450f8a1a 0x33be24885fc905b 0xf52678c3631181)) (q (w 0x33ce1b3892b0206 0x29ba67ac83d0add 0x2f143b44cf78276 0x30a67cc7610eca) (w 0x27c0074cfb802a 0x1c9a351c2090d46 0xb7c3dd472784fe 0x3f41cb808a99fb))) (q (q (w 0x3643d54cff81ee 0x4744f34d018ed6 0x1c443ac85b6823b 0x1f3c4a387ca8b6f) (w 0x324434987008eb3 0x1d663ac87cc93cf 0x27322f8c28d0be1 0x12a45a44d03889a)) (q (w 0x12a447885f09693 0x3641284d05851a 0x3426068875c9a0f 0x1f2c3e18bb31575) (w 0x2c162498b049a17 0x1ef43dc851b152d 0x1bf254bc7bb0f82 0x268a686c9790fc2))))) (q (q (q (q (w 0x37448e4d0f8926 0x344647b87a4923b 0xac2689c025018d 0x9a68ac1af19d2) (w 0x9e02580510602 0x3022448c28b1121 0x12f436a4c09825a 0x331e06f8cc68dab)) (q (w 0x2f4a1acc4b906b1 0x12f44c64d178b12 0x2e860388ba0931b 0x21fa5b5c2cb16d5) (w 0x164c5924d198982 0x346e2c48196964b 0x116a51bc3ed146d 0x4bc2ec445b885a))) (q (q (w 0x2bf60998afc8bb3 0x119224dc42f0935 0x45c619446585a6 0x248e09889229867) (w 0xd923f6c5970fd9 0x14cc51b4365859a 0xbf617e898a946f 0x11924c5c43115f9)) (q (w 0x163c4ae44658596 0x6c60d8835292bb 0xd4e3e68d0b0f75 0x1b9c3e68bb31219) (w 0x152c399857095fb 0x89c3f3886907ca 0x251c42385c917ce 0x1bb2113c51b04e6)))) (q (q (q (w 0x2544bc4d0b876e 0x195e1ed86569a3b 0xf2a68fc2c30a19 0x259a1e5c4151412) (w 0xd9c4fd4a09862e 0x1ea45db876913f7 0x2e2a690c7090faa 0x1042691c9cd128e)) (q (w 0x1c2a62cc3ef18b2 0x43c3824d25821e 0x34a64b684149a4f 0x34ae357810f0d61) (w 0x104455ac3bf1569 0xacc0c0870c9a5b 0xb7c3d04d2f846e 0x2c92698c3a91256))) (q (q (w 0xf9c3924d338926 0x4e41f386009a6b 0xedc3724d378e4a 0x2c9434886929a73) (w 0x34ee0e5800e8d23 0x1a46249851b0d21 0x2e160a184c11709 0x1b9a000c001124d)) (q (w 0x348c5ca4927876e 0xedc3714d23939a 0x1ba428d86ec9a7b 0x34f4226854d076e) (w 0x2eba57ecafd1a46 0x2ebe0448bb10552 0x1d943b083b70d21 0x1d8c36c876b0ece)))))) (q (q (q (q (q (w 0x124c68e86ec8d23 0x9cc54b4d3f964a 0x2c143e44a978f82 0x2a5c59287fb1a7e) (w 0x124c6854a9793ce 0x2a5c69c8d3d164a 0x1b9c563893e952f 0x1a6c2d68a97160b)) (q (w 0x16c440686750d1e 0x1a3c57e46918d22 0x66c15682110b62 0x25465b46918d22) (w 0x1bac3b48a978e12 0x4345d7869115fb 0xea2348c1270242 0x1a4c347885705be))) (q (q (w 0x1d845fd83b70a36 0x1b643b587670eca 0x2c1c3fd48578ed2 0x1bb2583c6c90d8a) (w 0xedc36886e91726 0xd2420783db175f 0x16c433a869b09ae 0x34f449383ad089a)) (q (w 0x222493c857160e 0x2a5c3754b0796c6 0x1a465838690952f 0x25f42148b850d69) (w 0x8c2348c1290d22 0x7942e685f91a3a 0x1fec65d89e702aa 0x16b42d8868f1a46)))) (q (q (q (w 0x23f422687d9101a 0xe844dd4231908e 0x1b4437489790836 0x89c37143a1876e) (w 0x1c643c387c10f7a 0x16c434789e70462 0x8c61db86ae844f 0x2642113c857044e)) (q (w 0x89c2fcc6e7158e 0x9fc42b8a97124e 0x346404442278526 0x49c094822710af) (w 0x7b434882a70242 0x285c4564227821a 0x2240d484bb054f 0x222493c2270d23))) (q (q (w 0x89c49384b91102 0xedc13986d0844f 0xf8c6484881969e 0x15c458485750ae2) (w 0x26460d08088924f 0x3224f3c22714fa 0x122250bc41516ca 0x348c3ac4a97897e)) (q (w 0x24ec5d78b4e8eb3 0x1d641d6841107b6 0x24ec69087d09277 0x84415889e70516) (w 0x89c4c882b3046a 0x186a49dc08916ba 0xac4044818902f6 0x89e113893b035e))))) (q (q (q (q (w 0x162c0e68c430111 0x269c32b88f68c37 0x34e468583ad1102 0x1c0232bcd03089a) (w 0x22063b086e31a3a 0x1bac3b48d1d0e11 0x16b468e86b09277 0x4a435c86af101a)) (q (w 0x89c086861b0242 0x68468c49e7824e 0x2d960d082b29613 0x34da5d7c08913ce) (w 0x1e1c3b08701084a 0x115c29385250e32 0x15442a78d0308b2 0x1a3c65d8baf0422))) (q (q (w 0x89c30d85b10d36 0x124c5db8724884b 0x1c963b487c70e12 0x109410886571a79) (w 0x1a6c5b18725175e 0x89c30d80890b62 0x2ebc1088656884b 0x2d8c21287d50f82)) (q (w 0x186c04485b10d36 0x6845244425844e 0x279c04484250caf 0x25ac24b8d34884b) (w 0x24342a885270a4a 0x1a3c3828baf0422 0x1e3c38e85b10d36 0x1f0c3b287bb0f9e)))) (q (q (q (w 0x89c30d808916c6 0x10943e686e7076e 0x89e4f380890cae 0x2d92212cd270dcd) (w 0x279c5848227046a 0x137434882278112 0x4a43644227844e 0x12fc0d08b668aa3)) (q (w 0x1a4653d8a1e8c37 0x1c1a392c0cf04a1 0x2e4a3c3c6e9021e 0xa0c5ef49e787c6) (w 0x2b6c0bf8bac943f 0x2241418a1f1656 0x58c5e54a1f844e 0x89c1418089143e))) (q (q (w 0x29260d68d2a943f 0x2c260448b61044d 0x2c1449d8d031101 0x2d3c1d08d389657) (w 0x2c1449d88811656 0x2c2410882350242 0x203442385ad11fa 0x89c682810d143e)) (q (w 0xb7c28c85f48743 0x26a457e88810ff6 0x4342fc880d0b5a 0x2d8c09381210c0a) (w 0xe8650f80890742 0x4a41d0823115f9 0x287c0868121024e 0x8c6044822710ca))))))))) (q (q (q (q (q (q (q (q (w 0x28841188409044d 0x2132113c2270462 0x222118c3f5051e 0x9a1d0c22716ba) (w 0x24b2204c19502fa 0xe5428845f58296 0x21360a589d88bf3 0x22060b4828704c5)) (q (w 0x98249dca2304c9 0x80c0c849d99a76 0x2bf61b38770943f 0x1dc2582c28913b1) (w 0x71a508c7771422 0x4cc28141c784d2 0xd9c5be4b098262 0xea416f87bc9657))) (q (q (w 0x8b44864b659256 0x16c4303822e96fb 0x18ae31589d8845f 0x2e0a46cc19b11b1) (w 0x181435449d980ea 0x2e4e20d8b989707 0x9425d7c36b19e1 0x18342ff829f0ffe)) (q (w 0x8c609082308bff 0xa72306c6510185 0x68443147ff9846 0x310e04580fe976f) (w 0x2fda011c0230611 0x106c3294bf78336 0x2f0e5e189149923 0x14a65bc6051279)))) (q (q (q (w 0x23da026c04d0306 0x117c31b4cbb84f2 0x3416249876299e3 0x144e1c483950a25) (w 0x28a2685c79105ad 0x346616282c3001a 0x1d024c4c2bd1311 0x16343e74d219196)) (q (w 0x2cec3d54d238b26 0xcbc18a4d278f92 0x344668887a2862b 0x1dfc249858f1481) (w 0x1de437b87710eee 0x16342c787cc9483 0x34de08886b09a6b 0x2225dbcbb70111))) (q (q (w 0x268436046f18de2 0x34f606c83d49a73 0x34f269fc11f0d71 0x2226a0c7e11286) (w 0x35163118d43834a 0x23da6a3c1a90111 0x6ac04442a5854a 0x352e0d586ba9a93)) (q (w 0x1bf26a6ca191675 0x43c36d4d4f8222 0x44c3684d518dee 0x34c13988349aa7) (w 0x9b468848358622 0x31dc3d24d118ee2 0xa9615288fa98ef 0x1dba3efc7df0545))))) (q (q (q (q (w 0x32e452c48fb8226 0x286e19a8a1a9aab 0x27ce19a833b13e5 0x355613980d31aa9) (w 0x270a6abc3570829 0x33d459d407180e2 0x20f459d49c38926 0x16443bc483d91ee)) (q (w 0x4a43674cf58b1e 0x356e69187d49ab3 0x1f0a6a9c1111aa5 0xc444ad4c7798ee) (w 0x26ce1ab89b29abb 0x22364468c0b0ef1 0x302e690880f0e81 0x42a45fc26b117d))) (q (q (w 0x6ac1ac47e98fd2 0x16240d58a8e86b3 0x355e0948d569abf 0x1dfa409c8130ef1) (w 0x221e44387d50b2a 0x1dfa6a8cd531aa1 0x356a6a9c70b0222 0x3442634d5b9a6a)) (q (w 0x1bac38487531ac3 0x1eac2c887709ac7 0x261655789849acb 0x98a2fcc3890bf1) (w 0x3740074d6782c6 0x35a26b5c0df1ad3 0x35b65e585e1005e 0x19126b7c1ab00a1)))) (q (q (q (w 0x35a44c24d7181ba 0x37c6b84985955e 0x33d4567877e9ad3 0xe241ca8c18959f) (w 0x17840178bca9ae3 0x10541ad8d369ae7 0x234c4c74d75821a 0x80c0cc48d393ce)) (q (w 0x279e2c88a2a931f 0x35de23281851579 0x1e5442484af12b1 0x35ee04a88549af3) (w 0x1b2a6bccd771af1 0x16443bd8d7d8252 0x1ce26bfcd790fa6 0x35ec3744d818352))) (q (q (w 0x1fa26bdc3ad078e 0x1d445fe81af1942 0x1a7c10882370476 0x1dec16f8d7b082e) (w 0x35ee6bc87d30b22 0x1ef422f81b30d95 0x1dec3d380d11af6 0x35fc6bc87d30b22)) (q (w 0x3a41e387868367 0x1a7c11d87869af7 0x35fc0d98d7b082e 0x1f4c2c8877b01d2) (w 0x48444841b39af2 0x16443bd81b30e0e 0x2220d9cd790fa6 0x6540444d7997a2)))))) (q (q (q (q (q (w 0x35fe1ad86ca9af7 0x12ec39c41b38366 0xb1468f41b38366 0x14bc25682d71a3f) (w 0x6940b644ad93ae 0x2c2c25884ed0786 0x347c28689291212 0xf0c0d4816c9b07)) (q (w 0x223e44783a49b0b 0x1dd26c3cb7b0f82 0x361c2c88af1111e 0x128c22584ed1b0a) (w 0x10641d686051396 0x223e48489291616 0x242444784b10bf9 0x347c1e184ad1252))) (q (q (w 0x1d02258cd8306be 0x1bb2447c7550b22 0x1dd26c1c6db0b22 0x14126c2c7c10b22) (w 0xb1449444b18962 0x1e742c8876e9b13 0x25cc201858a9b17 0x363425d816c9b1b)) (q (w 0x5b625885530786 0x12c649481af0c45 0x13b42aa81890559 0xaca6c6c1af12e6) (w 0x6bc2038d150aaa 0x12c468f8d8d0b16 0x363625d80888963 0x12b46c544b18962)))) (q (q (q (w 0x12c41aa8929095b 0x12b616584ac9b1f 0x363c20785891a89 0x5b60b684b1095a) (w 0x1814256c6a70111 0x223c11c8d828963 0x2cf26a2c09d012a 0x1fd421c80890276)) (q (w 0xd7c6a283ab0c5a 0x361416f84b10a1a 0x220c5214b3d8b12 0x13b40bf8d7a9b1f) (w 0x16246288b3d0552 0x112c501840f082e 0xef4298855f0ab6 0x2edc18b42a982da))) (q (q (w 0x143c0bd86050916 0xb542038a7f0562 0x136c50189af0b16 0xaa44c0855b09ce) (w 0x26be0b683bd0a62 0x1aea59ec7e10d71 0x360c4038b3d0226 0x74c21a82390cb6)) (q (w 0x1444286806b0832 0x156c225855f0736 0x328421c465b8a62 0x223a59ec2df0fea) (w 0x196c0db8c1913ea 0x18b41d5835f0a22 0x35946a28b3d0be6 0x275c4d78d8505be))))) (q (q (q (q (w 0xd6c4c084db09ce 0x157c22582110552 0x14c450183bd0ab6 0x24f20b6c1b302da) (w 0x286a258c3fb0962 0x12c62c484b11a86 0x156c274853118c5 0x17cc22f84b08be7)) (q (w 0xffc1fe8d77109e 0x362c0b681b30b12 0x1f22258cd8d0b16 0xb7c1d545f38b22) (w 0x8e17280228cb7 0x2c2c6c48d771091 0x14bc68f83ed0a0a 0x26be5b88088911f))) (q (q (w 0x181425284ed07fe 0x12c40d78a03127a 0x280e0b681b3111e 0x2e74501889107f5) (w 0x223c25881af1436 0x5b66c681b302da 0x5ec0bf8b810561 0x13845b641af832a)) (q (w 0x15ec20741b3869e 0x42c3f08bf88af7 0xb7c53487009123 0x6ba501c36716f6) (w 0x6be04481a90976 0x1172585c28312c9 0x58c5854b3d8276 0x1b3c2c786c89703)))) (q (q (q (w 0x5c45df848e973b 0x2fe60b1818c976f 0x215e150819b10ad 0x64c57681670851) (w 0x2c5e26081a3162e 0x134a628cc650829 0xfc5fc49139226 0x9e43834bf9850a)) (q (w 0x12c3654c638fa6 0x35de0c081909943 0x364600180090145 0x1f4a33ec4af0cf9) (w 0x1640854d938b06 0x15202cc0910162 0x1ce2048c0c30d0e 0x1b2c145810d1826))) (q (q (w 0x360459b47878f0e 0x104c1e3896d0676 0x4345b58795082a 0x21126c0cd7f0f0e) (w 0x6b43654d95821a 0x1b2c0488c5a9b2f 0x2fc6cb82b1030e 0x36540868795017a)) (q (w 0x308401a40918f0e 0x203400e865d0c7a 0x1e9c07180c300f6 0x1b2c58c83970712) (w 0x5ec145876703aa 0x4343ca827f030e 0x365c158403587b6 0x2442088415006a))))))) (q (q (q (q (q (q (w 0x8d411d87d10b26 0x1f2c3c3810d1b2a 0x61c65040359b02 0x43405b8d970562) (w 0x43442280350f0e 0x183c34d87ec806b 0x164413685870b62 0x444619870680f7)) (q (w 0x1b2c01a877b0f2a 0x2de50e829c8123 0x1ba205ec15d0c5d 0xd43bd80910226) (w 0x2462ca822e806b 0x4940eac96d082d 0x8d65df8966845f 0x30623c3c92b0ee1))) (q (q (w 0x72c5e64bbf86be 0x175c0fe88e4979b 0x2a0c1ec48e58b12 0x8240a08d3a9943) (w 0x21644864d81841a 0x365628d877e90b3 0x21665ea851b10b1 0x11225dfc519177d)) (q (w 0xb645788d978286 0x2db41f885829b33 0x2abc5db4d9b8b12 0x35ac6684bb79602) (w 0x13b421381b299a3 0x6ce2c48b3309d6 0x131a6cecadd0111 0x11045784d9f9286)))) (q (q (q (w 0x10646d0c58905b2 0xd6c35d4da38756 0x106423b87769b4b 0x14144a88a070922) (w 0x2bc416d89d70a5e 0x24ac1d4835f0ef6 0x171c3328851074e 0x1dc438987730b8a)) (q (w 0x1dd45788c909b4f 0x364068882c9923 0x36a61b383d8905b 0x100c2c484af09d9) (w 0x36ac27189589b57 0x138e20183fd0b12 0x128c0d98d4b0e51 0x1fd421a841b0eee))) (q (q (w 0x1dd457883a50c5a 0x117c48482a906ce 0x1dbc27188870962 0xff41d6844b0ee2) (w 0x12cc2be42a98806 0x223456785531212 0xaa63b783fd0552 0x146423183671921)) (q (w 0x16043bb86130ef6 0x62425484b318ba 0x223422587710ede 0x15435d44e3959e) (w 0xffc18381850316 0x1dbc27188490802 0x61c02a44e3959e 0x243c32949598302))))) (q (q (q (q (w 0x1dec213836716da 0x25642bf8b0f0a32 0xc1c3ba8af10d76 0xfc420083ff08c6) (w 0x1dc43b785891092 0x223456784e30896 0x284459a83d88ca7 0x3664394490f8ee2)) (q (w 0x1064104808f0756 0x341c27e8741036e 0x16bc42888b911d2 0xd9c487863f0c72) (w 0x14642aa877b0eae 0x275c1338287105a 0x138c32985830afa 0x16244468acf19ea))) (q (q (w 0x369433e44e38ee2 0x1ca2329c5890b06 0x194c42486bb1abe 0x12bc27186538ede) (w 0x6ac5bb482d89c6 0x1fd435d87290872 0x112c2c483ab0c5a 0x1dd43b884b106ce)) (q (w 0x20b4443845f15e2 0xf0429e4b3589c6 0x351436d855f0236 0xaa459a808f012a) (w 0x221c27184b109e6 0x13643a042a9905a 0x23c04e8d450872 0x29a431d8b350fea)))) (q (q (q (w 0x1dd457882a90dee 0x221c258845f06ce 0x112c271882d0efe 0x35146d142a98ee2) (w 0xf1c481856109fa 0x214445c89e50db6 0xf5431f8639100e 0x221c25883e306ce)) (q (w 0xaa43b8877f159e 0x138e40389e489b3 0x13f411c86850db6 0x156c2f785190e82) (w 0x24242ab89fe8bdf 0x13cc21485ef07fa 0x368420c87710ede 0xaa416c84470276))) (q (q (w 0x27522f7c58915e2 0x1fac2ad8a11075a 0xaa42f7877b0a5e 0x17be57882d909b2) (w 0x156c0fe83c70479 0xd9c3bd852f0a22 0x2bc422385ef06be 0xaa43b8858905b2)) (q (w 0x354442a45ef89b2 0x2d22342c3ad078e 0x220c50883d5121e 0x1dec1b383ab0c52) (w 0x17bc342855b0a5e 0x136415487710b12 0x8e43a045ef8dee 0x1a1604a809d0db6)))))) (q (q (q (q (q (w 0x12bc32945ef8bde 0x17bc416c88d0ca7 0x28422f7c6f709b2 0xd9c6d083ab110a) (w 0xaa43b8877b0852 0x1bdc32984d890ab 0x2546d389e48ca7 0xff41e383bd0db6)) (q (w 0x194c4468561075a 0x1dc437b84d90bde 0xfe448444d98552 0x17be3b7856107f3) (w 0x21521fcc76f07f1 0x156c29789e10d0a 0xfd415485ef07f2 0x13d21fcc82d09b2))) (q (q (w 0x129427484eb080e 0x156c485866f0732 0xb746a288551396 0x2b3c44384b109e6) (w 0x1dbc2c484d907f2 0x5e427543f98552 0x2b3c1428c9b04c6 0x1d5c06582a90b12)) (q (w 0xfe406886f701b2 0x32642c142a98ee2 0x1bdc15483f50522 0x32c06c80d10eae) (w 0x1402154c77107f2 0x31743e583671942 0x1f0c44687a50622 0x32c0db89e1095e)))) (q (q (q (w 0xaa42cb82631596 0x160c0bf85810a32 0x2c8c3dd43f987ea 0x299420d80890e9e) (w 0x18e447188b908ee 0xc441b383d90c76 0x278462e87c30f96 0xaa42cb888d0eca)) (q (w 0x160428c85830922 0x1d9406c83f907ea 0xfe415485970f4a 0xfe61fa8583095e) (w 0xfe226cc35b0d99 0x350c54743f98522 0x162425785831092 0x19f227ac5950f32))) (q (q (w 0x165427a858909b2 0x13d64a183d889b3 0x1656005800d0d59 0x14d416b85ef800e) (w 0xd6c1a783550afa 0x13642c4867d07fe 0x1a62329c1890552 0x1e0c6cd8cdf17e2)) (q (w 0x112c003800b001a 0x17f42748849084e 0x160c1ed83ff157a 0x194c25784f30b12) (w 0x136615484d902da 0x6140c580550d91 0x15dc424855b060e 0x1e441fe840107fe))))) (q (q (q (q (w 0xbec17a804e8ca7 0x1eec23184410d92 0x10a418886810836 0x12a40c2818b0f86) (w 0x1f2c1b384b31a16 0x21bc28c85350a5e 0x1e942c484910ca6 0x8411c80c68967)) (q (w 0x1b9c3a786c9024a 0x42c4f28a2f011e 0x4941a884168ca7 0x1b9c36488491a16) (w 0x194e3c889e50ca6 0xc4420c84870f85 0x23141ec84fd0616 0xf1c37346819106))) (q (q (w 0x1a042e289e50ca6 0x14d429787cb06ce 0x256436445358a32 0xffc424855b060e) (w 0x15f42bf83fd0802 0x1e4408884b30a6a 0x32cc382888d0f4a 0x165c2c483f909b2)) (q (w 0x272c4e043f98552 0x35142af44b388be 0x280c19583ab075a 0xd9c6c584b30f82) (w 0x221c2cb87cf0962 0xaa42c883f90f56 0x106425284868657 0x1f24195851909fa)))) (q (q (q (w 0x21441ec830b0622 0x17142e38883118a 0x1f3c25883670b12 0xfe43d588870b2e) (w 0x312195c2a90b22 0x30a40928209195e 0x1bb43aa86cf078e 0x2794517808f1a8a)) (q (w 0x1c2c088832b0216 0x221c15485910f56 0x24a420b432b87f2 0x254376811b0782) (w 0x1f5c427808f1a8a 0x1f3c44384b109e6 0x362c15485910b2e 0x214c49f43c187f2))) (q (q (w 0xf1c3768113012a 0x47c62644a5875a 0x12943eb884f0d9e 0x12c42798d8b0656) (w 0x1eac44385970f9e 0xcae154859107f2 0x18b43e487f503e5 0x2dec21383ab1996)) (q (w 0x156c4e0844b1112 0x1eac1b384f30f9e 0x1f240b8808883e7 0x13f40db841b04ca) (w 0xeac31488c50a02 0x12962c887c116f6 0x129430e84071999 0x7cc28c853d0732)))))))) (q (q (q (q (q (q (q (w 0x12c41b384f30782 0x32c44385970f9e 0x3643b580d10e16 0xaa42c887ab0656) (w 0x1046b741f387f2 0x100c48486cf0112 0x34438581f3080a 0x1eac4438d8b0656)) (q (w 0x16442cb83f90f9e 0x10a431b41f38552 0x294c36742a99396 0x221c6c5890903e6) (w 0x106c24387c88657 0x1f04213844b1b0e 0x35942fe84e906ce 0xeb425884f30676))) (q (q (w 0x221c6c58909069e 0x60c19f43c1959e 0x362c484834f09da 0x35921fccacf110e) (w 0x124425187c9149e 0xeb425887c107f2 0x221c6c589090782 0x117c15443c1959e)) (q (w 0x12c42798d8b0782 0x2b3c6c68887159e 0xf06336849e8553 0x1f046b280d113b5) (w 0xaa418583310bfa 0xeb4258832b0e16 0x221c6c58909069e 0x294c35d42a9959e)))) (q (q (q (w 0x201c4f286f70657 0x7cc04a892b0c62 0xf1c6c183ad0962 0x2b3c4438d8b1212) (w 0xaa66b282a90b22 0x162a198c32f062d 0x17cc3bb43f983e6 0xd9c30f8afe880b)) (q (w 0x103c28c8d650692 0x13cc0f9866f0ab6 0x361420d82df0552 0xfe425b84050972) (w 0x127e4438acf0962 0x103c1ed8a451ac9 0x106c24f844b09b6 0x12e425b8d85080a))) (q (q (w 0x2b3c25881f307f2 0x1dea154c2a9110e 0x1e921fcc7cb0b2e 0x101657e859706ce) (w 0xfaa24fc1c10ec9 0xfe2252c3b50b6a 0x12c61548367146e 0x2232259c8a70551)) (q (w 0x1dbc16b44d98786 0x1d5a26dcd0b0b2e 0x1bda274c7650b2e 0x1e9229ac7050b2e) (w 0x1b6a2dac7710b2e 0x8f22f9c6e70b2e 0xfe429788731832 0x220c1ea835f080a))))) (q (q (q (q (w 0xf6c154893f0b8a 0x10162f985b5111a 0x330a30fc63d1675 0x3482336c45f0972) (w 0xfc446846818cb2 0x1ab60f989ae8d0b 0xef40f98bbd1581 0x11bc15486ad111a)) (q (w 0x27946258534905b 0x136c1f883c70be6 0x1ab426c888d077a 0x130431b85530552) (w 0x22341de84db059a 0x1eea31bc6ad09b2 0x21841e88af10b2e 0xf4618886ad075a))) (q (q (w 0x11f412680611599 0x1e3c3dd841b0d06 0xf64462862d11c6 0xd9c1d386291106) (w 0x293c3ba40618622 0xf4403085970996 0x18b4403882f0c6e 0x10a41d683a70c62)) (q (w 0x20b41fc836708de 0xf1c2f980950d5a 0x16d404486ad111a 0x2c1c3e140618d5a) (w 0x1840f98597049b 0xcac29a43d18d5a 0x24ac318880713ca 0x275c1fc8771012a)))) (q (q (q (w 0x1841e88777094e 0xef42f984db07e2 0x1ab444684d9078e 0x18615481f3075a) (w 0xcae1fa811f0821 0xf464f48a071a79 0x10142e284e91106 0x26cc2f98d5113ca)) (q (w 0x1dbc1ed884905ce 0x14d406887130ee6 0x7cc15480610656 0xf6418584b287f3) (w 0x179c25884c11422 0x27942e288830112 0x103c62d8b190be6 0xcac29a80d107f2))) (q (q (w 0x223403082a903e6 0x1aea1fcc6bb0ede 0xfe43b844059632 0x12c60e081fa87f3) (w 0x12ce2a18a8314c9 0x132e1fc85970d91 0xd4444686130551 0x184207879106ae)) (q (w 0xfe42cb84cb03e6 0x17144418abe83e7 0x18465981110ca6 0xf6c3d8871d111a) (w 0x1e4442482e707da 0x14d42da83f90b2e 0x18615481f307ea 0x31ca0f9c3db1675)))))) (q (q (q (q (q (w 0x328c0fc42a99062 0x140454183d487f3 0x166a265c1b70196 0x136e22f84d99986) (w 0xf52030c6ad00c1 0xd9c1d544e986ce 0x3434448875c8a03 0x2cc22a1c8110a6b)) (q (w 0x2db22cbc4a10ffa 0x22fa2dac487065a 0x2cf468d45f38b62 0x22e4423462d96e2) (w 0xcc4313463789fe 0x128446b84870066 0xbd422044a1896e 0x213c20b459b8b36))) (q (q (w 0x15401080bf0c4f 0xc41984055807e 0x162463c894f0496 0x194e1b989c4817f) (w 0x261a341c3b714ed 0x6dc40746ad813a 0x20c61f18d54905b 0x162421188e7176d)) (q (w 0x21562c489b090a7 0x3292430cbd913c5 0x484646486f82ce 0x221e089893e910b) (w 0x221a446c4191339 0x183c403829f0fca 0x26a41d547e58226 0x25043358c34914f)))) (q (q (q (w 0xa1c53a466b839a 0x118c4248613117f 0x7345ee8cc491a3 0x58c5cc87349207) (w 0x734143825f02ba 0x215a487c63b11c6 0x1c2c030877f0222 0x97c133828504fe)) (q (w 0x243c3e48b9902ba 0x18fc31d860f11c6 0x18ee3028419039a 0x1dfc0888a1d10ad) (w 0xa1413f870b00c2 0x58c39e485784ce 0x1cf6302885704be 0xf6c0b18b3b0e69))) (q (q (w 0xa1c565858304be 0x1a84065863b0e7a 0x58c397463b839a 0x1eac143825f0e6b) (w 0x30d242bc1cd0e7b 0x1a8442b863b13b2 0x2fb4044463b839a 0x4a43934857850e)) (q (w 0x17243678061121f 0xc441b383d91106 0x32c42b87c90fa6 0x8dc43a49438d42) (w 0x220c2e480611ab6 0x1f4c188836707b2 0x256635080cb0f92 0x2b2c4e2cbd70b05))))) (q (q (q (q (w 0x250c4ac828710ee 0x1cf639e86a10c76 0x24fc3608cd30dbd 0x1dc440681110b5a) (w 0x1004424870d00c2 0x1e0c56d858307fe 0x21de0ca872e8e1b 0x384014870d030a)) (q (w 0x72c2c480cb04ba 0x98a386c6fd050e 0x1c36143870d0e6a 0x160c0c2817f10ed) (w 0x18ec2c4870d07ea 0x2d1a386c2870e7a 0x58c04447358b12 0x3844a1c26310ef))) (q (q (w 0x2cec4fc87c492b3 0x256444080cb1397 0xf6c1fa85c91106 0x1cf40e5828700c2) (w 0x18ee2b1870d0c76 0x1722386c5891af5 0x25661b3873d94da 0x33041ec49d58f2a)) (q (w 0xb6c44183e107ba 0xc444e785c91296 0x192415a836713af 0x267215ac6990c8e) (w 0x11f24edc4310856 0x275a23ec12f0266 0xd9c4e789db056e 0xc442e4866508fa)))) (q (q (q (w 0x275e1a283aa88fb 0xa0454f49db87b2 0x27fe00e805293c3 0xcf4010884f045d) (w 0x25a2522c05100a6 0xfcc66a4917922e 0x25940c28b0e949f 0x213c6964a6d82f2)) (q (w 0xe5c0464a7596d6 0x2a0e0b18b4c94ef 0x30b255ec23d0ac1 0xdca565c4930b1e) (w 0x6145714acf80ee 0x2c8e068898695fb 0x26ca03cc07903ad 0x316c42489b3878a))) (q (q (w 0x16860ee85a09663 0x2cd628c849113dd 0x21241f6846115f5 0x2cf625d88bc95f7) (w 0x28ea53ac11b14e9 0x7bc22e4b478352 0x2d2611087f088bb 0xdca48bc311122d)) (q (w 0x2d36130851713b2 0x25525bbc389159d 0x49c5fe4bb7943a 0x22964528a10977b) (w 0x205603088150ee1 0x25ba508c9bb0ee9 0x18624b7c6070d1e 0x1d1a5ebc34d0696))))))) (q (q (q (q (q (q (w 0x79c4614bdd9256 0xa8c02c80b102ae 0x9b434e40598166 0x55e28d89a28167) (w 0x18234ec4350f75 0x108c4ef4bf1908a 0x312e0888a14985b 0x211c20d88b919c9)) (q (w 0x123c3d280610f86 0x1f2c213803116c2 0x2f2c33981b703fa 0x50c3dd8a0b04be) (w 0x58c0a087910c56 0x8445db448f850e 0x1f3c12c81110412 0x9fc3bc8061091e))) (q (q (w 0xd4a5dbc2850e0a 0x84410481b71642 0x161c45c860f053e 0x1c12626c267108e) (w 0x2a5c6268c738222 0x1de45db8931084e 0x6240bd828500c2 0x2ede247814304fe)) (q (w 0x2edc0a087910c55 0x27e45908d5a989b 0x37c3d2870507c6 0x1f3c03a81fd0ce6) (w 0x1f2c0a08c4d0196 0x123c5db8bcb0286 0x18411b8d5a991b 0x37406f86729923)))) (q (q (q (w 0x1de469b889e9933 0x2eb40cd81a10346 0x3232650c1630e0a 0x1f3c650820902c6) (w 0x313464c8bb7091e 0x2ede106848f8282 0x1de40308a310539 0x64e0c08192989b)) (q (w 0x181c62682370741 0x162413382110b62 0xa0c64841938326 0x123c0c9c19300c2) (w 0x36a2626cbb702de 0x1e9440683110c7a 0x12fc31587c30196 0xc49687cb0f22))) (q (q (w 0x5bc0cc8c4d091e 0x6845d64c8d891e 0x5bc6268c8d00c2 0x33244994c4d976e) (w 0xac456d812102fe 0x24b41d08d5b0506 0x68468d8c4d0ce6 0x123c4e8848f0396)) (q (w 0x211c45c835293a3 0x123c5e84c4d97be 0xa1c6268190991b 0x211c45c835302c6) (w 0x24b464684c1097e 0x274403081b7091e 0x44c5188a54991b 0x8444e8877900c2))))) (q (q (q (q (w 0x32340b182390dce 0x123c107848f176e 0x16602c829e891f 0x7fc0b1819304bd) (w 0x81c0c9c48f0402 0x1de4088898693a3 0x1c1443a8bb780c2 0x32c4e881411932)) (q (w 0x123c0c9808f04ca 0x89c1418d5a90eb 0x1c146598bb6844f 0x211c45c83530512) (w 0x18425f848f011e 0x6dc2c484c1044e 0x80c0cc8875039a 0x2eda113c48f10ea))) (q (q (w 0x2abc38281910342 0x31321a9c2630196 0x12fc0c881a100c2 0x6dc101898f0982) (w 0x123c113825f1796 0x15943028940844f 0x5bc0b885370286 0x274623e87a490eb)) (q (w 0x3382113c163044d 0x211c4ca88fd075a 0x145a5dbc2df0836 0x1f2c0e685370aca) (w 0x130449087bb176e 0x89c0c9848f011e 0x21d45e686728acb 0x21d60c9848f179e)))) (q (q (q (w 0x1eec0a18a7315d9 0x64c247808f176e 0x21d43e58429044e 0x19ca113c7c30aca) (w 0x12fc0b88bcd15ae 0x1841134565891e 0x64c5d842278aca 0x1842e44227844e)) (q (w 0x89c0b78d768acb 0x21d40b7835290eb 0xd4e113848f011e 0x42c3e78d8f0b89) (w 0x1e943828111050e 0x9943e180cb01be 0x5bc0478195097e 0xd4c2478203044e))) (q (q (w 0x5bc12f81810ef2 0xd4c2478203044e 0x227a0c9c1931762 0x353c3b842278222) (w 0x1f241f1870286a7 0x1c0c0888776891f 0x24dc65f83a890eb 0x1da410e8756913f)) (q (w 0x1d741a9881494e7 0x1df40888708902b 0x1e9406c8764979f 0x22b625788ac989b) (w 0x1e2a646c1c1136d 0x1e2e15c82bd08ee 0xea41d5837906dd 0x14a61c1852886df)))))) (q (q (q (q (w 0x1a6c13680b30ae2 0x9a42cf4c918b62 0x3286084809904a2 0x261c40780d51951) (w 0x161c2d789231942 0x864491c29300c2 0x1842d886070546 0x5b43e84ca18526)) (q (w 0x5b62c7858d0f96 0x3fa652c0931341 0x45c5944ca9871a 0x32be08d89349653) (w 0x104a660c0e104c5 0x2362662c3f50236 0xc1448048d9897e 0x30a060c0c1018a))) (q (q (w 0x1a1c63243058732 0xb4c1818bda8d0f 0x24060e682dd08d2 0x2c4a572c1a515c9) (w 0x106c31b4b13897e 0x2f6e0e5886a8c6f 0x319610185891362 0x2ec40478061176d)) (q (w 0x1a642c584c10c96 0x80c0ff8bdb1012 0x31940e581cd0cba 0x3196260886a97b7) (w 0x2f6c68b817915ad 0x64256bc0890b12 0x80c04481a117ca 0x47c6414be583fe)))) (q (q (w 0x261a641c84f14a6 0x98c0658c831aa2 0x6042318899036a 0x1c047890102f2) (w 0x2f940308ad70142 0x7fc0e682dd17b6 0x334e03185a2999b 0x1e8a33dc0610cf5)) (q (w 0x11ec1d587c506ce 0x6440ae83410686 0x21442b286650112 0x1842688061108e) (w 0x19ab 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,19949416089176902293798930),(9,6789226065828324253831),(17,574473699432974587806878924934),(19,6493974573458757091462),(26,133055806062625),(38,114359947894920),(42,515041696071057532651427799185),(44,29233222134318968871025431756740292259702865338390),(48,1572993),(51,65289816507427531120648328),(52,134700644655253),(56,102266997989527),(60,133055068422323),(61,20771641885506027784754795814830170146),(68,174),(72,76472675203001665288863776),(76,1751936542622105623),(89,4722929492202868973627),(91,576496490458316848),(94,770185909051547674),(95,1139539913307807921),(96,547231159739103878495264227476),(106,1751936542890541083),(109,112163609231488),(113,12483526811),(114,36574286084320138514333728),(117,940909693458729988909940834361),(120,7708172398800220013494626989596701),(140,106114617417881),(142,12953297041),(156,1819509228529057826),(158,161631833489447),(159,161635054714919),(171,4722929499351238410332),(175,19998916651),(176,19999309867),(182,133049565028466),(201,1080966727188471920),(207,4132521061064267595810),(215,1974465),(216,9187564047073665368209),(217,75264561580639609889218736),(226,11289668611578937106450),(227,757653760826863226768471777298),(228,4206154918270511505435),(232,1094477525197996179),(234,8117504253317902237849),(236,837770698042949747),(249,1558366974286454810),(258,824250001340702771),(261,34760307072608531540148258),(267,15089981642828732096546),(275,68723839205405),(279,8117504253317902180497),(280,16980123805),(281,74957828291419568188227608),(282,73148720008337135053914268),(293,139103993028762),(294,131956294418538),(312,11585118260682304167978),(338,7708226831593123118503808989888592),(339,9150670558927454077103),(340,9335137990867517194400),(346,579400069269878819688704532571),(356,106114683740217),(366,1135044011537268920),(368,15436677319),(369,13423403142),(370,15436669062),(382,1135044011537080521),(386,74054676404190571306074248),(393,37783212016548400826384464),(394,15705284811),(395,13691871370),(396,15705137290),(400,1639378441600868427),(405,1139532766012219537),(408,14832722058),(425,105563585986593),(428,1085494517279613073),(434,1085496718383546573),(439,103375628089504462335557650),(441,14228807826),(442,16242073746),(446,921139219441970303187357696050),(453,133605831123122),(455,8154420235271450837128),(457,837769592356388891),(463,1657393389933232205),(464,1117014766332076160),(480,37480832969660160610156562),(484,1121523314298642585),(485,9150584974039846224024),(488,104575773159861363851878434),(495,297140974715023048830643142690),(500,247616118703174372530829410332),(507,576523981134979160),(508,11438053213201253146646),(514,954878032988340288),(516,71937580309202287578980486),(518,139104932995265),(526,194620672491619),(527,194621209362531),(528,194621209395299),(530,1080949682677350433),(531,16242229475),(532,16242262243),(541,196819494387750),(557,36271648864101102147403810),(558,59822521210098784730594229708680224808),(562,1121528814339956912),(574,576529479498555483),(575,130857656139978),(576,1094503914685292727),(583,9298212941231439978587),(589,33853944816841031007141922),(590,307042076882518952194087387170),(591,8855274888140710928435),(592,139104396075234),(594,2515266406971473413453842166808601),(598,1974507),(600,11437499272096353927190),(601,4482887926445196679541857483939869),(611,1288059731944095769),(613,54105149440898290397438034),(614,1040432681274515591),(620,1071984270166999240),(621,9187564047074940698824),(622,16175128798),(623,8892375605650314936494),(625,238050374557721),(628,1558308699163549722),(634,1292583126337929242),(640,1540294300586786838),(642,134156727894228),(644,9187573052623585460403),(645,136905372786877),(647,1099011914909302966),(649,1094498969097773234),(660,13724918087124272259124),(661,13724936101522781741108),(662,13724936103172250435636),(666,1288131758478589974),(667,1094477526137757862),(673,837755301188075542),(675,63145794043468081231188187460934246448),(680,131954348662896),(684,74962367014719950362837190),(686,511805451490984386646572033744089213370402),(690,3408064),(691,139104597016753),(700,8597223194669492920498),(701,75264561495060220040683704),(707,3539072),(714,13087408262),(715,9335137999664885334204),(716,213859441066002),(717,8781695141208057848002),(718,216058464321554),(719,1747451634491129890),(720,282280554353321082217551904786),(721,222655534088210),(722,224854557343762),(723,1842027226665910306),(724,3449143),(725,3481969),(726,3514655),(727,3547451),(728,3383424),(729,2269453),(730,1071986469458690257),(731,152294843170834),(733,3514649),(734,3547417),(736,3547421),(737,3383583),(740,3408000),(741,8892389112049741201553),(742,1769969632627982370),(743,563012083009732650),(744,1805998429646946338),(745,3911160132179350323234),(746,1328616869145673762),(747,1004405532986228875),(748,450391852064268328),(751,1121502422705299632),(752,1094478076094898330),(753,8781695141208057626798),(755,9335174029561080512725),(756,34458075451054643992657938),(759,1597584),(760,139104597401793),(761,4722659249284775673885),(762,73450729886136376067539078),(763,3547447),(764,133605495578802),(765,3732416491815269635043421132816416),(766,1121528814205984976),(767,8681324441756734285428465414176794),(768,14942313105852063088706),(769,3350845),(770,15705358563),(772,3383643),(774,534854176644378894203255701640),(775,3547457),(776,1085496717779533969),(777,9335174018564219273410),(778,3285347),(779,576519583088468048),(780,15052993570294320398402),(781,15772164271),(782,136905372786896),(783,1932103070188789786),(784,2744448),(785,75264524673627467636293808),(787,7969930298529202569373),(789,58639839069354977142194310),(790,59822521509699619707200346346832543784),(791,576493741612023834),(794,188023401283666),(795,4722888963655520280626),(797,626470204061659947571334308023),(798,3514715),(801,123616834470152191827386402),(802,124804368777350),(803,80273610948643),(804,80273610948709),(805,1035908187906162790),(808,116560246309013),(809,76171477315273468178522258),(810,136355885326525),(811,106114617442461),(812,1116992773347090489),(813,188023401234454),(814,1089951383434608754),(815,2434166482744992868098160277864488),(817,3383659),(818,3416427),(819,139104597450940),(820,1121502421899804825),(821,133605830910135),(822,136905372786883),(823,9298280542513307295960),(825,1080944184179867760),(827,13651153631026661179442),(828,4827800340280449238353410412642374),(829,3023040),(830,1139543212849496253),(831,4722659249284238802973),(832,1116998272919207993),(833,188024609194009),(834,1139547061408899277),(835,8892402621749917139120),(838,702641815480746012),(840,2329668603827925542803029412029136331589442111276283396130),(841,13872496542763753201752),(843,1116972981198831736),(844,1053922586415644778),(846,108207716328554185647472710),(847,9298280542512569057464),(848,12550815898),(849,7158165463548002771082),(850,93696068076206599713513494),(851,16175161519),(852,9298276039463033012434),(853,28723617905),(854,70372435427354),(874,1094503917571096746),(888,130854837076113),(902,14966718634),(914,1414163272303001629),(915,106115422748817),(917,9335137998014409965762),(920,1288079525166899232),(921,2535600816102142132265419658395682),(922,616563963369134864528970277043),(925,1842008535437951003),(926,576524531696025650),(940,5111781311528574055189794104475704),(963,12618437700773613142038),(965,199027308986435),(1003,9298280542513911234761),(1004,196819561537571),(1005,109962371137673),(1006,2629919),(1007,12802616883644618637344),(1008,1288079525166710806),(1009,10589007594799472443424),(1010,130873119857278282312908825),(1011,3449209),(1012,2066283055127843782678),(1013,1094503917638443206),(1014,4237577169922119083631047376055497164277121058),(1015,1076481271449346208),(1016,576527280542253112),(1017,247613398103517356856889901090),(1018,3481959),(1019,4722884455657577693222),(1020,3088512),(1021,544999334170386520),(1022,130857723322563),(1023,511845830827585578781057061702583154311216),(1024,1080985970856861853),(1025,106115422945434),(1026,576522881690370096),(1027,3547423),(1028,129205167055014),(1029,828762948495417479),(1030,3506304),(1031,576491542320398358),(1032,2351232),(1033,8855301932278463569979),(1034,11806781000567619272760),(1035,828762947153240211),(1036,11806479223652350337056),(1037,8781695141206178521223),(1038,8965991420966902775942),(1039,11806479192865622130736),(1040,109962371203209),(1041,132507124490410),(1042,30226503176130749723328530),(1043,16980541611),(1044,114859759342597481028821024),(1045,1139547611231568050),(1046,806214705802043414),(1047,3481935),(1048,8965694149300729634845),(1049,3514703),(1050,37782879880570133010530333),(1051,3416379),(1052,38690238436154151035953181),(1053,80273610948698),(1054,37783101309053563839152154),(1055,1134987379708313724),(1056,864771402066083904),(1057,837749804301860922),(1058,12953518240),(1059,3440768),(1060,139103053611202),(1061,8966176068551893532811),(1062,69520134534379144305860742),(1063,121509458231453),(1064,3449175),(1065,8966176092743833968815),(1066,14966710438),(1067,16980074643),(1068,316950433453550337362281832470),(1069,1071985919098699963),(1070,252231819058216986),(1071,819735405792378934),(1072,9187559539076260044984),(1073,130853696299147),(1074,139101174358176),(1075,1040432131183337622),(1076,3416445),(1077,95667310641286),(1078,1121496924475826326),(1079,130857655722129),(1080,8781496958632446058671),(1081,1139547611231617208),(1082,1053947876390813729),(1083,1532075),(1084,1062978718233223343),(1085,1139547611231699122),(1086,1094504467595583658),(1087,1071983717189550255),(1088,139100771532939),(1089,3416411),(1090,12953518237),(1091,157234525061145),(1092,9298280537558256320614),(1093,1139547611231748312),(1094,1022387491942850642),(1095,1139547611231822045),(1096,10552375365460568571926),(1097,139104395731104),(1098,12953518233),(1099,1044962120432017583),(1100,127005875364010),(1101,1134992872366907451),(1102,576496490458251296),(1103,1540331135837077574),(1104,8486340029205837258813),(1105,8929061886975671803965),(1106,12766236898772579254298),(1107,235850747658262),(1108,130857387450534),(1109,13208413754460270542886),(1110,9335169526511745941680),(1111,1035913683047768091),(1112,70374650331158),(1113,1085498366644265136),(1114,130857655943357),(1115,130853629116465),(1116,3449203),(1117,103366643761203),(1118,130854434504879),(1119,139102986543291),(1120,30226244885683271100547090),(1121,3689646080907303731218),(1122,3416435),(1123,9150639008432972570679),(1124,1071953480082595975),(1125,1116998270905163831),(1126,106115489947808),(1127,14020088512500852293692),(1128,9335174025712856744123),(1129,37783396492986988307562525),(1130,1071985919098314891),(1131,1139543212648317098),(1132,129205167054897),(1133,1121523865061171353),(1134,562985691509030944),(1135,1116999922856960055),(1136,136355885498585),(1137,3481963),(1138,8228090131721886228619),(1139,15973458095),(1140,11585073225236054728730),(1141,562985691509047338),(1142,1085497268072218825),(1143,1085498367650955373),(1144,1117027414004564156),(1145,1612416766616289350),(1146,96718788498638895130804256),(1147,14020088508102268911676),(1148,132506923581627),(1149,107215268880409),(1150,3449191),(1151,7084252354570109820987),(1152,623997044287575755326850785459),(1153,8965959894120512315530),(1154,74962293218737005958660296),(1155,1103501219409232066),(1156,136903761952962),(1157,9298280542513307254996),(1158,13872528070710124806169),(1159,12953542801),(1160,8634112159971199967296),(1161,911199132516133065542171721776),(1162,9187577558973267247304),(1163,576520133112717354),(1164,11806479192865622065184),(1165,869298094726332576),(1166,56523075042764573104979992),(1167,68457777383735339923533166142359355421),(1168,16040878255),(1169,247607957531442168560718463008),(1170,3689758687942834454562),(1171,7707939644313202640124046998339644),(1172,132505379938498),(1173,1540294300586934294),(1174,1094477526070509718),(1175,122060287877280),(1176,1094477526070542490),(1177,106115422830746),(1178,122060556279968),(1179,1540294300586934342),(1180,14942407690241203339330),(1181,58639802099289691528446086),(1182,133605831188693),(1183,157232310468633),(1184,1094498968359362743),(1185,12617998490),(1186,1666395641519759410),(1187,563016481593032760),(1188,576511335945879578),(1189,576519582350270546),(1190,65288746488181016082055303),(1191,139103993299131),(1192,1099011915513651410),(1193,16980541660),(1194,11806479192865420607517),(1195,111225898316026437949849648),(1196,576524531696099378),(1197,13356005721448725102666),(1198,563012083009585200),(1199,869297544769020057),(1200,3394610777814538125334),(1201,30226503171627699852034082),(1202,1089974476467519658),(1203,1090000867967975594),(1204,3473536),(1205,299613227610234533880162320418),(1206,119310703411353),(1207,8356949515742184425547805761994777),(1208,1558304301117038621),(1209,132507124957392),(1210,601696894284350887331099623488),(1211,8523269556600267137170),(1212,1288061931168702486),(1213,8191327260609185595549),(1214,15772475614),(1215,1396217593001820182),(1216,9187577559523492823249),(1217,74962256325246109491986630),(1218,73449401725068867697614982),(1219,70370891874326),(1220,477437642238345234),(1221,4612231018310575874088),(1222,1094503917638443208),(1223,8781474436235591499927),(1224,1581233),(1225,8781708636061403857066),(1226,70375657111574),(1227,96718788228419618550841369),(1228,133605831155925),(1229,576517383058284569),(1230,576524531696156754),(1231,134700376170642),(1232,576510784042172438),(1233,576529479565672540),(1234,136902151209113),(1235,563012083009781840),(1236,3514711),(1237,70374650331191),(1238,132502896590993),(1239,1974494),(1240,15973343398),(1241,122059280818321),(1242,576493741612089370),(1243,576493191252230170),(1244,576527276448301081),(1245,13208413754460270772294),(1246,1035929081647349934),(1247,1612416767421669479),(1248,1121530463808970968),(1249,316950433269073898224441057306),(1250,9335115454173588635786),(1251,157233854021658),(1252,13208891140419489685574),(1253,104581012674709786758701082),(1254,576527279736946744),(1255,576510785586020422),(1256,8855013684860083372139),(1257,1085498363825406097),(1258,8929102403979289780274),(1259,188021991890966),(1260,133605830647955),(1261,12766687180112852631574),(1262,4722911482201734832153),(1263,1058470172212674698),(1264,869297544165040273),(1265,9187559539076259971256),(1266,157236269916185),(1267,563008783400837149),(1268,1558296054712582203),(1269,8117414157133615882380),(1270,16980345009),(1271,7627097171416228316220263823319101),(1272,1121530461929537689),(1273,74962293205222907937661128),(1274,170428060852274),(1275,9335174019663999287456),(1276,576523980396781594),(1277,4722884447410435088413),(1278,73752592536779443454320793),(1279,7674638256168789745799),(1280,37783396497502685851615297),(1281,104581381591592257146544199),(1282,139104530301141),(1283,3689758687942767345698),(1284,8929287110393790283914),(1285,103366643761299),(1286,183625354707018),(1287,623997044361407791259610415304),(1288,886434588447054839993682411584),(1289,1558304301049856059),(1290,96718788228419618752167965),(1291,549710666226090511218712379526),(1292,2842752),(1293,1085498366912733360),(1294,2629760),(1295,6752314572079763898519),(1296,1139547061341700271),(1297,873796744135131270),(1298,9187564043226314096814),(1299,990910679237533849),(1300,8966135548799832473746),(1301,576529478961553437),(1302,576523980396781597),(1303,1288079524898275357),(1304,96218677297201),(1305,8929066404873044705419),(1306,196819561537634),(1307,16980533461),(1308,66497229585940075653529739),(1309,132502963740842),(1310,1824007881293578267),(1311,186371650371602),(1312,76171182126824894981734459),(1313,1558314197728321565),(1314,586846449922019633124460404881),(1315,30226244885682721344733202),(1316,869292045331791905),(1317,1040432681274695830),(1318,576496490458316832),(1319,7563885732483294199953),(1320,71939609680754869359984774),(1321,122059549286545),(1322,576496490189815840),(1323,1292583676697788442),(1324,601692661014597148005957599258),(1325,6490886100053603915788347133886496),(1326,34155844162801217355481122),(1327,8781690629910171271334),(1328,282280554205729115779860144146),(1329,103366847335741486050590742),(1330,13651113095329869160503),(1331,1085498366040080493),(1332,1558314196654506013),(1333,1878059874660343837),(1334,9335174000970892230833),(1335,11437499272096421175334),(1336,30226503176130749656219666),(1337,9150449853946866901047),(1338,1085489569007378585),(1339,121506505072786),(1340,1053905541636317274),(1341,2535581007851665260734022372622370),(1342,106115422879904),(1343,132504104689824),(1344,103366642786331),(1345,130854837248175),(1346,66498742345056558871937164),(1347,9335169527061367455961),(1348,114852675792886373922201692),(1349,1666456664482406450),(1350,76171477315286115515269330),(1351,1085498367919333552),(1352,8966180598543021744322),(1353,7627107077052457967525339046019156),(1354,183624683593798),(1355,1062978719843737770),(1356,132506654998729),(1357,34457706651298202059554834),(1358,846785445057493776497260380194),(1359,869298093920854161),(1360,222108463186019),(1361,1630361895557636173),(1362,1094505567107211466),(1363,133606435250378),(1364,1071983720075436198),(1365,1139516821147566234),(1366,8929066404872709161106),(1367,846779546028187787),(1368,1058449279075721355),(1369,1558308700170182715),(1370,72845971977061362870517913),(1371,96718677800186443045756969),(1372,1121517817747382456),(1373,13651113095330943262770),(1374,9187523502581048852632),(1375,104575773159861363851673626),(1376,1139547611231699156),(1377,1071985919098724522),(1378,188022394601527),(1379,1080966175620202523),(1380,9187577560622870315190),(1381,563013732679901244),(1382,36287776382994),(1383,14228807835),(1384,1089968428347703360),(1385,13577366650333306880080),(1386,819751900950118534),(1387,75263860361141288231428234),(1388,1139547061408850107),(1389,1139547061408858300),(1390,16174669994),(1391,824256600088977543),(1392,1135043461848514738),(1393,129205167063215),(1394,132502896591014),(1395,132502963740838),(1396,130854434496666),(1397,1116998273120755879),(1398,1071983720075149446),(1399,8966189605742276296870),(1400,126456722677824),(1401,8966189605742343676070),(1402,1139543759182545066),(1403,14832787602),(1404,139103993348271),(1405,76473450493252543043879088),(1406,130307900006575),(1407,1504261105521393734),(1408,1058470169796796554),(1409,1089998668676251814),(1410,626456299680560257235109888134),(1411,1925342),(1412,203417369329699),(1413,9335142478522279706794),(1414,9298158931028374454428),(1415,1139547611231781052),(1416,1071983716652630151),(1417,1058470170803527855),(1418,138553297805468),(1419,1089998115162079377),(1420,116562259886225),(1421,1071953480082710663),(1422,132506923581615),(1423,75264635363083714307678375),(1424,9298280542513844240568),(1425,576510782230208534),(1426,13577348635934797389872),(1427,134705611301043),(1428,65289410557456870878118033),(1429,13651108587333000847410),(1430,16175128777),(1431,9187564045973885362352),(1432,1139532764535791761),(1433,1121528814205984944),(1434,7627097208897392872371151748735037),(1435,9150670557826466250928),(1436,8892330563606056435906),(1437,1558304301117038618),(1438,132503701946543),(1439,136355549880537),(1440,116562394153159),(1441,112163810771143),(1442,6863017556168821358738),(1443,132504104591530),(1444,4722911482202137485337),(1445,4787193422950786419182440184782988),(1446,8966135549899478360242),(1447,1116994972370542650),(1448,1116992773347287094),(1449,136355549880529),(1450,1049465171041706154),(1451,131955691233424),(1452,132507124957359),(1453,1135035757280059467),(1454,15503966383),(1455,1094503367748239538),(1456,139101174431919),(1457,15772401839),(1458,12618662943977101787158),(1459,130857655730351),(1460,129204428857483),(1461,1085489569477165209),(1462,1071986469458690252),(1463,13208386729564038815782),(1464,16175055023),(1465,12323560016520980258896),(1466,196819561537574),(1467,14832787611),(1468,14027415690),(1469,138553901154375),(1470,13872528070710124879897),(1471,74962293218737002804281519),(1472,9335142478522279706799),(1473,76171477315285565692346578),(1474,9150666051479267631279),(1475,247607352773361936419373989912),(1476,1071962825998852256),(1477,9298276032309361516649),(1478,134156727894237),(1479,936845490255011985),(1480,3689592037711775326242),(1481,13355960682153648021546),(1482,9150675058121249792105),(1483,9150639029324163661929),(1484,1630361895557619754),(1485,16174768303),(1486,138554572406913),(1487,4612208486017445404701),(1488,103366643605651),(1489,9298276039463032807607),(1490,139104395952315),(1491,1666395641519816795),(1492,1139547061408899260),(1493,1139547057717436570),(1494,56826413437437686773571754),(1495,34760307036575886029111330),(1496,106115422945455),(1497,9298249016208954138736),(1498,2292182188483658372653995285299218),(1499,75262421249353772643966998),(1500,1089956880120168541),(1501,9150404784419448447030),(1502,106115087212567),(1503,1094477526070108243),(1504,1540294300586934297),(1505,623997044361407791259945992392),(1506,113643749955257346237980728),(1507,1842008533760188443),(1508,102815746990234),(1509,1094478076094898346),(1510,842273747041968275),(1511,1116998271174115361),(1512,130854434496678),(1513,1071957328440713351),(1514,12618117945200270843926),(1515,15053052125886106181698),(1516,136903225057464),(1517,75262532177551381731819654),(1518,12618392664777339355158),(1519,1139547061408465073),(1520,1071985919098495146),(1521,1040432681274720431),(1522,869297544702091415),(1523,563016481593065532),(1524,11437499272096421175318),(1525,1040454121281675399),(1526,103366643802259),(1527,10469466139),(1528,12349341825),(1529,139104395731128),(1530,1035891143395270746),(1531,1071952929722081323),(1532,8707705472689995227281),(1533,102264782405655),(1534,12215058455),(1535,28455182449),(1536,170428060852262),(1537,1288061932712206361),(1538,11806492703664571342873),(1539,1071985919098478762),(1540,222109201014823),(1541,614076294640189578897028169750),(1542,102266796662923),(1543,1035911484024561697),(1544,544971292731113504),(1545,869298093920878737),(1546,130854837149841),(1547,138555110088899),(1548,1099011913835569335),(1549,130306087846033),(1550,123617277192009961460531234),(1551,19940793260981850140194676532354359330),(1552,1558357077675171899),(1553,62481180045575623294736281731837919280),(1554,1914089222441812010),(1555,8597119597583875178641),(1556,136905573728409),(1557,1085498367919128721),(1558,8966176092743833829514),(1559,118761215754333),(1560,8191327252909919543441),(1561,999905780441489553),(1562,133605830836370),(1563,1396207697397170198),(1564,63145347830456800377835441619514777626),(1565,9187573055923462742210),(1566,1071953480082866215),(1567,96768768688167),(1568,93698245062271103771492374),(1569,544757697290689817830759743628),(1570,8191327262807805919377),(1571,534845714274322056791045767302),(1572,7674750854956036858001),(1573,11806492703664504242205),(1574,131953878499355),(1575,139104933011676),(1576,596759038213170141544192540832),(1577,8117540286512967712913),(1578,129204428857510),(1579,9187564038278109216928),(1580,8191313738812502548620),(1581,999920076575678609),(1582,1139547611231649980),(1583,4722884429816101527578),(1584,13872496542763753201720),(1585,9298248970028995584061),(1586,1076487314333581446),(1587,30225580726324427030282267),(1588,9187478462186862674077),(1589,67133518578307852735244229908847984674),(1590,116010960470195),(1591,1085497268340654256),(1592,139104060145821),(1593,1080949679992610849),(1594,136905573802137),(1595,12766227891567956033595),(1596,130857655943345),(1597,76473450493255290010960048),(1598,576519582752784426),(1599,4722884455657577725994),(1600,1085498367919390895),(1601,9187478457788816138385),(1602,101167352037399),(1603,1121515618254209169),(1604,75264524601574820460888221),(1605,7674768868804790558865),(1606,4722884429266077171738),(1607,139101174235281),(1608,7545373322991838050063339166851124),(1609,9150404801458388541468),(1610,13651153631026661253170),(1611,130854434496657),(1612,8855279414832968810608),(1613,15906332826),(1614,22951780374),(1615,15973351590),(1616,247607957531442168561255333920),(1617,15972311079),(1618,4722776342875020197913),(1619,7674750854955567030412),(1620,66498779342142890883367052),(1621,1558314198265192477),(1622,1116992772810219577),(1623,999920077045473433),(1624,9298239962829606625341),(1625,131951865233435),(1626,136904768684089),(1627,1094503367748329685),(1628,806214706070511642),(1629,114852565058373786924490781),(1630,100615380738087),(1631,12214550551),(1632,6936818038314068230282),(1633,130857454854339),(1634,1139532765475348633),(1635,12550643851),(1636,10470252679),(1637,1058470172212813978),(1638,5111783786802234149630074921607306),(1639,534845714274322054591687049350),(1640,73450914385105060206190726),(1641,1824003483247067163),(1642,61149396728644187176718764474444349462),(1643,66498779112442267255906444),(1644,702640711069573179),(1645,8966135534505979953305),(1646,1612355194636263522),(1649,126456320024634),(1651,72539681625894416395173928),(1652,1085498367650799792),(1653,8117418660733243310228),(1654,1062978719844131005),(1655,1121528813870252141),(1656,75264524673637914204905666),(1657,104584701487576381735501857),(1659,11437733490063571353655),(1660,7626800101776549144912080545464376),(1661,65288156192370657376403591),(1662,131956831289415),(1663,56825417187140972361957516),(1664,138550948364315),(1665,4722911480553876947000),(1666,8633913964753821999162),(1668,102258473934875),(1669,1080980472493310064),(1671,4722929496602325114972),(1672,940906974040006873023993561147),(1673,534850550051387489403358281862),(1674,1085498367650832544),(1676,133603750527158),(1677,122607359090854),(1678,1288061931168702489),(1679,16376553667),(1681,138554572284025),(1682,1134992876326101017),(1683,12766281934764289785882),(1684,8191291229612740444313),(1685,85772108693537),(1687,136902151168160),(1688,1540357524116144150),(1689,111225787635561995961163824),(1690,136355549028477),(1691,85771571175457),(1692,648588719045214230),(1693,7158178974346951868550),(1694,1558296054712647739),(1695,102265387196474),(1696,3394610782212584636438),(1697,1974449),(1699,16174817457),(1700,16174686353),(1702,576519582350270490),(1703,85767947296801),(1704,105563586494497),(1705,1135012669683630113),(1707,999917878022512785),(1708,138551418429564),(1709,138555110064257),(1710,13356005721448725102683),(1712,1288079524898250777),(1713,86447346507247450219020379),(1715,103366643802266),(1716,1022419930287661190),(1717,873801142584434822),(1718,73449401725068868234485894),(1720,1094496219781619895),(1721,1094478076094898315),(1722,8892330561403005444129),(1723,103915594268838),(1724,15973441702),(1725,15973351594),(1726,133053860290674),(1727,133057081909362),(1728,58639802162356030840946826),(1732,132506386596049),(1734,1974511),(1736,10201784459),(1737,8929287102146378956914),(1738,9298023770806375309376),(1739,8781690634857772146863),(1742,1974442),(1743,1562779309213696025),(1748,1558308699096301594)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576200 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e8c280c2df0a01 0x1f1404484c10f72 0x211c4288cd50926 0x1cda33dc67b00c2) (w 0x2edc3e047378326 0x1f4c3e480890982 0x80c04787370cf6 0xb742258be500c2)) (q (w 0x162c66681ff039a 0x2344581467b95ae 0xfc445f48d1800e 0xfd40b18cc0917f) (w 0xb5c5ec840f0af6 0x130c45f89090bce 0x73433d858b11a2 0x5c00382030396))) (q (q (w 0x15ee5ed81ff15ae 0x15dc198816b12cd 0x179c16b8bd9081e 0x19ee00389090abe) (w 0xccc3948a5b0255 0x259c6a8832d0fde 0x99c12b82890c1e 0xfc425385830b0e)) (q (w 0x2404030867b05aa 0x80c404897d0b16 0x4456b8be50af6 0x7fc0e68bdb0142) (w 0x2b92008cad7135e 0x80c008808902de 0x1e9c55d87a28257 0xcb655d87028513)))) (q (q (q (w 0x129e14480d10e0e 0x129c38080d10f41 0x1842b28987118a 0x15ee4ca86c4894f) (w 0x19ee4448b730f91 0x72c00880030145 0x159c28c84a68147 0x6dc2c58a1f0982)) (q (w 0x2d8c0b7808f039a 0x22400882030bae 0x226448041cb97ca 0x440b7812b03fe) (w 0x4412c88808257 0x285a253c0890256 0x2cc403481cb021a 0x129c2eb862b155e))) (q (q (w 0x2240958c29078e 0x2c00182030146 0x8d2034c1ff0022 0x5a40c640a382ea) (w 0x5d60cd8a548257 0xe60018039004d 0x72e044816f15b9 0x175c47281431641)) (q (w 0x72e0e58089039a 0x8220ffc171152d 0x22211ac08f1972 0x30ec30e44a78346) (w 0x8e41e385608acf 0x50c26089b08baf 0x4a40d382b28c57 0x222633687908fdf))))) (q (q (q (q (w 0xba617482ed09a1 0x3e2468c9090ac1 0x4a464748e58196 0x2546a049af9ab6) (w 0x5b60b687d2942f 0x22b211ac235130d 0x24044de487f90fe 0x8dc5d848ad846e)) (q (w 0x1a6034820c9203 0x83600c80171259 0x24b65e6817b1741 0x250250fc17b1261) (w 0x296e00786450586 0x17d250fca1f0bc1 0x287c4ec8921087e 0x734002892d041e))) (q (q (w 0x17d63f18886887f 0x1dc23f1c11514a9 0x1ddc3ba877b1656 0x1dd431b877a925b) (w 0x81a31bc0610eee 0x34dc35d406980d2 0xd9616a8364952f 0x182557c52f0a19)) (q (w 0x12f457941af835e 0x26be4d780609577 0x23d256bc10f1a39 0x47c52748f58b22) (w 0x159e3368566949f 0x3542426c0051099 0xf8c41a4a499492 0x2b9657e81fe906b)))) (q (q (q (w 0x166a4f9c2d113e5 0x163442c459b9986 0x174e09785d290b3 0x29b2579c4b915f5) (w 0x163c6874a6d8302 0x2bf615d8bae95f7 0x249a289c5131699 0x18460549278b1a)) (q (w 0xf0609783c09607 0x308a051cab10145 0x348c3ac4ab18b26 0x2d362c98d028eb3) (w 0x2ca0abc58d02ad 0x19b467840b38b22 0x19b62c789c28b23 0x2912204c1a30811))) (q (q (w 0x45c02a49c3822e 0x45e2a0875880ab 0x72232dc09d0cb5 0xa7c4e389f504ea) (w 0x9d630788070bee 0x21fa3acc42d086d 0x1634367487f8352 0x164c3644a458252)) (q (w 0x138c2c34b738d9a 0x49c36086af0d62 0x1b32271c1290242 0x138c522c129148a) (w 0x2ebe5b380889743 0x1636367858d0d99 0x138c5b984bb10fd 0x138e0948ba10d6a)))))) (q (q (q (q (q (w 0x138c2c6889316e5 0x26bc25d88e68b1b 0x138c044858d1826 0x1ad60bd8d9c8b1b) (w 0x162443fc1a11711 0x138c2c683a1135f 0x2fbc68443a18112 0x16360c884c289c7)) (q (w 0xe8411b8b610111 0x8dc5f88d5916c3 0x15445b9c58f0742 0x15461d0823717e2) (w 0x2e86385858f0e09 0x8d25d8cd2f0741 0x1ac436780cf04e6 0x4340948121046e))) (q (q (w 0x1ae41d085511762 0x2222a8cbb10252 0x15440348bb18286 0x22b211bc3a1046e) (w 0x8dc2a883a11202 0x15466a3823796c2 0x177c0bd8add046d 0x8de04483a10aa2)) (q (w 0x2be46168c0d15c1 0x2c745c2816715ca 0x24c3a343a18846 0x235413145518dbe) (w 0x349a2efc58913be 0xa408048ad9a02 0x3ea071c0e701c6 0x8b43b4490199d6)))) (q (q (q (w 0x325c0444add8db2 0x2d860b38c2c963b 0x121a5b3c58916cd 0xcf62c4833d0666) (w 0x2d625dbc589180d 0x3443794b598b12 0x2f6e4c882b0979b 0x2cea5adcb5b0f55)) (q (w 0x76c0e44be5820a 0x29ce539873e980f 0x1d3c3bc821d0f99 0x303606c862e9817) (w 0xc5a611c211018d 0x62c014848b0666 0x246e13f891a8667 0x23d21c8c3910a7d))) (q (q (w 0x30ee3d48c2d843a 0x323e04481a30d9d 0x28ea65cc1a316d1 0x2322241cc6f0906) (w 0x9e43b548c98b12 0x3ea44dc89b0dea 0x78c09c40e381c6 0x121c1978b6c98df)) (q (w 0x330620a8589082e 0x109c28181b710cd 0x1f4a666c4f30832 0x2743a54bb99772) (w 0x337e25f808899ab 0xe9c1d282df19a9 0x554414859e874b 0x93a66ac2a1053e))))) (q (q (q (q (w 0x57448b4ce18ba6 0x31a41ab8c8299cb 0x33c628c8afa99d7 0xfd41958935120d) (w 0x234e0e088d2920f 0x30a267ac1b70e79 0x106423f4d038472 0x1fd41a384350616)) (q (w 0x68c0294d07905e 0x1dbc4248b190042 0xfd408888651aa2 0x2c646244d0987da) (w 0x1bec0d183ed1092 0x21946a84c4987ea 0x31261fa8d091892 0xfd46248865152d))) (q (q (w 0x336435d4c498112 0x364365806118be 0x1df266cc6b70d72 0x1843bc877512ae) (w 0x162c260872c92af 0xfb41f882d70802 0x2fc2396c46313da 0xd9c2bf894b0aaa)) (q (w 0x1e0c3ca878d0e5a 0xfb41ed846305ae 0x61458789ed07e2 0x2644030472d8302) (w 0x343644185c91a13 0x27b41ed831107a6 0x98c3b14d0f86ce 0x27e268bc0cb01a6)))) (q (q (q (w 0x343c3818d171a12 0xf6c0c083f502f2 0x6843974d0f93da 0xd4c33f4d1780c2) (w 0x2b5c36f89a50ee2 0x1554034467f8dfa 0x19fc3ae857f12ca 0x201c3fa84370276)) (q (w 0x66c68b858712d2 0x614587844b02f2 0x1e8420d83f50302 0x27b468787a30e5a) (w 0x2c3c25386ca8cff 0x19fe33f8181030a 0x118c2138af90111 0x19fc4b382c11092))) (q (q (w 0x6040c28b0f02f2 0x259c3e2467f93da 0xf5a396c30b0622 0x5e40c2872d1a1a) (w 0x1c1c3d383db01a6 0x61458789ed07ea 0x1f8c374472d8302 0x158410887510bae)) (q (w 0x25924b3c77b00c2 0x2bd24b3c96703da 0x1cb43b38967046e 0x2c3c38381790336) (w 0x19fc1fa8181030a 0x84405b472d93da 0x9ac33f819b0ac2 0x1d042598770816f))))))) (q (q (q (q (q (q (w 0x1842ad8519016e 0x1cf205bc9ed0cfe 0x1bf437983670382 0x14644f683f5016e) (w 0x2de030867f0ab6 0xd9c3688a49142d 0x27b41fa83db0dfa 0x12ce33f80b70bae)) (q (w 0x1dc24b3c3db13f5 0x12cc4b386df0fc6 0x2dc2eb85610422 0x19fc0cd899100c2) (w 0x17d205bc9ed0e5a 0x454065877100c2 0x1d7436f877104c6 0x175c0c081790336))) (q (q (w 0x19fc2b08211046e 0x251445d87568967 0x18e430788b90546 0x292406883d50c7e) (w 0x5e40cd84b306ce 0x156c28c83f507b6 0x1842eb818113da 0x19fc2b08211046e)) (q (w 0x97c1b384ca8967 0x12cc37a86fd04c6 0x14641fa83db02f2 0x6044f6867f0ab6) (w 0x132e57a86f48967 0x34408887df07a9 0x26443ab45f587b6 0xd9c536819b0bea)))) (q (q (q (w 0xfd40c28b0f0996 0x12cc0c0817913da 0x132e33f8cb51a12 0x12cc2658af50eb9) (w 0x2c3c0bc872d016e 0x26ea05bc181030a 0x2b4a259c2df0836 0x84403344cb8926)) (q (w 0xd4c3b880610546 0x84029819b143a 0xfd43c188490d82 0xff420083ff07da) (w 0x1c4306405380c2 0x10041ff804c80cf 0x29540478c2280e3 0x1841fe8401130e))) (q (q (w 0xfd454b80d10336 0x1c435d807100a6 0x17d603883f50d62 0x31c04788111121) (w 0x14c03083fd0802 0x18361fa8071152e 0x18e666c882b047d 0x8e44338b5f11e1)) (q (w 0x5fc41381670c72 0x2d40298589032a 0xfb41fa808d00da 0x1624044819502f6) (w 0x1d0450a873e811b 0x4ec1008c010de6 0x181c64f821100c2 0x22442e385c30b52))))) (q (q (q (q (w 0x19c04680c3011e 0x10041f685890c1a 0x1c454b805307fa 0x222033c5f507ea) (w 0x16242fa8067117a 0x181c50a86b080cf 0x1c610883f50b62 0x23606880d90de9)) (q (w 0x212205ac76f1091 0x17cc100c3f50df6 0x17ce3ad88488b87 0x8042f981110b85) (w 0x1aea2e1c061016a 0xfd454b806100e2 0x8442e180210d72 0x8435c407180ce))) (q (q (w 0x1ada2e1c0670be6 0x18f4047809d0bfe 0x25222f9c3d712c2 0x1ac413585f3140e) (w 0x1841ed86c30d66 0xb9c1fa805301b2 0x17ce2e180670042 0x34622fac9f90cb9)) (q (w 0x27e44248795046a 0x80413580d907b6 0x1c402980610be6 0x8435d40718b86) (w 0x1c60338071016a 0x8405a81110401 0x333a2e1c3f5152e 0x17d452d8ac1047e)))) (q (q (q (w 0x38414382610ca2 0x2124162800b001a 0xfb41fa83db003a 0x1c403083fd0802) (w 0x80406880670b86 0x17bc424405380a6 0x215c007405380a6 0x1c402982cb003e)) (q (w 0x18ea2f9c0670b86 0x2945e58ba915b2 0xc1c1fe80c10ac2 0x240b4828714ee) (w 0xfc420082cb003e 0x170c038805307ea 0x21c4044401f80ce 0x170c03882870b12))) (q (q (w 0x222c11f40a580ce 0x5a400f80a515ea 0x170c03883fd0be6 0x7e0338053060e) (w 0x1d72029c8650111 0x14a033cbef011a 0x7e00f80538802 0x14c6a880610a85)) (q (w 0x1c1a038c3f5003e 0x295c08540a59646 0x252c12587028183 0xd9c06080cb01a2) (w 0x1841ed8071014a 0xfd400f80531aa2 0x1ba451686d080e3 0xfd41ed8071012a)))))) (q (q (q (q (q (w 0x1c60298061003e 0x261c0658ae900cd 0x1b7c04a872f014b 0x3544030858900e2) (w 0x1c61fa801f00a6 0x5ac05f83330319 0xa1c2c484a90496 0x254340882c817f)) (q (w 0x25042898ac110be 0xb0c005800d0dba 0x30603082c5000e 0x184052c0a50111) (w 0x144c0e68bfd1aa2 0x1c414383f50b12 0x2920b4c01f00a6 0x35cc481424b97fa))) (q (q (w 0x1624121824b1756 0x92e1438d5100c2 0x181412584631115 0x21241fe83f502d2) (w 0x14c14380bf0182 0x2fe03883ed003e 0x183c36d8a150da1 0x261c2c3809517f6)) (q (w 0x2122060cd5100c2 0x14c060416988c6 0xfd405f8067003e 0x59c198848a8183) (w 0x141c10489bd1b22 0x12a4587857f0486 0xe401142438846 0x19f419884670006)))) (q (q (q (w 0x90c42488b50302 0x12a466087fd0846 0x1a0420083ff0b12 0x1c41fe821110e6) (w 0x8e0608053003e 0x1b7c36889710dc9 0x261c40680950c7a 0xf6c05f80670046)) (q (w 0x7c0298d5100c2 0x21bc044401f87ea 0xe610882348047 0x14e0308a191149) (w 0x1c63d08cdd0f51 0x162405fc8e70111 0x90e0888c928183 0x8ba125c1110edd))) (q (q (w 0x92c37d43339632 0x5fc0c2870c8497 0x7c06085830a87 0x3061ad822e803f) (w 0x170e4c3809d0d6d 0x23a22f9c5190ff5 0x171441b8be90592 0x34aa164c5c70b52)) (q (w 0x26722fac5350de2 0x86c3b845ff883a 0x1134362460d8dbe 0xe4e1c987468c73) (w 0x342a31dc3670cb5 0x12441a4833709a2 0xcce19986e6866f 0x19460388bf50f45))))) (q (q (q (q (w 0x14ec4a9465b8f4e 0x25643e2467d85a6 0x2df436f467f922e 0x1bc603087710f52) (w 0x1cb66a880c1152d 0xb8a3efc19b0e19 0x1564578420d841a 0x238c23b47e385b2)) (q (w 0x1dc43bb831112d2 0xccc364482b80c2 0x141c2ef43338f22 0xf2436f45df84be) (w 0xa2430988870f42 0xa2611b87830ee2 0xbfc0fe84450b19 0x24242078bd905ea))) (q (q (w 0x275400f858b0c26 0x16b40db84290512 0x231411b8061101a 0x146445f82370aca) (w 0x12bc0c2894f12a6 0x5fc12f82630196 0x1eea144c2870b06 0xbd63d287c31656)) (q (w 0x19fa06dc06101b5 0x1cf4378836d159a 0x13445ab8b951662 0x1e2c06d88990326) (w 0x25a433287e70b56 0x8dc0308565108e 0x124428c88bf048a 0x19f40bf825f036e)))) (q (q (q (w 0xa1c2c184af129e 0x103c1a4853b059e 0x7c4a9828911c2 0x1c0a5806881b7) (w 0x28220a5c9090aae 0x22fc254816b0146 0x2dc09540a3850e 0x22fc00580291212)) (q (w 0x58c13180e1050e 0x2b6c2c584c317da 0x36c1fa8287003e 0x272c32d40298146) (w 0x1594423888311fa 0x64c0c88bad163e 0xf6c030858b0986 0x6140bf82630196))) (q (q (w 0x36c05180290aee 0xa611b801f050e 0xd9c4fc8a810e79 0x1841ed82870147) (w 0x38606d8519046e 0x209c13180cb13f1 0x1841ed828701c2 0x130439c80db046e)) (q (w 0x1cbc014801f0b16 0xa400f858b0982 0x21244948b2e8053 0x28c3ca40e187da) (w 0x52c05b80e10f06 0x199c26e851916e2 0xf6c0148ba9095e 0x8dc030801f01b6)))))))) (q (q (q (q (q (q (q (w 0x2712014c287117e 0x35cc2f0843f02fe 0xa1c014858b1796 0x8dc37b4029803e) (w 0x2de110822d0de6 0x1b3206dc58911cd 0x1e6408a86eb1662 0x16c0ef8a6081c3)) (q (w 0x183c076829f0542 0x2dc368405b8b82 0x4ae1758618816f 0x98a0a5c4f30fad) (w 0x29fc36441df919a 0x290a144ca2b0b1e 0x49c35780d11b3e 0xa2611b86b70512))) (q (q (w 0x20f40448b470d91 0x20d413980d302ba 0xa261f182890d72 0x1841f180d31a99) (w 0xc9c23b42898512 0x54421b431d863a 0x106c3b0415182b6 0x12f4577436d8ec6)) (q (w 0xa6431c8ab0888b 0x1a3c34d87ed16ba 0x1b3c2d886070cea 0x1af435986cd195a) (w 0x1afc53a44c38d86 0x14ee35d81130d5e 0xfd41ed82e70985 0x18404486bf109e)))) (q (q (q (w 0x1aec54b853b0d92 0x15de25b85968987 0x2dfa2c6c01d19f5 0x124c3e045978976) (w 0x2d322e0c47b18fe 0xe1c06145e1845a 0x184e44386e4870f 0x10ac3cf8ba70f65)) (q (w 0x325436746398862 0x1f12333c6c10d9a 0x1ef43e887d31a66 0x1ea45e086ea8cfb) (w 0x1cbe08986ea8cff 0x2f642af839905ad 0x313444386e68f17 0x209e4d483a68faf))) (q (q (w 0x1f7647a87dd0fc1 0x20b63768d01127d 0x264a1c3c38d070d 0x1624037884d02e2) (w 0xe363358423039a 0x1a3642081110d19 0x20d62b88ab70ab9 0x2a246ae8aa307d1)) (q (w 0x2aec22187030832 0xecc1d7844b0e02 0x1bfc3f8854d178a 0x110e42387e70df2) (w 0xe7c30c86430ffd 0xd7c56283b30a8a 0x146429385250a22 0x21440fc813b0886))))) (q (q (q (q (w 0x21a430785f70fce 0x1842b28587108e 0x1be437786ff0dee 0x19944fa81b7013a) (w 0x17dc4b485ab0aca 0x2cc2221c0610b0e 0x4141eb4545803e 0xb7c66f8d068fff)) (q (w 0x1c0c4a88701089a 0x25a444187ff0622 0xa4c0308bcf0aca 0x1c0a3ffc70507b6) (w 0x156c4a8844b134e 0xe541c487ff122a 0x26cc20a8b0d0692 0x15146a9810d18b6))) (q (q (w 0xd4c69b8d510df6 0x1ffe1498d750e0a 0x14943f8837f0add 0x181c14e8c1d0c32) (w 0x134c22b85b10d36 0x324a292c5b10cea 0x293229bc2110a6e 0x1524348456f9136)) (q (w 0x1bca348c2250456 0x226c37b8237042e 0x85e2b186ef0dfe 0x116439981dd18d5) (w 0x146c2c9854d178a 0x85c122827c907b 0x180c41e869103c6 0x22e424c86190c02)))) (q (q (q (w 0x2f9c0ab86750d36 0x1bbc37f85b1108e 0x146c57d85930df2 0x10741b1899c842f) (w 0x78c39985a70c9e 0x1bbc37f8be702ae 0x146c57d85930df2 0x164c2a7854b02b6)) (q (w 0x164c3fc851b0ff6 0x49c15541e38e12 0x8440cd82950dee 0xbbc368854d09ae) (w 0x99c2c983b908ae 0x9f41d7821684fb 0x16c45f386750d1e 0x1c2428d859303c6))) (q (q (w 0x85e09286b083c7 0x1bf41ee83e10c31 0x280422b8459183a 0x1be437786ff0ada) (w 0xb644c18a0284fb 0x2db418582d1139e 0xd9c4ce8419090e 0x18f426285890dfa)) (q (w 0xaae3848593101a 0x89437e83dd0e65 0x10441d689470a96 0x15c438184910556) (w 0x1be4377827d1596 0x1a6c34783db0ac6 0x78c10b85930b62 0x2a8210bc7090a36)))))) (q (q (q (q (q (w 0xeac4ce893905be 0xf8423e83671256 0x8dc37986fd013a 0x1be437f82170dee) (w 0x20344d481e30a36 0x251a0f1c7090b26 0x78c05b86d1076e 0x8744fa41e38e12)) (q (w 0x9f60c48488842f 0xa2636082890d61 0x209432685210bfd 0x365a155c3110b46) (w 0x68457143b98982 0x4cc5cc871a890f 0x1a2c64845ff825e 0x23ac32184f70c07))) (q (q (w 0x238c249827108f2 0x2b2c2c385af17fe 0x190c301427184da 0x26d408181f689ef) (w 0x183c10981b911ea 0x180e13685870bee 0x86419282f10fe5 0x16ac40f895d09a6)) (q (w 0xe0c2c3860f17fe 0x124c059826d1596 0x20cc23a834685e3 0xc946698502864b) (w 0x1e5c390861905da 0x1724462880d0f6a 0x2b2c1c184c51a6a 0x1da424980b304da)))) (q (q (q (w 0x2a8c20d845a864b 0x238c2678325058e 0x13dc32180b317fe 0x1da42628d350926) (w 0x1ed40ce87210272 0x116e5eb89a6864b 0x13dc0e088e9064a 0x1c8417882710c86)) (q (w 0x161c2d787b50f2e 0x2b2c1c184c51a6a 0x1f1c24980b304da 0x131469a86030ed2) (w 0x71c12942718ed2 0xfc62c41c784aa 0xfd400f84131632 0xc9608f86ca84ab))) (q (q (w 0x11d63ca8ceb0d95 0x2cea267c7df12b9 0x19343008a3d07ba 0x1e4c38f82df083e) (w 0x258c4e746038f66 0x133c1a5834d0c06 0xc4448b8d5d02ba 0x124c3d987930e3e)) (q (w 0x25a4471880d0c7a 0x180e3e987cb02da 0x1e5e1ee83611295 0x26523f9c99718cd) (w 0xc945dc47f9812a 0x21366288412907b 0x35c4c3805f07b1 0x197a02fc80d0c7a))))) (q (q (q (q (w 0x15260ad82f30a92 0x72232fcb630e71 0x2c40fb81e70492 0x201c2de85f7138e) (w 0x1d4404e80350f26 0xc9c24e41e7876e 0x261c12481f6893b 0x16f62c385f70126)) (q (w 0x1dea42bc4bb13a5 0x2c2c0b642a18542 0x261c3e5806116e6 0xd4065858b0976) (w 0x21c639c816f011e 0x1843bd8a311139 0x98c11b820304ce 0x1ce40b78a3304ca))) (q (q (w 0x24ea0b7c03510e2 0x5bc32e806f0f2a 0x19766b086e882df 0x5be39c816302dd) (w 0x359a438c90f0d95 0x261c0658739050e 0xd44388061011e 0x1d4405086e890e7)) (q (w 0x1ce2452c21d045a 0x560b7801517a2 0x1f4c24989170f4d 0x4413248bb8f8a) (w 0xc45d815d155a 0x1844c380cb000a 0x197c0b7808f10e2 0x12ec3e58873006a)))) (q (q (q (w 0x2f5a008c739002a 0x269c50086430702 0x2e5440c88a5022e 0x124c00887d10cfa) (w 0x5425d84c10f96 0x181c33a88730fa6 0x21c4030877b0b62 0x1c7c32f87c502de)) (q (w 0xd439c87b30f26 0x5605e81948023 0x33c13987390982 0x9cc00a8738817b) (w 0x1f4c0b68707019e 0x114422d40158ece 0x7841f288c30b4a 0x1a6c02e8acb11ee))) (q (q (w 0x26d44c387c50f96 0x5425f84bb0b62 0x1e4c38f80bd0f7a 0x5b408687390f66) (w 0x1c1c06787d304e6 0x237456840158ece 0x54086819b0e72 0xa8200ac7670fa6)) (q (w 0x2e2205ec19b0352 0x1ce20b7c739002a 0xc9412a40bd817a 0xa457a42738f2a) (w 0x9cc45182a182c6 0x9ce13387390d96 0x11462c4886f0e71 0xda61b4809b13b5))))))) (q (q (q (q (q (q (w 0x30ac386849119c9 0x11443e286030356 0x1e9c2c487390d96 0x1692228c01f02da) (w 0x2bfc095831100be 0x197a095c969105e 0x794526445b88a2 0x180e3218c1d1596)) (q (w 0x12ec32fc4510b15 0x2d7439c48718e72 0x328c21c487388a2 0x561928014914b) (w 0x1e54424884f18c5 0x1c1c13c8d929177 0xf1c45d84110236 0x2954133821b0dd2))) (q (q (w 0x304403087d1113a 0x2b4422880350526 0x61639c819b030a 0x33a245fc8650e71) (w 0x273408b844b0976 0x23c64cd86e891c3 0xeb447087d10cd2 0x84415888730f7a)) (q (w 0x23860b687390566 0x1f2c25d8a7f02dd 0x10441ed884f11ee 0x5b42d8869b11c2) (w 0xac413388bf0fa6 0x114439c87951afa 0xf7a0b7c1850f8a 0x29341bb821d0432)))) (q (q (q (w 0x22ec16b88290ae6 0x1c7c208892f07b6 0x114401a87950f66 0x16c434d86070ef6) (w 0x321c365418580c2 0x21cc3ca84cb172a 0x25c5b243df8692 0xefc54e88bf8dd2)) (q (w 0xf7c3e5892906ee 0x1e4c38f8185075a 0x1f1443987bd0f2a 0x20344d485b10cea) (w 0x1e9a0c2c16f00c2 0x1e5449483bf117e 0x114420883ad10e6 0x2e5434089cc87bf))) (q (q (w 0x21cc1de83bf0fa2 0x1b2a45fc3ad00c2 0xf7c3e588bf1632 0x6143e988490822) (w 0x26a40f684510f2a 0x6160b78061101a 0x203c3b382671501 0x131c10d8c03180a)) (q (w 0x49438386e90126 0x201c2d88607023e 0x1dec0c286cb0b0e 0x299a0c2c16f00c2) (w 0x22ec3e98575017a 0xd43ca83db1092 0x18439c84bb08a2 0x316c36540bd8526))))) (q (q (q (q (w 0x181c34d80bd0f2a 0x114414980610b62 0x103c1d688f1030a 0x16c4303869b017a) (w 0x1ef4228829300c2 0x104a05ec18510e6 0x5fc51d43df9afa 0x2f43bd81a909da)) (q (w 0x2f60c287390976 0x32ec3bd81270cb9 0x1aac2d885ad0d36 0x1c1c3e9816d0f4e) (w 0x103c4bd83db1092 0x1f142288795082a 0x131e05e87cb030a 0x99c3bd8c130d95))) (q (q (w 0x16c434d88f71976 0x213c3e9816d0e0e 0x1e541ed88490816 0x2f43e587c50e72) (w 0x86c02c40bd898e 0x1b2c09286e90126 0x161c30385b9100e 0x5bc030877b0b62)) (q (w 0x131c1d680bd0826 0xd43d987930e3e 0x1f4205ec18508a2 0x1c1c08f847503ce) (w 0x293413987d312aa 0xd44d986e90436 0x161c05e81ed08a2 0x32ba092c5b10c0e)))) (q (q (q (w 0x494365416f87ea 0x6a423282a6824b 0x355c36541858976 0x8845a683ad03cf) (w 0x2f443987bd08a2 0x34a2153c1250ef6 0x79c3bd4465824e 0x79e22880bd024a)) (q (w 0x6143e582a70fa1 0x1194374873910e6 0x2f416881250ef6 0x79a153c79508a2) (w 0x2f416882a71212 0xf6c15241e78f2a 0x269c17e8b94854b 0x6143e581e70692))) (q (q (w 0x1f1443987390fa6 0x616092877b017a 0x2f40f3c3570d95 0x1c1c6b087a6854f) (w 0xb4423286e907ea 0xf7a23ac79508a2 0x1144092877b054e 0x1dec0c282a708ea)) (q (w 0x2f42c38807024a 0x358453585c4824b 0x12ec0d488b2830b 0x27dc3e885930f96) (w 0x114439c8795082a 0x2d920b6c16d00c2 0x171c2078851075a 0x21cc0c28d6107b6)))))) (q (q (q (q (q (w 0x24c09087070f8a 0x114416884650dd2 0x1840b687a70f2a 0x2f609280bd03ce) (w 0x109c39c8ae50029 0x116c05e401590e6 0x25b44b786e8817b 0x114401a8795075a)) (q (w 0x2f43a882370ef6 0x1f442f086e8824b 0x1ef43ca890912da 0x1d4411b877b10e6) (w 0x9420b6c3ad017a 0x1d9c45180d300b6 0x1dec22880350f66 0x8dc03085870b5e))) (q (q (w 0x16e38380bd0ea2 0x1b2c58c83bd0bcd 0x61626288730f2a 0x1ba411682731499) (w 0x6143e886cb0a8a 0x11443bd80350f2a 0x2f43a8823700c2 0x6146bf87ca830b)) (q (w 0x1e9c014805a830b 0x114420783db07ea 0x61605e8751030a 0x15140d4c7f90dd1) (w 0x8dc03087950d96 0x21cc3de80bd0ea2 0x1ba20c2c185075a 0x45c11686cb18b6)))) (q (q (q (w 0x1dec22887950fa2 0x8dc43983ad030a 0x2b2a0f3c0bd0ea2 0xa5434588f70a52) (w 0xd43d9871f0c06 0x6143e9877b08a2 0x8dc03085b10d36 0xb72139c0bd0ea2)) (q (w 0x8a413984d30896 0x19d43bd82110446 0x1d4411b80610b62 0x6143e98493017a) (w 0xc9438342298a82 0xf1c374822912aa 0x5430387c503ce 0x114401a87cb0b62))) (q (q (w 0x1d4411b877b00c2 0x560c287d3017a 0x1e5452a819b0c45 0x1dec0308451006a) (w 0x2f43a884bb046e 0x15d20f3c3bd0e72 0xa542768491107a 0x6143e9877b0336)) (q (w 0x1842d8869b03ce 0x1d4439c84bb046e 0x11442098015017a 0x37c01e8c428453) (w 0x446c087070012 0x22743b3826704f2 0x79c108822911ba 0x1e5448483bd078e))))) (q (q (q (q (w 0x1dec03080350e72 0x1f4c05e8751046e 0x11442098015030a 0x1c1c13c89268023) (w 0x1ba4482811b0922 0x1a6c092896f05a2 0x8dc3bd8873006a 0x6143e980bd0ea2)) (q (w 0x104c00a84bb075a 0x443e8873908a2 0x1d4411b80610b62 0xb4445d4011817a) (w 0x1f442d8889d024a 0x1dec0308451006a 0x66c05e8751046e 0x4439c84bb0d0e))) (q (q (w 0x22ec44e40158f2a 0x1a1c0cd80150786 0xd439c87950976 0x8dc3bd806108a2) (w 0x5600880bd0ea2 0x23dc02d81ff0f89 0xcec34d88bb0f4e 0x5b42d882d107e6)) (q (w 0x441ed80150f96 0x18443984270e72 0x2f43a882370ef6 0x1b2a008c1850fa6) (w 0x443e5816d06a2 0xd3c4b681a8802b 0x1e541d68011002a 0x8dc03088730f7a)))) (q (q (q (w 0x244a008c0bd0ea2 0x2b943e2867d0926 0x237452a87670422 0x109c22880350e72) (w 0x440c287d30ef6 0x21c43e585b10cea 0x1d4411b806110e6 0x32ec3834015817a)) (q (w 0x103c20a83db023e 0x440c287d308a2 0x1b2c03085b10d36 0x8dc3bd88710f96) (w 0x12fc3e280bd0ea2 0x32ea01ec7390cbe 0x113c383861907ce 0x2c644d383771002))) (q (q (w 0x1f14301803d0692 0x197c0ce84bf0d96 0x1f2c2d8869b002a 0x6143e9801110e2) (w 0x1d4411b80610ef6 0xd443987bd017a 0x1ecc3ca873908a2 0x26c2008c71f0f26)) (q (w 0x18ac39440158286 0x34c37b4035846e 0x1d1c1d68b48807b 0x188457f405b846e) (w 0x313c0b4888a817b 0x5a61fa8410824b 0x3ae13680eb11e9 0x33520b6c8d90111))))))))) (q (q (q (q (q (q (q (q (w 0x16c4307869b0b32 0x106c6ae41858b0e 0x143c2f886048353 0x79e11b81250a5e) (w 0x42114cb470111 0x7c2c54273888a 0x31745bb8aae854f 0xc96093824085bb)) (q (w 0x24840b1893305ba 0xa0c15882ad046e 0x2c4a141c1a11506 0x2bd216ec2c50582) (w 0x22411b828302c6 0x1b7c1db87a88507 0xeae1d483ab06ce 0x2dac15488491569))) (q (q (w 0x1d542c7874e8553 0x1bb21efc061046e 0x2e8408784250b1e 0x102c14181e6888b) (w 0x79e2978c5d1a3e 0x42205cae10021 0xc9415644518a2e 0x116e03082370562)) (q (w 0xd7c20c84fb08a1 0x11d6661878888cb 0x131e3b2858f0ed5 0x11a2269c42317c1) (w 0x6f412844ed8846 0x9045f8426f84de 0x209a120c061046e 0x2a4400844fb86be)))) (q (q (q (w 0x163e00f897c8a53 0x18404481a108b5 0x79e03081e708b7 0x27444882c90d71) (w 0x2340088129021a 0x48411b81e71702 0x1840448d090562 0x342415881290d6e)) (q (w 0x300a046c061046e 0x1d7436f80670592 0x8dc3a386fd0aa2 0x79c5c0801100c2) (w 0x23411b88650342 0x224118845b134a 0x33c384408d80c2 0x184146808c83cf))) (q (q (w 0x1845228240811b 0x49c43f4231811a 0x356c25d80610462 0x182118c089011a) (w 0x30fc3f442298452 0x2e8422284c7019e 0x84404e865704fe 0x22415982b10cd2)) (q (w 0x8a41ef823100c2 0x4a45ce4231811a 0x8a403082310253 0x18404481a1011a) (w 0x2332114c17b0343 0x18411481a10252 0x2044030c1af011a 0x1842c3408d938e))))) (q (q (q (q (w 0x161c2fb8c408253 0x22740cd809d00c2 0x6dc3a9826700c2 0x686498826304ca) (w 0x1df40d08285179d 0x686131827f04c6 0x6840eb81411aed 0x1a5a0d7c263000a)) (q (w 0x1f320d7c1af1416 0x25a447181a91046 0x2cac3df41d780c2 0x211c45c81a10022) (w 0x1f1c3d48061036e 0x8a40c481fe8453 0x6260d781a1084e 0x75c0d484bb0f99))) (q (q (w 0x6be030896911c6 0x1f540d78ae50f8d 0x4421388810f52 0x9940c481a10f7e) (w 0x68625f8ae88313 0x22720d7c1d10021 0x1d943bc881318e6 0x20c43b841d180c2)) (q (w 0x2a5c3b785450efe 0x75e03086f71aa2 0x20dc44180f106a5 0x442d885c90d36) (w 0x2a5c3b785450efe 0x75c03086f71aa2 0x22425f8c9683af 0x17244418a430eee)))) (q (q (q (w 0x15143ab8d5306a6 0x354437b876f03ae 0x2e320ffc061152e 0xd2420b83db19e2) (w 0x245c20c815d099e 0x25a447184931aba 0x28d4380422980c2 0x156c20c84230896)) (q (w 0x8c61e38d031592 0xcbc44d88790111 0xf6c1fd85730676 0x14642988b19082e) (w 0x1a6c11487030462 0x1ffc42385b111fa 0x1bec2a28d5306a6 0xf1c0ff811118e6))) (q (q (w 0x1840868a971aa2 0x8c608887fe83ff 0xe3c06480a1047d 0x7fc62d8b0d072e) (w 0x74086824b0a8a 0x13211fcd51152e 0x1bca026c3ff003a 0x44463982430886)) (q (w 0x15146a981ff179e 0x16246a88a970496 0xd1c1d98a068483 0x1d045788a691356) (w 0x90437b87130ee6 0x25a441781ff179e 0x15146a985c91106 0x1846a88a970496)))))) (q (q (q (q (q (w 0x1444575801a8487 0x90c0508013070e 0xd4c0ff810d05c2 0x4e6a88a97003a) (w 0x44463982290e05 0x290c3bb401b821a 0x1724441801b0dee 0x92c1a985451aa6)) (q (w 0x6e0308d51152e 0x90c00980a10609 0xd5c5bc801b154e 0x13420b83491632) (w 0xd4c346801d047e 0x4346a88a970496 0xd0465184d68027 0xf8c22688ab07ae))) (q (q (w 0x1de43ba8af101a2 0x7fc5e782410dee 0x19d442388fd0b12 0x354c2e488830b62) (w 0x354454b824b0a8a 0x5cc044404d80c2 0x8fc2a1848a847f 0x283211fc01b0b12)) (q (w 0xf8c20b87010692 0x212c03383d707b6 0x13411f830b0062 0x25a42e4882f1106) (w 0x92c1a985451aa6 0x6c0868d51152e 0x2d4c2cd423f80c2 0x1562121cb6d1836)))) (q (q (q (w 0x108c12182d105c6 0x7fc2c4801b047e 0x8fe001810d152e 0x17244418be510e9) (w 0x5b43ab424380c2 0x19d411881d712ae 0x11b412187eb0b62 0x10541ed82e30692)) (q (w 0xc11f8c5b1366 0x3544125835303fe 0x5b6030810d152e 0xe543ba89c90a29) (w 0x26cc58687e3154e 0x8fe3bc854518b6 0x108c130838d0099 0x8fc52c851704ce))) (q (q (w 0x290c1eb87770616 0x17241af88fd1106 0x1d5c4a4881d108e 0x1bdc0eb80d107c6) (w 0x15146a981ff179e 0x2a5c6a8824b06a6 0x5b40098005021a 0x3374380404d80c2)) (q (w 0x23f457084190846 0x6c1208847039e 0x1340888c730462 0x92c2a2816d0026) (w 0x2a5c6a881ff179e 0xa6c4e6401380c2 0x19d422b834d09ae 0x149200dc0610b62))))) (q (q (q (q (w 0x2ac43f884590ad6 0x211c3f38299052e 0x13603085b10cea 0x8941158a7b0a8d) (w 0x1fc20b6c061053a 0x5b414d86430a4e 0x1343f683dd0c32 0x181c33a869b0036)) (q (w 0x1bbc37c86ff0b62 0x136030811118e6 0x30643f189ab0e81 0x15cc47b85190eee) (w 0x24920b6c0610ef2 0x30643a089ab05d2 0x1dcc38985190ad6 0x152a118c06106be))) (q (q (w 0x9ec11889a30e66 0x1f9c33a869b02da 0x211c2d8835f06c2 0x3441f187571292) (w 0x1c4c3b681d70ef2 0xc6c1a9804d0dee 0x92c2a2896d1aa6 0x4c1d683c5179e)) (q (w 0x1840ff8d51152e 0x184465b81b08027 0xd6c1e384170c3a 0x27d4379404d8b12) (w 0x17e46b881b702db 0x15d416b889b052e 0x1c2c48284910676 0x7fe03083db0222)))) (q (q (q (w 0x19c6b8853702d9 0x25cc43a843d1676 0x24f42888951036e 0x17244418389072a) (w 0x1a6c58a81ff07b6 0x13442385a90b62 0x43408883530b12 0xd6c1258d510a8a)) (q (w 0x5b60308013152e 0xfec0ffcd491435 0x1514009858902da 0x5b66a88a970496) (w 0x2a5c2c48d491855 0x28f41ec42318026 0x107c354864d06be 0x8c424884770832))) (q (q (w 0x10cc30888750622 0x13437c86ef09e6 0x1724441896911c6 0xb54088854506a6) (w 0x92c1ad816d0e5a 0x43454b8d510026 0xd7c5c1423180c2 0x1c0448286350946)) (q (w 0xb4416a83ad0462 0x21440b6872d082e 0x16242a2835b108e 0x4c1258111009a) (w 0x1840868a971aa2 0xcec6a48b36809b 0x316c6ba83c712da 0x434125804d16d6))))))) (q (q (q (q (q (q (w 0x2a5c009835b1aa2 0x90c54889f2809b 0x10541e3896d0676 0xd4c1f1835b18b6) (w 0x354c37b8013021a 0x354454b876f0a8a 0x16240ff416d809a 0xd94546846a83ff)) (q (w 0xf8c4a4824306be 0xb5416885451aa6 0x5b40ff8417078e 0x1dbc1a986f701a2) (w 0x2a5c1ad810d009a 0x5b60308d510026 0x26ac21a854913e9 0x1d043ba8af1036e))) (q (q (w 0xc344a885110832 0xe5449e8d710eee 0x3041fd8a4307ae 0x23f4441835f06c2) (w 0x17244a4816d0b52 0xd4c06883e3108e 0x75c2a287571aa6 0x1bdc3b687730ede)) (q (w 0x354400984c5009a 0x2962009c061152e 0x1d040e6848104ce 0x20c44c38757013a) (w 0x1dc403083e301a2 0x1dda026c01f0efe 0x3441f1804d1a9a 0x18400f87710efe)))) (q (q (q (w 0x3062c48c96809b 0x136009804d0ded 0xd8403e85b3006d 0x29a407780ed1052) (w 0x16fc303827907c6 0x172444185b10d36 0x26c40685ad13ca 0xde03080d1130e)) (q (w 0x10c647815d0319 0x150c06d876b038e 0x1b3c2d180c10bda 0xdc391879b0112) (w 0x34451789870136 0x20dc18d801f09e6 0x18440685ad0b92 0x224060875c8087))) (q (q (w 0x261c65f86c1046a 0xb6c1b7407d80c2 0x2f1c1f286250c32 0x211c4288109030a) (w 0x13cc03080cd04f2 0x36e38b87810f3e 0x9e44aa821100fa 0xc6c00f80430f56)) (q (w 0x10e03085b10c0e 0x226c37a80390add 0x1bcc04486b10182 0x18440685ad138e) (w 0x4ac17786188183 0x42453185a501db 0xc443cb805f0182 0x1bfc37e870b0e06))))) (q (q (q (q (w 0x4c02186ef0df2 0x211c428831b009a 0xf5a021c061003e 0xf8c0688037061a) (w 0x220c38187a30f92 0x8ba095c0610b92 0x1bb436780bd0692 0x261c49f83db0746)) (q (w 0x3444b8879d07b2 0x172444189e70622 0x5b6030880d0b5a 0x36c1f384970ae9) (w 0x9e44aa821100fa 0x181c00f816d0f56 0x36e03085b10d36 0x211c42880ed14c5))) (q (q (w 0x57c48b40ed80c2 0x16942f280ed092e 0x36406b8109147a 0x1bf438580c10f2e) (w 0x36c37786f90dfe 0x4c02680430256 0x222021c061003e 0xf5a00ac589002a)) (q (w 0x16fc44180ef0646 0x9e42d885c9006e 0x30603083e301a2 0x1f6526821100f9) (w 0x36e030804d0026 0x9d43188a3f06dd 0x287c3a38cbf043a 0x32c06784e3019a)))) (q (q (q (w 0x1e843d482df01b6 0x9e406087810e2e 0x184026801309e6 0x36e01186b0819b) (w 0x3362c48043019a 0x36c13c80c100f9 0x10c02685890026 0x4c4c3407d80c2)) (q (w 0x332a06dc061197e 0x183461486a1164e 0x32c2718a4d0422 0x9e4060874701b6) (w 0x334021804d0026 0x2ba404440c180c2 0x1bcc04e80a4819b 0x1842c480130182))) (q (q (w 0x1d5406886ac814b 0x4c052870b0f56 0x19a052c061003e 0x30605280cb143e) (w 0x16240b888e71795 0x36e04480a50086 0x226c3b580391499 0x134009807d01b6)) (q (w 0x18406080a5003e 0x13631580888073 0x108c03ec167176d 0xe602180390112) (w 0x11fa052c1a70cd1 0x24542988b19058a 0xd5c1ad8589154a 0x2c640188cd68183)))))) (q (q (q (q (q (w 0xd441608317005a 0x21c05f80e281b7 0x14c463a8043198e 0x2420383ff0b12) (w 0x16244318088817f 0x279c35840e3894e 0x19ec35d86c70d82 0x13141a4808916b2)) (q (w 0x18400f880d1066 0x239c0be810081db 0x224077c589032a 0xffc07680870257) (w 0x12b4203866916ae 0x57e5ab8d4316ae 0x16d423a86170d31 0x1c005800d0f06))) (q (q (w 0x24a46c484e709ca 0x5b603083490b12 0x16a40c2cc010d6d 0x4ec030818d908e) (w 0x6d410881c790aa 0x100c2eb88db0ac2 0x6d20ffc15f02da 0x57c0b6823b038e)) (q (w 0x28a421e8854838f 0x8c458889848463 0x60401c89eb06e6 0x16240da81790a7a) (w 0x11a420383ff003e 0xbfc1ae8339059a 0x57c0b68c29112a 0x8440e3423183fe)))) (q (q (q (w 0x141c1dc41c78462 0x6d41718be30a7a 0x8dc6818239099a 0x7fc17f8469038e) (w 0x5b60af801f02da 0x11220dac5070af1 0xdcc0da85170406 0x13341718d13013e)) (q (w 0xbfc20384030b12 0x7c29e8469036b 0xbfc11c8d0302be 0x185c3c441c78bae) (w 0x13843c187fd0f1a 0x71c0da892903ff 0x175c68182390a7a 0x57c1a4801f0b12))) (q (q (w 0x117c0ff41b580c2 0x1841a485891252 0x162458d8088838f 0x31c464808883ff) (w 0x100c203816d03fe 0x7fc0128c4683ff 0x101c0b686690072 0x14f42018bd9036a)) (q (w 0x960af801f1852 0x16240cb813b0319 0x6d40b6808900c2 0x327a012c0250422) (w 0x3bc44d415f8b12 0x16245268089117a 0x18420383ff003e 0x6362c6814c82db))))) (q (q (q (q (w 0x101c0c684a702bd 0xd5c50789150732 0x7c012835b0806 0xd6c20189e30472) (w 0x10a20afc02506ae 0x16242aa859b0046 0x1d5a0c6c15f004a 0x34143b541b583ae)) (q (w 0x226c6398c0d09a2 0x1d5a0dac061036a 0x20540da816d1482 0x5742d886070cea) (w 0x124044886f032a 0x1cc35080c31202 0x112c1ba807900ee 0x16240c6855b0736))) (q (q (w 0x101c1ff8349003e 0x844201802506b6 0x1e603082390476 0x1e0c3ce847f0569) (w 0x1c005800d0582 0x18400f8589058a 0x2245f5800e82db 0x1e404180e3094e)) (q (w 0x440af816d05ae 0x1e6012835706a2 0x20e01285890045 0x19d44c381b506a5) (w 0x6542d8815d00ce 0x1bc52886a101f2 0x38c511800f0d46 0x19a417180830852)))) (q (q (q (w 0x23c024801d008e 0xb3c1cc80c50192 0xd2400f85890a7a 0xd5c1ad840707fe) (w 0x112c614815f004a 0x18420180790ac2 0x126114878c803b 0xb043c1879d0182)) (q (w 0x30a42988b190666 0x29c20383ff003e 0x74012835b06a2 0x1243ce406f8806) (w 0x7c58c83330f06 0xd44203840307fe 0x2fc073404986b6 0x3e40808371050a))) (q (q (w 0x12429880870736 0xe406d803f0182 0x9400e806f0476 0x100c20383ff014e) (w 0x10f440885f4803b 0x8f408e87270a1e 0x74203858917fa 0xd6c1ab89150ab6)) (q (w 0x1de2012c0610806 0x5448a40498fae 0x94201835b06ae 0x185c23a40258a62) (w 0x1e0c68f878d0aaa 0xd242c480251632 0x134c013402580c2 0xc0198531122a)))))))) (q (q (q (q (q (w 0xb045bc802d05ae 0xd5c1a880250182 0x100c203858906b6 0x12b45ab4025803a) (w 0x24a42764027804a 0x156c17f80270a0a 0xe2013c4031a3e 0x3f2037c40717b6)) (q (w 0xee5bc80310076 0x2a140be818b0915 0xffc2c4806f0076 0x2da4044403b880e) (w 0xec0c088b516f2 0x9fc01c403b8b12 0x5ac2ef806f850a 0x14c400e803a80f3))) (q (q (w 0x26bc0444027804e 0x1b1a041c4070077 0x1b1205fc0610c2e 0x8f436080bf002a) (w 0x9400e83490106 0x13411e4025804e 0x242c29e81c7122a 0x7c17e801d0806)) (q (w 0x2140734027804a 0x3bc0b2817d01fa 0x16240448b5511ce 0x3b4273840707fe) (w 0x27044c084e70366 0x2d5c01284030ab6 0x2d640444085804e 0x9c5ab80850aaa)))) (q (q (q (w 0x2d5c44c8a0e804f 0xbf420181631736 0x9c11e8089003e 0x2592013c025003a) (w 0x21611b827f119a 0x17d2013c083004d 0x2ff42c4804b1042 0x61c40685ad046e)) (q (w 0x2140d6811d0562 0x9417e801d080e 0x960308027003e 0x2242c48bd30811) (w 0x9c012823d080e 0x9601384a7003a 0x1843e189d10f9d 0x12e0308804804f))) (q (q (w 0x21620383ff0255 0xe643c5800d0115 0xd3c2af801d010a 0x100c012856109ce) (w 0xe40d980ec810b 0xacc270835b010a 0x94203856109ce 0x58c3ef40858806)) (q (w 0x112c1a4804b0112 0x22e20180250ac2 0x22c0138ae50111 0x22e0088085003e) (w 0x109c21e88090111 0x942b0808b0852 0x275c6d4408b8806 0x1dc404a80d906ce))))) (q (q (q (q (w 0x220c00886db0eae 0x18442388510aca 0x1c6c3f98762817f 0x269c0cb843d0b6a) (w 0x221c64e882d08d2 0x742c480950226 0x211c428860717b2 0x12440cd880d0b5a)) (q (w 0x6742d8867509a2 0x158422580850096 0x7c1a48403004a 0x6f42e940c180c2) (w 0x269c06c8253136a 0x1b6437686df04da 0x20dc04480110182 0x6742b288c50c72))) (q (q (w 0x1584225804b017e 0x1241a48403004a 0x22c00f880d0b5a 0x2114030801d010a) (w 0x2112045c025080e 0x2a1205fc025080e 0xd72060c1830302 0x35ea064c045007e)) (q (w 0x3040648a8502f6 0x7420383ff0b12 0x157c298808517b2 0x2fc01c8403004a) (w 0x328c40f401d8116 0x32b436786b91802 0x1aba012c01f0b12 0x337436240858226)))) (q (q (w 0x211c36388fd0846 0x1b3436486cf0452 0x24a428284190d82 0x101c2018c170a7e) (w 0x22e030801f003a 0x1a6c0de83dd1069 0x1cf44fc86070d1e 0x146c13680d90b62)) (w 0x1acc36786b90d7a 0xd9c36686bb0d92 0x7400886c100c2 0xbf803e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,19949416089176902293798930),(8,1982578),(9,133603548954657),(10,15503974583),(13,4464621020979015458849),(14,16711934161),(15,2072799),(17,15973834897),(18,6491138670954520373167037073596471),(19,1135039063197114480),(20,16980074679),(26,15503646784),(27,4612095887779282812957),(28,133605629624476),(29,14966857888),(30,7084252335878412132379),(33,1094503367278330012),(36,10552618579638032203888),(37,62129386946608),(38,1892535),(41,1089999765569536026),(42,62871300789924015014879377),(44,29233222134318968871025431756740292259702865338390),(45,65591346733833365157003289),(47,576510785048805395),(48,129),(51,12483526683),(52,1121499123901980838),(55,133605629599931),(56,13208985775935048138842),(60,1103515515140956347),(61,20771641885506027784754795814830170146),(62,129207784693935),(65,14966988993),(66,83572547919905),(68,174),(69,1094497319226318992),(70,3691249690),(72,76472675203001665288863776),(76,1751936542622105623),(81,56826413180695670279602267),(82,9187347839653445312657),(89,563009333223759931),(90,1139532215182950464),(91,702645112874147868),(94,576519582283071558),(95,73148867528258074409648272),(96,8117522252870723018904),(100,1080978822957080717),(102,15973441690),(106,1751936542890541083),(112,76473708675550947574030365),(114,36574286084320138514333728),(117,63144820787416098778774548763889852448),(120,7708172398800220013494626989596701),(139,76171255940843675956478008),(140,106114617417881),(142,12953297041),(146,9335174031210415063234),(148,432),(156,1819509228529057826),(158,161631833489447),(159,161635054714919),(165,9298280541962477576307),(168,1612345298024603689),(171,563016481593196636),(176,19999309867),(180,1139532766012244125),(182,14966874227),(183,1139532765005586585),(186,797207507151290400),(194,1396215949707116582),(196,74961887160650264221007992),(201,1080966727188471920),(207,4132521061064267595810),(208,129205167055002),(212,109412398879118454434881627),(215,842266599142613106),(216,9187564047073665368209),(226,11289668611578937106450),(228,4206154918270511505435),(229,76171514118675878886400139),(232,8855301948774091194416),(234,8117504253317902237849),(236,837770698042949747),(239,869298094726185114),(241,9150287690829002579996),(243,1116978477548396571),(249,1558366974286454810),(256,139103053611036),(258,824250001340702771),(261,34760307072608531540148258),(262,1094484673970004151),(267,1396182409300860978),(275,68723839205405),(276,601706264676852413687430733915),(279,8117504253317902180497),(281,74957828291419568188227608),(282,55617339787097661344317466),(283,1581239),(294,131956294418538),(298,9334926302989574709393),(311,11585073224685896048666),(312,614088988508747883508341940279),(313,1058472919313989746),(318,1071985919098593450),(321,16980123835),(324,702640715096481851),(336,139104462790831),(338,7708226840056821498547662473748560),(339,2072814),(340,9335137990866040520857),(341,1427417852999141843093269745204805572466327570),(366,129205704024239),(369,13423403142),(370,15436669062),(372,13577380161132188737607),(376,1427417852666936256187502621697016664359829538),(378,111834493805477343605424178),(382,1135044011537080521),(393,37783212016548400826384464),(394,15705284811),(395,13691871370),(396,15705137290),(398,1630361895557537869),(400,1639378441600868427),(402,1116998822876594337),(405,1139532766012219537),(406,916146356987535491015058538524),(408,14832722058),(411,911196413207928329047955734632),(414,1058470172212961421),(425,105563585986593),(428,1085494517279613073),(436,1558433493665660947),(438,8634112156672665083962),(441,14228807826),(442,16242073746),(446,921139219441970303187357696050),(453,133605831123122),(456,138555110105305),(457,102266795638811),(463,1657393389933232205),(464,9150679564477508870319),(466,1540357528612438098),(469,12618689922695522992150),(476,1040455772025577647),(480,37480832969660160610230290),(484,1121523314298642585),(485,9150584974039846224024),(488,104575773159861363851878434),(500,247616118703174372530829410332),(507,576523981134979160),(508,11438053213201253146646),(514,954878032988340288),(516,8781438396991668363398),(517,1135043460707270770),(518,139104932995265),(526,194620672491619),(527,194621209362531),(528,194621209395299),(530,1080949682677350433),(531,16242229475),(532,16242262243),(541,196819494387750),(543,1094506113641406611),(552,124258908258418),(558,59822521210098784730594229708680224808),(562,97863179329587),(574,576529479498555483),(575,130857656139978),(577,8892389114248965783727),(579,129205569806511),(583,9298212941231439978587),(589,33853944816841031007141922),(590,307042076882518954942866456610),(591,8855274888140710928435),(592,139104396075234),(594,2515266406971473413453842166808601),(595,1450129),(598,1974507),(600,11437499272096353927190),(601,13208413755560453562471),(609,74961592165876818852839457),(613,13577366650333239771216),(614,1040432681274515591),(620,1071984270166999240),(621,9187564047074940698824),(622,16175128798),(623,8892375605650314936494),(628,1558308699163549722),(634,1292583126337929242),(635,1427417853830152761565665606005765183031877666),(637,235859404849174),(640,1540294301392265238),(642,134156727894228),(644,9187573052623585460403),(645,136905372786877),(649,8966135554847280685234),(660,8707921675711766085746),(661,13724936101522781741108),(662,13724936103172250435636),(666,1288131758478589974),(669,8892330548208933666849),(673,1941727),(674,139101241286801),(680,100065759412247),(686,511805451490984386646572033744089213370402),(690,3408064),(691,136905507086567),(699,1139543212648104124),(701,1035907087723069462),(707,3539072),(711,16980467943),(712,9187564047074940698841),(714,13087408262),(715,9150670557824788332719),(716,213859441066002),(717,1071984270166999249),(718,216058464321554),(719,1747451634491129890),(720,282280554353321082217551904786),(721,222655534088210),(722,224854557343762),(723,1842027226665910306),(724,3449143),(725,3481969),(726,3514655),(727,3547451),(728,3383424),(730,1071986469458690257),(731,152294843170834),(733,3514649),(734,38687876996188294187581465),(736,7342856267819662037427588050796586),(737,819734305608826906),(740,3408000),(741,8892389112049741201553),(742,1769969632627982370),(743,563012083009732650),(744,1805998429646946338),(745,477436539572674600),(746,1328616869145673762),(747,136904768413849),(748,450391852064268328),(753,8781695141208057626798),(756,34458075451054643992657938),(759,1597584),(761,1103448436743397464),(763,3547447),(765,3732416491815269635043421132816416),(766,1121528814205984976),(767,199027308847139),(768,14942313105852063088706),(769,556723222466168892127839933873859724591136),(770,15705358563),(772,3383643),(774,864774697379110967),(775,3547457),(777,10552591536044666003482),(778,3285347),(779,576519583088468048),(780,15052993570294320398402),(781,15772164271),(782,136905372786896),(783,1932103070188789786),(787,7969930298529202569373),(790,59822521509699619707200346346832543784),(791,576493741612023834),(794,188023401283666),(795,73148646198845036336513074),(796,24832262245),(797,1540294301392265271),(798,3514715),(801,123616834470152191827386402),(802,124804368777350),(803,80273610948643),(804,80273610948709),(805,1035908187906162790),(808,108208011494538635434139738),(809,76171477315273468178522258),(810,136355885326525),(811,106114617442461),(812,1116992773347090489),(813,108208011530569639193878618),(817,3383659),(818,3416427),(819,13651725658000272023602),(821,133605830910135),(822,37783212016547850265255962),(823,9298280542513307295960),(825,1080944184179867760),(827,13651153631026661179442),(828,4827800340280449238353410412642374),(831,12618689922695858905176),(832,1116998272919207993),(833,188024609194009),(834,1139547061408899277),(838,7084252366119948566561),(840,284383374490720373382679385148133515967118628992000034),(841,13872496542763753201752),(843,1116972981198831736),(844,1053922586415644778),(846,108207716328554185647472710),(847,9298280542512569057464),(848,12550815898),(849,7158165463548002771082),(850,93696068076206599713513494),(851,16175161519),(852,9298276039463033012434),(853,28723617905),(858,1974461),(874,1094503917571096746),(888,13873068541700488462426),(902,14966718634),(914,1414163272303001629),(915,106115422748817),(917,9335137998014409965762),(919,1116976278525190177),(920,1288079525166899232),(921,2535600816102142132265419658395682),(922,616563963369134864528970277043),(923,131953946189936),(925,1842008535437951003),(926,576524531696025650),(940,1612345298226266150),(963,12618437700773613142038),(971,576529478961553493),(1004,196819561537571),(1005,109962371137673),(1006,37782289463144991978422294),(1008,1288079525166710806),(1010,130873119857278282312908825),(1011,3449209),(1013,1094503917638443206),(1014,4237577169922119083631047376055497164277121058),(1015,106115221545105),(1016,576527280542253112),(1017,435582699335138179984660135717740365439001),(1018,3481959),(1019,4722884455657577693222),(1021,544999334170386520),(1025,106115422945434),(1027,3547423),(1028,129205167055014),(1029,828762948495417479),(1030,3506304),(1031,576491542320398358),(1033,8855301932278463569979),(1034,11806781000567619272760),(1035,828762947153240211),(1036,11806479223652350337056),(1037,8781695141206178521223),(1038,8965991420966902775942),(1039,11806479192865622130736),(1042,30226503176130749723328530),(1043,235851150409750),(1044,114859759342597481028821024),(1045,1053947873169522752),(1046,10552672619532743835680),(1047,3481935),(1048,8965694149300729634845),(1049,3514703),(1051,3416379),(1052,38690238436154151035953181),(1053,80273610948698),(1055,1134987379708313724),(1056,864771402066083904),(1057,837749804301860922),(1058,12953518240),(1059,3440768),(1060,139103053611202),(1062,72846562281873973028716704),(1063,121509458231453),(1064,3449175),(1065,8966176092743833968815),(1066,14966710438),(1067,132502896558225),(1068,37783396492986988106031126),(1069,1071985919098699963),(1070,252231819058216986),(1071,819735405792378934),(1072,9187559539076260044984),(1073,130853696299147),(1074,139101174358176),(1075,1040432131183337622),(1076,3416445),(1077,95667310641286),(1078,1121496924475826326),(1079,130857655722129),(1082,1053947876390813729),(1083,1532075),(1085,1139547611231699122),(1086,1094504467595583658),(1087,130854837149856),(1089,3416411),(1090,12953518237),(1091,157234525061145),(1092,136904701403248),(1094,1022387491942850642),(1095,1139547611231822045),(1097,139104395731104),(1098,12953518233),(1099,1044962120432017583),(1100,127005875364010),(1101,1135009371148263485),(1102,576496490458251296),(1103,1540331135837077574),(1104,8486340029205837258813),(1106,13208940670668870565937),(1107,235850747658262),(1108,130857387450534),(1109,13208413754460270542886),(1110,12766281934768450797660),(1111,1035913683047768091),(1112,70374650331158),(1115,130853629116465),(1116,3449203),(1118,130854434504879),(1120,30226244885683271100547090),(1121,3689646080907303731218),(1122,3416435),(1123,9150639008432972570679),(1125,1116998270905163831),(1126,106115489947808),(1127,14020088512500852293692),(1128,1121523864255873208),(1129,37783396492986988307603485),(1130,1071985919098314891),(1131,1139543212648317098),(1134,562985691509030944),(1135,1116999922856960055),(1137,3481963),(1138,8117288054694178029595),(1139,15973458095),(1140,11585073225236054728730),(1141,562985691509047338),(1142,1085497268072218825),(1143,1085498367650955373),(1145,1612416766616289350),(1146,11806479192865622130720),(1147,14020088508102268911676),(1148,132506923581627),(1149,107215268880409),(1150,3449191),(1151,7084252354570109820987),(1152,990879889489084564),(1155,626471714776127024850298708113),(1156,136903761952962),(1157,9298280542513307254996),(1158,13872528070710124806169),(1160,8634112159971199967296),(1162,9187577558973267247304),(1163,576520133112717354),(1164,11806479192865622065184),(1165,106115422896288),(1166,56523075042764573104979992),(1167,68457777383735339923533166142359355421),(1168,16040878255),(1169,247607957531442168560718463008),(1170,3689758687942834454562),(1172,132505379938498),(1173,1540294300586934294),(1174,111834567592453643610619954),(1175,122060287877280),(1176,1094477526070542490),(1177,106115422830746),(1178,122060556279968),(1179,1540294300586934342),(1180,14942407690241203339330),(1182,133605831188693),(1183,157232310468633),(1184,1094498968359362743),(1185,12617998490),(1187,563016481593032760),(1188,576511335945879578),(1190,65288746488181016082055303),(1193,16980541660),(1197,13356005721448725102666),(1198,563012083009585200),(1199,869297544769020057),(1202,1089974476467519658),(1204,3473536),(1205,299613227610234533880162320418),(1206,119310703411353),(1208,1558304301117038621),(1210,601696894284350887331099623488),(1211,8523269556600267137170),(1212,1288061931168702486),(1214,15772475614),(1215,1396217593001820182),(1217,74962256325246109491986630),(1218,73449401725068867697614982),(1219,70370891874326),(1220,477437642238345234),(1221,4612231018310575874088),(1222,1094503917638443208),(1223,8781474436235591499927),(1224,1581233),(1226,70375657111574),(1227,96718788228419618550841369),(1228,133605831155925),(1230,576524531696156754),(1231,134700376170642),(1232,576510784042172438),(1233,576529479565672540),(1235,563012083009781840),(1236,3514711),(1237,70374650331191),(1238,132502896590993),(1239,122608499941536),(1240,15973343398),(1242,576493741612089370),(1243,576493191252230170),(1244,576527276448301081),(1245,13208413754460270772294),(1247,1612416767421669479),(1249,71636529531496537045278865),(1251,157233854021658),(1254,576527279736946744),(1255,576510785586020422),(1257,1085498363825406097),(1260,133605830647955),(1262,4722911482201734832153),(1263,1058470172212674698),(1264,869297544165040273),(1268,1558296054712582203),(1269,8117414157133615882380),(1271,7627097171416228316220263823319101),(1272,1121530461929537689),(1274,170428060852274),(1275,9335174019663999287456),(1276,576523980396781594),(1278,73752592536779443454320793),(1279,7674638256168789745799),(1280,37783396497502685851615297),(1282,139104530301141),(1283,3689758687942767345698),(1288,886434588447054839993682411584),(1289,1558304301049856059),(1290,96718788228419618752167965),(1295,133603213631642),(1296,1139547061341700271),(1298,9187564043226314096814),(1299,990910679237533849),(1300,8966135548799832473746),(1303,1288079524898275357),(1305,8929066404873044705419),(1307,16980533461),(1308,66497229585940075653529739),(1310,1824007881293578267),(1313,1558314197728321565),(1315,30226244885682721344733202),(1317,1040432681274695830),(1318,576496490458316832),(1319,923324245609709713),(1320,71939609680754869359984774),(1321,122059549286545),(1322,576496490189815840),(1324,601692661014597148005957599258),(1325,8965959893568273334406),(1326,34155844162801217355481122),(1327,8781690629910171271334),(1330,13651113095329869160503),(1332,1558314196654506013),(1335,11437499272096421175334),(1336,30226503176130749656219666),(1337,9150449853955188408377),(1338,1085489569007378585),(1340,1053905541636317274),(1342,106115422879904),(1343,132504104689824),(1345,130854837248175),(1347,9335169527061367455961),(1348,114852675792886373922201692),(1349,1666456664482406450),(1350,76171477315286115515269330),(1351,1085498367919333552),(1353,7627107077052457967525339046019156),(1354,183624683593798),(1355,105563586428961),(1356,132506654998729),(1357,34457706651298202059554834),(1359,869298093920854161),(1360,222108463186019),(1361,1630361895557636173),(1363,133606435250378),(1364,1071983720075436198),(1365,1139516821147566234),(1367,1139547611231699154),(1369,1558308700170182715),(1371,96718677800186443045756969),(1372,1121517817747382456),(1374,9187523502581048852632),(1375,104575773159861363851673626),(1376,1139547611231699156),(1377,1071985919098724522),(1378,188022394601527),(1379,1080966175620202523),(1381,563013732679901244),(1382,36287776382994),(1383,14228807835),(1386,819751900950118534),(1389,1139547061408858300),(1390,9150422813657874776121),(1391,824256600088977543),(1393,129205167063215),(1394,129207784399023),(1395,132502963740838),(1396,130854434496666),(1398,1071983720075149446),(1400,126456722677824),(1401,9335137995815655063728),(1403,14832787602),(1405,563013732679901276),(1406,4243201542550767337506),(1407,1504261105521393734),(1408,1058470169796796554),(1409,74960485185570012660121622),(1410,626456299680560257235109888134),(1411,1925342),(1412,203417369329699),(1415,1139547611231781052),(1418,138553297805468),(1419,1089998115162079377),(1420,116562259886225),(1422,15973441681),(1424,9298280542513844240568),(1426,13577348635934797389872),(1428,65289410557456870878118033),(1430,16175128777),(1433,1121528814205984944),(1434,7627097208897392872371151748735037),(1435,9150670557826466250928),(1436,8892330563606056435906),(1437,1558304301117038618),(1438,132503701946543),(1439,136355549880537),(1440,116562394153159),(1441,112163810771143),(1442,6863017556168821358738),(1444,4722911482202137485337),(1445,4787193422950786419182440184782988),(1446,544997684231733304),(1447,1116994972370542650),(1448,1116992773347287094),(1449,136355549880529),(1451,131955691233424),(1452,132506722230447),(1453,138554169589835),(1454,15503966383),(1456,8966176092743833870474),(1457,15772401839),(1459,129207582982319),(1460,129204428857483),(1462,1071986469458690252),(1463,13208386729564038815782),(1464,16175055023),(1466,196819561537574),(1469,138553901154375),(1474,9150666051479267631279),(1475,247607352773361936419373989912),(1477,9298276032309361516649),(1478,134156727894237),(1479,936845490255011985),(1480,3689592037711775326242),(1481,13355960682153648021546),(1483,9150639029324163661929),(1484,1630361895557619754),(1485,16174768303),(1487,4612208486017445404701),(1489,9298276039463032807607),(1490,139104395952315),(1492,1139547061408899260),(1495,15973834928),(1496,15503646887),(1497,9298249016208954138736),(1498,2292182188483658372653995285299218),(1501,9150404784419448447030),(1502,106115087212567),(1503,1094477526070108243),(1505,623997044361407791259945992392),(1508,102815746990234),(1510,819740900195745819),(1514,12618117945200270843926),(1515,15053052125886106181698),(1516,136903225057464),(1518,12618392664777339355158),(1519,1139547061408465073),(1521,1040432681274720431),(1522,1558304301117038625),(1523,563016481593065532),(1524,11437499272096421175318),(1527,10469466139),(1529,139104395731128),(1531,1071952929722081323),(1532,8707705472689995227281),(1533,102264782405655),(1534,12215058455),(1535,28455182449),(1536,170428060852262),(1538,11806492703664571342873),(1539,4206154918270847049755),(1540,222109201014823),(1541,9150666030035837517881),(1543,1035911484024561697),(1544,544971292731113504),(1545,869298093920878737),(1546,130854837149841),(1547,138555110088899),(1548,1099011913835569335),(1549,130306087846033),(1550,123617277192009961460531234),(1551,19940793260981850140194676532354359330),(1552,1558357077675171899),(1554,1914089222441812010),(1555,8597119597583875178641),(1556,136905573728409),(1557,1085498367919128721),(1558,96718677800160054364004384),(1559,118761215754333),(1560,8191327252909919543441),(1561,999905780441489553),(1562,133605830836370),(1563,1396207697397170198),(1564,63145347830456800377835441619514777626),(1565,792356583155550861076210311200),(1566,1071953480082866215),(1567,96768768688167),(1570,8191327262807805919377),(1572,139103053283361),(1573,11806492703664504242205),(1574,131953878499355),(1575,139104933011676),(1577,8117540286512967712913),(1578,129204428857510),(1579,9187564038278109216928),(1581,999920076575678609),(1583,4722884429816101527578),(1584,13872496542763753201720),(1586,1076487314333581446),(1588,9187478462186862674077),(1590,116010960470195),(1591,14905419605058984935458),(1592,139104060145821),(1593,1080949679992610849),(1595,12766227891567956033595),(1596,130857655943345),(1597,76473450493255290010960048),(1598,576519582752784426),(1600,1085498367919390895),(1601,9187478457788816138385),(1602,101167352037399),(1604,75264524601574820460888221),(1605,7674768868804790558865),(1606,4722884429266077171738),(1609,9150404801458388541468),(1612,8855279414832968810608),(1613,15906332826),(1615,15973351590),(1616,247607957531442168561255333920),(1617,15972311079),(1618,4722776342875020197913),(1619,7674750854955567030412),(1620,66498779342142890883367052),(1621,1558314198265192477),(1622,1116992772810219577),(1624,9298239962829606625341),(1625,131951865233435),(1628,129204361502859),(1630,100615380738087),(1631,12214550551),(1632,8707921672962651586720),(1634,1139532765475348633),(1635,12550643851),(1636,10470252679),(1638,111834013960417611940257874),(1640,73450914385105060206190726),(1645,8966135534505979953305),(1646,1612355194636263522),(1647,1958123),(1648,777458384895057663468415369256),(1649,126456320024634),(1651,72539681625894416395173928),(1653,9187478454487999553681),(1654,1062978719844131005),(1655,1121528813870252141),(1657,104584701487576381735501857),(1658,806214709829066834),(1659,11437733490063571353655),(1660,7626800101776549144912080545464376),(1662,131956831289415),(1663,56825417187140972361957516),(1664,138550948364315),(1665,136905573720217),(1672,940906974040006873023993561147),(1674,1085498367650832544),(1676,133603750527158),(1677,122607359090854),(1682,1134992876326101017),(1688,1540357524116144150),(1692,648588719045214230),(1693,7158178974346951868550),(1694,1558296054712647739),(1695,102265387196474),(1696,3394610782212584636438),(1697,1974449),(1700,16174686353),(1703,85767947296801),(1704,105563586494497),(1705,1135012669683630113),(1710,13356005721448725102683),(1713,86447346507247450219020379),(1715,103366643802266),(1716,1022419930287661190),(1717,873801142584434822),(1718,73449401725068868234485894),(1724,15973441702),(1725,15973351594),(1734,1974511),(1738,9298023770806375309376),(1742,1974442),(1748,1558308699096301594)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576200 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22c05f85ef1251 0xee404440838106 0x30c3ed820e8117 0x5746ce8b56817f) (w 0x1b0406c826d0c5e 0x20c11b86cf0d76 0x20e35c8061003e 0x94044887f0d75)) (q (w 0x211c30385a90d6e 0x101c2c480830b62 0x2f92012c061003a 0x1b1c60889170ada) (w 0x664404829d02ba 0x8740c2813b1946 0x1adc36086cf0b12 0x211c2d485b10c0e))) (q (q (w 0x7c044880d0c7a 0x8a4008408380c2 0x101c201847d01b7 0x121c36340e380c2) (w 0x1aec53f86c901c6 0x9420380890106 0x7c367801d0d9a 0x2efc48640838d82)) (q (w 0x1f9431886950d06 0x8b442c8011039a 0x2532076c061012a 0x374064800f0602) (w 0x32614280fb0202 0x3c67a8adf0111 0x100c1ff80c90102 0x946638083080e)))) (q (q (q (w 0x1dc1ba40c980c2 0x3be04389fd01f6 0x32407cc51b0d99 0xffc14280ef1252) (w 0x4401284070806 0x32600f801d0a72 0x2e7c077c1e30e09 0x23e207dc6cd0a36)) (q (w 0x1845cf8703111a 0x5b406480fb01f2 0x11f41b3801d004a 0x7c36780610022) (w 0x35a451c89308193 0x2fc050809f0c8a 0xffc1aa8929010e 0x7460b84070806))) (q (q (w 0x73411b8039003e 0x28604180250cd6 0x2d5c50f80dd0ca5 0x7400f80390142) (w 0x2860418237004a 0x1aec05080c90d81 0x1aea050c083046e 0x3b435740bf846e)) (q (w 0x9400f86cd0d9e 0x28400e8083017e 0x28f41b440258d82 0x245c210864d0b46) (w 0xaf4099870d02ba 0x211c42881a300c2 0x9440680890c7a 0x8a43dd40a180c2))))) (q (q (q (q (w 0xd2400f86170f82 0x941ad84070806 0x2e5c3e140bf80c2 0x16d424880a08193) (w 0x166c05f80c90143 0xd6c00e85890896 0x282076c4f3004a 0x2292050c4f30b12)) (q (w 0x211c02582df11fa 0x2fc05087c30f72 0x941ad83490b12 0x166a050c06101da) (w 0x162405080ed88da 0x941ad8357003a 0xd5c00e846c8143 0x16d207cc02506b6))) (q (q (w 0x11344d387a30cf2 0x3e42cd87a105be 0x2843d487ab0f4a 0x741a4801f0b12) (w 0x286030802506b6 0x3ee2c485430b69 0x4060648b750f71 0x4ae03083110b81)) (q (w 0x3240808ca30095 0xd242c4865b0256 0x238c42388fd003a 0x4407d802712d2) (w 0x18400f802506b6 0x16240ae80ed0203 0x941ab835b003a 0x742c480ec8257)))) (q (q (q (w 0x3b6012835b06ae 0x13540258471172d 0x3b4080870d0336 0x19d407d80270256) (w 0x7c05080110b62 0x941ad801d0692 0x146c4ce404b80c2 0x942050c06106ce)) (q (w 0x1d32076c0d904da 0x3b43b1866b042e 0x84444a41018f46 0x1d344dc89f50dca) (w 0x6dc0808777046e 0x2c6405080110716 0x1e8c3e387c90f1a 0x16a40258025003a))) (q (q (w 0x7c2c385af108e 0x284008410180c2 0x166c05f87bf0f82 0xd242c4861716a6) (w 0x12c012835b003a 0x18407d8101003e 0x3e42cd8070817f 0x211c47e80bf0f4a)) (q (w 0x941ad801d0b12 0x268a025c0610096 0x1c603083e10932 0x1de205fc0d706d1) (w 0x8c01240f99422 0x1bc6b640238b12 0xe45a98447028e 0x742c48237041a)))))) (q (q (q (q (q (w 0xb14012835706b6 0x3ee02586050852 0x84410e87ef0eed 0x4ae1d988248203) (w 0x18416c83471356 0x57c236844682bf 0x2240808c010276 0x2144419863d017e)) (q (w 0x1f1c38d87af0b52 0x38c3a68847101a 0xb1458c837706ae 0xd2400e802506b6) (w 0x12c01186050b12 0x2b7c17140e380c2 0x184c2368089112e 0x20344da85ad036e))) (q (q (w 0x1ddc3b1826d01b2 0x3ec1148061046e 0xd5c203840301c6 0x10a400e802506b6) (w 0x7602580230c0a 0x11e40cd815d0e19 0x25a4249895d11c6 0x12c20c801d0f46)) (q (w 0x7603080230692 0x11dc05f84971181 0x214431e88e305b6 0x20344b480bd0622) (w 0x1c743d887c3108e 0x106400e87a50f1e 0x12c1628b1906ee 0x8c1a4802506b6)))) (q (q (q (w 0x2ed423b401d80c2 0x18f447182db017e 0x20344b480bd10a2 0x1f3c3e48b5b108e) (w 0x1edc391879b0f56 0xddc20c8023003a 0xd6c02582c51632 0x18400f8349004a)) (q (w 0x1c643d68824803b 0x7041098ce08047 0x21f4008402582aa 0x38e28680108097) (w 0x4207dc5110021 0x207400841018846 0x5ae279842882bf 0xa8a0b6c5070021))) (q (q (w 0x14bc008418580c2 0x62e2998010830f 0x152a0c6c0610a9d 0x1842a6419580c2) (w 0x6b61b880108333 0x15d20d9c06109a1 0x1842b841b580c2 0x75e0308572838f)) (q (w 0x420e6c1cd0021 0x73c00841ff8a62 0x80e030829e839f 0x109a106c06109ad) (w 0x13cc485420f89e6 0x8a64a08010842f 0x203a118c6a90021 0x1844dc423b80c2))))) (q (q (q (q (w 0x8fe5028010847b 0x42120c0611355 0x2a340084243946e 0x94e3f580108497) (w 0x16c213ac061139d 0x18441c428d80c2 0xa7e03087f0853b 0x1722151c061108d)) (q (w 0x18440642b180c2 0xad603089688567 0x277215ec0611525 0x1844db42c980c2) (w 0xb3e49e8010859b 0x3c2170c061130d 0x13cc17e40f180c2 0xbfe282801085fb))) (q (q (w 0x2a1a180c06107ed 0x2664008430589e6 0xcbe03089968647 0x42199c4f30d3d) (w 0x13cc5194339954e 0xd96279866e8677 0x2c821b4c0610fed 0x1844ce436f89e6)) (q (w 0xdd643d801086e3 0x421bbc9750021 0x13cc5d44387931a 0xe2e2798bb28713) (w 0x421c6cb0f0021 0x13cc56d438f982e 0xe662798bde872f 0x268a1cdc0611219)))) (q (q (q (w 0x306400843df80c2 0xfde514801087cb 0x421ffc0611369 0x3012201c06114b2) (w 0x18461c440780c2 0x109e03085fa8847 0x42214c0611139 0x1b54008443d986a)) (q (w 0x1116030862e8887 0x33e2223c4f312c9 0x336c008445780c2 0x116e0308c5e88b3) (w 0x273208bc4f3022d 0x1844d0446b80c2 0x11c65d1801088db 0x4223ac9d90021))) (q (q (w 0x35b40084481930a 0x128e0308948890f 0x20c2263cd190021 0x34e2267c01100c2) (w 0x13cc5e144d180c2 0x1356284801089a7 0x27e226bc4f30d09 0x24c400844e180c2)) (q (w 0x1396668801089c7 0x42273c06114a9 0x2abc00844ed9582 0x141e44780108a0b) (w 0x312a284c4f3162d 0x214c008450d80c2 0x14460308c8c8a1f 0x285228ac0611949))))))) (q (q (q (q (q (q (w 0x18402c451780c2 0x1496030899480b3 0x11f2293c0610fc9 0x18463e447d80c2) (w 0x144e28980108a5f 0x185a298c061122d 0x184458453380c2 0x14e6030857a8a6f)) (q (w 0x4229ec4f31259 0x18411a4543971a 0x151e2798636846b 0xba22a4c5670021) (w 0x296c00842e980c2 0x153650f80108a97 0x1cf221fc43f0021 0x313c008454f80c2))) (q (q (w 0x157e5b080108ab3 0x14a2b3c0610b85 0x184526405389e6 0x15b60308a888ad7) (w 0x28a2b7c0611691 0x18419b40a380c2 0x5d60308174866f 0x18e2178c06105e1)) (q (w 0x1843f9457189e6 0xaae03082aa8ae7 0x4227bc06109ed 0x1843cb45758cd6) (w 0x15ee03085bc8af3 0xa8202fc06100bd 0x18430142a189e6 0x16e030805a89e7)))) (q (q (q (w 0x4205ec0610179 0x1840754125824a 0x4e009801080c3 0x42021c0430021) (w 0xe400840eb8742 0x1be03780108073 0x1aea008c0790021 0x20c20b4079995a)) (q (w 0x204c3b240838822 0x1dd45c987708743 0x1636146869a8b0f 0x164e1f1861f0565) (w 0x75a2cdc51b0331 0x70411d45b18a32 0xad420d8c248b67 0x27ac07380fc8b7b))) (q (q (w 0x16fe2268b6e81cf 0x45437e8ceb0d81 0x1b7c3b88783021a 0x1d040e085468b83) (w 0x3ec28c829e8b87 0x17262a286b68b8b 0x24ac5fe85df8e8a 0x1d1c1d682b31352)) (q (w 0x179e1e38bfc8bc3 0x17c615989a917b9 0x13c22fac5e7075a 0x1324248874f069e) (w 0x9e411381c70336 0xf8c3a342278896 0x9ec5c34279919e 0x2544b6822704f2))))) (q (q (q (q (w 0x1d14387874917fa 0x6540ad869b0de6 0x251c5dd828d0d1e 0x17843aa85f50ea6) (w 0x16c3404227875a 0x1d4c4a38bbb0dae 0x26a4113892b0bea 0xeb42f087550566)) (q (w 0x1804637827880b7 0xd8c02d896d0636 0x89c29b83a705da 0x2eec4a3819502b6) (w 0x1a6c4d485f50ea6 0x1d5414682b30d1e 0x1c3c3a486f30bc2 0x16e1d687450e86))) (q (q (w 0x14dc1d382ed15f9 0x227a113c2b31352 0x6f45c342799352 0x89c13c83a30cee) (w 0x1d24149895f0e7e 0x22e410882b30e1e 0x1a3c0ca815b0546 0xeb44a3851b051a)) (q (w 0x25b418d805b014e 0x17442f542278e8a 0x1d244614279838a 0x6540ad87430e1e) (w 0x89428d828d0d1e 0x9ee04d83ad128e 0x18641f48c1d17cd 0x9ec49583a706c6)))) (q (q (q (w 0x89c3a0889f05da 0x1c3c3a4896d0636 0x16c07487450e86 0x6540ad82b31352) (w 0x251c28d828d0d1e 0x2214340415b875a 0x15044a3821102b6 0x17c202dc05b075a)) (q (w 0x1d4c1e3815b97fa 0x56a02dc3ad00b6 0x16c3aa85c9075a 0x2144151405b8e8a) (w 0x251a113c92b02b7 0x43c379427b8422 0x177c36b83f50527 0xd3e3a2854485db))) (q (q (w 0xa4e1a782930dad 0x294c14789070b01 0xa4c0898741003e 0x4343a2834f0dae) (w 0x1cfa147c6b705da 0x16c3a384cf0e4e 0x43435b8351082e 0xa4e379828f0eaa)) (q (w 0x8be117801d18b5 0xa4c08786d70d6e 0x133a149c6f30e8a 0x1d54393873f09c2) (w 0x1d1c06883db051e 0x1bcc08686b70526 0x1bcc267873e851f 0xa3c08887408527)))))) (q (q (q (q (q (w 0x1d14619428f8de6 0x293c4b642ed851e 0x21c07a8c52869f 0x21c05d8c5281eb) (w 0x752043c021109e 0x844278041008e 0x2ee17686b6808f 0x1044b680f50185)) (q (w 0x2e3c25386b68083 0x43405d801d0d6e 0x4743a040bb851e 0x2ec36b828f0226) (w 0x30e0db80fa8177 0x33fa05dc0bb0d6d 0x31e419880090062 0x60420a84170b12))) (q (q (w 0xd7c07140318306 0x1d04340805881eb 0x1f84044873f13c2 0x1d240538095076e) (w 0x1d4c05d87430e1e 0x1cfc4ff848083ab 0x139c47a82670336 0x181c05d87450406)) (q (w 0xa14240428f851a 0x7408f874513fe 0x17a407642ed8346 0xa3c11582ed0e7e) (w 0x7405d87491032 0x2fc09485af0ea6 0x75436b863d1352 0x181c2dc82b30b5a)))) (q (q (q (w 0x1d1c00f8755051a 0xa2c54f428f823e 0xa2e044828f0e82 0x2af2147c74500a9) (w 0x47c14782ed8cae 0x309c1458561003a 0x7408f8417109e 0x2422147c1a30e8a)) (q (w 0x47c3a2828f1916 0xa2e044828b003a 0xd94231820f10b5 0x2f9c13380a2851f) (w 0x1cfc14787531776 0x18f41e98d3d0616 0x1d3415983db109e 0x16c23e8367082e))) (q (q (w 0x743aa87470516 0x47c3a28589003e 0xa3e08f8c308517 0x181c2dc85ad03a9) (w 0x1b5c3a3828d0566 0xa2c08f8ceb1866 0x2ff423641d58e8a 0x9b42b5428b8176)) (q (w 0x7560ea86b686a3 0x77a1d1cae50bc5 0x118442442818502 0x12e463d81a509be) (w 0x2d720c3c1870caa 0x1c15f8a51003e 0xad20c3c4b9030e 0x38438444618fea))))) (q (q (q (q (w 0xa1c1cb40e18efa 0x120635a8388872f 0x2cdc27883030829 0x14de1ad85ee89bf) (w 0xeb414f45b99252 0xfd407085b9082a 0x15fc28c818b1126 0x7c08684af0b06)) (q (w 0x16e426f40e18902 0x60408684af047e 0x386240801f01c2 0x232c46f801f0551) (w 0x386070810d1126 0x4343c182a90b81 0x14dc20a418b881a 0xaa608683c70552))) (q (q (w 0x1dbc37d81150db9 0x27dc1f685b8822b 0x434154811518ae 0xa4400f8115881a) (w 0xc043c442a981c2 0x104462b83ad1112 0x7c0c5811507ea 0x43407082a9071a)) (q (w 0x2892070c4af098a 0x153a08acb33034a 0x118421b418b86ce 0x12bc1488c708553) (w 0x10341928bf28523 0x116a192c1ed1126 0x11741be440d84d6 0x17442d386890cc2)))) (q (q (q (w 0x31ea109c2130432 0x5d42b582671b1a 0x1d6c3af87110426 0x3842578563098a) (w 0x10de15188b911fa 0x5d60ba8b3d0111 0x5d410981ef0eb1 0x15fc28c84ff0262)) (q (w 0x158c2628437050e 0x22e447e80e1095e 0x146405141758546 0xa1c2c1857f07b6) (w 0x5d420d836d0f46 0x83c2508541095e 0x2e640ae844682eb 0x1ddc143841b0eee))) (q (q (w 0x12840ba87710eae 0xad4471820f03da 0x15ac3ab4175864a 0xe241cb8a7304ce) (w 0x25c43d041ef895e 0x1c04143858307b6 0x12840ba87610f72 0x7b4158888303de)) (q (w 0xc9414880e1095e 0x10343ba4175841e 0x84a0f7c8af0e02 0x5743cf88d714f2) (w 0x93c10e80d3025e 0x1314135851711d2 0x70410780e10ac6 0x23f409485af0c1e)))))))) (q (q (q (q (q (q (q (w 0x5d40f782a31172 0x170a143c291064a 0x99c46b857f0a32 0x34c288845b02ba) (w 0x12bc0f682870ee2 0x34e0ba820f064a 0xcb2143c41b0e05 0x12bc2bf85190942)) (q (w 0x8741438212865b 0x99c0bd856b11ae 0x1bbc37b86ff065a 0x23f445c81ef01a6) (w 0x83c0ba81c10546 0xa440708563098a 0x2a2c08a40d3864a 0x12bc2bf83890a32))) (q (q (w 0x7be2b580b482eb 0x7be0f7821d0169 0x66410e803d0ee1 0x79c0f789530a32) (w 0x23a42758a8f0896 0x5d4133850b0302 0x38425781ed0382 0x16bc06984b90522)) (q (w 0xa8c45c87e70252 0xd542bb403d864a 0x4542fe850b02d6 0x2bcc2be4115895e) (w 0x182c3f381990a32 0x29cc3ad87570406 0x12e4275844b0ed2 0xe5c1338181007a)))) (q (q (q (w 0x7b406981150712 0xf619280e1095e 0x1562069c19b0851 0x288404441158a0e) (w 0x7b42638af302eb 0x350c122803d022a 0x2cdc18184f083cf 0x60426389291672)) (q (w 0x7b412281e70b06 0x454257823f003e 0xeb407241e7807a 0x29cc3ab85191672) (w 0x2e942be875b0ed2 0x454257823f003e 0x24a4476817481cb 0x12bc11f81ef9092))) (q (q (w 0xf40f380e5022a 0x3960f680e1064a 0x39446f856b0edd 0xf419280e1022a) (w 0xb140c3817481c3 0x160c01e838d03da 0x12bc07082670afe 0xe5401e838d03de)) (q (w 0x38413385830afe 0x4fc0fa403d895e 0x39617b8a5e81c3 0x138208ac10d1891) (w 0x1b4228418787b6 0x30e28c80c283cf 0x7be1b1838306e1 0xf4a0fac51b0591))))) (q (q (q (q (w 0x50c68d423f94e2 0x2bb40b9816a850f 0x89a0b9c8a9001e 0x39455e4291875a) (w 0x87410140e588c6 0xbde45382b28593 0xc0e26d85910295 0x85e1698463042d)) (q (w 0xc9644d88ff0efd 0x182196c3e309d1 0x18245dd860f0d36 0xf8c196829d0c7e) (w 0x1d543a386f306ce 0x16e3a080bb00b6 0x16f214ec58d11ed 0xd240d9432d8926))) (q (q (w 0x8d6108823486ab 0x13d21b1c3ad0329 0xb821c4c7e101b2 0x226c3ab438d80ce) (w 0x18c54d4325864a 0xb7c29282f706f2 0x68c5fc406385c2 0x10a41c18c1e872f)) (q (w 0x1036565829d0ad6 0x101c443824913e9 0x9448c44378436 0x9d2223c26d11ea) (w 0xade15d82b9056e 0x1e0215cc32305fd 0x9ac39242b7856e 0x183c45b81848577)))) (q (q (q (w 0x117625e8a508647 0x11fa240c01103a5 0x120417f82d5062e 0x40425e858b087a) (w 0xc0028273028e 0x4045ae8a5084e7 0x3aa240c273097a 0x4041fb843d09aa)) (q (w 0x3ac004855e81d7 0x12f452884810a1e 0x3fa075c2730202 0x33b40e7847503ce) (w 0xcc4242800f067a 0x11fc4ef82c1062e 0xdcc57b8ca883cf 0x3fc08d899e867b))) (q (q (w 0x118c29f40fd81fa 0x38c07e82cf109e 0xb4019827d067a 0x2c00488d508fe) (w 0x12f400f803903ce 0x8dc13982530202 0x92a016c97d01d6 0x12c0fe88d10952)) (q (w 0x12f456182d71552 0xe8c1fb40338202 0x2421e83730066 0x110c16b82f9062e) (w 0xafc08084bd1586 0x2d0c2214033805a 0xb4c01684bd1586 0xe1a019c1010066)))))) (q (q (q (q (q (w 0x2d04071824b0aa6 0x12e2c7802d0202 0x6400b85551689 0xe1c0088451000a) (w 0x103c17f8b4105c6 0x46025802d0202 0xb440088b410495 0x12f42da8b6d0a52)) (q (w 0x163c01682bf0202 0x4416a8b6c8023 0x11fa008c101097a 0x121419c4017897a) (w 0x522008c0330022 0x33fa016c1770aea 0x3f4200884f0792 0x52411b817b0072))) (q (q (w 0xdcc11889770b16 0x2c004802f0056 0x5da001c2ff0006 0xe2015c5750286) (w 0xb5c401833f109e 0x1c2f184630aaa 0xbfc016817f02fa 0x359c008802b003a)) (q (w 0x8c41fb825d04ae 0x162c18c843d06e6 0xbe00880030056 0x155442782ad0071) (w 0x7416b84d9067e 0x100407b83fa8067 0xe45de82f68097 0x1b4025808301fe)))) (q (q (q (w 0x8ec35b40eb86be 0x20c07f8039177a 0x11440db806b0096 0xbec108804f01d6) (w 0x118c220856105b2 0x14fc01982d10786 0x63c0bf817d11ce 0x140068475005a)) (q (w 0x162c00e802b005e 0xbfc00880030632 0xae2318abc8007 0x1a6442180d90cd9) (w 0x51c339883f1076 0x60c56a402d87ee 0xfcc00280810096 0x52416b846305da))) (q (q (w 0xb4002800d039e 0x4422882310c3a 0x10041ed801d0a32 0xbe13183f307fa) (w 0xabc06284630d01 0x300416c82110882 0x4a404e85f705ee 0x1362025c84f03aa)) (q (w 0x2c54422853f0aaa 0x150c20085890072 0x99c0eb88ac809f 0xac4025863d10d2) (w 0x13c5d883db0566 0x2bb409d8003035e 0x1cc567800500da 0xb3c161835f06e6))))) (q (q (q (q (w 0x14641fe84010b12 0xba025c0110a86 0x524027800311ce 0x2423a81cf15da) (w 0x12c2a18451000a 0xca017c589059e 0x5e40be88a91552 0x16241318c9b0006)) (q (w 0x213c664400380de 0xe2019caa915da 0x13644278555055e 0x13e2a184010b12) (w 0x331c220801902bd 0xcc0278b1508c6 0x1e7200cc58900de 0x1e0c3c687910cda))) (q (q (w 0xfdc00180cb0032 0x114428c831507b6 0x12c118861d0a86 0xbc008801d059e) (w 0x2c01688a88007 0x15d439a8039109e 0x18740178003046e 0x146402584510462)) (q (w 0x742a183fd0022 0xe16783db0b12 0x1d9200cc1a30e19 0x301c600402d8326) (w 0x201c2fb89c703f6 0x44c36f402f856e 0x21435d40338ee2 0x13e47d86dc8097)))) (q (q (q (w 0x652036c21b06a1 0x1ce229843505d6 0x20941e98a951181 0xadc1b383b3075e) (w 0x3ae0d18b66810b 0x4b4099843b0e31 0x3f6142848681ef 0x29207fc2350ad5)) (q (w 0x235419d40a58246 0x1f02080c5891602 0x1e8400f812388fa 0x162458e41478f72) (w 0x5e615b8a468293 0x60e2c4820f08fd 0x271c0c7c0cb0341 0x55419788c28327))) (q (q (w 0x8dc3bc81d10a1a 0x4a4049860f0e9e 0x1d943d8871d05c2 0x15aa049c2b70e0a) (w 0x230a0f3c7790742 0x79c0e881bd02aa 0x1d943d8871d07fe 0xadc3bc8c730742)) (q (w 0x7ec2d18c0883a3 0x8d615b809d13ea 0x1020e8cac703a1 0xf3431a4041808e) (w 0x20cc4d48347008f 0x92e3dd8cfd0566 0x15bc11e835f0185 0xa3c3e683ad0d06))))))) (q (q (q (q (q (q (w 0xacc4d486c919d6 0x30cc364423d801a 0x3411e86e704a7 0x95e21f858a847b) (w 0x95c3b2809508d9 0x8dc3bc81130f4a 0x8f6373823d0e9e 0x8f4129c00d04a5)) (q (w 0xd3c59482d6847b 0x3ec03b81ad149e 0x1de040800d0d92 0x8f40d6c11f0d91) (w 0x82404782e0847b 0x5e41d6824084bb 0xf6c1ee83e1082e 0x904179869c84e7))) (q (q (w 0xd1450384210022 0x34f41eb8b3b18ee 0x4342d2864f04e6 0x1c743b28c4d0e62) (w 0x4a440387a50f62 0xad43fa82b30c7a 0x57c350427d856e 0x143a7827d01ba)) (q (w 0x7402b8009001a 0x57e11e801f0f9e 0x14fc1c88395082d 0x1b9c04f886d00ee) (w 0x7c00e810d0226 0x8dc3bc81cf047a 0x121c3b2407782be 0x34002826704da)))) (q (q (q (w 0x3fa156c2370ef2 0xab439b8765189a 0x57c11b877900ee 0x1de11e801f0f9e) (w 0x31340afc26d01fd 0x1cdc11b87790eca 0x1406e8b04847b 0x129206ec009001a)) (q (w 0x214418f83a70762 0x2542e38d410712 0x1e943d883670092 0x3a415b86e70eca) (w 0x1f3c06e823700ee 0x15143644049847a 0x8f43e7804901bb 0x94c3734049801a))) (q (q (w 0x8dc3bc80490226 0x105c594884e847b 0x205c0c0805484a7 0x94c1fe834f13d6) (w 0x27c020823d003a 0x1b2408986e70102 0x8dc3bc8049021a 0x23145324049801a)) (q (w 0x3264314838b0eca 0xf1c1a78ac50f9a 0x1243a78005075a 0xd9c00685450102) (w 0x1f32002c7a500ee 0x106410782170142 0x105c427833108fe 0x162400e8027000a))))) (q (q (q (q (w 0x46c03b87a50012 0x30cc00685450f9e 0xa42002c6c9001a 0x1dc024874f013a) (w 0x85c10740558f4a 0xcc40fa847f0f9a 0x9c20b87cf109e 0xa3c2c4801d003e)) (q (w 0x24006836700aa 0x1243a780770f4a 0x6b436480050dce 0x1465982e0800b) (w 0x1f3446987648013 0x2240d380a514fa 0x1de436485450f9e 0x240868c73084a))) (q (q (w 0x1438287a5001a 0x8dc0e84009813a 0x243a7873700ae 0x316c3644009800a) (w 0x289a02ac00d0093 0x1402a8039003a 0xb6c55f40558012 0xacc12083e30c7a)) (q (w 0x7c11b87cf0e9e 0x1e943d8871d0072 0x1f3a03bccb30e0a 0x1dc02440a5806e) (w 0x140068055075a 0xfc405240498012 0x1c143d2896d0636 0x29600680dc80ab)))) (q (q (q (w 0xdc14682c7123d 0x1c743e680a50f9e 0x1de438287a50f62 0xadc00280090026) (w 0x84455c83fa814b 0x32c401b856b0636 0x15438287a50f9e 0x13b45838604806f)) (q (w 0x29401b83ed024a 0x1243bc801300aa 0xde00680050012 0x15620a8b190d91) (w 0x1c143d285930499 0x1541f687cf1966 0x340028037024e 0xd141eb40558092))) (q (q (w 0xeb415982410c7a 0xdc11b874f00aa 0xf6c0028cb30f4a 0x1c9c36440378092) (w 0x8dc3e7874f04fa 0xe400e801f0802 0x1402b8049006e 0x2343a740378012)) (q (w 0x24a02ac2370093 0xe4373805704ae 0x32cc01b842500aa 0x109402480050012) (w 0x160028cb3006e 0x168a004c2b71271 0xadc2d24037856e 0x15615b86188093)))))) (q (q (q (q (q (w 0x167202bc2b70b31 0xadc3f64093856e 0x37615b83e8814b 0x28f2092c2b70e65) (w 0xadc39d41ad856e 0x8f615b8acc83eb 0x1572126c2b712d5 0xadc04c4253856e)) (q (w 0x35615b80d48133 0x1ea0e4c2b70391 0xadc1e0407b856e 0xab615b88c284af) (w 0x162157c2b71245 0xadc6504059856e 0xb4615b8bd6858f 0x1a42169c2b705e1))) (q (q (w 0xadc2b942d5856e 0xaae15b82aa85c7 0x18a000c2b70001 0x4841404063856e) (w 0xa7c061823a8503 0x7840e483d88187 0x8ec061829f06be 0xbb600f832a856f)) (q (w 0x24d2178c01f1989 0x12fc43742f9803e 0x5be00f816e85f7 0xdda18acc8918ad) (w 0x120c3024317846e 0xc6e10881848633 0x1112195c53b152d 0x1edc156433d819e)))) (q (q (q (w 0x254292433f8e46 0xd4609d8856869f 0x2dba1b9c23d1731 0x99c2b5437788c2) (w 0xacc27c8826870f 0x88404b856f0476 0x874352818c8713 0x112c5bd8438831b)) (q (w 0x1fd457384ef0276 0x1b3c15a835b0356 0xe2e04487c10976 0xe8e37680ed0dbd) (w 0x3b21e0c46d0f51 0x5044d843e9836e 0xfc62c483ed8112 0xfde0bc83e107a5))) (q (q (w 0x140c390847d1311 0x18f445c851b017e 0xacc151818b1352 0x814128442586ce) (w 0x12fc1f642058406 0x18d428c80f484a3 0x30cc37340f58d26 0x1e4463986c90226)) (q (w 0x7c417043ed8ef2 0xf6c0ab41f187fe 0x10fe24985308877 0x7ea220c4c7001d) (w 0x70415185a9013a 0xafc224813b1086 0x110e32284c1001e 0x114e26082bf0891))))) (q (q (q (q (w 0x7b4221845d02ed 0x110e00782bf0c8a 0x1d141dc801702ed 0xb0415f86450886) (w 0xce40bb4017801e 0x191400b84410772 0x5e00782c1057e 0x191400782bf0115)) (q (w 0xafc0b18a508117 0x5c007864518ca 0x10fc33940178116 0x22416e84bb0d32) (w 0xa0c46f408b9076 0xa34226868f0332 0x38c28c8b710ce6 0x1e7428287990b12))) (q (q (w 0x192c2a5885f0116 0x1914161815d002e 0x1e0a045c089001e 0x38e20d852f0622) (w 0x22c43582dd0d32 0x5c325800f02ba 0x192c0ae80e28117 0x12fc0078699002e)) (q (w 0x160c135820081c7 0x23ac2d7879d049e 0x11440db82cb0252 0x131c22883170586) (w 0x5740bf817b01c6 0x210c00782c30c8a 0x1e72045c0890116 0x8dc420826d054e)))) (q (q (q (w 0x36428884450e8a 0x2e4c3c681711086 0x3c0ae82b511c6 0x5c325886b0116) (w 0x249417b40e39076 0xb7c292832705de 0xb7434c85310a66 0x57408480d90eb6)) (q (w 0x21ac00786490c8e 0x11420b8c0170c96 0x152c42182cd036e 0x5c4170809d0e8a) (w 0x3c161864502ba 0x65a071c0e31076 0x39a0b8c14d0346 0x5f40bd869903e6))) (q (q (w 0x20ec435816702c6 0x18f40b882370d1a 0x21ac00b808b0566 0x38c08286bf021a) (w 0x127c3a74017801e 0x38e00680168117 0x80a073c0cb0d41 0x5c6296822303d2)) (q (w 0x5de3b880d90ead 0x15045f383e303c5 0x5fe0d38ad482fb 0x222077c0ef0e15) (w 0x44437a4197935a 0x7a613887d483c7 0x7ce22d82970b65 0x1df2100c1910111))))))))) (q (q (q (q (q (q (q (q (w 0x306c660424f8e5e 0x8b401a8680854f 0xbbe06b82e0857f 0x1a820e5c1cb1a75) (w 0x33218bccc7123a 0xc9e2c482e10196 0x62a19cc0d902bd 0x2541e040018002)) (q (w 0x57c36d418b876e 0x3645fe815f846e 0x62c36f83b988da 0x16b400f8b4f105a) (w 0x524366418b8566 0x20640004149876e 0x1bb436d851b017e 0x52436986eb0dbe))) (q (q (w 0x26a400f81ed046e 0xa3430382b30c7a 0xf4a000c18b048a 0xd1408f83e384e6) (w 0x1c846b186cd017e 0x26a42d687a90faa 0x2a8221fc2b30c7a 0x6b4050850108fa)) (q (w 0xedc36986df0dda 0xb841d5839d087e 0x15c40008b5117fa 0xacc15889a9118a) (w 0x1d8a000c01f003a 0x11b423e86b910de 0x30ba21fc0890b12 0x1d743608061023e)))) (q (q (q (w 0x25429a8177087e 0x16b411b801d127e 0xa3434d86070566 0x400f83ad105a) (w 0xc9a21fc2b30b5a 0x10fe21f8441812a 0xc5a0afc0d902bd 0x1b440af86d90396)) (q (w 0x1b7c376836714d2 0xacc31e843f0dba 0xc5e000801f07e2 0xbdc388882507ed) (w 0x26a41b38515017e 0x105a1fbc2b30c7a 0x2fa408f82110666 0x7541fb875d0d82))) (q (q (w 0x16b400f801d0a6a 0x15c409485f70566 0xeb441682b1118a 0x16b45fe8001003e) (w 0xc5c1d883b50566 0x618b8bfd064e 0x32c04481a10dc9 0x1cc4170847d0db2)) (q (w 0x436f86ed0dae 0xc5c5fe82b30b5a 0x2fc11f4001803e 0x1ea439083ab06ce) (w 0xc5e1db83b10156 0x146c13380a3169d 0x1bb45f383671a7a 0x7c18b86eb0dbe))))) (q (q (q (q (w 0x74086841707b6 0xacc31e89a9075a 0x415888c50ae2 0x5dc27087708147) (w 0x1bd408e86b8862f 0x8dc05d8be90667 0x4a42fb83db062e 0x72c07384e88757)) (q (w 0x8dc1f8804f0ee2 0x43420b83db003e 0xacc31e83ad003a 0xca073c0a30002) (w 0x1a8406584e11236 0x39c05d823b036e 0xf6c089810f0756 0xeb400e810d082e))) (q (q (w 0x39e00080af0156 0xc2c42782170305 0x11f41e986d10dca 0x1b7c376836714d2) (w 0x18f405180e70dba 0x105c1ed801f0566 0xeb400e8001021a 0x28e0a4818a8003)) (q (w 0x11b404484090d71 0x39e1f885890802 0x105c08f846d0d71 0xe400e83ad01ce) (w 0x39e04a8001046e 0x52638b80630f41 0x404a80e7002a 0x1d9406d876281cf)))) (q (q (q (w 0x11b40c1c01f0ed6 0xe320c5c3ad0802 0x62c20b846d1a7e 0x741d6861d0022) (w 0x215c16887648317 0x2094024813b068e 0x22416f86b9005e 0x1c443af87610e7e)) (q (w 0x4a423682ef1066 0x5da017c18b0566 0x7d420b82d1054a 0x47c3d287a3086e) (w 0x19d434d85f717de 0x187400885ad0c0e 0xa3409482e109a2 0x1d1c3ae81490566))) (q (q (w 0xbc38b879f0f56 0x741d6809501ce 0x41d883b5003e 0x35a4350402f8146) (w 0xfc40e685750072 0x6dc23240a3846e 0xbe220802e81cf 0x1bb436f83b90db1)) (q (w 0xc9a017c02f003e 0x401780a317fa 0xd7c11f82f6805f 0x26a431e80fb017e) (w 0x8ec159853f036e 0x8dc3848b5107de 0x1ed4390824f021e 0xf6c000801f0f52)))))) (q (q (q (q (q (w 0xeb400e810d082e 0xec41db80af0156 0xc45d7418b805e 0x6c43bc80db0eee) (w 0xcc025877f07de 0x162411b8039009e 0x740868417003e 0x44c0c58001075a)) (q (w 0x1ebc5034031805e 0x35744f48d3d0363 0x22b420c818304fa 0x7c00880030c3a) (w 0x199400e841707b6 0x18f44d480bf0562 0xccc3ab41f58566 0x8c2168434847f))) (q (q (w 0x34f41ce80e7104a 0x105c1ed81f513d2 0x18f409883ad003a 0x6fc15188fd0566) (w 0xa9608e86fc8047 0x8c01780330d82 0xc405d823b047e 0x2ac0868113021e)) (q (w 0xbc1d883b5015e 0x213a011c18b0002 0x43420b803901ca 0x8c051801d005e) (w 0x22a41d680010316 0x39c17b40318b12 0x112c3ba8af1086a 0x4ec48d8abd0062)))) (q (q (q (w 0x6dc2fb88fd03f2 0x44c11d81290546 0x2ec05780ab021a 0x40c580230146) (w 0x1532011c02f075a 0xb9c42740319ad2 0x426783d10da2 0xbc086841707b6)) (q (w 0x1b4c37083ad003a 0x18f437686df0dba 0x600f80230566 0x2a0c45e81a30095) (w 0x8c00086d90112 0x2f72000c589005e 0x26a433f8bfd0712 0x24ac3d440238566))) (q (q (w 0x24fc0c78088805f 0x14641af83e48067 0x18c434a86830736 0x28e11681cd0a4e) (w 0xb84303815905c5 0x8b4146846b09ce 0xacc27d80c28157 0x222072c221015f)) (q (w 0xa146b3418b8342 0x1f840198768831f 0x19fc3188095100e 0x146c37840338f52) (w 0xa3411b87ab0d1e 0x7c0d0c023044e 0xce04a80010066 0x1dd2110c34f0f7d))))) (q (q (q (q (w 0x14943a5423f8a4a 0xea447a8ce28667 0x16b44d48607105a 0x7c00082b3051a) (w 0xe1c272434f845a 0x8b401c83f1069e 0x40088237047e 0x25400880010666)) (q (w 0xcc1c780110442 0x8821a7c001003e 0x25c019801101ca 0x8a019c001069e) (w 0xd3e000824f046e 0x251a1c3c1130efd 0x8dc1c381a10152 0x8c1a7801f0002))) (q (q (w 0x149460740238002 0xd3e04a80a9847e 0xcc0118011046e 0x39405d43878002) (w 0x8841c38bfd0713 0x401980230022 0x1f1c23e87d48047 0x2540d080338f52)) (q (w 0x6860008023003e 0x109c044819b050d 0x3f43b4428784da 0x1f543d4838f050e) (w 0x149c09442878ea6 0x8443ee8769039a 0x1ea43a983f1050e 0x1df404a801f0faa)))) (q (q (q (w 0x149c3b442878086 0x8ec0368129036e 0x1df412782871196 0x7c11087d50342) (w 0x8860008023012a 0x16b46b1811d0d99 0x1ea411082370566 0x8b415f823e8443)) (q (w 0x1fc1f285b6850f 0xe9c0f5838506be 0x16ec4d485190162 0xacc14f846d05de) (w 0x28c3ae407f81d2 0x1c5c3cf87710156 0x75203fc04300fe 0x884143807f015e))) (q (q (w 0x8c0d080430002 0x2a415f82208047 0xd2021c0010046 0x2bc05d407f8226) (w 0x8c054804300fe 0x8e00082210342 0x23d4133848717f5 0xa343038bfd0ad6)) (q (w 0x8e04a80228087 0x7543a38bcd05c1 0x8840d080e500ff 0x8c11b8bfd0002) (w 0x8c11b8bfd0712 0x8e00081a10442 0x1b6406c85d30599 0x89410481b7039a))))))) (q (q (q (q (q (q (w 0x1bac37082110456 0x28e0118bfd011e 0x149437182270021 0x1092058c6df0157) (w 0xc0413d8209036e 0x8c37686eb0002 0x1b74051804281cb 0x39401c81070046)) (q (w 0x2c40478bfd07e2 0x436f801f0dda 0x10e01186db08de 0x16a4428818d074d) (w 0x2ff405540a38fce 0x1b7c02182370002 0x11f436f40438046 0x1bb401180430dca))) (q (q (w 0xdca055c023003e 0x17c292846d083e 0x2c618882b10cca 0xfc40af80fd0db1) (w 0x12432780b117fa 0xe436f831100be 0x1b9436e86d30002 0x8c00f86ed0156)) (q (w 0xfa436c40e58086 0x1b9a0c6c3e501f6 0x112c56581c711de 0x162414f8195052e) (w 0x7437686db0002 0x394146869b0d1e 0x8c00f86eb0dca 0x1a0411d40438086)))) (q (q (q (w 0x3ec0c681b70dae 0x1b6c00083a706be 0x26a436f86ed0156 0x7c15888370566) (w 0x41c02185190046 0xa04368404381ca 0xb8436c80cb01a2 0x8dc5fe802308da)) (q (w 0x34601186df0086 0x405782111089 0x8c05586d70dd6 0x8dc5fe80d1021a) (w 0x1a40ec40238086 0x34c410880890286 0x16b44d4860700b2 0x1dc4159828d0b76))) (q (q (w 0x89c01187170f3e 0x162021c001012a 0x18342dd85ad0c0e 0x1dc43a382b3051a) (w 0x89c02187170f3e 0xe2021c001012a 0x47c204406983aa 0x162400a80890a72)) (q (w 0x15d2055c3f10002 0x2ac01c40318062 0x8ea055c043012a 0x5dc21b821b0392) (w 0xb842d686070bee 0x254159828d0252 0x1640bb40af80d2 0x8542dd85ad0c0e))))) (q (q (q (q (w 0xa341708137026a 0x25400080af0566 0x110402180ab00d2 0xc8c09d81f88087) (w 0xef4060805080b3 0xaa028c03f082e 0x1441fe884f002a 0x3544025804f003a)) (q (w 0x560118043021a 0x540218001069d 0x22460a86c0802b 0x2ff40008589044e) (w 0x2c2015c015046e 0xc9c0d687630c9a 0x19942ff846d05c2 0x30dc22440438562))) (q (q (w 0x2ae2c4841901ce 0x1e8c3d2834512b5 0x1fc05580430f56 0xea41d382d90a92) (w 0xa8c33285f710a2 0x400882b10252 0x5411b8bfd003e 0x1d82021c0230056)) (q (w 0xb7c0a4832708da 0x2ff4199802b0482 0x5411b80430002 0x1b0408782a48087) (w 0x3452057c043002a 0x1c0a058c58908be 0x43c69280771aba 0x35743644077803e)))) (q (q (q (w 0x1dc08e86c70d9e 0xea41d382d90156 0xa8c33285f710a2 0x2bc05882b10252) (w 0x25c08680010022 0x5411b80430176 0xae011802b003e 0x14e408e85250e01)) (q (w 0x2ec04b802b021e 0x400a82370086 0x2240e58866802b 0x2ff41f8815f0db2) (w 0x1b740118227011e 0xc04371801f0dda 0xae00a86df0002 0xf6449b83dd14e1))) (q (q (w 0x40c4d4863d19e6 0x89c159802b0136 0x1b4c370800106ce 0x5400f86ed0dbe) (w 0x11dc67786e68057 0x124327841f1aba 0x8c158805f0cca 0x7c376801d0da6)) (q (w 0x4437283110866 0x10e00a86df0056 0x198c28c869b0ad9 0x10642318d5d0ab6) (w 0xff4001884f0dce 0x12c028854907b6 0x443728043021a 0x1bb436f801d0dba)))))) (q (q (q (q (q (w 0x540158039003e 0xf6c20140438046 0x43402581b700a2 0x3640af826d0746) (w 0x20dc1f880fd0db2 0x1b8c29282b117fa 0x1b6c01580390086 0x7436e80230002)) (q (w 0x5400f86ed0dbe 0x357405886e68087 0x2b1436880ab0242 0x18f433285f71486) (w 0x4a437282d91352 0x4412082b30562 0x2ff429286e30056 0x1bb402182370dae))) (q (q (w 0x8c00a801f0dbe 0x27c0b940018002 0x84444c84cd1496 0x50c00085890646) (w 0x8e01b85dc802b 0x92015c58915d1 0x4fa012cbe9052a 0x2fa40fd821f0046)) (q (w 0x10e09485f70382 0xba028cc9b072d 0x1e1c017c8510146 0x9448c407790a2) (w 0x9630785f70b5e 0x2d6204bc09d0961 0x28e16f84390896 0xaa055c35106d1)))) (q (q (q (w 0xacc2d6810b0196 0x231404582f48057 0x16244e940af8562 0x4a400a80348163) (w 0x1f404440158112 0x34600a80c1841e 0xfc42c48bb115d9 0x2ac36040e582d6)) (q (w 0x2ae16f85010f46 0x1eac5ad836704e9 0x11f419c876281cf 0xda465e88f481fb) (w 0x181c07e87a30eba 0x14a07ec2df051a 0xb7c07380fd02ee 0x3f600f80d1028e))) (q (q (w 0x58c0d28c3d0145 0x1624055808f01fa 0xacc4d480d1028e 0x22400a82a311fa) (w 0x194411c836e8147 0x3f404785010217 0x23f415989a90002 0x540a380270546)) (q (w 0x3f605180d1003e 0x1b1c3818d6b00a1 0xd9c0d48a690f1a 0x9c1f880010216) (w 0xa8c47e863d003e 0x199416f80e70566 0x5405181470562 0x22407e801f01a2))))) (q (q (q (q (w 0x6ac4e18c2a802b 0x340401286b90eb6 0xb8429a839302ee 0x7c00e80010b12) (w 0x15c415985ad0252 0x9600a82b1118a 0x75439f839300b5 0x5400f8025013a)) (q (w 0xa343038446804b 0x1daa028c2b1106e 0x16e3d587550e62 0x274608821d07f1) (w 0x17dc2c487550efe 0x11f43a340a38252 0x11f43b840d18e9a 0x66406888c7043a))) (q (q (w 0xa3434780a30a36 0x112c00f80150066 0x5ac596830309b2 0xce00f8589095a) (w 0x28e3d5863b0ea9 0x83c00a81010049 0x342012c46f0066 0x51c05580a3013a)) (q (w 0x26a400f8089004a 0x9601980150566 0xce3aa819300b5 0x7543a38cab0de5) (w 0x9cc1a283d28157 0x1c441b380bf05ee 0x19c028811b0eba 0x2744e3819302ee)))) (q (q (q (w 0x423780330156 0x18f44d4801f003a 0x22415888c50ae2 0xce00a82b30b5a) (w 0x1d5402d809d0055 0xacc2d68089003e 0x46c1f1402b802a 0x2fc17b8703068a)) (q (w 0xd9c51785ff08fa 0x18f44d4801d0002 0xac446285710cca 0x2ae15985ad013a) (w 0xbdc26582f315f9 0xd141a0830f113e 0x124c00c815d08f6 0x2ac38b87a30d82))) (q (q (w 0xa3433a80d1013a 0x23142b886651352 0x9c15980890562 0x54012801f0066) (w 0x61c20b40158056 0x24dc17b83ad0206 0xd9c15989a9021a 0x36a418f83ea8033)) (q (w 0x1f5406c8d3d0a3a 0x14640f08d03038a 0x17b420e850309fa 0x15c01b86410c9a) (w 0x2fc074801905be 0x1eac6a9872306ce 0x2314159863d1352 0xeea012c1ed0562)))))))) (q (q (q (q (q (q (w 0x148411380570c66 0x140c27e808f0262 0x1f420c8ccd0142 0xac44628001014e) (w 0x6416d808906ce 0x18f44d4801d017e 0x50c284402b8566 0x9401586c10112)) (q (w 0x7400f801508de 0x105a012c0c10002 0x36a41ed81030522 0x1eac5ad836707a6) (w 0xae159863d021a 0xb6c15581051b51 0x26a42ff80bf05be 0xac433282b30c7a))) (q (q (w 0xac4462857106ce 0x6400f80250056 0xd8a019c01d002a 0x1ea422584170a36) (w 0x2cb418184d9109e 0x5ac00f801d0b12 0x2c404440578f06 0x51c16f83690276)) (q (w 0x1e8c146868f00ae 0x29e01280e480af 0xb7c20d88f30bad 0x9c05381470ca2) (w 0xd4c36087a300ae 0x4012802b0066 0x23f4086801f003a 0x29c2012c0150546)))) (q (q (q (w 0x10741e984fd0702 0xdc20b864d07b6 0x6411380bf075a 0x1eac39180a306ce) (w 0xacc31e89a9021a 0x2ec04e82b1118a 0x26a428082aa8067 0x2c2411382eb0566)) (q (w 0x35c15888c506ce 0x105c1ed84e107a6 0xd9c00c8227075a 0x66159863d021a) (w 0x11bc01980bb013a 0xac44628571004a 0x28e00e801f002a 0xd642e5884f045d))) (q (q (w 0x1e0c04480010356 0x5405186c106a6 0x52c0ab87a8814f 0x33041ed884f0922) (w 0x83c69883ad082e 0xacc4d4810d014e 0x11bc01980bb013a 0xac44628571004a)) (q (w 0xd4c3c1801d003e 0x189a053c0a3002a 0x7400083c7042e 0x49421d40ab803e) (w 0x27d40cc84170376 0x87428d83af075a 0x1a3c15187a900ee 0x27409485f7051a))))) (q (q (q (q (w 0xa9a03bc7170ee2 0x1dc1e380ab041e 0xd4c36080a70f4a 0x11bc01980a30f06) (w 0x43400f801d0002 0x2ec15888c50ae2 0x62019c015004a 0xac15888c50ae2)) (q (w 0xd9200cc01d003e 0x2ac20b8147137e 0x15c0138077078e 0x1e0c1a986c10f46) (w 0x274019802b0032 0x7400080250176 0xa8c47e810d003e 0x4640004015802a))) (q (q (w 0x409389ae8033 0x16245414015802a 0x5600a8088804b 0xae2c485f700b1) (w 0x346a019c26d0819 0x1b1a02bc1430346 0x13dc16940599596 0x28e03c820280ef)) (q (w 0x32e400781cf0d45 0x29e000880b002a 0x2ae2c481a310c5 0x2152058c5d501c1) (w 0x8741e040c18286 0xb840bb802b14e6 0x54034809d0252 0x30604480c10057)))) (q (q (q (w 0x27d40ee82490391 0x17dc45681d7138e 0x4a444188690b5a 0x84428c85650566) (w 0x118c03488d10ab6 0xfcc16282d70792 0x105c1ed800307de 0x7400880c1078e)) (q (w 0x5401c811b003e 0x36436040c18002 0x1ae4068c26d01fe 0x39600f86bb0d9e) (w 0x108407a80090c99 0x11344dd839f0832 0x1d843b5802d05be 0x7c00a875f0ed2))) (q (q (w 0x39607580e4805b 0x12416840e78112 0x2bfc05f80f506fe 0x1f043e787c9115a) (w 0x2dec3ea87230f6e 0x181400a87ab0716 0xacc31e89a91066 0x3a600f828d0d1e)) (q (w 0x2ae0e780ab001d 0x9d41af86b908a2 0x1d843b182df0622 0x18141f880150eba) (w 0x34606886ba81d7 0x2ae1f880150155 0x3d600f80150815 0x30407580ab01a1)))))) (q (q (q (q (w 0xe3c07480890157 0x39c30280f5003e 0x222068c0150182 0x11a2015c0d10056) (w 0x2ac24882cb1902 0x1814456845907be 0x1594441808901ca 0xf6c00f80c10b12)) (q (w 0x46c00e83c7082e 0x8e42eb80150072 0xac0008d030a32 0xfc0d18ca68157) (w 0x340403080890d72 0xb84434860f02ee 0xf6c00f85650252 0xf1c20b84c7109e))) (q (q (w 0x408d801d0056 0x2ac034809d0072 0xa4c65f402b802a 0x540338535138e) (w 0x8dc15985ad00b6 0x22201fc01f0056 0x66015803f0032 0xae00a83f10061)) (q (w 0x27417080cb15d1 0x642c4802b00d2 0xc604480150072 0x6401880250111) (w 0x219c05c84168033 0x108c0db83db17c6 0x11141ff888310d2 0x1b1c06c826d0aca)))) (w 0x15c36086cf0d72 0x7c086801d0002 0x6401a80150022 0x4b)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1826968),(1,9298199468923317624946),(2,16107331696),(4,1824024376250146892),(8,15772475506),(9,105563586183201),(10,1826931),(11,94018043199622),(12,1826848),(13,4464621020979015458849),(14,1827025),(15,2072799),(17,19797393426),(18,8523400170336316481711),(19,1135039063197114480),(20,16980074679),(21,122608097353885),(22,34349392301733927170680183420047854993620232650810),(23,127248592617462620597182486),(25,20771621605576233774097302412889178144),(26,15503646784),(27,27179368466),(28,122608432676978),(29,14966857888),(30,16980516919),(32,58638805916562366233976973),(33,299616249887777480767975899154),(35,12618036868312350785611),(36,27447803922),(37,105563317993505),(38,1892535),(39,107215269855265),(40,309519770349819128640803627040),(41,1053947873639006234),(42,1837523629186318408),(44,8633724813569673797692),(45,10552672619534757101600),(47,50032745381907),(48,7708108006276379231926934898696224),(49,4206321569047702142998),(51,12483526683),(52,1004408282234634294),(54,4611978784842451255321),(55,122608231604338),(56,563013732679770189),(57,113652235457531251960594505),(59,1393959929388077116456099580447658356863565858),(60,1116998272919142457),(61,2535600816101810032318700593831970),(62,129207784693935),(63,100059182268438),(65,990910677492433040),(66,57495885442121480975145892094381670418),(67,58638805916562366166868105),(68,174),(69,8855274924974552252467),(70,3691249690),(72,76472675203001665288863776),(73,26374062098),(75,1396179110363324454),(76,213858702868503),(80,563016481593114715),(81,792356585627828941550120304672),(82,517282369375258677201055587897399489036322),(83,71032620024015833535996049),(84,8486367048603638439958),(87,72544183289034427643879536),(88,6287799547125243822428282320912418),(89,563009333223759931),(90,1139532215182950464),(91,702645112874147868),(93,12214255649),(94,58829979648070),(95,190238463582227),(97,63473070155292609173970966),(100,9150666053128802877545),(102,15973441690),(105,97311141625888),(106,213858971303963),(109,552186545419059908800668328027),(110,30226576990133590396829724),(112,93702598165047054264844328),(113,107213860454534),(118,11585118278275161350194),(119,9298276037809067155484),(120,940939013525403965817992208413),(123,24026857507),(124,886437612163876186140134916160),(125,134154512908402),(127,6751801097942783492122),(138,16980353057),(139,76171182108771461058199608),(145,9298194904293009309787),(148,432),(149,299611716010260680221451894802),(156,1819509228529057826),(158,161631833489447),(164,1035890592498057238),(168,1612345298024603689),(171,563016481593196636),(173,343),(176,19999309867),(180,1139532766012244125),(182,134705409581170),(183,139101711081625),(184,7545848691664692194682847879233561),(186,139104865886438),(187,105565599039515),(188,3689727158896816308242),(190,47152719195987749615919164),(191,7121262963802745479302),(193,4868357728220370734428911387238458),(194,1441187618644951072),(196,74961887160650264221007992),(197,15772115098),(199,102816082534554),(202,1693419988130267224),(203,16174629009),(204,1693419988130267192),(207,4132521061064267595810),(212,109412398879118454434881627),(215,842266599142613106),(216,70726071567072634002276386),(217,1657386792527921232),(218,1711436585126035516),(227,1711436585663037500),(228,513442246847520795),(230,102816619585650),(231,100617327632498),(232,72542633564357355266506770),(234,12215099446),(239,869298094726185114),(241,837755296960430113),(243,72542633564357355064721440),(244,623996741834561727563032961079),(247,63228496027733),(248,2213875032562933694490),(249,34759015656392787813941270),(250,338959623435145186987599078894134003949602),(255,136905641074802),(256,11812552870),(257,1441187618913452064),(258,53175488961148411874944578649900449818),(261,34760307072608531540148258),(262,1657386792259289136),(263,15436898419),(265,33801217365467661710479232388333880493770145194018),(276,1017928977057505394),(280,9298276030116244635762),(281,74957828291419568188227608),(282,11437508277096249835538),(283,1581239),(285,30790016974870),(286,3892666386),(287,1035933473317584918),(288,5906153527),(289,16980287602),(293,72544035183605948539928656),(294,36573880323514957748928546),(295,1116998270905679905),(296,129204898619527),(297,62476251402708055010567875211961892898),(298,9334926302989574709393),(299,4575296993366718636050),(302,828762948695752730),(311,11585073224685896048666),(312,614088988508747883508341940279),(316,247605539273943042284344066066),(318,594274089862354300721718288402),(321,16980123835),(324,702640715096481851),(325,819738701172531254),(326,413),(327,999917877552455825),(334,563012083009683516),(336,139100771704947),(337,420),(340,57181517660198),(342,450388552724004882),(343,30225543832837928878620704),(344,416),(345,428),(346,424),(347,57491565271537488621634143700157653014),(348,134155586969714),(349,1414166021082071069),(350,931043344219167655751412547668),(355,30225543832837929415491616),(356,11806461178467179749408),(359,124259646742642),(360,1837530777085706321),(362,34714767393886764328940354632340517085829843591202),(366,129205704024239),(368,2147696662),(369,6490618680823613076419200992632857),(370,15436669062),(372,1657386792527667271),(374,139102717714577),(376,139102180843673),(379,5503500310),(380,139102986510496),(381,15772016785),(382,1135044009322422387),(383,134155586928754),(384,63228831555672),(386,9335169523761758806131),(393,37783212016548400826384464),(394,9187564038276364107933),(395,864793390754791488),(396,8892366596250828931247),(397,1441253589946597408),(398,1630361895557537869),(400,1639378441600868427),(402,1135012671697158205),(405,1085489568873054241),(406,4612203994514123972650),(407,11806208973589042167833),(408,14832722058),(411,111230030909170938604486760),(413,6899902034917157068915),(414,32989308600349),(415,1134975279308275730),(425,105563585986593),(426,1657439569421631592),(436,517972787932479526),(438,8634112156672665083962),(439,9298280541413661147251),(440,63779392733266),(442,1139547610090455154),(443,517972787999858726),(446,921139219441970303187357696050),(453,138554640220284),(455,138555109695602),(456,138555110105305),(457,102266795638811),(459,1062952328141971601),(460,1139547057784496243),(463,1657393389933232205),(464,8855301948774091194429),(466,1540357528612438098),(485,9150584974039846224024),(488,104575773159861363851878434),(495,68727262249052),(502,1080985969245421601),(504,14966775943),(511,32989308665882),(514,954878032988340288),(515,1441187618913443865),(518,20771621605576233774097302412956287008),(527,194621209362531),(528,194621209395299),(532,35738154827808),(542,124256760512626),(546,32989308600346),(552,124258908258418),(553,1040455771824185510),(555,931005871798895159290219675704),(556,8338757084265414074482),(557,517946946456313882),(565,66527433523256),(566,50031738748950),(568,9298276030114566692978),(574,68727195131995),(583,9298212941231439978587),(589,33853944816841031007141922),(590,307042076882518954942866456610),(593,50583642456090),(595,1450129),(598,1974507),(601,13208413755560453562471),(609,74961592165876818852839457),(611,107214867447922),(617,623997044287575774020696080499),(619,1139547061341495411),(622,16175128798),(624,63228093358106),(625,842273747041992818),(627,35737886392352),(630,1139547610090733682),(633,67959316865511071794822338479277752352),(640,1540294301392265238),(642,1139547610090717298),(646,1441187618846343197),(649,8338923720201010036850),(650,409860005374984217),(658,6912933910),(661,13724936101522781741108),(663,58830449360938),(664,59380809293866),(665,58830785044560),(666,1288131758478589974),(670,111834272426513169860001842),(673,134155587002482),(674,139101241286801),(675,70730646814484620961644594),(680,100065759412247),(684,139104932823154),(690,3408064),(691,100065222066202),(693,35738154893344),(694,14020088509751939129436),(696,24831221861),(698,124257364795506),(700,68726658130005),(701,2250768520160596983833),(707,109416273042152204259557418),(713,563008783400542234),(714,13087408262),(715,9150670557824788332719),(717,13872514559911175979064),(719,1747451634491129890),(720,282280554353321082217551904786),(723,1842027226665910306),(724,3449143),(725,3481969),(726,3514655),(727,3547451),(728,1711502556964552764),(729,517946396499173398),(735,108203325485551235583762470),(737,579425458704555253046377447483),(738,7748434218219788238904),(742,1769969632627982370),(743,563012083009732650),(745,477436539572674600),(747,136904768413849),(748,450391852064268328),(755,136903761772567),(761,1103448436743397464),(763,3547447),(767,199027308847139),(770,15705358563),(775,3547457),(778,3285347),(781,15772164271),(782,136905372786896),(790,59822521509699619707200346346832543784),(794,188023401283666),(798,3514715),(801,123616834470152191827386402),(808,108208011494538635434139738),(811,106114617442461),(812,1116992773347090489),(818,3416427),(819,13651725658000272023602),(822,37783212016547850265255962),(825,1080944184179867760),(827,13651153631026661179442),(832,1116998272919207993),(841,13872496542763753201752),(843,1116972981198831736),(851,16175161519),(853,28723617905),(917,9335137998014409965762),(923,131953946189936),(1004,196819561537571),(1015,106115221545105),(1018,3481959),(1021,544999334170386520),(1027,3547423),(1033,8855301932278463569979),(1034,11806781000567619272760),(1036,11806479223652350337056),(1037,8781695141206178521223),(1039,11806479192865622130736),(1044,114859759342597481028821024),(1045,1053947873169522752),(1047,3481935),(1049,3514703),(1058,12953518240),(1062,72846562281873973028716704),(1063,121509458231453),(1067,132502896558225),(1070,252231819058216986),(1072,9187559539076260044984),(1074,139101174358176),(1076,3416445),(1082,1053947876390813729),(1083,1532075),(1089,3416411),(1104,8486340029205837258813),(1109,13208413754460270542886),(1110,12766281934768450797660),(1116,3449203),(1122,3416435),(1123,9150639008432972570679),(1126,106115489947808),(1130,1071985919098314891),(1131,1139543212648317098),(1134,562985691509030944),(1135,1116999922856960055),(1137,3481963),(1138,8117288054694178029595),(1139,15973458095),(1141,562985691509047338),(1146,11806479192865622130720),(1150,3449191),(1152,990879889489084564),(1156,136903761952962),(1160,8634112159971199967296),(1162,9187577558973267247304),(1168,16040878255),(1170,3689758687942834454562),(1175,122060287877280),(1177,106115422830746),(1183,157232310468633),(1185,12617998490),(1187,563016481593032760),(1198,563012083009585200),(1206,119310703411353),(1212,1288061931168702486),(1215,1396217593001820182),(1217,74962256325246109491986630),(1220,477437642238345234),(1221,4612231018310575874088),(1223,8781474436235591499927),(1224,1581233),(1236,3514711),(1245,13208413754460270772294),(1251,157233854021658),(1268,1558296054712582203),(1271,7627097171416228316220263823319101),(1272,1121530461929537689),(1274,170428060852274),(1280,37783396497502685851615297),(1289,1558304301049856059),(1303,1288079524898275357),(1313,1558314197728321565),(1321,122059549286545),(1326,34155844162801217355481122),(1335,11437499272096421175334),(1337,9150449853955188408377),(1338,1085489569007378585),(1343,132504104689824),(1354,183624683593798),(1355,105563586428961),(1356,132506654998729),(1361,1630361895557636173),(1365,1139516821147566234),(1369,1558308700170182715),(1371,96718677800186443045756969),(1378,188022394601527),(1381,563013732679901244),(1386,819751900950118534),(1390,9150422813657874776121),(1393,129205167063215),(1394,129207784399023),(1400,126456722677824),(1403,14832787602),(1405,563013732679901276),(1408,1058470169796796554),(1409,74960485185570012660121622),(1412,203417369329699),(1420,116562259886225),(1426,13577348635934797389872),(1434,7627097208897392872371151748735037),(1436,8892330563606056435906),(1437,1558304301117038618),(1439,136355549880537),(1445,4787193422950786419182440184782988),(1446,544997684231733304),(1447,1116994972370542650),(1451,131955691233424),(1453,138554169589835),(1454,15503966383),(1457,15772401839),(1459,129207582982319),(1460,129204428857483),(1464,16175055023),(1469,138553901154375),(1474,9150666051479267631279),(1477,9298276032309361516649),(1480,3689592037711775326242),(1481,13355960682153648021546),(1485,16174768303),(1508,102815746990234),(1514,12618117945200270843926),(1516,136903225057464),(1523,563016481593065532),(1524,11437499272096421175318),(1527,10469466139),(1531,1071952929722081323),(1533,102264782405655),(1534,12215058455),(1535,28455182449),(1536,170428060852262),(1541,9150666030035837517881),(1543,1035911484024561697),(1544,544971292731113504),(1545,869298093920878737),(1550,123617277192009961460531234),(1552,1558357077675171899),(1556,136905573728409),(1558,96718677800160054364004384),(1561,999905780441489553),(1565,792356583155550861076210311200),(1567,96768768688167),(1570,8191327262807805919377),(1574,131953878499355),(1578,129204428857510),(1581,999920076575678609),(1584,13872496542763753201720),(1588,9187478462186862674077),(1590,116010960470195),(1596,130857655943345),(1600,1085498367919390895),(1601,9187478457788816138385),(1602,101167352037399),(1609,9150404801458388541468),(1615,15973351590),(1625,131951865233435),(1635,12550643851),(1636,10470252679),(1638,111834013960417611940257874),(1646,1612355194636263522),(1647,1958123),(1651,72539681625894416395173928),(1653,9187478454487999553681),(1659,11437733490063571353655),(1662,131956831289415),(1664,138550948364315),(1665,136905573720217),(1672,940906974040006873023993561147),(1688,1540357524116144150),(1693,7158178974346951868550),(1694,1558296054712647739),(1695,102265387196474),(1700,16174686353),(1703,85767947296801),(1704,105563586494497),(1705,1135012669683630113),(1710,13356005721448725102683),(1716,1022419930287661190),(1724,15973441702),(1725,15973351594),(1734,1974511),(1738,9298023770806375309376),(1748,1558308699096301594)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576200 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cc138842f0149 0x2fc0c1827d04da 0x43400e80150bfe 0x4a430782b31352) (w 0xc600f88ad0032 0x1dda01fcd110eb9 0x2fc018827d01b6 0x22b41738a99007e)) (q (w 0x741ed83fd109e 0x131c0088039021a 0x159443486651106 0x5403482b31352) (w 0x2402018c01f0032 0x3ec0e9806b00ea 0xeb41c883a706be 0x43400f801d082e))) (q (q (w 0x15e00c80150072 0xacc4d4809d0062 0x7d2018c01500d2 0x22b4173803f0bfe) (w 0x105c30e83db109e 0x19944348031078e 0x1a426385651106 0x64086801d0002)) (q (w 0x54008801f0072 0xc401280888063 0xc624883de804b 0x1f543e089bb0f9d) (w 0x1b02035c01f16f6 0x59c010848b1842 0x42c484670612 0x2cc35d4075803a)))) (q (q (q (w 0x1d418484910042 0xbfc20c806b08ce 0x213c353802d0a7e 0x41ed83fd07de) (w 0x541c78039003a 0xacc4d485651106 0x23f4146868f0cea 0xfc4172801f0546)) (q (w 0x2d2a010c46f004a 0x1624255804511ce 0x43400e841712da 0xe401080010032) (w 0x8600f8015071e 0x1b243628cdd0d99 0x860108088805b 0x541f7853f0a85))) (q (q (w 0xe4415c4045803e 0x54035c045082e 0x64086801f003a 0x1d4010860480eb) (w 0x8601280150072 0x1d603c881f0d71 0x1d43b983d10ead 0x66c0d586c10d9e)) (q (w 0x4a430785651106 0xa8c47e80f70042 0x213c17383db004a 0x5401c801f071e) (w 0x1d6012801d0632 0x106403a82fb0059 0x9415188fd008a 0x30a03ac0150072))))) (q (q (q (q (w 0x14941af87bf043a 0x105c1d683a5047e 0x43400e808900ea 0x27401282b31352) (w 0x6400a802100d2 0x1814022805680eb 0x84034809d00ea 0x5401c82b31352)) (q (w 0xaa43624021804a 0x5b405382070276 0x5403e82c50832 0x112c11c8d030112) (w 0xe2a022c0010bae 0x7c2c48c810062 0x741e3841707b6 0x340c28c8019021a))) (q (q (w 0x5944c740318002 0xb2c183800f018e 0xf1c2c4803108d2 0x175c1f88019021a) (w 0x1143028459039e 0x840008239004a 0x1ae2007c089002a 0x31e4360830b13d2)) (q (w 0xf6c2c48b6705f6 0x401083c7082e 0x220c00c810d003a 0x60a018c0890aca) (w 0x10bc640803f07a2 0x150c28c83df0922 0x2240188605115a 0xb9c1ed858901ee)))) (q (q (q (w 0xf1c20b84c7109e 0x43400e80010042 0x220c00a80390032 0xa8c47e856510d2) (w 0x3e00f8025001e 0x1e436682b70d81 0x35a40a2834510ae 0x2b141af8231031e)) (q (w 0x105c1d683bf0482 0x740008a99109e 0xe3c04e8245021a 0xacc4d485651106) (w 0x3c0158069003e 0x8600c80150072 0xf541eb8b3b0361 0x4436085ff020a))) (q (q (w 0x542b286651106 0x12d41cb82e70032 0x7c1ed83f3109e 0x54008800f0072) (w 0x2cfc40d8d68804b 0x41e28983031e 0xeb412082d90b12 0x740108025082e)) (q (w 0x1a400f838f021a 0x5401c800f0056 0xb2010c0890032 0xbec01082a311fa) (w 0x3c57284191736 0xb4302806a805b 0x64086801f003a 0x22401080150072)))))) (q (q (q (q (q (w 0xb1401280888043 0x105c00f861d0006 0x43400e8001078e 0xe00a80210032) (w 0x162463c8ae30111 0xe40078cc70662 0x841e38417002a 0x64086801d0002)) (q (w 0x7ec09d8d78803f 0x144c09481b70bee 0x1624001801f0c0a 0x105c0158069013a) (w 0x43400e8001078e 0xe4010806f0032 0xea000c015001e 0x600c8001021a))) (q (q (w 0x45b1400389ba 0x2240008b70801f 0x151432c850c802b 0x1b7a00cc6b70de6) (w 0x1e0c1a9811314ea 0x1ae200ec0010ee2 0x251c3b5401f8a8a 0x167a010c76914e6)) (q (w 0x11b4134819d0132 0x1f340e083ff058e 0x3643da87210ea6 0xae0ce82ae804b) (w 0x2f52016c11f04a9 0x1d6c2a286d9013a 0xe600481388063 0x8428d827700e2)))) (q (q (q (w 0x67435c80310ed6 0xacc608856b1352 0x1da439f8a730eca 0x2172010c75f0e22) (w 0x3643a78c0b0116 0xee001804d0042 0x6201fc02b1821 0x15e04e804583aa)) (q (w 0x1d1446f8cf708a5 0x1edc01f4069858a 0xfe13687550e46 0x116c0ea817d0ea9) (w 0x17dc0348057007e 0xec094846d0c1e 0x8406c80250112 0x1b02010c003009a))) (q (q (w 0x2fa43d585510a8a 0x1343a3821d185a 0x1ea4094860f0bee 0x8601087830eba) (w 0xbda012c5450ea9 0x33340f7808f02f2 0x7ca01dcb850832 0x2fc4c4403f813a)) (q (w 0x26a431e847d0142 0x1b642a282b30ed6 0x1d6c38887690d72 0x2fc01d808880af) (w 0x15944628b091352 0xacc31e83d9063e 0x15c406c84e106ce 0x15c0018565118a))))) (q (q (q (q (w 0xee21980210226 0x1a63608c330dbd 0x44c01d878306a6 0x7ca01dc0010042) (w 0x274089805701b2 0x1ea410e85b280af 0x2ec04e80570eba 0x8601084330076)) (q (w 0x11b4026809d0e81 0x10a01dc7570ee2 0x2fc01a80bb013a 0x10cc15989a90c7a) (w 0xec3b887570e26 0x1d3a010c0210efa 0x1e94026846d013a 0x2d72021c0030eca))) (q (q (w 0xb436040578002 0x168401180e080d7 0xb24188819d00be 0x1cfc53987631822) (w 0x17dc307875f0ed2 0x159433285ff0252 0x1be04e874c8047 0x7543aa87450031)) (q (w 0x193c20f8d5d013a 0x1bc188805f0092 0x183c2ff802308da 0x662b286650252) (w 0x20543d5826700d5 0x1d1c10e8c2d0592 0x183c3c1875d0f52 0x13400c804d0252)))) (q (q (q (w 0x8421980430022 0x30cc36c40198076 0x84009875b0d72 0x8e00080190226) (w 0x1b3201dc00107d9 0x10e3cc824f1866 0x357455b898b1595 0x4a430786cf04da)) (q (w 0x42035c5650cca 0x30cc372406f8042 0x44c00986c70f1a 0xeb42e240718002) (w 0x8ec0b4835f036e 0x1e4366806b1426 0xacc31e8013021a 0x1ae00080bb013a))) (q (q (w 0xfd42638b190825 0x2f203ac0010486 0xdec16885c5073a 0x22b4509804906be) (w 0x1e6159863d0f6e 0x9b440f8bf70889 0x4a430784c100f2 0x6fc09d808901b2)) (q (w 0x8ec6008131036e 0x1ac03a81e9043a 0x10cc011803b00e2 0x2740108013021a) (w 0x1bc09485f70176 0x8e0018019009a 0x4c011878300d1 0x400c81130042))))))) (q (q (q (q (q (q (w 0x1dfc20f8d5c8047 0x1aec02480750c9e 0x2fc0088777006a 0x15944d4863d0cca) (w 0x4c08684330566 0x1de43b887130042 0x4600c80230006 0x660b080370bc9)) (q (w 0x162a007c00f0111 0xac16340218002 0x9ac0f8850c8047 0xae1468607019e) (w 0x22201ac0570111 0x174156404d8b2e 0x25e43a4870f03b6 0x324c0aa802b0576))) (q (q (w 0x16b4192856b0852 0x15e09485af0566 0x1a63a0809d1605 0x1d5c37b80cf138d) (w 0x1be135833c80d7 0x14bc23b805f04ad 0x1c623b89e90652 0x167a03acc3f0111)) (q (w 0x1e606c80d50f3e 0x1bc38482ed0d99 0x235c26b815d0e56 0x14ba03ec799041e) (w 0xdf412384790642 0x9a42d386710d16 0xab2045c2a31172 0x13fc0e18099837a)))) (q (q (q (w 0xa8c45c87210f6a 0x224330862c8143 0x66c05081e50b4e 0x1ed40a8808b0852) (w 0x1f1c20d84c50e42 0x1f415188fd0f7e 0xdda052c7690faa 0x139c0458159029e)) (q (w 0x294045c41b0ad6 0x1f43e385650cca 0x1efc39087b5098a 0x1f63ea87690022) (w 0x1a2c1be81c3006d 0x22e413485a70272 0x34f43d440378546 0xdf40b884f90706))) (q (q (w 0x190c2a2868b0dd6 0x10a405081e50d9a 0x1c843da8151006e 0xa3430387d50f32) (w 0x22e447e82b30c7a 0xda050c41b0546 0x2842b584e7033a 0x1f3400787c70836)) (q (w 0x1c843df876900fa 0x1b8a01bc0110f6a 0x1f6000870114ea 0x28636783ad051d) (w 0x43ce845508d6 0x1bb411684e7033e 0x1314192826914ea 0x1e7439187b70ed6))))) (q (q (q (q (w 0x174c03740a58002 0x2ae04e8be8814f 0x5d2059c75b003d 0x1e2403e40b98022) (w 0x1bec2a286b080fb 0xaec0e1833e817b 0x8ac3768a750e16 0x2942b58225045a)) (q (w 0x1f043ce81290b5e 0xdc00880b90ed6 0x127410640a58002 0x8941158295164a) (w 0xb440d940b9889a 0x14742d3857f0922 0x115c0ce85190a3e 0x19d413380b909ce))) (q (q (w 0x1c443af828d0d1e 0xdc0528765089a 0x30623780110ec2 0x15ac00fc01f15b9) (w 0x1d6c00f40c38eb6 0x1d74018813c803f 0x147c35c85cd0bb6 0x7c2738457033a)) (q (w 0x30c06087630b7e 0x1d7c38887610eca 0xa3434780a5006e 0xa8c47e82b31352) (w 0x12441aa401f8022 0x4bc0e180188063 0x4a42d7806f0576 0x161400485f28033)))) (q (q (q (w 0x4e41fa8491092a 0x1b4c37180b7164a 0x2de37286e70dc2 0x8b41158295017a) (w 0x306146867504ce 0x1e24068c5450d89 0x1e9412584e081ab 0x113410640db989a)) (q (w 0xd241d680d501b6 0xfd408d82f10822 0x8ac14a80b70182 0x99c1468675045a) (w 0x2de000826904d6 0x674060cb910b7d 0x228438186ef0dfe 0xb436440e18742))) (q (q (w 0xb436240e58f22 0xc42c2402d8f12 0x31841d68519081e 0x394016844d169a) (w 0x19d405580e107ea 0x23f42d4828d0d1e 0x9a413582670546 0xb600080b709ce)) (q (w 0x1b8436980c10dc5 0x1eb2018c6e50dce 0x744156813b0b7e 0x5740e180890322) (w 0x1bc15d8019025e 0x16bc15188fd017a 0x15ac11582250252 0xc12037c4290336)))))) (q (q (q (q (q (w 0xefc06d844d066e 0x10441a480d5075a 0xfd408d816f05e2 0x8b4115803100de) (w 0xb42b582c9044a 0x29401b801f001e 0x23f414686750c0e 0x7e00080110546)) (q (w 0xc9405c80a1022d 0x1edc3e0828d0cea 0x11bc3e7879d0e46 0x30cc077402d8002) (w 0x8b400c86ed0d9e 0xdc237802d0ad6 0x7c3ce876b0022 0x2e42016c001014a))) (q (q (w 0x1edc10e80318456 0x1be3b582690e46 0x28618e84950365 0x190c1c082eb00a9) (w 0x1bc273811718c2 0x1dac146868f04d2 0x26ec2df87230f6e 0x23f43e087c90836)) (q (w 0xc2037c7cf0546 0x1bc2b582c9044a 0x1f2420d85bf0142 0x1c8c3e78b8b005a) (w 0x199400f87c10f6e 0x1594303867511fa 0xdc008828d0546 0x5540cf401f814a)))) (q (q (q (w 0x181c19788f511ba 0x1c2453a86eb051a 0x1c843cc87690032 0xb600084c50f6a) (w 0xc941d6828f0d71 0x158c56e856b128e 0xc6000875b003e 0x71c11583e70935)) (q (w 0xc9437a856b17ce 0x1d6c388803114ea 0x146c34d84c50ac6 0x181c237802d1032) (w 0xc6000801f051a 0x13ac24d844b0fb1 0x8b4248832900fa 0x71c0cd81550032))) (q (q (w 0x9b446e88f517ce 0xb428d88190062 0xa8c303869b11fa 0x131400f8011051a) (w 0x67a016c4b708de 0x8ca018c1550446 0x1c240f680cf04de 0xc43758a7500ae)) (q (w 0x4a42b581550b5e 0x1e643b4826d11ba 0x7c2b187b50e42 0x9e2018c001098a) (w 0x1c443af821d0456 0x125c5518156806f 0x251c0cc8379049a 0x206427f8065006e))))) (q (q (q (q (w 0x181c34788b90cca 0xa34151856506e2 0x1c443b0876306da 0x13402b40378a36) (w 0x19402681d480cb 0x66c10e81c70922 0xa3446e856b0d36 0xdc136851b0ac6)) (q (w 0x7c008802d0062 0x1ed4171893e805b 0xa3430387690e42 0x2392018c56b02aa) (w 0x20a402083ff07b6 0x8cc04f8081037a 0x2da434b80310dd6 0x3bc3a9811f04a2))) (q (q (w 0x158c237801900a2 0x1b3404487990f6a 0x66c146869b0c0e 0x2374136856b02aa) (w 0xba421a40198ed2 0x2a8c2908055089e 0x106c14e8acb09e6 0x55400c87c70926)) (q (w 0x16b42d587f511c6 0x1aac5ff88dd0ad6 0x1efc3b487cd04da 0xe200cc7b50e42) (w 0x280440c822b0932 0x1134303868f0332 0x1d843b287fb051a 0xc628d875f0e22)))) (q (q (q (w 0x132409c80090329 0xde21787bb0e32 0x94a01cc71d0935 0x113434987d906fe) (w 0x23f434780370072 0x15ac11281550546 0x1a6c0e38be70652 0x6428d826d051a)) (q (w 0xdec673403791ba 0x1eec20d837100e6 0x71c19480370926 0x1a6c47e8155044a) (w 0x23742b58be70d1e 0x9b428d828d0546 0x4401680190062 0x17404c4019803e))) (q (q (w 0x20aa00fc2e107fe 0x11cc2c3402d9222 0x1d5c016877100e2 0x1994159863d098a) (w 0x1ddc00889110aca 0x222016c019095a 0x22ac09d819b18aa 0x113459281b30686)) (q (w 0x19d43ba877d0ef2 0xb415188fd051a 0x82a018c0190022 0x2d425189e905ce) (w 0x1c4c3b8858307b6 0xacc31e877f0ee6 0x12fc39440378922 0x99c222815d0912)))))))) (q (q (q (q (q (q (q (w 0xc42488177006e 0x4400c8757041e 0x244457880f88063 0xb415188fd0062) (w 0xb600880190efa 0x1bdc53a893f0db5 0x1d5c3b7877101e2 0x16bc31e828d0d36)) (q (w 0x415985ad0252 0xc600c802d02ee 0x31406380870d75 0x1dc407886f70236) (w 0xa3434d87570ede 0xacc09485af0c7a 0x2b436d82e1011e 0xeb4108817705c2))) (q (q (w 0xc43bc87fb18c2 0x1df4016851b0eea 0x4400c828d0d1e 0x2b745a780908033) (w 0xfd43b4875b14ea 0x2cd42c0402d8002 0x313406182670b06 0x19d434783f5005a)) (q (w 0x443b48761051a 0xf2a016cd0100ce 0x151408f8b1905f2 0x1b04018c00107ea) (w 0xb406c87830486 0xb600c8d0100ce 0xb845fd80b30ed5 0x15143664037805a)))) (q (q (q (w 0xb8404a86eb0f32 0x1b8a01cc02d0faa 0x8b40f3404181a2 0x1b242a280310dce) (w 0x4f445540318f22 0x13663082df0456 0xc402687890081 0x4407b80930bb6)) (q (w 0x23f4146868f03da 0xb8404d80950546 0x181412182ff0a32 0x5400c8011001e) (w 0x112018c02d0072 0xa3430389c70e8a 0xdc01882b30b5a 0x15143404031805a))) (q (q (w 0x9a42958b3a8083 0x176c1028421009a 0x24c09d864f0d16 0x2dec45589bb0092) (w 0x7b43e087ab0e46 0x641c587cf0136 0xa343478607006e 0xa8c47e82b30c7a)) (q (w 0xb8404781290b5e 0xb401c80110062 0xc415985ad00b6 0x271c0e489f4805b) (w 0x6600c873f14e6 0xc61688a750ec9 0x4242928049169e 0x1d7c3ad85330af2))))) (q (q (q (q (w 0x19c00080d70e22 0x12401840378eba 0x14cc2c985790dea 0x1b64388875f0eb6) (w 0xb8404d8001127e 0x1d843ae8763006e 0x1e2018c2b30b5a 0x206438b88dd02aa)) (q (w 0x364146860711ea 0x9b407f80d90f52 0x3c01680110062 0xe4c06c8c3a8063) (w 0x1da440c8018806f 0xdc4e381d48033 0x16b42d4801900ae 0xa3415982a30c0e))) (q (q (w 0x6601685630062 0xb6218842f038d 0x1b6a018c3db0b61 0x2cec1ed809518b6) (w 0x1ddc0bb876f0d76 0x18f43ab877108da 0x3c01bc0010566 0x2fc04240198032)) (q (w 0x26a4419830105be 0x140201cc2b30c7a 0x26a43df87a9020e 0x30cc60740458566) (w 0x44436287890e02 0x12600080110032 0x31841d983af05a9 0x15143d5851b0ff6)))) (q (q (q (w 0x7436086df0f4a 0x3dc02480390f06 0x1a6c34786750226 0x22e42b888fd051a) (w 0x4400c80450546 0x1560828018809b 0x41c29283b31249 0x18d202ec3d900af)) (q (w 0xf7402e83cd0256 0x18f44d480bf07c2 0x2415e40658566 0x128c1eb8361061a) (w 0xacc31e828d0d1e 0x1be30a86890c9a 0x2a5402e8009008d 0x26a4419864d00de))) (q (q (w 0x2616f82b30c7a 0x2cec1888a9500b9 0xa6c592404785be 0x1763498b4d0ad2) (w 0xd1a00dc3b30035 0x1be16f83d914ba 0x6402680430025 0x41c29240438002)) (q (w 0xcac1ad8415075a 0x832038c001021a 0xeb41a48b4d0536 0x4341fa81690826) (w 0x1082039c001089a 0x18f441980470012 0xa8c47e87d90566 0x2dec4dd87b70013)))))) (q (q (q (q (q (w 0x4c01d844d00e6 0xa8c47e828d0cea 0x12403883ec808f 0x15a039c0010032) (w 0x1f641468675073e 0x128c15188fd089a 0x154038804700af 0x6402680490086)) (q (w 0x11c03280730022 0x1f64026805500e2 0x1240218073089a 0x4400c82a311fa) (w 0x10bc4f7802c80f3 0x11c03980790862 0xa3434d868f0cea 0x124021805500e2))) (q (q (w 0x10e0088019009a 0x1ec06e837f00b9 0x1a3c33a801b073e 0x15143d5844d051a) (w 0x7436086df0f4a 0x1ea43c187170f3e 0x44c08880430eba 0x15a00dc0490032)) (q (w 0x3e4226800900ca 0xa8c03888fd0ef2 0x1c4c3b881770072 0x2bc43ba877d0ee6) (w 0x2600880190036 0x4610c819d0309 0x661a6834b1249 0x6e20d82130115)))) (q (q (q (w 0x763d780510f91 0x4cc38d85cf0e45 0x7fc4f84039825e 0x11e30d80888087) (w 0x1263b085010eb9 0x195c044404d82b6 0x23202ac12100a3 0x2ff202bc05500ce)) (q (w 0x8dc2c987550a8a 0x1d343a386f300fe 0x19c023823700ae 0x15c35b405d80aa) (w 0x30fa02bc23700ba 0x69c10881f902f6 0x43404487ef1826 0x2ec04e81290bee))) (q (q (w 0x1b3a02ec057046e 0x1ae404488650512 0x15c086805d0d8e 0x1e0a023c04700aa) (w 0x1d6c046805581b2 0x2240bf86be80af 0x1c0068017046e 0x141200bc0470016)) (q (w 0x1052023c37518da 0x4207405d8002 0x1c6000841080cb 0x294a039c001125d) (w 0x459c40798002 0x1f60008c5a80f7 0x30ca040c00118d1 0x453a40858002))))) (q (q (q (q (w 0x2360008c82810f 0x33aa047c0011889 0x426140918002 0x266000884c8127) (w 0xa3a04dc0010629 0x4195409f8002 0x2861d685248003 0x222052c1410111)) (q (w 0xcec04440ab9242 0x2ce56a8088815b 0x22205acb010111 0x62404440b78542) (w 0x22616e80888173 0x2f6003800b01c5 0x2fe086811500e1 0x115a060c0170011))) (q (q (w 0x13fa061c76b0a36 0x132062c4310856 0x1e46a8404d813a 0x2fc1e389090096) (w 0x31e2a286ba80f3 0x1e405f83c7009d 0x34608f809080f3 0x1ae206ac2fd09a5)) (q (w 0x4343ad81e30122 0xfe680803e81af 0x35e00b80d70ead 0x1bb410d857b080d) (w 0x2c206dc28d0c0e 0x29bc134814f025a 0x4a42fb856b09ce 0x70415188b9018a)))) (q (q (q (w 0xb0405e848c8163 0x4b411a40bd858a 0x70409485f7012e 0x106c281836b09fe) (w 0x25e0e082a31172 0x23f438e801b0f75 0x70406282b10cca 0x176200dc2a31172)) (q (w 0x70429e40dd84ee 0x1f0a070c2a31172 0x8a071c71b0046 0x70406288fd01ee) (w 0x6c011c2a31172 0x31407180c10a82 0x158c15188b90382 0x5c007804d01c2))) (q (q (w 0x1dc40d487768037 0x3863ba877f0ef2 0x5c15886650046 0x2bc026800f0036) (w 0x30200dc00f03da 0x8e00d801700f2 0x5c3b48a730185 0xa3434781ed01ae)) (q (w 0xab2057c0230036 0xda421a836b02a6 0x170c57885030a46 0x1dd43bf87771222) (w 0x31447e81ed0e26 0x30e15188b90382 0x1e3443a80910d8d 0x25c3d040e3821a))))))) (q (q (q (q (q (q (w 0x30c01f80e308fa 0x2bc01180c1002e 0x6e01a800f0036 0x23ac0cd815d1af5) (w 0x35c004402391ba 0x244367403f802e 0x25e086879d1aa6 0x11e00d81ed008d)) (q (w 0x11c057c0ab0041 0xc4403140478182 0x1d8404e85d908f6 0x4415886650926) (w 0x103413b828d0c0e 0x1d7c38880c10a82 0x3c3b1801b0eca 0x5c3ab80470ed6))) (q (q (w 0x107c06e847880c7 0x199424980630866 0x103460e864f0562 0x1d8c00d80c10a82) (w 0x181c00887110ebe 0x5c3ab800f051a 0xfc023876b0eca 0x4a4403806a8023)) (q (w 0x27c35d403f802e 0x3043b783c7007e 0x14543b8403f802e 0xfc00b86db0022) (w 0xf6c030805a807f 0xf1c08d80850106 0x1bfc377803280b7 0x16c38587030e0a)))) (q (q (q (w 0x6c0f680570056 0x3042a0803f0022 0x201c146869b0c0e 0x16e00780470252) (w 0x1b9437386d30065 0x36c136806d005a 0x1504146869b00b6 0x4401f80470182)) (q (w 0x101201fc00f0036 0x1dbc040809116ae 0x179c11d405b821a 0xf6c0f281b900e2) (w 0xb40da8acb00ee 0x25c071826d0926 0x150401d803900b6 0x4c2b288690182))) (q (q (w 0x4400d81ed002e 0x3c023803f021a 0x6e6a48c9e8023 0x31447e841b0425) (w 0xb615188b90382 0x151a01ec03d0021 0x1f0201fc77d1b2a 0x8e0118723005a)) (q (w 0x23d405887230115 0xac4332828d0c0e 0xa8c45c81c1018a 0x30c3ab40238046) (w 0xb6007803d002e 0x80c1928d3f0135 0x1d6c14686070022 0x5c0048047807a))))) (q (q (q (q (w 0x1bd4521875c80b7 0x16c10d86d9010e 0xb4159863d0022 0x1dac00787630eb6) (w 0x1504011405b807a 0x446c684c50182 0x16c0e0802d003a 0x353a00ec00f007a)) (q (w 0x407680550122 0x30404b826d08b6 0x4a42d78011002e 0x74086802d007a) (w 0x1d5a00ec04d0382 0x8e00b8009008e 0x10c192803100f5 0x1b6404383c71852))) (q (q (w 0x2401182110436 0x1d6c146869b003a 0xf43b580170eae 0x5c01b40238022) (w 0x1c2a018c00f005b 0x1b7a01bc0db010e 0x7c406c86fd010e 0xdc136806d11ea)) (q (w 0x181c00880570056 0x8c018803d051a 0x40a6801a8047 0x4c060809b000e) (w 0x43400e81ed002e 0x6e0088d8d0046 0x36341ad8d490131 0x6c0018010803b)))) (q (q (q (w 0x460a8801e8007 0x15ac0ce81db014d 0x33c135842907fe 0xad43fa84b28037) (w 0x1fd420d8010803f 0x6c067850d04d6 0xa3437982b50c0e 0x1c3c3a481d50e96)) (q (w 0xc00b87410e7e 0x8e42a2836e8023 0x1d6c0248bfb0d72 0x1b6a011c2b31352) (w 0xc5c49f83db00fa 0xae00b876f02ee 0x11a449f85d70db9 0x1b42018c2cb00aa))) (q (q (w 0x3fc192826b0a8a 0x34429a8bef012a 0x4a440380170062 0x201c008802b0063) (w 0x1b1a015c0c10252 0x18f400786c11566 0x44011802b0566 0x34440940118182)) (q (w 0x1d9462686c901fe 0x443a787910ef2 0x460608003002e 0xa2c00d85930049) (w 0x1d1c1c986f30d6e 0x1d243a2874f03aa 0xc00b87410e7e 0x19c1a5806e8037)))))) (q (q (q (q (q (w 0x1d8c06883110a66 0x1c443af875b0eba 0xacc31e82b5105e 0x6e018801a8047) (w 0x8a012c24309d9 0x304007802d0036 0x1b3c36180328047 0x8c35c86c70072)) (q (w 0x18142a0802d004a 0x8e00880c1001e 0x1de43b2801b0d91 0x6e00b80c10046) (w 0x1ee401280330f81 0x242a0800f0c0a 0x1dd43b087190f5a 0x4400b801b0f76))) (q (q (w 0xe540474011806a 0x35441e38d0300fa 0x1cc16b401b8122 0xf1c11c8b5717b2) (w 0x5c54b804b0102 0x4405d80c1021a 0x43400b801b0006 0xc00880bb0182)) (q (w 0x1e3424880bc8037 0xd241ed866d0626 0x1464225879d0f06 0x175c03c805d00e2) (w 0x2402a83c71a06 0x2ec0868017009e 0x1e443ad80030022 0x34c2001c0150036)))) (q (q (q (w 0xda2004c2b31352 0x463e087c916f6 0xa00bc2450005 0x231c2cd401b8316) (w 0x1d343e387c90192 0xa011c28d0d1e 0x964001402b8506 0xc606f8002805b)) (q (w 0xa019c25f0005 0x984001403784c6 0xf613280028073 0xa021c1cd0005) (w 0x9fc001404790ee 0x13614280028093 0xa027c25b0005 0x24cc00140558452))) (q (q (w 0x16e53f800280af 0xa030c1af0005 0x2aac0014063815a 0x5e00b823c80cf) (w 0xa035c0b50005 0x2f24001406d819a 0x1de238800280df 0xa03dc9430005)) (q (w 0x1cdc001407d89c6 0xa601480028103 0xa043c1df0005 0x2dc001408b8aea) (w 0x24605c8002811f 0xa044c0890005 0x1d40fd40039a76 0x80203ac5f7013a))))) (q (q (q (q (w 0x61401f40958732 0x181c10080950336 0x99c019403f851a 0x337c46a806a812b) (w 0x26e32887a48133 0x29e10783670132 0x83c04c806300d5 0x1ae2c3877680c7)) (q (w 0x10605180410405 0x1e843d5832d0f45 0x264405940998f4a 0xa3430380408147) (w 0x10406380688083 0x1d52020c26700ce 0x19e3a686f31486 0xc44298805f002d))) (q (q (w 0x1dc43bf87770926 0x5e14686070592 0x17e3a381d500cd 0x18f402f80750251) (w 0x19e01e81b70566 0x19c4c880170ef1 0xa34303805f0592 0xdc13382b30c7a)) (q (w 0x6dc048801b0082 0x5e0238037007a 0x5e00b8d8d00d9 0x271c5fe854500bd) (w 0x18f42d6856705c2 0x32c007801b8566 0x138200bc0170083 0xf6c0138651020a)))) (q (q (q (w 0x27400483ad00e2 0x2ec086805b0056 0x3c15a87f5002e 0x43400e8000804f) (w 0x2645c981228003 0xeb405f80010046 0x2ec035809d005e 0xad447182a3002e)) (q (w 0x1e8200ec027001e 0x8c01d801f0246 0x244007808f003f 0x9c000801d02ba) (w 0x2fc00f401d802e 0x29c02283a5075a 0x1fd400e80270002 0x5c15982b51352))) (q (q (w 0x1240434001801e 0xeb4054401d821a 0x20a00fc09f010a 0x7c04986c50142) (w 0x4c05d810d013a 0x400b801d0027 0x43402788cc803b 0x14466480a2803f)) (q (w 0x7400b810d003e 0x600b80010026 0x6a009c04700ad 0x10400940178196) (w 0x761d683a48027 0x26428081230f71 0x99c0698074803f 0x4a401e8037036e))))))))) (q (q (q (q (q (w 0x17c04e801f02ba 0x38415989a91106 0x18c2b2808f0cca 0x18c00d401f8026) (w 0x7e00a801f0196 0x14142ac806115ed 0x8e01080ab008e 0x2c641ab81ff1229)) (q (w 0xbdc02c8b7a804f 0x10f41af8267000a 0x2182002c4510072 0x140db81f70422) (w 0x9c5ab82ff0a32 0x1fc09485f700ca 0x337c011801b0212 0x7c00a80210156))) (q (q (w 0x25fc5ec402f8002 0xcd4002835d036e 0x146409485f7004e 0x1c0a002c2cf05fe) (w 0xe6659870b0ada 0x17401c80f300f5 0xb3c17f8519000a 0x524517802f07b6)) (q (w 0x42443485ad00fe 0x4c00d85650566 0x8466f80ab002a 0x16000801f0046) (w 0x7dc57d821b0dc9 0x1fc0a481b7079e 0x33f45bd84510036 0x17dc00e83a906be)))) (q (q (q (w 0x4a428c823f1352 0x9417f8bfd0566 0x6e1d683bd078e 0x2ac00d80170009) (w 0x7c00a802119be 0x352002c0010026 0xa6414e40138056 0x384071809712ba)) (q (w 0xad447180790076 0xf6c02e83490026 0x54009c10d00e2 0x5e000800500c6) (w 0xeb41e38bfd0011 0x38a004c001002e 0x14401d86cf15f6 0xb3c1fd82ff0a32))) (q (q (w 0x1c4039802707b6 0x2ac012810d00ba 0x12a00bc02119be 0x155c4228d5101a2) (w 0x5c1de83c705fe 0x5400480210156 0x60008005021a 0x13846d48311091d)) (q (w 0x260fe836e800b 0x4200bc0290001 0x1f409d806f02fa 0x129c100803704ce) (w 0x26c01e81b70cce 0xa8c3fa88b9002e 0x11c03e8091056a 0x460008081001e))))) (q (q (q (q (w 0xa40c080090401 0x2603e8037007a 0xf1c357808d0da1 0x4c08981110786) (w 0x11c0044013801e 0x2600a80010022 0x972008c19b0635 0x4a430782030422)) (q (w 0x11c00480cb012a 0xad4471801701c2 0x6e0008237001e 0x444077804d0065) (w 0x11c11b80e10036 0x415a88e3002e 0x3214170401d801e 0x29401f8211003f))) (q (q (w 0x441004021846e 0x46094860f003e 0xc01880050135 0x18f402380cb0042) (w 0xb415a87f50566 0x5c00e81b70012 0x2d6a001c001001e 0x29c6d480450cee)) (q (w 0x740db80030136 0xa8c31e87f51172 0x2406582b3056a 0x5c03b8017001e) (w 0x5400786050002 0x6c00980528007 0x32c0078001046e 0x181404580030012)))) (q (q (q (w 0x42002c001001e 0xdbc0fe80530026 0x11c00280430052 0x24065800f046e) (w 0xd400a80010006 0x2001c0070003 0x2c00040058586 0x260068000800f)) (q (w 0x2005c7150001 0x6417b400d8f0a 0x1e3404e82df0a66 0x2c00687830112) (w 0xa43ce400b8002 0x2c3a280550352 0x1e3415886650f06 0xd43c486730112))) (q (w 0x1405780090002 0x1652002c003000e 0x40238005032e 0x6) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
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
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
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
  intro h7 h15 h31 h39 h43 h55 h59 h61 h79 h84 h86 h95 h103 h107 h109 h112 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u43 (R u39 Z2399 39) 43) 63)
  have good : Claims4 f s2576200 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1375,(R u112 Z2465 112),Z3596⟩,⟨Z486,Z1529,Z2732,Z3837⟩,⟨Z723,(R u98 Z1838 98),(R (R Z2935 u59 59) u61 61),Z3955⟩,⟨(R u86 (R u82 Z1113 82) 86),(R u34 Z2131 34),(R (R Z3226 u125 125) u128 128),(R Z4083 u109 109)⟩⟩,⟨⟨Z185,Z1404,Z2513,Z3684⟩,⟨Z546,(R Z1630 u31 31),Z2781,Z3880⟩,⟨(R u112 Z819 112),(R u34 Z1911 34),Z2971,Z4013⟩,⟨(R u86 Z1210 86),(R u43 Z2179 43),Z3324,(R Z4127 u109 109)⟩⟩,⟨⟨Z288,(R (R Z1444 u84 84) u90 90),(R Z2641 u123 123),Z3742⟩,⟨Z612,(R u98 (R u65 Z1692 65) 98),(R u127 Z2850 127),(R (R Z3908 u8 8) u109 109)⟩,⟨Z960,(R u39 (R u7 Z1962 7) 39),Z3071,Z4035⟩,⟨Z1248,Z2265,Z3458,Z4157⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z1496 u95 95) u125 125),Z2679,Z3800⟩,⟨(R (R Z666 u79 79) u109 109),(R (R Z1793 u103 103) u107 107),Z2897,Z3932⟩,⟨(R (R (R Z1046 u5 5) u22 22) u23 23),(R u43 Z2065 43),(R (R Z3122 u123 123) u128 128),Z4059⟩,⟨(R u18 Z1297 18),Z2337,Z3517,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1390 u95 95) u123 123),(R u112 Z2472 112),Z3615⟩,⟨(R (R Z506 u66 66) u90 90),Z1536,(R Z2748 u125 125),Z3847⟩,⟨(R u15 (R u7 Z735 7) 15),Z1850,Z2948,Z3959⟩,⟨(R u86 (R u82 Z1120 82) 86),(R u98 Z2148 98),(R u127 Z3260 127),Z4092⟩⟩,⟨⟨(R u65 Z225 65),Z1411,(R (R Z2539 u81 81) u114 114),Z3718⟩,⟨Z571,Z1649,(R u86 Z2788 86),Z3884⟩,⟨(R u112 Z823 112),(R u34 Z1922 34),Z2989,(R Z4019 u23 23)⟩,⟨Z1217,(R (R (R u43 Z2195 43) u47 47) u59 59),Z3333,(R Z4131 u109 109)⟩⟩,⟨⟨Z398,Z1453,(R Z2646 u123 123),Z3765⟩,⟨Z617,(R u34 (R Z1729 u2 2) 34),Z2872,(R Z3914 u8 8)⟩,⟨(R (R Z964 u81 81) u84 84),Z2011,Z3091,Z4042⟩,⟨Z1260,Z2269,Z3465,Z4161⟩⟩,⟨⟨(R u65 Z437 65),Z1501,(R (R Z2696 u84 84) u114 114),Z3806⟩,⟨Z671,(R u34 Z1800 34),(R Z2906 u128 128),Z3937⟩,⟨(R u86 Z1057 86),(R u43 Z2077 43),Z3194,Z4063⟩,⟨(R u18 Z1306 18),(R Z2351 u48 48),Z3553,(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1394,(R (R u112 Z2484 112) u128 128),Z3620⟩,⟨(R u15 Z513 15),(R u86 Z1546 86),Z2753,Z3860⟩,⟨(R u15 Z780 15),(R u39 Z1866 39),(R (R Z2961 u123 123) u125 125),Z3985⟩,⟨(R (R Z1176 u71 71) u95 95),(R u98 Z2157 98),(R u63 Z3268 63),Z4096⟩⟩,⟨⟨(R u65 Z238 65),Z1415,(R u34 (R u18 Z2561 18) 34),Z3724⟩,⟨Z588,(R (R Z1656 u95 95) u128 128),(R u86 Z2795 86),(R Z3896 u8 8)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1937 98),Z2994,(R Z4026 u23 23)⟩,⟨(R u86 Z1224 86),(R u43 Z2227 43),Z3341,Z4145⟩⟩,⟨⟨(R Z403 u71 71),(R (R Z1470 u31 31) u61 61),Z2654,Z3784⟩,⟨(R u15 Z622 15),(R u98 Z1735 98),(R Z2880 u55 55),Z3918⟩,⟨(R u18 Z972 18),(R u112 Z2052 112),(R Z3096 u59 59),Z4047⟩,⟨Z1280,Z2294,Z3491,Z4165⟩⟩,⟨⟨(R u65 Z446 65),Z1507,Z2707,Z3817⟩,⟨Z701,(R u34 Z1811 34),(R Z2911 u128 128),(R Z3943 u23 23)⟩,⟨Z1064,Z2100,(R Z3199 u61 61),(R Z4069 u109 109)⟩,⟨Z1344,(R u112 Z2369 112),Z3575,Z1344⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1399,Z2488,Z3641⟩,⟨(R u15 Z524 15),Z1620,Z2767,Z3868⟩,⟨Z815,(R (R Z1904 u103 103) u109 109),Z2965,Z4005⟩,⟨(R (R Z1181 u71 71) u95 95),(R u98 Z2163 98),Z3317,Z4100⟩⟩,⟨⟨(R u86 Z276 86),Z1430,(R (R Z2619 u55 55) u59 59),Z3737⟩,⟨Z601,(R u34 (R u1 Z1666 1) 34),(R u127 Z2837 127),(R Z3902 u8 8)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),(R u98 Z1944 98),(R (R Z3013 u90 90) u114 114),(R Z4031 u23 23)⟩,⟨Z1236,Z2243,Z3432,Z4153⟩⟩,⟨⟨(R u1 Z411 1),Z1479,Z2665,Z3791⟩,⟨(R u15 Z634 15),Z1746,Z2888,Z3924⟩,⟨(R u18 Z983 18),Z2056,Z3117,Z4051⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z2302 u47 47) u61 61),Z3498,(R (R Z1286 u81 81) u90 90)⟩⟩,⟨⟨(R u65 Z452 65),Z1516,(R (R Z2722 u55 55) u61 61),Z3828⟩,⟨Z719,(R u98 Z1828 98),Z2922,Z3947⟩,⟨(R u86 (R u82 Z1103 82) 86),(R u34 Z2119 34),Z3221,Z4075⟩,⟨(R (R Z1366 u31 31) u59 59),Z2375,Z3582,(R (R Z1366 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1381,(R u112 Z2466 112),Z3604⟩,⟨Z489,Z1530,Z2733,Z3840⟩,⟨(R u15 Z725 15),(R u98 Z1839 98),(R (R Z2938 u59 59) u61 61),Z3956⟩,⟨(R u86 (R u82 Z1114 82) 86),(R u34 Z2134 34),(R (R Z3227 u125 125) u128 128),(R Z4084 u109 109)⟩⟩,⟨⟨(R (R Z188 u66 66) u84 84),Z1406,Z2525,Z3686⟩,⟨(R (R Z560 u79 79) u107 107),(R Z1631 u31 31),Z2782,Z3881⟩,⟨Z820,(R u34 Z1912 34),Z2972,Z4015⟩,⟨(R u86 Z1211 86),(R u43 Z2185 43),Z3325,(R Z4128 u109 109)⟩⟩,⟨⟨(R u86 Z289 86),(R (R Z1446 u84 84) u90 90),(R Z2642 u123 123),Z3745⟩,⟨Z613,(R u98 (R u65 Z1694 65) 98),(R Z2855 u103 103),(R Z3910 u8 8)⟩,⟨Z961,(R u39 (R u7 Z1965 7) 39),Z3082,Z4036⟩,⟨Z1254,(R u112 Z2266 112),Z3460,Z4158⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z1497 u95 95) u125 125),Z2681,Z3801⟩,⟨(R (R Z667 u79 79) u109 109),(R (R Z1794 u103 103) u107 107),Z2898,Z3934⟩,⟨(R u86 Z1051 86),(R u43 Z2067 43),Z3177,Z4060⟩,⟨(R u18 Z1299 18),Z2339,Z3521,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z1391 u123 123),(R u112 Z2474 112),Z3616⟩,⟨(R (R Z509 u66 66) u90 90),(R u86 Z1540 86),(R Z2750 u125 125),Z3849⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z1852,Z2958,Z3960⟩,⟨(R u86 (R u82 Z1121 82) 86),(R u98 Z2151 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4093⟩⟩,⟨⟨(R u65 Z226 65),Z1412,(R u34 (R u18 Z2551 18) 34),Z3719⟩,⟨Z572,(R Z1653 u95 95),(R u86 Z2789 86),Z3885⟩,⟨(R Z824 u79 79),(R u34 Z1924 34),Z2990,(R Z4020 u23 23)⟩,⟨Z1218,(R (R (R u43 Z2196 43) u47 47) u59 59),Z3335,(R Z4132 u109 109)⟩⟩,⟨⟨(R Z400 u71 71),Z1455,Z2647,Z3771⟩,⟨Z618,(R u98 Z1730 98),Z2873,(R Z3915 u8 8)⟩,⟨(R (R Z966 u81 81) u84 84),(R u39 Z2014 39),(R Z3092 u59 59),Z4044⟩,⟨Z1273,(R Z2273 u107 107),Z3467,Z4162⟩⟩,⟨⟨(R u65 Z440 65),Z1503,(R (R Z2697 u84 84) u114 114),Z3809⟩,⟨Z687,(R u34 Z1801 34),(R Z2907 u128 128),Z3938⟩,⟨(R u86 Z1058 86),(R u43 Z2080 43),Z3195,Z4064⟩,⟨(R u18 Z1308 18),(R Z2355 u48 48),Z3559,(R u18 Z1308 18)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1395,(R (R u112 Z2485 112) u128 128),Z3632⟩,⟨(R u15 Z518 15),Z1606,Z2755,Z3861⟩,⟨(R u15 Z783 15),Z1888,(R Z2962 u123 123),Z3987⟩,⟨(R Z1177 u95 95),(R u98 Z2158 98),(R u63 Z3269 63),Z4097⟩⟩,⟨⟨(R u65 Z239 65),Z1418,Z2594,Z3725⟩,⟨Z590,(R (R Z1657 u95 95) u128 128),(R u86 Z2799 86),(R Z3898 u8 8)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1938 98),Z2997,(R Z4028 u23 23)⟩,⟨Z1228,(R u43 Z2231 43),Z3375,Z4147⟩⟩,⟨⟨(R Z404 u71 71),(R (R Z1471 u31 31) u61 61),Z2655,Z3786⟩,⟨Z628,(R u98 Z1736 98),(R Z2881 u55 55),Z3920⟩,⟨(R u18 Z974 18),Z2053,Z3111,Z4048⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z2297 u47 47) u61 61),Z3493,Z4166⟩⟩,⟨⟨(R u65 Z447 65),Z1510,Z2710,Z3823⟩,⟨Z713,(R u34 Z1813 34),Z2912,Z3944⟩,⟨Z1065,(R (R Z2112 u107 107) u109 109),(R Z3200 u61 61),Z4071⟩,⟨Z1355,(R u112 Z2370 112),Z3577,Z1355⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z1400,Z2499,Z3680⟩,⟨(R u43 (R u15 Z525 15) 43),Z1623,(R Z2776 u22 22),Z3873⟩,⟨(R u112 Z816 112),Z1905,Z2966,Z4007⟩,⟨Z1182,Z2166,Z3318,Z4101⟩⟩,⟨⟨(R u86 Z281 86),Z1439,(R (R Z2620 u55 55) u59 59),Z3738⟩,⟨Z606,(R u34 (R u1 Z1668 1) 34),(R u127 Z2841 127),(R Z3903 u8 8)⟩,⟨Z917,(R u98 Z1948 98),(R (R Z3015 u90 90) u114 114),(R Z4032 u23 23)⟩,⟨Z1239,(R Z2249 u48 48),Z3437,Z4154⟩⟩,⟨⟨(R u1 Z414 1),Z1481,Z2671,Z3792⟩,⟨Z637,(R u43 (R u39 Z1751 39) 43),Z2891,Z3925⟩,⟨(R u18 Z985 18),(R u112 Z2057 112),(R (R Z3118 u123 123) u128 128),Z4052⟩,⟨(R u18 Z1290 18),Z2329,Z3500,(R u18 Z1290 18)⟩⟩,⟨⟨Z455,Z1519,(R (R Z2724 u55 55) u61 61),Z3829⟩,⟨Z720,(R u98 Z1829 98),Z2932,Z3948⟩,⟨(R u86 (R u82 Z1107 82) 86),(R u34 Z2122 34),Z3222,Z4076⟩,⟨(R (R Z1367 u31 31) u59 59),(R Z2380 u109 109),Z3589,(R (R Z1367 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1388 u95 95),(R u112 Z2468 112),Z3613⟩,⟨Z492,(R u86 Z1534 86),Z2736,Z3841⟩,⟨(R u15 (R u7 Z726 7) 15),(R u98 Z1840 98),Z2946,Z3957⟩,⟨(R u86 (R u82 Z1115 82) 86),(R u34 Z2137 34),(R Z3229 u128 128),Z4089⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1407,(R (R Z2537 u81 81) u114 114),Z3706⟩,⟨(R (R Z564 u79 79) u107 107),Z1644,(R u86 Z2783 86),Z3882⟩,⟨(R u112 Z821 112),(R u34 Z1916 34),Z2977,(R Z4017 u23 23)⟩,⟨(R u86 Z1212 86),(R (R (R u43 Z2191 43) u47 47) u59 59),Z3327,(R Z4129 u109 109)⟩⟩,⟨⟨(R u86 Z293 86),Z1447,(R Z2644 u123 123),Z3756⟩,⟨Z614,(R u98 (R u65 Z1695 65) 98),Z2859,(R Z3912 u8 8)⟩,⟨Z962,(R u39 (R u7 Z1971 7) 39),Z3085,Z4037⟩,⟨Z1256,(R u112 Z2267 112),Z3462,Z4159⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z1499 u95 95) u125 125),Z2690,Z3803⟩,⟨(R (R Z668 u79 79) u109 109),(R (R Z1798 u103 103) u107 107),Z2901,Z3935⟩,⟨(R u86 Z1052 86),Z2070,Z3188,Z4061⟩,⟨(R u18 Z1303 18),Z2348,Z3524,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1392 u95 95) u123 123),(R u112 Z2476 112),Z3618⟩,⟨(R (R Z510 u66 66) u90 90),(R u86 Z1541 86),(R Z2751 u125 125),Z3854⟩,⟨Z777,(R u39 Z1854 39),(R (R Z2959 u123 123) u125 125),(R Z3981 u23 23)⟩,⟨(R u86 Z1126 86),(R u98 Z2152 98),(R u63 Z3265 63),Z4094⟩⟩,⟨⟨(R u65 Z227 65),Z1413,(R u34 (R u18 Z2557 18) 34),Z3721⟩,⟨Z575,(R (R Z1654 u95 95) u128 128),Z2793,Z3886⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1932 98),Z2991,(R Z4021 u23 23)⟩,⟨(R u86 Z1222 86),Z2223,Z3337,Z4141⟩⟩,⟨⟨(R Z401 u71 71),Z1464,Z2652,Z3773⟩,⟨(R u15 Z619 15),(R u98 Z1731 98),Z2875,(R Z3916 u8 8)⟩,⟨(R (R Z967 u81 81) u84 84),(R u39 Z2017 39),(R Z3093 u59 59),Z4045⟩,⟨Z1274,Z2281,Z3488,Z4163⟩⟩,⟨⟨(R u65 Z441 65),Z1504,(R (R Z2699 u84 84) u114 114),Z3810⟩,⟨Z694,(R u34 Z1802 34),(R Z2909 u128 128),Z3939⟩,⟨(R u86 Z1059 86),Z2083,Z3197,Z4065⟩,⟨Z1341,(R u112 Z2367 112),Z3560,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1397,(R (R u112 Z2486 112) u128 128),Z3635⟩,⟨(R u43 (R u15 Z519 15) 43),Z1617,Z2756,Z3864⟩,⟨Z789,(R (R Z1899 u103 103) u109 109),(R Z2963 u125 125),Z3990⟩,⟨(R (R Z1179 u71 71) u95 95),(R u98 Z2160 98),(R u63 Z3271 63),Z4098⟩⟩,⟨⟨(R Z244 u71 71),Z1426,(R (R Z2615 u55 55) u59 59),Z3733⟩,⟨Z594,Z1659,(R Z2800 u114 114),(R (R Z3900 u8 8) u23 23)⟩,⟨(R u18 Z887 18),(R u98 Z1942 98),Z3003,(R Z4029 u23 23)⟩,⟨(R Z1233 u84 84),(R u43 Z2232 43),Z3415,Z4149⟩⟩,⟨⟨Z405,(R (R Z1473 u31 31) u61 61),Z2656,Z3787⟩,⟨(R u15 Z630 15),(R u98 Z1739 98),(R Z2883 u55 55),(R Z3922 u23 23)⟩,⟨(R u18 Z981 18),(R u112 Z2054 112),Z3112,Z4049⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z2299 u47 47) u61 61),Z3495,Z4167⟩⟩,⟨⟨(R u65 Z449 65),Z1512,Z2719,Z3826⟩,⟨Z715,(R u98 Z1826 98),Z2920,Z3945⟩,⟨Z1069,(R (R Z2116 u107 107) u109 109),(R Z3201 u61 61),Z4073⟩,⟨(R (R Z1363 u31 31) u59 59),(R u112 Z2371 112),Z3578,(R (R Z1363 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨Z172,Z1401,Z2511,Z3682⟩,⟨(R u43 (R u15 Z531 15) 43),(R Z1628 u31 31),(R Z2778 u22 22),Z3874⟩,⟨Z817,(R u34 Z1906 34),Z2968,Z4009⟩,⟨Z1200,(R u43 Z2172 43),Z3319,Z4102⟩⟩,⟨⟨Z282,(R (R Z1441 u84 84) u90 90),Z2624,Z3739⟩,⟨Z607,(R u34 (R u1 Z1669 1) 34),(R u127 Z2843 127),(R Z3904 u8 8)⟩,⟨(R (R Z938 u3 3) u23 23),(R u98 Z1950 98),(R (R Z3016 u90 90) u114 114),(R Z4033 u23 23)⟩,⟨Z1242,(R u112 Z2261 112),Z3439,Z4155⟩⟩,⟨⟨(R u1 Z420 1),Z1490,Z2673,Z3795⟩,⟨Z650,(R u43 Z1754 43),Z2892,Z3927⟩,⟨Z1023,(R Z2060 u103 103),(R (R Z3119 u123 123) u128 128),(R Z4055 u109 109)⟩,⟨(R u18 Z1293 18),Z2335,Z3505,(R u18 Z1293 18)⟩⟩,⟨⟨(R Z483 u2 2),(R Z1521 u22 22),(R (R Z2726 u55 55) u61 61),Z3830⟩,⟨Z721,(R u98 Z1836 98),(R (R Z2933 u59 59) u61 61),(R Z3951 u109 109)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R u34 Z2125 34),(R (R Z3224 u125 125) u128 128),Z4077⟩,⟨Z1369,(R u112 Z2462 112),Z3591,Z1369⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z1389 u95 95) u123 123),(R u112 Z2470 112),Z3614⟩,⟨Z498,(R u86 Z1535 86),(R Z2747 u125 125),Z3842⟩,⟨(R u15 (R u7 Z729 7) 15),(R u98 Z1841 98),Z2947,Z3958⟩,⟨(R u86 (R u82 Z1119 82) 86),(R u98 Z2145 98),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4091⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1410,(R (R Z2538 u81 81) u114 114),Z3716⟩,⟨Z565,Z1646,Z2787,Z3883⟩,⟨(R u112 Z822 112),(R u34 Z1917 34),Z2978,(R Z4018 u23 23)⟩,⟨Z1216,(R (R (R u43 Z2193 43) u47 47) u59 59),Z3328,(R Z4130 u109 109)⟩⟩,⟨⟨Z392,Z1452,(R Z2645 u123 123),Z3763⟩,⟨Z616,(R u34 Z1719 34),Z2871,(R Z3913 u8 8)⟩,⟨Z963,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3086,(R Z4040 u109 109)⟩,⟨Z1259,(R u112 Z2268 112),Z3463,Z4160⟩⟩,⟨⟨(R u65 Z434 65),Z1500,(R (R Z2695 u84 84) u114 114),Z3805⟩,⟨(R (R Z670 u79 79) u109 109),Z1799,Z2904,Z3936⟩,⟨(R u86 Z1053 86),(R u43 Z2076 43),Z3191,Z4062⟩,⟨(R u18 Z1305 18),Z2349,Z3546,(R u18 Z1305 18)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R (R Z1393 u95 95) u123 123),(R (R u112 Z2482 112) u128 128),Z3619⟩,⟨Z512,Z1542,(R Z2752 u125 125),Z3858⟩,⟨(R u15 Z778 15),(R u39 Z1855 39),(R (R Z2960 u123 123) u125 125),Z3983⟩,⟨Z1156,(R u98 Z2154 98),(R u63 Z3266 63),Z4095⟩⟩,⟨⟨(R u65 Z237 65),Z1414,(R u34 (R u18 Z2560 18) 34),Z3722⟩,⟨Z584,(R (R Z1655 u95 95) u128 128),(R u86 Z2794 86),(R Z3895 u8 8)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1936 98),Z2992,(R (R Z4024 u23 23) u109 109)⟩,⟨(R u86 Z1223 86),(R u43 Z2226 43),Z3339,Z4143⟩⟩,⟨⟨(R Z402 u71 71),(R (R Z1469 u31 31) u61 61),Z2653,Z3774⟩,⟨(R u15 Z621 15),(R u98 Z1732 98),Z2878,(R Z3917 u8 8)⟩,⟨(R u18 Z971 18),(R u112 Z2051 112),(R Z3094 u59 59),Z4046⟩,⟨Z1277,Z2283,Z3489,Z4164⟩⟩,⟨⟨(R u65 Z443 65),Z1506,Z2700,Z3813⟩,⟨Z695,(R u34 Z1810 34),(R Z2910 u128 128),Z3941⟩,⟨Z1063,Z2089,(R Z3198 u61 61),Z4066⟩,⟨Z1343,(R u112 Z2368 112),Z3574,Z1343⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1398,(R (R u112 Z2487 112) u128 128),Z3639⟩,⟨(R u43 Z522 43),Z1618,Z2761,Z3866⟩,⟨Z814,(R (R Z1900 u103 103) u109 109),(R (R Z2964 u123 123) u125 125),(R Z3997 u109 109)⟩,⟨(R (R Z1180 u71 71) u95 95),(R u98 Z2161 98),(R u63 Z3273 63),Z4099⟩⟩,⟨⟨(R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22),Z1427,(R (R Z2616 u55 55) u59 59),Z3735⟩,⟨Z599,(R u34 (R u1 Z1663 1) 34),(R u127 Z2834 127),(R Z3901 u8 8)⟩,⟨(R u18 Z898 18),(R u98 Z1943 98),(R Z3012 u114 114),(R Z4030 u23 23)⟩,⟨Z1235,(R u43 Z2233 43),Z3417,Z4151⟩⟩,⟨⟨Z406,Z1478,Z2664,Z3789⟩,⟨(R u15 Z631 15),(R (R u98 (R Z1745 u66 66) 98) u114 114),(R Z2884 u55 55),Z3923⟩,⟨(R u18 Z982 18),(R u112 Z2055 112),Z3113,Z4050⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z2300 u47 47) u61 61),Z3496,(R (R Z1285 u81 81) u90 90)⟩⟩,⟨⟨(R u65 Z450 65),Z1513,(R (R Z2721 u55 55) u61 61),Z3827⟩,⟨Z718,(R u98 Z1827 98),Z2921,Z3946⟩,⟨(R Z1075 u81 81),Z2117,Z3220,Z4074⟩,⟨(R (R Z1364 u31 31) u59 59),Z2374,Z3579,(R (R Z1364 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨Z176,Z1403,Z2512,Z3683⟩,⟨Z541,(R Z1629 u31 31),(R Z2779 u22 22),Z3875⟩,⟨(R u112 Z818 112),(R u34 Z1910 34),Z2969,Z4011⟩,⟨(R (R (R Z1205 u8 8) u22 22) u23 23),(R u43 Z2174 43),Z3323,(R Z4125 u109 109)⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z1442 u84 84) u90 90),Z2633,Z3741⟩,⟨Z611,(R u98 (R u65 Z1689 65) 98),(R u127 Z2847 127),(R Z3905 u8 8)⟩,⟨(R (R Z940 u3 3) u23 23),Z1955,(R (R Z3017 u90 90) u114 114),Z4034⟩,⟨Z1247,(R u112 Z2262 112),Z3451,Z4156⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1495 u95 95) u125 125),Z2678,Z3799⟩,⟨Z652,(R u43 (R u39 Z1763 39) 43),Z2895,(R Z3930 u109 109)⟩,⟨(R (R (R Z1044 u5 5) u22 22) u23 23),Z2064,(R (R Z3120 u123 123) u128 128),Z4057⟩,⟨(R u18 Z1296 18),Z2336,Z3506,(R u18 Z1296 18)⟩⟩,⟨⟨(R Z484 u2 2),(R u86 Z1528 86),Z2727,Z3835⟩,⟨Z722,(R u98 Z1837 98),(R (R Z2934 u59 59) u61 61),Z3953⟩,⟨(R u86 (R u82 Z1109 82) 86),(R u34 Z2128 34),(R (R Z3225 u125 125) u128 128),Z4078⟩,⟨Z1370,(R u112 Z2463 112),Z3595,Z1370⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
