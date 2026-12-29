import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2301766 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 1745097) (lf 62129722695729) (lf 119859250413626)) (node (lf 101715094462613) (lf 925777) (lf 139104060407996) (lf 101715094462613)) (node (lf 15637749927) (lf 977398781112287384) (lf 3514795) (lf 15637749927)) (node (lf 101167352037526) (lf 131407143526599) (lf 12483493946) (lf 101167352037526))) (node (node (lf 84122371432583) (lf 1035937878814244998) (lf 1666395641519816754) (lf 16241918066)) (node (lf 981870491076804746) (lf 120410953392339) (lf 3547567) (lf 981870491076804746)) (node (lf 3288703019) (lf 990912328639266970) (lf 3285391) (lf 3288703019)) (node (lf 1116998273120780456) (lf 136904835915945) (lf 14362574934) (lf 1116998273120780456))) (node (node (lf 112160656171146) (lf 12175328519691929477186) (lf 139104933028083) (lf 16913031292)) (node (lf 811043) (lf 14832804051) (lf 3244349) (lf 811043)) (node (lf 106114751783057) (lf 1135028616763703500) (lf 3219847) (lf 106114751783057)) (node (lf 1548349) (lf 130307900334283) (lf 1876003) (lf 1548349))) (node (node (lf 14161436819) (lf 15906480331) (lf 136905574121656) (lf 131957099724906)) (node (lf 127005875314855) (lf 122609976631495) (lf 3359063) (lf 127005875314855)) (node (lf 837769598262853778) (lf 8929278099347788546210) (lf 12483428410) (lf 837769598262853778)) (node (lf 106115490054320) (lf 110016824881924623227781164) (lf 1876142) (lf 106115490054320)))) (node (node (node (lf 1597575) (lf 1876181) (lf 13577380161131920359472) (lf 131953878499386)) (node (lf 828746454143238280) (lf 132505178546321) (lf 1949918) (lf 828746454143238280)) (node (lf 15637881001) (lf 1558296054712647754) (lf 3342691) (lf 15637881001)) (node (lf 66524279136297) (lf 1071983720075411622) (lf 14630977626) (lf 66524279136297))) (node (node (lf 110512261177481) (lf 14564270279) (lf 134706483585203) (lf 14362894422)) (node (lf 121508719730843) (lf 133605361377491) (lf 3260709) (lf 121508719730843)) (node (lf 7315267629) (lf 6241869901) (lf 3506545) (lf 7315267629)) (node (lf 33539064487979) (lf 136904835670185) (lf 15704752234) (lf 33539064487979))) (node (node (lf 114361021636748) (lf 129207314768011) (lf 1117027414004498644) (lf 131956025983066)) (node (lf 1859747) (lf 16443482325) (lf 3195205) (lf 1859747)) (node (lf 132504104607913) (lf 14967070935) (lf 3473789) (lf 132504104607913)) (node (lf 106115557187741) (lf 1071986469458690218) (lf 16107462768) (lf 106115557187741))) (node (node (lf 117108525703317) (lf 15906611405) (lf 2072701) (lf 138554572243056)) (node (lf 127005338427527) (lf 999917878962176150) (lf 3490135) (lf 127005338427527)) (node (lf 4094107701) (lf 893029) (lf 14362476630) (lf 4094107701)) (node (lf 680003) (lf 139104396091597) (lf 16241770610) (lf 680003)))) (node (node (node (lf 1335443) (lf 6912811079) (lf 1085498367919587504) (lf 1597632)) (node (lf 972878684850667656) (lf 50033618231379) (lf 8658034801) (lf 972878684850667656)) (node (lf 1342130966025822242) (lf 122610379350227) (lf 3506535) (lf 1342130966025822242)) (node (lf 136902151184567) (lf 66527500755017) (lf 16241590386) (lf 136902151184567))) (node (node (lf 13624254603) (lf 15638077641) (lf 133605831098546) (lf 15435874371)) (node (lf 990878240020267148) (lf 8929206034056162730178) (lf 3326251) (lf 990878240020267148)) (node (lf 130853696299178) (lf 12839492372788973043788) (lf 3277173) (lf 130853696299178)) (node (lf 172627285393450) (lf 1925227) (lf 1425571) (lf 172627285393450))) (node (node (lf 5570453523) (lf 1053962173196812426) (lf 66528306077753) (lf 15705350250)) (node (lf 1876137) (lf 188022327492678) (lf 3342661) (lf 1876137)) (node (lf 1466419) (lf 1859683) (lf 3441023) (lf 1466419)) (node (lf 105565801365660) (lf 1941613) (lf 12215238710) (lf 105565801365660))) (node (node (lf 118207768879251) (lf 5436432455) (lf 14020102025498824769596) (lf 118207768879251)) (node (lf 8486285992611741450374) (lf 136903762043093) (lf 3490139) (lf 8486285992611741450374)) (node (lf 1396146674501828646) (lf 1941733) (lf 16107307120) (lf 1396146674501828646)) (node (lf 1728707) (lf 16175194347) (lf 12214362166) (lf 1728707)))) (node (node (node (lf 11208417415) (lf 127008023060679) (lf 1990771) (lf 1876160)) (node (lf 102814874558603) (lf 63227757748243) (lf 3293443) (lf 102814874558603)) (node (lf 129205167022219) (lf 999920078253867210) (lf 3391851) (lf 129205167022219)) (node (lf 106115288604825) (lf 108807456308923179341512744) (lf 1425564) (lf 106115288604825))) (node (node (lf 909820593553113227) (lf 1663051) (lf 66528306159669) (lf 16107044931)) (node (lf 990895282651824268) (lf 6241820755) (lf 3277113) (lf 990895282651824268)) (node (lf 167129056116776) (lf 121510733389981) (lf 3424633) (lf 167129056116776)) (node (lf 103366643826858) (lf 1630361895557480490) (lf 1573027) (lf 103366643826858))) (node (node (lf 12013723795) (lf 6241787981) (lf 1693423836756508728) (lf 16644874360)) (node (lf 100617059377319) (lf 122610110882003) (lf 3457359) (lf 100617059377319)) (node (lf 102816619585683) (lf 106994141370980030466244642) (lf 1245328) (lf 102816619585683)) (node (lf 106115490054320) (lf 68726792478765) (lf 1597614) (lf 106115490054320))) (node (node (lf 118209782145171) (lf 1712209) (lf 139104127525053) (lf 118209782145171)) (node (lf 7046897705) (lf 136903762043033) (lf 3318163) (lf 7046897705)) (node (lf 101717107957911) (lf 1612345848116297798) (lf 1278104) (lf 101717107957911)) (node (lf 11953940565911115726914) (lf 16040943791) (lf 136351656640566) (lf 11953940565911115726914))))) (node (node (node (node (lf 1138823) (lf 1876169) (lf 13577380161132188991568) (lf 15369453626)) (node (lf 119307280507017) (lf 7583965261) (lf 1139544861982818492) (lf 119307280507017)) (node (lf 12416589993) (lf 1117012018828214424) (lf 3539297) (lf 12416589993)) (node (lf 100617260679318) (lf 1071984270166999238) (lf 1573016) (lf 100617260679318))) (node (node (lf 92919001325703) (lf 1646665) (lf 1666395090623021106) (lf 16644571256)) (node (lf 981886983818403986) (lf 133605092925651) (lf 3383707) (lf 981886983818403986)) (node (lf 4094009387) (lf 999919527894007962) (lf 3375473) (lf 4094009387)) (node (lf 1116994424628641944) (lf 136905372803273) (lf 14631010394) (lf 1116994424628641944))) (node (node (lf 114908697043081) (lf 129207314784459) (lf 136905641320661) (lf 15369683030)) (node (lf 1368227) (lf 16443416787) (lf 3350935) (lf 1368227)) (node (lf 132504104607919) (lf 995415378645057692) (lf 3375485) (lf 132504104607919)) (node (lf 68723570860085) (lf 130307900334251) (lf 1876131) (lf 68723570860085))) (node (node (lf 7748434236364146507923) (lf 14832771277) (lf 136905573990584) (lf 136355146301546)) (node (lf 127004935774343) (lf 122609976631447) (lf 3408215) (lf 127004935774343)) (node (lf 1089971177395601554) (lf 1876069) (lf 1573008) (lf 1089971177395601554)) (node (lf 1597507) (lf 139104396091627) (lf 15436464230) (lf 1597507)))) (node (node (node (lf 1204363) (lf 1026937276964864194) (lf 132507057856689) (lf 136351925076026)) (node (lf 972861642219094152) (lf 131955422757064) (lf 8658067577) (lf 972861642219094152)) (node (lf 8560118009301034123400) (lf 190221686366290) (lf 3359079) (lf 8560118009301034123400)) (node (lf 1405154423445291048) (lf 1908841) (lf 1876120) (lf 1405154423445291048))) (node (node (lf 900803498022609030) (lf 15638012103) (lf 134156727894226) (lf 14631329882)) (node (lf 103914386137229) (lf 120410953375891) (lf 3309861) (lf 103914386137229)) (node (lf 131403519221931) (lf 8389369947) (lf 3391859) (lf 131403519221931)) (node (lf 1414163272303001642) (lf 8855486620552901755048) (lf 16107405424) (lf 1414163272303001642))) (node (node (lf 114361021636744) (lf 1053962173263995074) (lf 1135041812513980628) (lf 136354072559706)) (node (lf 434217) (lf 14832803989) (lf 3227973) (lf 434217)) (node (lf 132503030800529) (lf 14967062742) (lf 3359103) (lf 132503030800529)) (node (lf 139101174472891) (lf 1071986469458493610) (lf 16241680498) (lf 139101174472891))) (node (node (lf 116558434312338) (lf 14832738445) (lf 68727329366109) (lf 138555109113976)) (node (lf 127005875298439) (lf 972895731106496662) (lf 3359067) (lf 127005875298439)) (node (lf 7852204085) (lf 958565) (lf 14630912090) (lf 7852204085)) (node (lf 811075) (lf 1080994218402152652) (lf 16644423800) (lf 811075)))) (node (node (node (lf 1597587) (lf 56630687899719) (lf 1085498367919390896) (lf 14362869846)) (node (lf 972878684850651272) (lf 63228026200147) (lf 1056889) (lf 972878684850651272)) (node (lf 102816082649227) (lf 121510733439179) (lf 3211625) (lf 102816082649227)) (node (lf 101717107875993) (lf 66527500754985) (lf 16644243576) (lf 101717107875993))) (node (node (lf 11476885643) (lf 15638143177) (lf 2007157) (lf 15436636262)) (node (lf 990895282651873428) (lf 8043744303020015894674) (lf 3211569) (lf 990895282651873428)) (node (lf 130853696299174) (lf 139103053766869) (lf 3309941) (lf 130853696299174)) (node (lf 103916399648939) (lf 1630362445917470794) (lf 12215148598) (lf 103916399648939))) (node (node (lf 10403094675) (lf 1679437) (lf 1693423836756607080) (lf 16108003440)) (node (lf 15302197410) (lf 22951944274) (lf 3211591) (lf 15302197410)) (node (lf 32439284441139) (lf 63229100089443) (lf 3473791) (lf 32439284441139)) (node (lf 138551351550138) (lf 68727060930667) (lf 12483674170) (lf 138551351550138))) (node (node (lf 100615582834823) (lf 663627) (lf 14020102025498287898684) (lf 100615582834823)) (node (lf 8486322021408760414342) (lf 119311441764505) (lf 3539291) (lf 8486322021408760414342)) (node (lf 170428060852274) (lf 2007269) (lf 16241524850) (lf 170428060852274)) (node (lf 1859779) (lf 16175194343) (lf 13087719478) (lf 1859779)))) (node (node (node (lf 13355901063) (lf 118210990497927) (lf 64329148555347) (lf 15436611686)) (node (lf 120407060603019) (lf 63228026183699) (lf 3326211) (lf 120407060603019)) (node (lf 837765199679471754) (lf 8191345281055680184474) (lf 3457387) (lf 837765199679471754)) (node (lf 136902151184553) (lf 136905372803303) (lf 12483526714) (lf 136902151184553))) (node (node (lf 86321394720907) (lf 6107537483) (lf 68727597867093) (lf 16107724912)) (node (lf 319523) (lf 7852433491) (lf 3359035) (lf 319523)) (node (lf 106114751783081) (lf 139103053766813) (lf 3449251) (lf 106114751783081)) (node (lf 103366643826842) (lf 131407546245347) (lf 1597603) (lf 103366643826842))) (node (node (lf 14161207443) (lf 7315628109) (lf 136905641238745) (lf 16913309820)) (node (lf 96218610196615) (lf 119311441748119) (lf 3490127) (lf 96218610196615)) (node (lf 133603213631667) (lf 133606435250403) (lf 1278096) (lf 133603213631667)) (node (lf 12953551032) (lf 68727060930637) (lf 14362722390) (lf 12953551032))) (node (node (lf 118209782145159) (lf 663629) (lf 139104597410012) (lf 118209782145159)) (node (lf 11879653543) (lf 136903762026649) (lf 3375457) (lf 11879653543)) (node (lf 100617327796375) (lf 1612345848116297766) (lf 1335448) (lf 100617327796375)) (node (lf 1679555) (lf 16040911023) (lf 12886425658) (lf 1679555))))) (node (node (node (node (lf 1204359) (lf 1745101) (lf 13577380161132188991536) (lf 126456320278586)) (node (lf 101715094446217) (lf 7583965257) (lf 3129472) (lf 101715094446217)) (node (lf 11879653513) (lf 1794139) (lf 3162467) (lf 11879653513)) (node (lf 1515577) (lf 1071984270166999206) (lf 1597592) (lf 1515577))) (node (node (lf 92919001391241) (lf 7047094345) (lf 134706483716307) (lf 16913006716)) (node (lf 981886983818403978) (lf 118211795902611) (lf 3178789) (lf 981886983818403978)) (node (lf 7315234859) (lf 1810525) (lf 3457393) (lf 7315234859)) (node (lf 1116998273120665752) (lf 136905372803241) (lf 1876124) (lf 1116998273120665752))) (node (node (lf 96766755176584) (lf 120410282221707) (lf 139104664576213) (lf 15369715802)) (node (lf 1400995) (lf 14832836821) (lf 3547567) (lf 1400995)) (node (lf 132503030849681) (lf 1135028616763703452) (lf 3391869) (lf 132503030849681)) (node (lf 68723570860077) (lf 131407411962059) (lf 15436374118) (lf 68723570860077))) (node (node (lf 86321931657363) (lf 15906513101) (lf 136904768684216) (lf 138554169589866)) (node (lf 100617059360903) (lf 122609976533143) (lf 3424599) (lf 100617059360903)) (node (lf 1089973376418857106) (lf 827491) (lf 1179715) (lf 1089973376418857106)) (node (lf 581699) (lf 132507057873101) (lf 15704899690) (lf 581699)))) (node (node (node (lf 1335435) (lf 1630279) (lf 132507057660081) (lf 138550948364346)) (node (lf 972878684850667668) (lf 114912656949392) (lf 8658067569) (lf 972878684850667668)) (node (lf 1400875) (lf 190221686366282) (lf 3424615) (lf 1400875)) (node (lf 106115288719529) (lf 66528037642343) (lf 15436284006) (lf 106115288719529))) (node (node (lf 10403029131) (lf 13490512009) (lf 134156727894194) (lf 1876035)) (node (lf 121508719730837) (lf 133605092909203) (lf 3326245) (lf 121508719730837)) (node (lf 96768768688294) (lf 8389369941) (lf 3424627) (lf 96768768688294)) (node (lf 172627352576050) (lf 9150634525732254580904) (lf 16912711804) (lf 172627352576050))) (node (node (lf 936845489248239752) (lf 981896882577490058) (lf 1135043461982748884) (lf 138553095848026)) (node (lf 10773348927599370633250) (lf 16443416725) (lf 3260741) (lf 10773348927599370633250)) (node (lf 132504104607889) (lf 761937) (lf 3383707) (lf 132504104607889)) (node (lf 139100906021021) (lf 1062978719843958954) (lf 16644333688) (lf 139100906021021))) (node (node (lf 116558702747794) (lf 15906480269) (lf 14020102025498824900700) (lf 116558702747794)) (node (lf 6715398561535624495238) (lf 999917878962077846) (lf 3391835) (lf 6715398561535624495238)) (node (lf 1499191) (lf 1876195) (lf 1876112) (lf 1499191)) (node (lf 1630403) (lf 1135037413930598604) (lf 16912859260) (lf 1630403)))) (node (node (node (lf 873787397950750854) (lf 6912925767) (lf 1085498367650955440) (lf 14631305306)) (node (lf 102814874558611) (lf 63228026216531) (lf 1056881) (lf 102814874558611)) (node (lf 129205167055019) (lf 121510733439131) (lf 3342697) (lf 129205167055019)) (node (lf 136901614297257) (lf 66528037642313) (lf 16912679036) (lf 136901614297257))) (node (node (lf 13624369291) (lf 14564270217) (lf 68727597867123) (lf 15704342595)) (node (lf 990895282651873420) (lf 8929206032956583854226) (lf 3408183) (lf 990895282651873420)) (node (lf 130853629149350) (lf 121510733455517) (lf 3252619) (lf 130853629149350)) (node (lf 103916399648923) (lf 1630362445917470762) (lf 12483584058) (lf 103916399648923))) (node (node (lf 12013707411) (lf 5436448843) (lf 13872528070710125199416) (lf 16242221170)) (node (lf 1368103) (lf 22951944262) (lf 3244363) (lf 1368103)) (node (lf 32439284424723) (lf 106993846205060452603936802) (lf 3506559) (lf 32439284424723)) (node (lf 106115557171377) (lf 62129722712141) (lf 1573038) (lf 106115557171377))) (node (node (lf 118207768879239) (lf 614471) (lf 139104664527037) (lf 118207768879239)) (node (lf 3825541159) (lf 136903762043081) (lf 3244381) (lf 3825541159)) (node (lf 170427993702438) (lf 1892455) (lf 16644178040) (lf 170427993702438)) (node (lf 630857) (lf 16175194287) (lf 15369420854) (lf 630857)))) (node (node (node (lf 13356032135) (lf 127008023044231) (lf 64329148424243) (lf 15705047146)) (node (lf 120409073885339) (lf 102157552558725185994768402) (lf 3350935) (lf 120409073885339)) (node (lf 1053937981793255562) (lf 999920078253867162) (lf 3506539) (lf 1053937981793255562)) (node (lf 136902151184537) (lf 132506789404873) (lf 1573020) (lf 136902151184537))) (node (node (lf 112710479126669) (lf 7181279307) (lf 68727597867061) (lf 16241942642)) (node (lf 352291) (lf 7852499029) (lf 3391803) (lf 352291)) (node (lf 97318524493969) (lf 139103053717661) (lf 3506553) (lf 97318524493969)) (node (lf 103366643761306) (lf 131407546245323) (lf 14362632278) (lf 103366643761306))) (node (node (lf 12013756563) (lf 14027432139) (lf 136905641107641) (lf 128658296356966)) (node (lf 127005338443943) (lf 122610110881991) (lf 3162451) (lf 127005338443943)) (node (lf 133602945163411) (lf 8634112179769926238370) (lf 1335440) (lf 133602945163411)) (node (lf 12953551024) (lf 68727060930605) (lf 14631157850) (lf 12953551024))) (node (node (lf 819738705199775878) (lf 7583965261) (lf 139104597409980) (lf 819738705199775878)) (node (lf 12416524455) (lf 136903761928345) (lf 3408225) (lf 12416524455)) (node (lf 101167352135846) (lf 1612345848116068390) (lf 1425560) (lf 101167352135846)) (node (lf 1745091) (lf 1080995317913796782) (lf 12482797626) (lf 1745091))))) (node (node (node (node (lf 1335431) (lf 1876173) (lf 13577380161132188794928) (lf 128655343566906)) (node (lf 119307280490633) (lf 132505178579089) (lf 1958111) (lf 119307280490633)) (node (lf 15637815465) (lf 51133398278219) (lf 3309923) (lf 15637815465)) (node (lf 66524279136309) (lf 1071984270166769830) (lf 14362542166) (lf 66524279136309))) (node (node (lf 110511187435657) (lf 14027399367) (lf 134706483716275) (lf 14362001475)) (node (lf 981886983751221386) (lf 133605361361107) (lf 3227941) (lf 981886983751221386)) (node (lf 4094042157) (lf 6241869909) (lf 3482023) (lf 4094042157)) (node (lf 1531963) (lf 132506789159081) (lf 15436316774) (lf 1531963))) (node (node (lf 114358941221000) (lf 129206375243915) (lf 1135043461982863588) (lf 126458467762266)) (node (lf 1466531) (lf 16443449557) (lf 3178821) (lf 1466531)) (node (lf 106114751733905) (lf 1135028616763637916) (lf 3416479) (lf 106114751733905)) (node (lf 1423171021246464044) (lf 1071986469458690250) (lf 15704809578) (lf 1423171021246464044))) (node (node (lf 117108257235091) (lf 14027432077) (lf 1121530463204868280) (lf 136355548954736)) (node (lf 127005875364007) (lf 999917878962176198) (lf 3473751) (lf 127005875364007)) (node (lf 3825639475) (lf 860261) (lf 1597584) (lf 3825639475)) (node (lf 614467) (lf 139104127639757) (lf 16107552880) (lf 614467)))) (node (node (node (lf 1597579) (lf 5839069255) (lf 1085498367919587536) (lf 1572931)) (node (lf 7969822186296669536392) (lf 1728595) (lf 1056893) (lf 7969822186296669536392)) (node (lf 1342104577746755618) (lf 190221619183690) (lf 3457383) (lf 1342104577746755618)) (node (lf 106115288719513) (lf 62129454243913) (lf 16107372656) (lf 106115288719513))) (node (node (lf 11476770955) (lf 14564335817) (lf 134156727763122) (lf 1876163)) (node (lf 846763051944411276) (lf 133605361344659) (lf 3244331) (lf 846763051944411276)) (node (lf 1071953480082866342) (lf 8389369933) (lf 3178869) (lf 1071953480082866342)) (node (lf 172627352576042) (lf 9150666052578913616040) (lf 1425443) (lf 172627352576042))) (node (node (lf 1204243) (lf 1053954476615417994) (lf 2039929) (lf 15436914790)) (node (lf 1384611) (lf 1761367) (lf 3293509) (lf 1384611)) (node (lf 1080969475564880040) (lf 193522637176912) (lf 3408255) (lf 1080969475564880040)) (node (lf 139101174472861) (lf 1071985919098699946) (lf 16912769148) (lf 139101174472861))) (node (node (lf 100615582834835) (lf 8707854109071898132620) (lf 14020102025498824900668) (lf 100615582834835)) (node (lf 8486322024707362447522) (lf 999917328870719638) (lf 3440987) (lf 8486322024707362447522)) (node (lf 31339772796967) (lf 1908965) (lf 15704653930) (lf 31339772796967)) (node (lf 1663171) (lf 1135039063399366860) (lf 12886392886) (lf 1663171)))) (node (node (node (lf 13355786375) (lf 12027736550504451858498) (lf 1085497268139327664) (lf 1572965)) (node (lf 120407060603027) (lf 50033618214931) (lf 3162371) (lf 120407060603027)) (node (lf 129204361715851) (lf 122610245066955) (lf 3359083) (lf 129204361715851)) (node (lf 136901614297241) (lf 66528037642281) (lf 1335452) (lf 136901614297241))) (node (node (lf 13624500363) (lf 8560262142083443769480) (lf 66528306159701) (lf 15705071722)) (node (lf 8117414155484147122316) (lf 1744981) (lf 3522871) (lf 8117414155484147122316)) (node (lf 1450033) (lf 139103053766861) (lf 3375481) (lf 1450033)) (node (lf 102816351084699) (lf 1630362445917274154) (lf 1572899) (lf 102816351084699))) (node (node (lf 10403111059) (lf 6241755211) (lf 1693423836756607032) (lf 16643981413)) (node (lf 56628540153895) (lf 188022327492678) (lf 3359055) (lf 56628540153895)) (node (lf 63225878470707) (lf 106994141352965631956762658) (lf 3539327) (lf 63225878470707)) (node (lf 106115490054320) (lf 62129722712109) (lf 1425475) (lf 106115490054320))) (node (node (lf 118209782161559) (lf 183623811153990) (lf 139104664395965) (lf 118209782161559)) (node (lf 3825606697) (lf 119311441666201) (lf 3342685) (lf 3825606697)) (node (lf 101717107957927) (lf 57731273482311) (lf 16912613500) (lf 101717107957927)) (node (lf 696397) (lf 16040943847) (lf 131953610063926) (lf 696397)))) (node (node (node (lf 891803995751907463) (lf 963880284776317062) (lf 1666395641519816786) (lf 16107700336)) (node (lf 120409073868939) (lf 102158438002440724053245970) (lf 3482023) (lf 120409073868939)) (node (lf 1053944578863022218) (lf 999920078253801626) (lf 3244397) (lf 1053944578863022218)) (node (lf 136901614182553) (lf 132506789404841) (lf 1597596) (lf 136901614182553))) (node (node (lf 112159850864778) (lf 7181393995) (lf 112434676543674628493180980) (lf 16644595832)) (node (lf 417827) (lf 14564368595) (lf 3522875) (lf 417827)) (node (lf 132503030849705) (lf 139103053652125) (lf 3187075) (lf 132503030849705)) (node (lf 102816283967642) (lf 131407546245291) (lf 14631067738) (lf 102816283967642))) (node (node (lf 14161240211) (lf 14832738507) (lf 136905574121688) (lf 136354877866086)) (node (lf 100616656707719) (lf 122610110881943) (lf 3293523) (lf 100616656707719)) (node (lf 133603213598867) (lf 8929260084949279064226) (lf 1425552) (lf 133603213598867)) (node (lf 12953518256) (lf 110016824868412175078228012) (lf 1425509) (lf 12953518256))) (node (node (lf 84122774184073) (lf 663625) (lf 139104597278908) (lf 84122774184073)) (node (lf 11342766217) (lf 1117012018962530504) (lf 3490145) (lf 11342766217)) (node (lf 101167352135830) (lf 1612345298024710182) (lf 12215058486) (lf 101167352135830)) (node (lf 1679561) (lf 1974385) (lf 13087752250) (lf 1679561))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9da336c2a905cd 0x7ac1bc466f8502 0x3041bd467183ca 0x8bc10540bb8176) (w 0x19d62a6850a8ce7 0xe0a29cc53b0a71 0xbdc105467786b6 0x19ee1c684528cf3)) (q (w 0x128e251854b0909 0x152a33ec54d0a6d 0x121427d867f8a9a 0xde433a85368d03) (w 0x12ea33ac38d0cf6 0x13e425544bb8a9a 0x1a0e0fc80cd099e 0x5fa342c49f0a1d))) (q (q (w 0x19fc29b468781fa 0x19ec344c4850cff 0x1a360c2817e8d17 0x19ca347c101075d) (w 0x1534291469184ba 0x1214204854b0d27 0x132c29a851e8d2b 0x4d21efc1f907be)) (q (w 0x15542424697822a 0x121425085568d33 0x1a7603a82ec8d37 0x1a7e063815f0029) (w 0x122c21e81c308dd 0x89c11782ec8387 0x100c349850a8d43 0x1a8e1f1840e8d27)))) (q (q (q (w 0x10ba352c2f908c9 0x16f400a46a78882 0x140427f46298c52 0x1aae29384d88d53) (w 0x136a356c14903bd 0x26c00a44db8a02 0x153427546af812e 0x12f62a384bc89d7)) (q (w 0x16fe31585bf0029 0x52315c4eb0a85 0x522dcc6110b72 0x12122dac5ff0b6a) (w 0x1a6c25b45ff8aa2 0x1ac60cc80d28d37 0x11f233cc2f30cf1 0xdc41b986b383a2))) (q (q (w 0x29400580a28d6b 0x2962e180148147 0x5440d645c38416 0xdc41b9847a8d6f) (w 0x139629d84e48d73 0x16ce2f985b30029 0x82a2f9c0e70305 0x151c2a24337866e)) (q (w 0x1af608080d28d77 0x72c32d85cf0d61 0x196c2e780d28d7f 0x190c2de80d28b9f) (w 0x190e26381f88b7b 0x1b0606280c70371 0x1b0e1b8837308f9 0x173c360c6c10d62))))) (q (q (q (q (w 0x127425646c58332 0x44c09a449d819a 0x1b1e2208462895b 0x1b261b683730859) (w 0x1b2e0dd80330371 0x1b3606180c70305 0x1b3e0f681f105dd 0x762368c1150795)) (q (w 0x12f425a46d38286 0x10b225ac175035a 0xd6c1e446d58882 0x1b6607381328daf) (w 0x13b236dc54d09ad 0x122c31144ed8a8e 0x1b7e24986228dbb 0x1b8606e839f070d))) (q (q (w 0x1b22fcc4930bf1 0x4d2165c2cb015a 0xa5431046e381ce 0x7cc1c446e58c2a) (w 0x121c25646e783da 0x16c42ec8014895b 0x1b3c36680148dd3 0xdb41b9842a8d9b)) (q (w 0xbcc15282e88dd7 0x3c606180f0854b 0x1bb606c813b0265 0x199a2aac5010aa9) (w 0x1182377c4950926 0x1052378c36f06e6 0x1492379c22f0466 0x153428b449f893e)))) (q (q (q (w 0x14b629d852c8a2f 0xfb2017c02f0089 0x14fc24b46f586e2 0x33400084a5092f) (w 0x1bde21b8456894b 0x3ba295c5470a55 0x128425f40ef8186 0x12fe21a84708943)) (q (w 0xd7e064836d06bd 0xf3a25dc4bb0a85 0x11ea37cc033006a 0xf8c23d46fb8866) (w 0x108e0ab84228dfb 0x6f219bc333066d 0x149c28d4315862a 0x1bfe07d81308a37))) (q (q (w 0x4ca28cc5470a31 0xf442074701827a 0x7bc0f883228e07 0x137629f84dc8e0b) (w 0x72c23f4707898e 0x1c2e09b84068e13 0x1432239c3d308e5 0xb14105470d8a76)) (q (w 0x1c4601981308e1f 0xeb233ec67d09ad 0x1c4e2078413020e 0x1c5616382350415) (w 0x117c23181090755 0x1c6608384648e2f 0x3c60bf80fd01e1 0x15ee2c2857b0029)))))) (q (q (q (q (q (w 0x131a2c2c13703bd 0x125e0fc8001092e 0x131e1fd83f906b9 0x54e0a981550949) (w 0x520aac4770899 0x40c0d140cf819e 0x60a0d1c1dd03b6 0xb1c23d44a582b6)) (q (w 0xd761b6835c8e37 0xa606880290415 0xd1a38ec48f0c49 0x14a21a2c345040a) (w 0x19e434e43478a02 0x1c7e164842a8d3b 0x1c861d482f508bd 0x1c8e22f810908c5))) (q (q (w 0x1b5a392c47f0bd9 0x97c18e46d787ee 0x56c21847278646 0x121433f84568e53) (w 0x153a33fc43508af 0x1214184872b89da 0x1cbe247832b0e5b 0x93a398c23b092d)) (q (w 0x93e18e8319006a 0xfb2399c72301a5 0x10cc22943ed84d2 0x1cd61c1842b0716) (w 0xeca39bc1490821 0xa4424b473987a6 0x154c242473b852e 0x143c39ec5270aa7)))) (q (q (q (w 0xfb61f6840e8a1f 0x4d239fc32b0619 0xd1c27f46ff8dfe 0x1d060ad842c868f) (w 0xa161c782850805 0x1af61c186bd0711 0x34a34dc69b02e5 0x157c2be8743804a)) (q (w 0x16623a2c5e10b62 0xa2a3a3c09300d2 0x1d260228047081a 0x16c43a386b10ba9) (w 0x15f417987450bc2 0x1d2e1f185ec8e8b 0x34a3a2c7450695 0x179a3a6c5d50336))) (q (q (w 0x1244245874b8e96 0xc8419a85988e9f 0x1d2a3a2c7450643 0x1cca3a5c495091e) (w 0x100a3a8c44305e2 0x1d0c3a447538502 0x17842d8855f0afa 0xbec2be4743840a)) (q (w 0x1abe35785988e93 0x1d562ec85b10696 0x1d0e3a2802d0e85 0xe123a2c03b0071) (w 0x51c0ef4757873e 0x1d6e182834a8eb3 0xc863ad83210bb9 0xd66283835906f1))))) (q (q (q (q (w 0x151c2a7c54f0909 0x1d76237875b8a8a 0x11bc0e080b70b31 0x12142a5854d0a86) (w 0xb242f585ed0e9e 0x10cc2218445059a 0xc401a83c10856 0x13a205bc3d10e86)) (q (w 0xb542aac4850aaa 0xbaa3afc2150e87 0x8842be82f300e2 0x16c42ec80b7002a) (w 0x1d843aa83208ec3 0xf3c34f811a8643 0x176a3aac4870862 0xd6c19047638ebe))) (q (q (w 0x16c42ec80b70eaa 0x178c3b087628643 0x10ac22185eb0e9e 0x1af23aac3210782) (w 0x9343aa8349043e 0x16c405b83210782 0x121c10285d90bc2 0x17b40e68598816f)) (q (w 0xcac39283218656 0x1af63ad846c8783 0xf02392c1930301 0x7240ed43c1864a) (w 0x8435887468eab 0x15f42af85d505e6 0x1d1e05b85e10b62 0xb52268c4d103f1)))) (q (q (q (w 0x11b42a2854709c6 0x10cc22285ed0656 0x1d860e781da89c7 0x1d1e2f187470ec5) (w 0x1d5a3b2c3490ec5 0x111406983ef01c6 0x38e102835b0856 0x2dc071874b0e8d)) (q (w 0x2de2f085b1090e 0x179c1c6850f06f1 0x143e349837881c7 0x1a4e21583bb0911) (w 0x1d5e1738747858e 0x143e1c682810a1d 0x1a4a274c50109d1 0x1a4e1e8821509c6))) (q (q (w 0x176a3b3c1190d3d 0x1d7c2f146938d26 0x8843ab86928ed3 0x2dc2f185dd0bb2) (w 0x584005811a8d27 0x1dae25085568eaf 0x77a0d8c4850362 0x176435746b18d62)) (q (w 0x2dc34983230b62 0x2dc1de84888647 0x131425b43238646 0xb9c00d82e8896f) (w 0x176a262c7470037 0x2dc19184c50ed2 0xb5429384e68647 0x100c1a3834e898b))))))) (q (q (q (q (q (q (w 0x42608481de868f 0x1222293c14903b1 0x2de19183f7016e 0x17b2191c4950bcd) (w 0x1d2c05b4693891e 0x1abe140834e816f 0x1d1e00d822105cd 0x101c09b80490abd)) (q (w 0x1da60ca84648e97 0x10ac3b6c4330d79 0x11823b7c5ed091a 0x16c41a3838b0e9a) (w 0x14923a6c5e70bc2 0x1cf620185258e7a 0x1d343b8c5eb071a 0x12343b784270502))) (q (q (w 0x17b419585e30bce 0x82c1f383e507a2 0x1dbe2f085d9016e 0xcac3b7876d085d) (w 0xf942f3848d07a2 0x2dc10583e70bda 0xde23b6c5e10bb2 0x12141c585510e1a)) (q (w 0x179c24687428edf 0x1d9418c47438bb6 0x9a4130876d0bba 0xf9c2f685e7091a) (w 0x2dc10583e50bc6 0xd1a3b2c5e10bb2 0x1d9c3ab476d8502 0xe0c1c2801d01c2)))) (q (q (q (w 0xf3c069844d0742 0xd6c1fb842b0862 0x82c13083e70eca 0x17642f085b1016e) (w 0x1254214874c816f 0x13f4357474d8bce 0x10cc23685450a8e 0x1d3421644fd892a)) (q (w 0xa0427e84890776 0xcac2f380b707a2 0x1c5a1ddc3e70bda 0xeec10582bf0586) (w 0xeee05b85d90bc2 0xf4424a82810e79 0x179c1dd85eb071a 0xfc424443bb8bc6))) (q (q (w 0x1d2a1ddc3bb09fb 0xb44270854d0a46 0x151e10a85458502 0x178c05b828f07a2) (w 0xf9c2f6848f0bce 0x82c132826d07ca 0x176c2f085d9054e 0x2dc1dd85dd0552)) (q (w 0x1a2634484588777 0x11b421987170ee1 0xf9c2f6832b0eb6 0xb642ee820b0502) (w 0x17642f083490546 0xeec2f180b707a2 0x151a1ddc5e7092a 0xa3c1e8826504da))))) (q (q (q (q (w 0x179c24a85e3016e 0xfba1ddc3bb0bb6 0x14ca2a3c5e108d2 0x7e421f84cf09f2) (w 0x114c22c828302d6 0x148c29b82850806 0x128c357c38d092a 0xb0c38b85eb0a8e)) (q (w 0xeec10582b7057e 0x17842ef85d7092a 0x2dc1e884190bb2 0xde21ddc5e70bc6) (w 0x40c0c04547871a 0x15f40a686b08e7b 0x17842d885d50abe 0x8542aa82d08d63))) (q (q (w 0x82c15185db051e 0x17842ec83bb07ca 0x17aa2aac5e3016e 0xb0c2aa874f0e66) (w 0xeec1f2820b057e 0x2dc2ec85e10b62 0xeec1fb84888777 0xe1407e84648aab)) (q (w 0xe2c3b6474d8742 0x1cca3abc2e10706 0xf9c220820b057e 0x1d9e026855e8ecb) (w 0x1d9a265c4cb03f1 0x9b41c280ff01f6 0x34c10583a104ca 0xeec1fb835b0586)))) (q (q (q (w 0x16c42f085d9016e 0xacc10283ee8ecf 0x1d9c21680610eae 0xeec1fb835b07a2) (w 0xcac18285550bce 0x176405b87650bda 0x34a3abc5b10bc2 0x8341c187678742)) (q (w 0xd6c14783d10a8a 0x178405b83bb07ee 0x82c132826d0b62 0x177415482a70bb6) (w 0x2dc2ec85e10eae 0x7410f42a78bce 0xe2210fc383070a 0x100a2a2c3830d1e))) (q (q (w 0x148c10f82810716 0x176c16884e10a9a 0xf442ec855505c2 0x8342f380b7051e) (w 0xd6c1fb82a70a8a 0x117a153c5e10776 0xe7c06945558736 0xfdc1ad868f843e)) (q (w 0xa9c1f2820b0546 0x2dc2ec85e10b62 0x1d9434942a78776 0x16c4153874f0bd6) (w 0x2de05b85d90bc2 0xcac153c681069d 0x11ec19282a68777 0x2dc1dd85ed0882)))))) (q (q (q (q (q (w 0x11ea340c5e70502 0x1c42be46938882 0x1d3e2ec85b1002a 0xc943abc281054d) (w 0x1a042ee82430632 0x179c2f085d90416 0x1a4c19f85988d03 0x177414083bb0bda)) (q (w 0x82c05b86810692 0x1a062f385e10bb2 0xd623b2c7570bcd 0x1cec24c838f09f2) (w 0x138416882970002 0x13ec280854d0a22 0xa0410a834f09fe 0xe3e08083aa86b3))) (q (q (w 0x177224cc4950ead 0x1a4c192833706b2 0x8543a143378bda 0x179c24a86810bb6) (w 0x1a042ed83370bc6 0x177c2d785d7092a 0x178c05b83b10832 0x17842ec820b04a6)) (q (w 0x1dc18143378bce 0x7e2340c2e705de 0x13e410884cf899e 0x3341a884ab06f2) (w 0x10ec21e80f70856 0x19ec22c84090866 0x140429e85110a52 0xd1c1a783dd09fe)))) (q (q (q (w 0x14a6140838d0922 0xcac2ee82430631 0x16bc2eb8529064a 0x82c12985e30bbe) (w 0x17ac2f385e10bb2 0xd44215453d866e 0x19ec1bc84330e87 0x153429d85370a1a)) (q (w 0xe34248854b0aa2 0x14ee226842a8a1b 0x1436248850d0909 0x13ec1a7832508f5) (w 0x19d428584330a9a 0x178c1c6849106f2 0x1bea285c5e70502 0x14dc1a7867b064a))) (q (q (w 0x128c2a8c49109f6 0x17ac24880b70502 0x17b42f185e7066e 0xcac294453d8a7a) (w 0x17ac2ef85af0bae 0x4a609483de8df7 0x12121efc5510bd9 0xf7c2a6854b0922)) (q (w 0x1bec2f185e70502 0x17ac12983490bba 0x14321efc5e30bce 0x178c2f385eb042a) (w 0xcdc29e83df0bb6 0x2dc2f085d90416 0xf7e1438412866f 0x143620783a501a5))))) (q (q (q (q (w 0x14f61f8869304c6 0x14362f085b10a19 0x14322a5c2870abd 0x123c1dd827907e2) (w 0x82c19b853d0bda 0x16c42f080b70bb2 0xa5c14887308777 0xde413b82d10722)) (q (w 0x153428884d709c2 0xd3c27f84fb0a02 0x1c4a14bc2150926 0x2dc1dd84e18a96) (w 0xfc42f085d90416 0x1dbc20743bb866e 0x176c10a848f0a96 0x14f42f684890692))) (q (q (w 0xf1c1a885e10b62 0x7e2121c3f10486 0x90c27044ff8e0e 0xcdc1f883bb0bba) (w 0x2dc2ec85e10416 0xbc43a342438bc6 0x135c33743378bb2 0xd6427d823b0a9a)) (q (w 0x1a4c2f6832b069e 0x1c5c10a8281058a 0x175c1f885e70646 0x10642f085df0b5e) (w 0x110c2f180b70762 0xeee0a6855e8647 0x140427844e18baa 0x176c191848889e3)))) (q (q (q (w 0xc62191c243066e 0xfc41e28717058a 0x14063b58484866f 0xc8c2ee83370911) (w 0x90c221842b0bc2 0x16c43a882428647 0xd2c19143378bc2 0x1cca19bc337060a)) (q (w 0x123c2f68693058a 0x143622185e10b62 0x8543a4876f08bd 0xcdc2ee83490bb6) (w 0x10ac1a883230a1a 0x90c2f180b70886 0xcde34585e68647 0xd6619583db06b1))) (q (q (w 0x138c1ac84fd0bcd 0x175c3a385db042a 0x10642ec85df0b5e 0x17b416385e30762) (w 0x178a1acc243088a 0xfc43894337866e 0x19bc33e867a89c7 0x9dc26284d889fb)) (q (w 0x179c1f8871304f2 0x1d1c2ed821509fa 0xd642ee83190472 0x17ac05b85d90bc2) (w 0xb1c21985e30646 0xd1a1acc2430592 0xcac294834787b6 0xc64140838d0bba)))))))) (q (q (q (q (q (q (q (w 0x175c1f883c50bce 0x17ac24485df0b5e 0x17b421585e30646 0xd6412182c508f6) (w 0x85407143c5816e 0xd442f585e30bb6 0x17643a383f10856 0x12241e283590646)) (q (w 0xf1c01b824c81c7 0x14040d643598792 0x14a41408346878b 0x11ac33a4347871a) (w 0x131610a83470a1e 0x179c262850b0bd9 0x124c2ef85af0bae 0x178c10a842b06a2))) (q (q (w 0xcac23d85ec89b3 0x175c14b850b864a 0x136214bc5df0b5e 0xc8c2ed85eb0d62) (w 0x8e41e344d9816e 0x85426284fd06a2 0x13f635885e6898b 0x177c2d785d7098a)) (q (w 0x11142f684870bc6 0x38c2ed84d90866 0x2dc12185eb0926 0xcac1a344c58646) (w 0x178c2ef85af0bae 0xcf42cc43478bce 0x124c1a385ed08f6 0xd1a26cc5eb0d62)))) (q (q (q (w 0x136422285ed0d62 0x38c26283490bba 0x90c19185eb0926 0x1cac18540e3816e) (w 0x85413b4243890a 0xd1e0d9811a8647 0x176410f838b08a5 0x16400a44c58bd6)) (q (w 0x13141a482e90036 0x19bc26b854d0a6e 0x8e42ec85b1049a 0x17842a2820d0bce) (w 0xd2434744d7806e 0x17642f0824d0912 0x110c26b85b1006e 0x10ac2198205058e))) (q (q (w 0xd6c1e386d70862 0x135e07183f7016e 0x13662f085b10ecd 0x543a6815d01d9) (w 0xe1410f801d05ba 0x120429d84d90706 0x1b5c2188037068e 0x135c105825f0b62)) (q (w 0xd6c1e385e10bb2 0x122407183f7016e 0x17b2076c0e307ee 0x124c24785eb0882) (w 0x38c1ad842b01da 0x3b60c8846281c7 0x1b210fc1f306bd 0x3241ae405580aa))))) (q (q (q (q (w 0x5960638164868f 0x1122159c1f10565 0xdcc225435d86e6 0xd86064836086bf) (w 0xad20b1c0c702c5 0x31408d42b583e2 0x47e062811e8237 0x93208ec0c50239)) (q (w 0x7c4158424d83de 0x3ce06180f28563 0x111a110c1ed0441 0x31c0b0444786e6) (w 0x11261b9844c82c3 0x92a1f5c37107d5 0x7bc128424b83de 0x112e0f7869084a3))) (q (q (w 0xeba1d5c36f0755 0xdc41f743af86de 0xeb61b783ac87df 0x131a226c3730e29) (w 0xb240aa44c78192 0x44605e811082ab 0xe6226bc4910cf5 0xdac21f439986ce)) (q (w 0x85e0f28216887f 0xf82120c1e70481 0x7a414e43e186d2 0xa7e0f4829e853b) (w 0xd5a087c0bd021d 0x3041aa43578182 0xa9603882a48183 0x1cea1aac6bf0d89)))) (q (q (q (w 0x126c00044d983d2 0x126e25380cc8003 0x332253c4a90199 0x13240fc40cd8956) (w 0x7e626681f88953 0x1412242c5570909 0x150425444ab8a7e 0x126e29a849a8953)) (q (w 0x129a264c5350995 0x14840fc44a78a42 0x132e27c84de83f3 0x12c2266c4f9099d) (w 0x130c00044b18986 0x30e06180148003 0x52064c0c90029 0x31c00a40c5818a))) (q (q (w 0x130e2e28014818f 0x52267c5cb0029 0x165c00a44df8b92 0x14162e6801489f3) (w 0x52286c5c70029 0x1c06940158aba 0x3600680d2800f 0x34a008c01101a5)) (q (w 0x7ac1ab40d38b76 0x3060f580c086af 0x3021abc36506ad 0x18bc05240c186ca) (w 0xd960f98346814b 0x131a1b0c36d06c1 0xdcc0aa44c786da 0x3260f980c882ab)))))) (q (q (q (q (q (w 0x130a069c62f01a5 0x18f426744c38c66 0x137e31d84de899f 0x141227cc59f09f1) (w 0x18dc28645058c7e 0x562b380148a1b 0xc3a287c1cb0d81 0xc8a288c54f09da)) (q (w 0xd1c2154323847e 0x3400380c68a43 0x14d6276854e8a53 0x104a29ec23f0e59) (w 0x184216453f84d2 0x76c2ea45418566 0xe441c986828a9b 0x155e01980a08aa3))) (q (q (w 0x101a2aec11d037d 0xfa438945258a4a 0x165e160871e8acf 0x167e21682c30861) (w 0x14422d8c3f30911 0x8342a24511847e 0x155622185548b77 0xeca2e2c28f0e85)) (q (w 0x16c15945c786a2 0x4400386e88b93 0x10ba2e6c00d0b97 0x18ce0a8862f851e) (w 0x12940bf80e10349 0xe6e1cd83ec8c6f 0x1ba21f6c3d30a49 0xab41774525843a)))) (q (q (q (w 0x18f63ad84708c77 0x19d62f0819b0b99 0x101a33dc3d10e15 0x49c34145858b0a) (w 0x11bc0e18395072e 0x148c2a18403080e 0x145600085148cfb 0xba400d80570dd1)) (q (w 0x77c0a485ca8d1f 0xf6c34145cb8bc2 0x4dc204468387ba 0x11640c2845103be) (w 0x14dc22985230a6e 0x1a461e9840288a3 0x11ea358c18f03b5 0x2dc1f546bf86ba))) (q (q (w 0x178410584450a16 0x17a415386c18bb2 0x1442153c5e70502 0x1b162d785df09b2) (w 0x17941ad83f70989 0x14e422983950d8a 0x17a42f585db0bfe 0x12a426982168df7)) (q (w 0x136c229866f072a 0x1c1e2ff86990a72 0x340248105008d 0x1c2e01e826f04a2) (w 0x175c2ef83270e0d 0xcdc1ba82530bce 0x177411f82cf0bd6 0x13ec275830c8e2b))))) (q (q (q (q (w 0x8fc38a871f869e 0x177415385e70502 0x151412385248e2b 0xd6c1fb82ad078e) (w 0x1c542f280b701c6 0x17ac2f083370df6 0xa9c12985e70bd2 0x9943a542538bba)) (q (w 0xd3c28583d104da 0x1a6425186a90a46 0xf1a136c5e70502 0x10cc136452584be) (w 0x94e2ee82a704a6 0x157a153c54b081d 0x178c19182790e16 0xc942cc82a707e6))) (q (q (w 0xfa42f285dd0bc2 0x9e427084168647 0x136c1f48323069e 0x1752191c6990d52) (w 0x1bee2cc854b839e 0x1c56192870b88fe 0x144c1a383750731 0x9ec14784a90856)) (q (w 0x1c541a78309044a 0xc8c10582b7088a 0x1aa4229838b01f2 0x1a6422b853909da) (w 0x179411f85ff0a9e 0x175c2ef85e10bb2 0x8961ff85e90bba 0x1094190811b0791)))) (q (q (q (w 0xc8e192850b0902 0xa5a38ac2390e59 0x10942f1871304f2 0x17ac2f0835106b6) (w 0xa5e1f880e3016e 0xf1c12383230e29 0xfc4147829706b2 0x176411280b701c6)) (q (w 0x176c2f485dd0bd6 0xd4435b859e844b 0x174c0e083b30416 0xf0423f83d107d2) (w 0x17842ec83250a16 0xf82395c23f0866 0x4961dc83b3024a 0x10ac26483510a3e))) (q (q (w 0xa3c148827f04f6 0x1aa43958309069e 0x1a6425084ed0a32 0x177c11f84850a9e) (w 0x10cc1ff85ed0bae 0x1bf429283588523 0x179405b83f1052e 0x176c11284330522)) (q (w 0x17a42f685dd0bb2 0xa5e2a58480844b 0xf862cc832507d2 0x142c21583d10b8d) (w 0xf8410584450546 0x17521f0c5e10bb2 0x171e20b8525829a 0x82c1a884450855))))))) (q (q (q (q (q (q (w 0x171c1e883e90766 0xd3c14782790abe 0x114c1c583e10612 0x14e427685190d52) (w 0x17642ff854f0d32 0x17321f0c23f0bc2 0xe7c15345c78bc2 0xa9e1f983e90b8e)) (q (w 0x82c222854b08fd 0xc942cc82a70a97 0x171a153c5e10bb2 0x98c2e6c40f073e) (w 0x1cae1f483f308f6 0xfcc38f82790b99 0x13fe27f829e8b9b 0x1474396c4f10619))) (q (q (w 0x17a2398c3d10766 0x91c1e343e187c2 0xc8e2858323084a 0x109438982630df9) (w 0xf1a399c3f106b6 0x82c19187330e2a 0x38c1f8828f0546 0x17641f085e5016e)) (q (w 0xc8e2f485eb0bc2 0x82c15182a70a41 0xc9428586fd07d2 0xc221f0c5e10bb2) (w 0x1d1c2f2828f047e 0x153c24383f109da 0x1cac23d82630e26 0xf842f085d907d2)))) (q (q (q (w 0x8fc39885cc8613 0x10ac2f28351068e 0xc2410582a301c6 0x894191843307c2) (w 0x17742f085d904a6 0x1202112c5e90bda 0xb4a129c3250642 0xa542ff830989ca)) (q (w 0x1202191c5db0643 0x19ba1f0c3250df6 0x4840d74521842e 0x11fc06685d30382) (w 0x177c21984390782 0x107a1e0c3250b5e 0x8fc06083c1060e 0x133426985070a42))) (q (q (w 0xe341cb83950952 0x175c2ef8403080e 0x128414083270652 0x136c2ff852d090a) (w 0xf0625185230d32 0x17ac1e083d1052d 0x14862cc8325059e 0x83413b827f092d)) (q (w 0x106c229838b0706 0x178c1f9830f0536 0x177c1e883b306a6 0xd8411f85af0bae) (w 0xa6e2ec84190762 0xf8424bc3e30bca 0x14e4276851909b6 0x17ac2ff854f0d32))))) (q (q (q (q (w 0x14842f383270652 0x3e41cc43238646 0x106c1f0c45708a6 0x14862ff853906a6) (w 0x1324289851f024a 0x8fc29e82930952 0x104a092c54f0a32 0x17941f183f109c2)) (q (w 0x9e413f827b024a 0x177c34c86a9069e 0x1d5c2f385ed0bae 0xc8e2f683230bd6) (w 0x179411f83530765 0x892270c3d107c6 0x82a112c5dd0646 0x1204191c33d067e))) (q (q (w 0x17642cc85d5039e 0xa3c29e451f8bc2 0x17ac19083c08b9b 0xb1c35f43218bce) (w 0x106419083d10a16 0x10cc3834321864a 0x177c251826d0d5e 0x179411f85e70bae)) (q (w 0xb3c2f583d1016e 0x43436b426d8bd2 0x128411f85e5035e 0x175c2ef84850e0e) (w 0xf061ba83270652 0xcda357c0e10e49 0x174c21981c10782 0x9b4129850b0902)))) (q (q (q (w 0x1b0410282ff059e 0xca419383210bd2 0x17ac2f38765064a 0x9ec14d42538bda) (w 0x1aa429c8519069e 0x17fc2a784db09e2 0x82c2f282b70d32 0x17842ec83e907c6)) (q (w 0x104a136c5eb0bda 0x157c2f283f10a4a 0x9e413f827b024a 0x177c34c86a9069e) (w 0x1c6a14dc3ff0bae 0x9b414d42ff858a 0x1d0c1d9426d8bd6 0xafc11f854f0a32))) (q (q (w 0xfa42f2820b088a 0x17842ec83d1016e 0x17b413685e90a3e 0x9b62ee822504a6) (w 0x13c429c8519092d 0x1a642ff854f09b6 0xc8417f86be8643 0x152a190c5eb0832)) (q (w 0x17a42f085d907d2 0x166419082970bda 0x9b41928329064e 0x17b42ee822504a6) (w 0x9fc13d8124844b 0x10d435e4125869e 0x102407b845484a7 0xcac3ab426d872e)))))) (q (q (q (q (q (w 0xc8418282248643 0x17540e781dc866f 0x1afc1e88407026e 0x8042a9849f0832) (w 0x16641928281066e 0xc8619085ed0eae 0xbb4173805b0569 0xfcc1ce8382866f)) (q (w 0xf8c14d43c18432 0xe2c381429b8bda 0x10d4229846d092f 0x1aec2ff85390536) (w 0x1aa41a782790a9e 0x33214dc3f10d32 0x11c40b480f907b2 0x19fc266845308da))) (q (q (w 0x14f40928293086a 0x9fc13d829b0bca 0x1aa429c86bb069e 0x177c34c85ff0a9e) (w 0x179c2f585af0bae 0x5340ee41258642 0x892149c1cf04f7 0x13841b085e30782)) (q (w 0x106418285d907c6 0x80435f429b8bda 0xc1414d85ed044a 0xa54169429b8832) (w 0x13a428c829b0bb6 0xcac19286990a9e 0x49619085e7024a 0xd6c1fb82190705)))) (q (q (q (w 0xc8611f85e48537 0x10421ecc35b0781 0x2da118c4130462 0x132c28344e187b2) (w 0x9da14fc357053e 0xfdc33b4217842e 0x13f63ab84fc8997 0xf1a285c4cb0bc9)) (q (w 0x152e1fb851f86b6 0x8fc2f2829b016d 0xe5425484d3042e 0x177c1e884030716) (w 0x2de2f182cf0bae 0x8e40ff85bb0cdd 0xfdc1ad83c706b2 0x178c05b82170642))) (q (q (w 0xc142f585e10bb2 0x134c2f38281059e 0x2de2eb85df0952 0x5ae22c816b087d) (w 0x14c405b838d09ae 0x127c112822303f2 0x1a642a9853909b6 0x175c2ef85e70bfe)) (q (w 0xc9c19483050bd6 0x4942f484fd0656 0x85e151842a816f 0xecc1a883c1054d) (w 0xf4427085e5047e 0x146414b832b0bda 0x17b42cc83250a9e 0x2dc09285e90656))))) (q (q (q (q (w 0x111410b422589fa 0x5ae0b58452842f 0x9da0f0c1cf03c1 0x14c40b58377069a) (w 0x85c105822303f2 0x17941a3823f0766 0x17641e883e307d2 0x17a42eb85df0bc2)) (q (w 0xcac2f683270652 0x153c28c85ff0a72 0xa5c2f1869909b6 0xc942f580b7044a) (w 0x13f419585ed0b32 0xc1c33740b7824a 0x1b14285422585a2 0xe2c10a85e90bc6))) (q (q (w 0x83c0fc853102d6 0x14e426d8225041a 0x177c2ff869909ca 0xc9c19583290bae) (w 0x88c14884c4844b 0xd441ab8507099a 0xf8c2f2823f0766 0xca42eb85df07a2)) (q (w 0x17a419585ed064e 0x8942f385e307e6 0x49427e80b70bb6 0x14642ff85390bd6) (w 0x166419282970a9e 0x49627e832b0bda 0xc1c13b827f09b1 0x1a6427284db05a2)))) (q (q (q (w 0x176c09282150bfe 0xca42d785df016e 0x1dc17640b789fa 0x96412b8276824b) (w 0x121c1f8824e844b 0x1044292828c84b3 0x8041028259081e 0x10cc229838b0d7e)) (q (w 0x9662f585d908f6 0x32c07c843f08ad 0x144c299816b0732 0x17fc29c84a9099a) (w 0xe7410683828197 0xadc15c820b05a2 0xa4610782d481f3 0xffc2eb85df0196))) (q (q (w 0xa5e23485ff09ca 0xa5c14dc2b905a5 0x214bc5ff09ca 0x132410782d10532) (w 0x619884f509ee 0xa5c20c836101f2 0x175c2ef85e10bb2 0x13942f183f30b5e)) (q (w 0xfa41f184690bfe 0x14bc1c5816a81f3 0x178c1ab84ab0706 0x1454290429786a2) (w 0x83414b82d30532 0x7dc12b82250766 0xf8c2f280f903ea 0xffc2d785d708d2))))))))) (q (q (q (q (q (q (q (q (w 0x14e427285e307e6 0x136c2a785190bfe 0xeca07cc69907a2 0x1cd41ad85e504ea) (w 0x14642ff8539051e 0xb4c10685e90a9e 0x1334283835703eb 0x175c2ef82d5041e)) (q (w 0x17fc27285e307e6 0x7042a641f787a2 0x10d433f846f030a 0x17b4197832d03ee) (w 0x176c05b85eb01f2 0xf442a786bb0ec6 0x17fc29c83e081f3 0x7dc23581f483ef))) (q (q (w 0x144c283835705aa 0x177c25484cd0196 0xa442f183f307fe 0x32e2eb85ff09ca) (w 0x894106829703e9 0xfcc065832f04b6 0x17fc29c84e50bc6 0x1afa065c69909b6)) (q (w 0x7d612c847b0586 0x7de254851303ed 0x17b419784350522 0x177c065841903ea) (w 0x2dc2ee85eb0bae 0x1d8c1ff85db064a 0x3e42ff853909ca 0xe1c07d85c68197)))) (q (q (q (w 0x114c106838b0822 0x32c15c82bd05a2 0x17fc272853901f2 0x178c1f985db0bd6) (w 0x49c23740cb8ec6 0x3341ee80f9880e 0x141c060842102ce 0x9b42298395099a)) (q (w 0x14e429684350cfe 0x127c2a786bb0bfe 0x11ac22940c18aa6 0x83426541678806) (w 0xec406085e905aa 0x13942d785d70bbe 0x71a107c5e30bfe 0x11bc33e8169024e))) (q (q (w 0x43a093c4350cfe 0xed409080cd0386 0xf4c203812706ae 0x175c2ef820f0bca) (w 0x1aec28c84a30b5e 0x179c2a9849f0a9e 0x12bc260838d0a0e 0xe5c1ca84c9099a)) (q (w 0xcbc19681670716 0x17fc29c85d70bbe 0x179c1408553093e 0x77c0a385c6819b) (w 0x4dc0f085d482cf 0x71e12d81c3880e 0x177c0c285990002 0x17b414085af0bae))))) (q (q (q (q (w 0x175c2ef800083c3 0x3842e340018b5e 0x10740b985d1070e 0xfdc112820d05a6) (w 0x115c22c838b0002 0x139424284b703c2 0x127c26d85ff0a72 0xb4a0b9c6990aa6)) (q (w 0xd6c1068735051e 0xfdc0b985e905aa 0x179c2ff853909ca 0x17ac2ed80cb019a) (w 0x106c1694173816e 0x412d82570766 0x17fc27281e108ae 0x154c24f854f0a32))) (q (q (w 0x132427a83308003 0x71e2cc81c703c3 0x17b42eb85df030a 0x175c2ef81e0841f) (w 0xb4c147842a844b 0x96c12b83b306a2 0x83c22b8433044a 0x179400085e90522)) (q (w 0x17fc27285e302e6 0x154c24f854f0a32 0x32c06685e70502 0x605b85eb0bb6) (w 0x176c000821505a9 0x139414d85ff09ca 0xa72000c5db0bfe 0x32e210841f00a2)))) (q (q (q (w 0x33615483d901c5 0x32071c3490911 0x17540ef85cb0292 0x5ce2f0867f030a) (w 0x874107c07505dd 0x25c34786e90606 0xc740ff8205048a 0xaa4066824f0632)) (q (w 0x17ac2ec81730bd2 0x17740008349064a 0x9da066c599016e 0x32c1bb83530482) (w 0x190c26a84dd069a 0x10d422983910992 0x14e429685d70bbe 0xcbc34c84db0bfe))) (q (q (w 0x83c2be40cb865a 0x1ba41a68277041a 0xc7411c8035012e 0xd2419282a90632) (w 0x32c0fb41738b32 0x175c2ef827f0502 0x7de21a832d065e 0x17ac06680cb0bc5)) (q (w 0x136c0b985e9059e 0x2dc2ee80010d32 0x130409384068197 0xe5406084c907a6) (w 0x7dc06585e709ae 0x5cc2f4843508a6 0x175c2ef832f065a 0x2dc2ee85eb0b5e)))))) (q (q (q (q (q (w 0x14e42518001059e 0x136c2a786bb0bfe 0x3062a9849f0d32 0xecc21b823d03c1) (w 0xf042f18353083e 0xa3c150820b0446 0xfa42f28361049e 0x17640fa83d107c6)) (q (w 0x17ac2eb85df0bc2 0x14b40008349064a 0x153c28c85ff0a72 0x2dc2ee80c10bda) (w 0xe540e340cb8832 0x177c22b8453030a 0x127c2ff85390bae 0x1c2a066c5ed0aa6))) (q (q (w 0x17b419280cd0866 0xf440e140cd8502 0x1bdc35f8599030a 0x179c14080cd056e) (w 0xc942f584190196 0x154c24f85ff0a72 0x30605b80c10bda 0x15f2065c3f10d45)) (q (w 0x834177874f00ea 0x8e401a834d04ee 0x17a41548319063a 0xc9434c84db0182) (w 0x2dc2ee80010692 0x102412d81288003 0xeca05bc38d0806 0x13f2060c25b04ae)))) (q (q (q (w 0x86417340018002 0xe241158384819b 0x147c12f8358824f 0x8cc065412986b6) (w 0x2640de4173845e 0x71e35b842e8387 0x78613e83db0805 0x82a0fac15b02f9)) (q (w 0xfba0fbc339066a 0x1182107c3c704d2 0x12bc08842238866 0xfcc1cd42258936) (w 0xbd4178820a847b 0x93e33a84648483 0x95e17e82fb0415 0x157c2be819d02cd))) (q (q (w 0x77a000c0010baa 0x98c3394167833a 0x25c18e4259858a 0x128c291858484b7) (w 0x6f402e816284db 0xfdc10f41638372 0x9f61c5838284eb 0x1a62148c0250121)) (q (w 0x6ea14bc23f0e5a 0xa04348429982b6 0xa761d285c68537 0x1a4c23e81cd0685) (w 0x150421542a18882 0xaf608383aa854f 0xc7a168c3e50415 0x8041a142f183ee))))) (q (q (q (q (w 0xe4c06b837a85f7 0xbf612f870e81af 0xba2183c28f0e5d 0x10aa18cc2ad00f2) (w 0x82a190c2a30886 0x5ce1f1817305fe 0x96a17fc4cd0a65 0xafc15a425b855e)) (q (w 0x8141f486be855f 0xcc634f81ba864f 0x19d4230847503b1 0x96422f43478776) (w 0x11740ef435988f6 0x93c24985eb0baa 0xeec1a3841706b2 0x17ac2f385ed053a))) (q (q (w 0x124c24a848f0baa 0x600085e10bb2 0x17aa127c19b08c9 0xb1c1af429d8926) (w 0x3541a8837a868f 0x10f421d868286b3 0xe461ad854486ef 0x1a0a1c9c10d0261)) (q (w 0x16ca1ccc395072e 0xe6e2fa8011001a 0x4ba1dac3c30261 0x1c1cd43bb8286) (w 0x9f61a8827c8737 0xf0616382bf0855 0xaca1e1c40d0261 0x47c09a42b3857e)))) (q (q (q (w 0xf6e06e838487b3 0x9321f0c2bf0b91 0xffe1e783c904c2 0xe6a0b5c2ff02d5) (w 0x6640ef42ff8bea 0x14c05c439b828e 0x171439c4053816a 0x106e06e812e881b)) (q (w 0x10760de805d0371 0x10c220fc059018d 0x8a4110443f82c2 0x10c2221c2ef05d2) (w 0xaa421f445d8552 0x31406181348937 0x12be0a5804a8957 0xd0a260c16502fd))) (q (q (w 0x131623f847d04d2 0x5c2264c6f10cb1 0x11dc1af417182ae 0xb4637982d08997) (w 0x582266c4410e81 0x11f412f83cd0366 0xf32269c3e708f6 0x11ec23e83130366)) (q (w 0xc5623c83148627 0x13561e78487063d 0xc5e1de83170911 0xc5423f81b509a9) (w 0x1224188847e836b 0xc5c0da83bf0366 0x90415381610626 0x10ac03084d303e2))))))) (q (q (q (q (q (q (w 0x6d61e08441085a 0xdc40b083130541 0x18426983c1036a 0x6d6220842d0856) (w 0x1c8c22f836f0a51 0x10ac0f88061036a 0xf3a0dac441085a 0x2130c3c904c2)) (q (w 0xc4624482a187f2 0xf22189c4950ea5 0x133a18ac26107de 0xc5e32a800d000e) (w 0x14a21dec13b000d 0x1c2da43bf8276 0x4ba269c603001a 0x3400380c50186))) (q (q (w 0x4426944d581a6 0x135600884d489a7 0x1c00680110b71 0x167c22444d98c32) (w 0xfe409844dd885a 0x105413286f489c3 0x5dc0d044e58822 0x3f4097417781fa)) (q (w 0x3f409941a18206 0x4b227bc10309eb 0x16b227ec10301fa 0x30c0c145078656) (w 0x144e263842c8a17 0x9da28ac3e30821 0xab4221451f847e 0x39607281828a43)))) (q (q (q (w 0xffa292c19b000d 0x141c2d1452f87f2 0xfc41f983648a0f 0x12c13380408a63) (w 0x9a41f54533808a 0x153606d81328a83 0x14ba2afc13b01a5 0xfe434b452f822a)) (q (w 0x166608a83ce8b0b 0x77a2d6c4330c5d 0x150423f45af8336 0x6c03e454188fa) (w 0x64099401b85d2 0x118c119838e8b67 0x26c18f438f88c2 0x10122dac249063f))) (q (q (w 0x9c0454405871a 0x17160e581d88b77 0x104c20b83f30759 0x17260cd8460875b) (w 0x82a2e5c23f0619 0x1411045d18512 0xe122e9c2b5066e 0x41c09945d98742)) (q (w 0x19aa2eec0dd070a 0x5f22efc48f0926 0x6340ef45e18322 0x1b3431445e38276) (w 0x179e1fd86e28bcb 0xba2201c5230805 0xfec24445eb80be 0xb9c11587468bdb))))) (q (q (q (q (w 0x5f402c81648457 0xfe424441658302 0x8c03a80908c5f 0x19ae08b81308c87) (w 0x139423082c705a1 0x40409942d188ca 0x139233ac1070ce7 0x37426a4677874a)) (q (w 0x117a33ec36d06ca 0xdcc104836f0602 0x6743aa43018406 0xd860f983608d07) (w 0xf82263c1f3098d 0xb2426542db85b6 0x132e1a4866c87c3 0xbf2336c3f90da1))) (q (q (w 0xfcc37042fd83de 0x14a600885288d1f 0x11ca25fc48b097d 0xfec20d4473891a) (w 0x14561f885148837 0x19aa072c07b01c9 0x2434e466b87f2 0x14ee375853a8d23)) (q (w 0xa6a27fc1e909fd 0x1bc41c7429b892a 0x1a2e248868a871f 0xe6233fc48b0cfd) (w 0xda41bb439986ce 0x15461b3855086ef 0x932228c49108a1 0x9361e383c9006e)))) (q (q (q (w 0xa12294c0d30a51 0x12340f04285892a 0x4a61fb81288d2f 0x2da1c8c3f70721) (w 0x72c22440b78922 0x134e30184d287ef 0x4ca34ec11f0259 0xfd424446a3871e)) (q (w 0x4cc06c84d48d83 0x85610a837c8d8b 0x81c366c3710499 0x1042370c36d0da3) (w 0xbb2371c36f06e2 0x39c1c746f58442 0x1bee02f84308def 0xeba37bc6f70301))) (q (q (w 0x46a093c385024e 0xde1e483c7006e 0x46e00680110955 0xe1609d80d3077a) (w 0xef400680110985 0x4428244ab8276 0x1bf632c8007001a 0xee2381c23f061d)) (q (w 0x1dc0bf4707847e 0x195421a865a8e17 0x4406447158cb2 0x1c6e1b68007001a) (w 0x762392c0110185 0x1cb60cd872b8276 0x4c222ac38d08a9 0x4542704731877e)))))) (q (q (q (q (q (w 0xf2c13a83cc89c3 0xf360a3852884eb 0x5fa399c15b0371 0x660ad81f50032) (w 0xbbc36782290e1d 0x56c1af46cf85d2 0xf3e1fc83ce8e6b 0x4ca111c2230841)) (q (w 0x6cc0ec473b81b2 0x122c3ad84be8e87 0xc2c2d684708e93 0x128c27885430b5b) (w 0xd1c232474b8d32 0x172438d434788c2 0x1d360ca871a8b93 0x162c00680110af5))) (q (q (w 0x14323a7c58b000e 0x1944008800d000e 0x64c06c81808ea3 0x4400380c48ea7) (w 0x137638d84dc8eaf 0x1d6e29386d30b8d 0x171a3b1c3f50b8d 0x30c06287630776)) (q (w 0x1324008800d000e 0x21ddc0d3089e 0x11d439b876387ea 0xeec3ad83a508c2) (w 0x1cde22084608777 0x13523adc1cb0371 0x171c0a183f50dc6 0xeee1dd819b0b8f)))) (q (q (q (w 0x4be06a810d025d 0x130a3b2c00d0029 0x193c0068011000e 0xc5e00883168ecf) (w 0xaa439386cf0639 0x8bc265476b8692 0x12342a9422f844e 0x1db608a86fe8997)) (q (w 0x117a127c3a1049d 0x53a3b7c37306de 0x53e0248047020a 0x10ba3b8c14103b9) (w 0xcb4268477382b6 0x61c24e432f865e 0x14dc22c41898312 0x6be28081ae88b3))) (q (q (w 0x16b2280c0dd0bb1 0x16f22d6c6bb09da 0x15a22ecc1df0332 0x37409945698282) (w 0x161c2b485d88d77 0xe3422c45698c26 0x55c1e244598946 0x1dd61e883128bb3)) (q (w 0x119a3bbc3f509ed 0x15a42ed43a98752 0x1bcc134820a88cf 0xe842e445698826) (w 0x176e03081608b93 0x16b22b4c2c50ad1 0x17422d6c6b70656 0x1bc31445d1850e))))) (q (q (q (q (w 0x1cdc11982bc8d6f 0x110435142bd8d8e 0xe7414484148d47 0x153c28c83b8873b) (w 0xb4616884108773 0x142a0e1c1130385 0x34c0088007001a 0xb5a285c1930a52)) (q (w 0x153216bc1e503d2 0xe841c34737827a 0x18f6195863c8ef3 0x1d5e069800d0ead) (w 0x1b543bdc7230e35 0x34050477d8882 0x142c0bf477f8022 0x1e0637586548a17))) (q (q (w 0xf2218bc655062d 0x1e0e243871b0eae 0x5f23c2c3a70829 0x1c00680c38186) (w 0x8241a186b882fb 0xcac2b54787840e 0xb3402a47898aee 0x14a43ab81be80ab)) (q (w 0x1e3611082ea8f17 0x1e3e3ab877f037d 0xf12285c15b0a15 0xd9c229479182a2) (w 0x14a43be436786d6 0x14a43ab81b886d7 0x14050477d8d86 0x14a43c747938006)))) (q (q (q (w 0x1c00887648f1f 0x1e5601e80b08ecb 0xd023cbc3a508c9 0x1a405847998592) (w 0x4040b24335866a 0x5f20b2c4650d8e 0x31c061417d8a52 0x64e0c982908187)) (q (w 0x118a148c03b008d 0x121c1ff47358e6a 0x9fe13f834e87ff 0xf7a3cbc19f0f2d) (w 0x13e21efc48707ca 0x1e6e00680070022 0x137a3cec0690119 0x137e00680070022))) (q (q (w 0x1e7e21585db0859 0x1d5a236c62b08d9 0x72c3be462b820e 0x171628785c48efb) (w 0x197433084550cc5 0x1254247866888ab 0x137629484dc8cbb 0x16f63c783490b79)) (q (w 0x5f6069801102f9 0x121c1ff86d10ead 0x1c2df46d18e36 0x137a3d0c011001a) (w 0x19143d044df8ca6 0x15b62b687648f43 0x1ab23b2c1470b5d 0x14a436a46ad831a)))))))) (q (q (q (q (q (q (q (w 0x1e9613183408f47 0x1e9e03c807b0191 0x3406980070e49 0x1b1c16d842a8e4b) (w 0x8a418147a98882 0xe3a3d5c2e905de 0x11ac201438f8882 0xe3434584990946)) (q (w 0xe7c27244038502 0xf74142446b8292 0x62c25c84a703f2 0x135c344843b087a) (w 0x148c1c681e10a6e 0xf4c35e418b8946 0x7e62d2879a83c3 0xe72142c64f0955))) (q (q (w 0xfec36c439d87e6 0x10162488404894f 0x9fa255c4870265 0x131c33e427f8926) (w 0x5960ca81648973 0x54a0cac70505e1 0x123c31e40bf817e 0xb4637182d082a7)) (q (w 0x5aa178c493069d 0x12341f6416b86ce 0x135e371856887db 0x130a2b4c48f0b59) (w 0x7c421545ad86a6 0x193e24f84048c7b 0x189a202c3d30809 0x4ec00042d785ae)))) (q (q (q (w 0x12241fd80008c4f 0x39c1fd81268cfb 0xa162028284824f 0xf22202c71b024d) (w 0x1ab42e346bd87f2 0x4ec14287508b8f 0x1162142c1df026e 0x33410546ad830a)) (q (w 0x1b6609d84a6819b 0x10b23cdc6c10001 0x11f438d83710a52 0x1eb609d81de88fb) (w 0xe34251828108a1 0x178c37e84df0ece 0x1df23d7c5c70002 0x1df60e581db031a))) (q (q (w 0xd923d7c67d0f5d 0xb1c3d547b18cd6 0xc640ae8079085e 0x3c42524319855a) (w 0x1dc2f240f182b6 0x1dc16a86128bcb 0xf4c07b864e85ab 0x18740c584590996)) (q (w 0x185c2db861b0c4a 0x5b4000862f0c1e 0x5b63d7861f0f5e 0x1dfc06c84fd03e9) (w 0x56c08981bf013e 0x62e03b86b6813f 0x420dfc0650111 0x17942bd41f5804a))))) (q (q (q (q (w 0x1b94169457b859e 0x193e19d831c8bcb 0x167416985e5051e 0x30405b46b78c26) (w 0x10ac1418351069e 0x84c14782bb02d6 0xd9c1c682d505a6 0x1e7205bc4190866)) (q (w 0x30621582a70566 0x2dc0c080d50429 0x13ec2c184690d6e 0x13a425185370a46) (w 0x19c42a785190d32 0x6141c685ff0e1a 0x5ae309868b08b2 0x602109c0d909b1))) (q (q (w 0x5ac03b82130d5a 0x5b43d7861b0b06 0x2642ce416b8002 0x11a405b85e48427) (w 0x14dc29184fb0b06 0x146434c84e90946 0x17fc38686710a9e 0x2de309868b071a)) (q (w 0x30210ac00b0981 0x2dc10a818106b2 0x116434581850866 0xe342ce85830016) (w 0x185205bc5ff0e1a 0xa3c060c61d0e06 0x8341a882ef079e 0x60406a837d06f6)))) (q (q (q (w 0x11642c18077030a 0x17fc278870d016e 0x26c30d838d0d32 0xd401982130b3a) (w 0x186c3468458816f 0x2dc2dc805d00ae 0x40b687af02d6 0x1ebc31187af0c3e)) (q (w 0x80415f86f4816f 0x4fc098416b856a 0x2109c00102db 0x5ac22142158226) (w 0xa0e2b3820a82d7 0x23a153c13f0e75 0x8da114c229045a 0x18a2014c3a70052))) (q (q (w 0x17437d422d8af6 0x26c04b85b8846f 0xaee1a987068567 0x154215fc5970681) (w 0x10ec1a7873f04aa 0x1a2427d84ed087a 0xcac251854f08ae 0xb56081875684ab)) (q (w 0x10c21acc133026a 0x5760ae8367855a 0xdee0f881ed05cd 0x103a01cc0990071) (w 0x18ea1bec36f06e2 0xd861b080c90f4e 0xf3e12f8269078d 0x7cc0f88013087d)))))) (q (q (q (q (q (w 0x10f629281da8877 0x1932260c3e30499 0x199a292c6650b96 0xc2a2a8c48b091a) (w 0x5140004567851e 0x179624682968af7 0x8fc30f82810e3d 0x1922309c6150c3a)) (q (w 0x1e443a546298b96 0x19361b686cc8c77 0x19960ff82010681 0xc9414bc2970c39) (w 0xafa333c6150e3a 0xafe094835b04d2 0xb2421787230a51 0x1b041ef83410582))) (q (q (w 0x9cc1864671828a 0x4440d8427389da 0x13fc26880510962 0x5141ef8341056e) (w 0x8ec14787470002 0x714186830b04fe 0x1a6431d84ed0d52 0x106419282cf0a9e)) (q (w 0x14615f83b10cca 0x14431186710001 0x186430b860f0ac6 0x14fa028c6670e3a) (w 0x14430a411184c6 0x8f42aa87a480a3 0x172c13d856e8477 0x153c31d84ed0382)))) (q (q (q (w 0x9a427143b1864a 0x6642b6453f84c6 0x9ec0ed85590ccf 0x144192863b0382) (w 0xf1c0a4871a8ce3 0x123c33846898222 0x1402c878c8ce3 0xfcc23587a08d1b)) (q (w 0x9a43b187128d5b 0xd942cb834104c6 0x1ab632286650d5a 0x9ac131814d0091) (w 0x165c1a0856b0d6f 0x1914356823b06ca 0x1b3634681608d5b 0xb0416486e5885e))) (q (q (w 0x1bd62e3853f0682 0x1ab415f86450cca 0x1ab60d380510ce2 0x67435b879908c5) (w 0x19c435685890ad6 0x14d4292405180a2 0x14d61d287688a4b 0x1492338c0510c49)) (q (w 0x1bd2356c5df064a 0x196c33286ad057e 0x1ab60d3867100a2 0x1ade1a086b70aed) (w 0x196c11d83650b2e 0x10bc07686cc8477 0x1adc366c2c10592 0x19c4356823b057e))))) (q (q (q (q (w 0x1460d3866500a2 0x18a2066c6eb0199 0x1264330423b8bca 0x8ee2a784ed0476) (w 0x179602883250aa2 0x1794314c4990c91 0x187a2f2c051064a 0x1ab619286718932)) (q (w 0xab40b046b780a2 0xc942b387468deb 0xafc2a784ed0cca 0x159e02885510bca) (w 0x77437dc1410001 0x76c081871a8e0f 0x70411c820f03ba 0x13b4192863b061a))) (q (q (w 0x159c24385510a9e 0x83e02885e50d6e 0x179415f84030c8d 0x192c02886490aa2) (w 0x83413e420f841e 0x127c28f83b30536 0x150c2a486db0a2e 0x8fc23983d30502)) (q (w 0xf4c23685ca84fb 0x11b63b787168537 0x15a2239c48d0c3d 0x1c6c3cf44bd897a) (w 0x145e12781a701da 0xa6e3a8829b09bd 0x93c15f85170866 0x83c35b8051064a)))) (q (q (q (w 0x10ac37a842c849f 0xa3c12140ed81da 0x1c642d7442d8e8e 0x10cc14d85178336) (w 0x145c3c1429b88da 0x82c134842d0536 0xc9412786650d9a 0x1adc3b78051034e)) (q (w 0x1854028c48f041e 0x93c28b87a0849f 0x173a028c20f00a2 0x15dc2ca820f8736) (w 0x184a028c0510d6e 0xafc38e83250b62 0x185438e8296849f 0xa6e38e863a852f))) (q (q (w 0x9c42f7816f06fd 0x544186834f0e16 0x61427686a90e1a 0x153c34c85ff0362) (w 0x16dc307861b04aa 0x43438e829b038a 0xfc41e383cb06a2 0x100c30f416f8c46)) (q (w 0x1c74311816f0c36 0x97c134832502df 0xa5c30a82c50606 0xb141a08665064a) (w 0x135a0e2c24f00a2 0xbe42c1424f87e2 0x71602881c504ab 0x9c60e2848f0761))))))) (q (q (q (q (q (q (w 0x9c411dc48f0475 0x940264271864a 0x19242b5814d075a 0xc9418182710932) (w 0x9ac13482630cca 0x71402882c50682 0xc943cd823a838b 0x1440e282f90b12)) (q (w 0xd3c139854e838b 0x138c31486990d52 0x12642c7423b8bbe 0xc9417c879b04d7) (w 0x98c13482bf0476 0xb143328341040e 0x7160e2832500a2 0xc94309868f0e35))) (q (q (w 0xd9400085df05ba 0xb140e282d90a76 0x6643d6423b80a2 0x1852139c71b04e3) (w 0x9cc11d82bf02de 0xc94181853b0002 0x199416c86eb05fa 0xb140e2834104d2)) (q (w 0x116c215416f80a2 0x1bac11e840f06ca 0xb141a0826904d6 0x121c16c86eb04b2) (w 0x7140b782f9064a 0x9540b7423b80a2 0x50c000423d80a2 0x8f4135824f04ab)))) (q (q (q (w 0x9640b782f90476 0xc940e282d90dd6 0x138c334416f80a2 0x177c29282bf0932) (w 0x199432d8259064a 0xb141a0826902de 0xbe42ca41c580a2 0x146028816f038a)) (q (w 0x1a420b7c53d0b51 0x16421841c58436 0x101210dc2e9087e 0x8ee00080770ea6) (w 0xe0a11ec1450739 0xdb41b786eb05c2 0x4f438d424f890e 0x10fc2dc803b008a))) (q (q (w 0xa3c175807100ea 0x8ec2a784ed0616 0x16740d38219047a 0x1b7c2c180270002) (w 0x51411842198ac6 0x1c4045423d890e 0x64c294429780ca 0x10c414b843f00ee)) (q (w 0x153c276830b051e 0xc8c013821906ca 0x14419286190b06 0x16742b186df034e) (w 0xfc411841938c2a 0x85c1a1421987c6 0x8c6094835b04d2 0xd0a14dc1ff05f5))))) (q (q (q (q (w 0xa6c3a3853f0582 0x4a61f186b50252 0x4a417dc4990b55 0x69c0288193064a) (w 0x1c6c0a585628253 0x934326820b0432 0xcf419f83e307e2 0x1440c981290d5a)) (q (w 0x19c41f1823c8253 0xcf4326820b0002 0x121c2b1859d067e 0x14419281930252) (w 0x64e24a861e8253 0x11043b7872306d5 0x144a094c0510252 0x17b424487470dea))) (q (q (w 0x69c37787af0002 0x198210cc1290f36 0x192211ec6630922 0x10aa17ec64b0922) (w 0x12241b285130dea 0x69c000836b8bda 0x336066836486ff 0xe7610081ff0856)) (q (w 0x12840d681c10a81 0xec6192830b09e6 0xec21f1c5130001 0xa3c17e83e302a2) (w 0xdfc3d78489073a 0x4a4028879b0432 0xbf624986fc8433 0x5ba1bfc67d0e8d)))) (q (q (q (w 0xdfc14785a30dde 0x86a0b7c79b064a 0xa6c0b740cd819a 0x86e377824282df) (w 0x86c1bfc7070ad5 0xc94066828f0f36 0x55422281a70252 0x864028816f067e)) (q (w 0x1ebc3cd86ee819b 0x33609480cd02df 0x866068837308f9 0x442066c3110199) (w 0xe6c26a421b84aa 0x121c2bc855b0282 0x7e21cec0010f0e 0xe7402841f98736))) (q (q (w 0x13521cec0cd0252 0x50c36986e30eee 0xe740e780cd090e 0x33600080510252) (w 0x14a21d8c7710ab1 0x9cc0ed84310332 0xc2c14786eb0762 0x1bbc0e7869909e2)) (q (w 0xc94066837f0002 0x144094839d039e 0x9ce2558000819b 0x63c3a9852902fd) (w 0x1c6c076437f80ee 0x4a406684410e46 0x14fa066c051034e 0x1942076c29b0462)))))) (q (q (q (w 0x160a094c6eb0b9a 0xcfc19281290cf2 0x167406680510dbe 0xfc432681728253) (w 0x5cc094861482e7 0x334028859d067e 0xe7624c86528253 0x334192826b0cf2)) (q (w 0x1442ce833f0252 0x9ec23b842a8253 0x13b4185855b051e 0x16c41b283250a9e) (w 0x1b0414e80510252 0x40a184d6853b 0x98c094829d090e 0xbec06682c50686))) (q (q (w 0x9ec2ac429d864a 0x121c12a86f287c7 0x73c36183230f36 0x33414e80510252) (w 0x73c361867904d6 0x334192829d067e 0xbea12ac0510252 0xc941a1820701da)) (q (w 0x95406682c500a2 0x86433c826a81db 0x3b419f81cf02e6 0x334028832504aa) (w 0x4a62d180ed8252 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,174),(3,15302197383),(6,15302197387),(8,15302197395),(10,80274013634694),(12,1094477526137757831),(13,67103352950441142543122578),(20,40047374898444427758836872034806734993),(23,792727552393306248),(27,8781713157805590397102),(28,7453326872378002735243),(40,76171292748756839694876731),(41,990895282651816076),(42,134702188167317),(79,73450656099160081296490635),(81,119859250954395),(82,125903880405126),(91,74962256289212361784475776),(93,196819561537571),(95,30225580726326077036003368),(96,1558374128561946706),(97,7158165463545855164550),(98,873792345753075846),(99,873796743799586950),(100,124804368777350),(101,1139543212648366288),(102,73450397984372782437777467),(103,873791246241448070),(105,1597608),(107,13208413748962376736809),(113,15973703895),(114,968374537145409671),(118,614091709883532988581237448763),(119,1035927981531660455),(120,73450729886136376067539078),(121,1035927981128999046),(124,7708226811946787237148528652976173),(132,128106058088617),(135,163831125213227),(136,1085498366912733360),(141,8781677106465160364166),(142,128654538793098),(143,128655344099466),(146,8191327264457341984921),(147,74962256293718160435437736),(148,614091709883532988581237981243),(151,1071953480081825831),(167,8855374009667872235660),(169,68727262109756),(170,136355885326525),(174,1094498968694874259),(176,102266796662930),(177,1089974476467519658),(178,9335174016363987919017),(179,136902151110809),(181,599232500440088165882096926854),(182,1085498363825438889),(183,136354341593271),(184,11437499272096421175334),(187,1116998273120755879),(190,125356675096744),(196,123617129618052973334986786),(197,6752197464743073595478),(201,16107700353),(202,68916963058801972490772634),(208,1071958427885191337),(209,1116998823077920920),(215,70372771192874),(216,70372704010282),(218,9335174031210683580598),(223,6789108968389319221384),(225,846779546028187787),(226,68916963040788673559994503),(227,11585654290203432943675),(240,4722929496602325114972),(250,1026904837546188937),(251,8412710713539151020189),(252,106113342316689),(263,1135013219238289532),(265,132507124449449),(266,12550758539),(267,1139544311555875029),(269,1085498366912733377),(271,16242229475),(272,126457260597382),(273,111834825837838182355058738),(274,32040223802813787805122594),(276,7416487435122425118868),(277,70428415494743934782554306),(278,8191178607732460666966),(279,1094495120404390089),(280,5132051339615880605609152222871708),(283,133605830647955),(285,9150666051478529433753),(286,1117024664687747178),(288,9187505488733838868674),(289,70374918938706),(293,128657491853515),(294,8781713157805590659276),(295,1094501718413795543),(296,128657491845258),(297,4722929499351238410332),(299,9187505488733100589209),(300,1026942225639678146),(301,8966117539901095518355),(304,1071985919098724522),(309,16107372636),(310,7121271945159651459152),(312,106114617516185),(313,14966718630),(314,1090000867967975594),(317,132504104698001),(318,589329278778118739702150029372),(319,193522167414857),(321,42041866001038708603197611320584765634),(322,7464506159602556173793417789120625),(328,936835043887767688),(329,1139543209829179537),(331,7969961800084342595720),(332,1094478076094898330),(333,121510666248348),(335,34458149440711615975153682),(336,1958123),(338,999917329071677587),(339,1085498364362350761),(343,1089990971155439762),(344,1089990970954121427),(345,986393882047766662),(346,1089990970819895442),(349,13355960682153648021546),(350,76473745663680668939780273),(351,76171292811814381706494146),(357,121508719665298),(360,623997044324505297010971574448),(362,125356742156459),(363,22952984643),(365,119861331779735),(376,193522167414864),(382,16644374657),(383,12215189558),(384,136904567341208),(387,116006866083914),(388,28253544530),(392,1925342),(393,202317723697256),(394,9298240007917839073450),(395,16241721458),(396,74962366933644158732271763),(399,8191345281055142944907),(400,1121529913046393045),(401,9335079443521531822237),(403,9335169527061703000269),(407,15053106169082238533698),(408,73449401725068866288173190),(410,8080633257327412322444),(411,73148203422957272563351750),(418,138553297944732),(419,1135044011537268920),(426,869297544836096124),(427,194621209362531),(428,1071982068056318118),(430,136355885498580),(431,138554908754132),(432,579424553117143850369313489030),(434,15705358563),(435,1094498968694833299),(437,4949509652880452048461849045680303),(443,2535600817311215543840439949131810),(445,122060287959235),(446,132507124932816),(447,8412683677646594629785),(450,1071982068593205423),(455,76473745663680668939780263),(456,614091710584585833374241325254),(457,130853696299051),(460,2535600816102142132265419658395682),(461,106114214731921),(462,16108003420),(468,9187577545777181294761),(469,1080992019110232232),(470,74962293209714411527602344),(471,1117024664621220008),(472,106115489980568),(474,8781717661405284794543),(476,576519582752784426),(477,139104932995265),(478,1026926829792256135),(479,68915929924027608517173394),(480,133605831155925),(481,8892402630545473134762),(482,70372771192882),(486,1026926829926490257),(487,1071985919098855629),(492,8781704123664878059658),(493,8781695141208057569449),(495,8892389112049741201553),(496,134706416558269),(497,132504104698008),(501,131957302051020),(502,563012083009585200),(503,138554573168844),(507,9150688559029829476539),(511,8670987650769452613770),(513,576529479901257831),(518,896342341883292443312474710090),(525,1040428282691272873),(526,103366643761299),(527,873796744135131270),(529,13651108582383788974135),(541,133603750527158),(542,1121521664494370951),(543,8966135548799832473746),(545,8486502191235264069766),(547,138555110105330),(548,138555110105300),(549,1026940026280878283),(550,1103501219409182857),(552,15200986377992790671440),(554,7626800101776696917023053826572344),(555,70376865300536),(556,576527280341049400),(558,1094498968963571890),(563,1753174),(565,76171219038350535688724649),(569,131954281291901),(578,3539072),(587,1085498366039531625),(588,925788),(589,73450582456316567458594962),(590,15089887040847405711394),(591,3481969),(592,3547451),(593,3383424),(594,1094477526070509718),(595,127005875372207),(596,14499591248083033849922),(597,122607359090854),(598,1004405532986228875),(599,1085481870748164232),(600,3350827),(602,270248416926646310),(603,3547447),(604,1053967119187042471),(605,3121467),(606,15385679000908801212475),(607,14020088512500852293692),(608,76473450493254742402875596),(609,1035908187906162790),(610,9335151499467107565724),(611,16040878255),(612,15369437304),(613,28455182449),(614,9335174031210079281335),(615,1089951383434608754),(616,15052993570294320398402),(617,12483625018),(618,1071982067452338344),(619,72846562277375322143342768),(620,1573032),(621,3514703),(622,1135043461848531112),(623,16107503728),(624,129205167063215),(626,9298244511517399384240),(628,3514711),(629,3383643),(630,3416411),(632,3514715),(634,1071958427952341161),(635,130854300278953),(636,85771705991302),(638,101716571013289),(639,282280555275775397087943393298),(640,9187550532427431927977),(642,1116972981198831736),(643,138553096110173),(645,8966144543354501931158),(646,1053922586415644778),(647,1139516821147689113),(648,70375925571666),(649,9003105614084372316335),(650,1139543212648366256),(652,3416427),(653,3481963),(655,1504261105521393734),(656,73450730043779953600913542),(659,1085473625686343849),(660,15302287528),(661,3416435),(662,3449203),(663,8670987648018593210506),(664,16175194339),(665,792719306056089736),(666,1121528812863414441),(668,3449209),(669,9298276039463033012434),(670,576519582350270546),(672,1139544862251368636),(674,614090803816416130059610947782),(675,13208413754460270772294),(677,1094504467595583690),(678,1071953480082858119),(679,3408000),(681,3473536),(682,9187573055923462799573),(683,981878737481195666),(686,8633918497494601515146),(687,107215337169071),(694,1376400),(701,16174686353),(706,129205167055014),(715,133605831188693),(716,8781708649256550097071),(719,133605831123122),(726,69518621698681124309262435),(727,136902151110825),(729,1071953480082710663),(730,8670969634721742692491),(732,105562915291270),(733,7969898747490334834833),(734,8412719703144071921750),(735,981864992377716826),(737,64080595611984007657504902),(738,1139516821147615385),(739,16174817463),(740,9187577554025263407273),(741,190222693007451),(743,16912810108),(744,8892357580805304238225),(745,4908912643605202259445476209877192),(748,576523978249035831),(749,116010960470195),(750,1071983720075223209),(751,16913465473),(752,1121502422369714342),(753,106115154436265),(755,127005875364010),(757,8191327264454456033427),(758,15503966383),(761,1040432131183337622),(764,136351656714294),(767,3440768),(787,12953460905),(788,131956025819226),(789,128108406907051),(791,15772401839),(793,134156726722611),(795,5030639290387257434695406179254422),(798,134156727894211),(801,7969961814928823361671),(806,1071985919300157644),(807,9335052420824926757018),(814,16913399937),(818,138553297944777),(819,106115288473744),(821,129204428857483),(822,1062978718233223343),(823,183626025746502),(824,16107700316),(825,1071984816231407785),(826,130857521504425),(827,76171514199768713148104873),(828,8412692696941886718105),(829,13577871088677286715472),(830,1892574),(831,68727597850680),(832,614085362801592058547415859383),(833,1121502422637977753),(834,3481959),(835,824256599686439062),(836,596759038729742033150407164097),(837,66528239034471),(838,69521204589670402100715667),(841,1139547611231781084),(842,576522881690370096),(843,1657393389933232205),(844,3506304),(845,70372502724658),(846,8633913992795529724042),(847,8965991420966902775942),(848,999917328803635350),(849,5132066197314535787362824788246703),(850,1121523864993988761),(851,1139547611231568050),(852,3514721),(853,3481935),(855,1040432130579177622),(856,106115490046105),(857,9335151509361370022044),(860,16980418780),(861,1071983716719780009),(862,1062978719843737770),(863,9335169527061367455956),(864,16175055023),(865,16980418748),(866,1071982067922108591),(867,1139547611231617208),(868,16309330098),(869,103366643826827),(870,41377150563858413092814479522610553018),(871,68916963067816319242567830),(872,1058468522609672330),(873,1085473625686343855),(874,1139547611231699122),(875,1094504467595583658),(876,1040437629077020841),(878,136352327803005),(879,16644571265),(880,130857656164570),(881,132507124932784),(882,4949509651671304867927132388933814),(883,130857387450534),(884,95667310641286),(885,16309330130),(886,1071962826468614313),(887,16644964481),(888,16711983288),(889,1085498366644265136),(891,75264635363083714307678358),(892,1071985919098314891),(893,12953460881),(894,16644374648),(895,130853629149353),(896,1071952929924366481),(897,190222692999250),(898,122060489121946),(899,12953550993),(900,1139544860908855483),(902,3449191),(903,8412710712439907877058),(904,1071953480082743435),(905,614091106047893552814687387848),(906,1135043461781430389),(909,1859752),(910,16913006721),(912,1121530462063894697),(913,136905573990569),(914,15302197415),(915,999919527894032538),(916,1094498968359362743),(917,869298094524981417),(918,1121502422705234089),(919,68725584314442),(920,589328374629765038460366045330),(921,1094478076094898346),(922,623997043402050974995499638963),(923,1071952929924194439),(924,13356005721448725102666),(925,1071957328440713385),(926,824256049930616982),(928,1099011914909311159),(929,7121285486749288890539),(930,7453250304037310570635),(931,69521425955105635693035714),(932,563016481593065532),(934,136904432885943),(935,1376408),(936,15704850538),(937,824254950418882710),(938,106115422945437),(939,15302221992),(940,106115221495953),(941,1139516821147631786),(942,576529479565672508),(943,8590778455),(944,139101174431901),(945,1974511),(946,136902151053457),(947,15436415078),(949,8966144560948835467414),(950,1071985916481233065),(952,106115489980561),(953,1099011913835569335),(954,202326045237352),(955,132503567720617),(956,9187550532425552830630),(957,136905574080728),(958,139101174456503),(960,15369650290),(961,1062978719978348712),(962,8892402614602017669289),(963,139103590629532),(964,138553096011869),(965,125356876300442),(967,1026940574358634652),(969,119857237680263),(970,8117490716677812420753),(971,1121528812863299737),(973,1974494),(975,1099011914909302966),(976,14631108698),(977,9335174031210213818536),(979,1022435325195247754),(980,76473745663672971553079447),(982,106115221545129),(984,1035952720677560459)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2301766,get4 s2301766 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2301766 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4a419f86790b11 0x3b402880cd0c8a 0x11040d386b281db 0xb141a1826900a2) (w 0x163a094c0cd01da 0x5ce0c9834f0502 0x12840d686330615 0x86627d84eb0a06)) (q (w 0x6441b287a90ded 0x11041dd836b0bda 0x14a42e4836484ab 0x95416c86a70856) (w 0x81c0d381290002 0x14422082c50686 0xc8a094c0cd01da 0xbe402881290b16))) (q (q (w 0x4a606680ed05ea 0xfc41d2871b078d 0x8640b940cb8196 0x70417c84410196) (w 0x66c09d86a28197 0x431783f90f06 0x97c2c480cb0776 0x1314103826304d2)) (q (w 0xb1419282310686 0x3b417c80510882 0x1932065c129019a 0x32c19f83230542) (w 0x33407682f50252 0x7f41a0405180a2 0xec400040cb83f6 0x32c23b86110d62)))) (q (q (q (w 0x7cc0f8843b0856 0x1892028c1a700a2 0x10cc20640cd8dba 0x153c0f0853d0a32) (w 0x42420b40ed847e 0x70c1984109875a 0x1aec30c84d48253 0x5ce1f98563028a)) (q (w 0x20d3c69f0ab9 0x1ec252417382e6 0x25406240eb81d6 0x86639982990066) (w 0x4fc08dc0070235 0xfd41a082070222 0x40b983650b2e 0x155423584dc82e7))) (q (q (w 0xd042cb82c506ca 0x50c1fa86e30222 0xbc20b9c1730002 0x956140851d0d52) (w 0x32214ec675075d 0xbc60e18129012a 0xbd62b1813d0d75 0x17b412783fb09ba)) (q (w 0xb8c25242fb8002 0x43a070c77301c2 0x1c6a087c5090962 0x87407483870742) (w 0x18c064433187f6 0x109c0d082e50226 0xe843918465070e 0x2a4056871b01ba))))) (q (q (q (q (w 0x2b61fd833105e2 0x2b605684250ef5 0x6861fd80dd0ef1 0x17b405682dd0e36) (w 0x3a41c440ad8bf6 0x6e2178c3fb043a 0x4a434f8095018a 0xfec28041298386)) (q (w 0xbc409480a90f16 0x2b42cb8341040e 0xd1417d80510bf6 0xc9424c40a98002) (w 0x48c08740ad8c92 0x95439c83b706ae 0x182c11f83d304fa 0xc94303860d0c12))) (q (q (w 0x43e1fd83750832 0x874074829d070d 0xfec08781c90252 0x1440b986650002) (w 0xc9431483450152 0x1dc42b040e982e6 0x41fd827d0382 0x43e303860d0c12)) (q (w 0x17b4094824f0879 0x43c10ec0010392 0x874300410f864a 0x14405480e9021e) (w 0x3b2054c173068a 0x18242468607064a 0x11cc31240e98c1a 0x1874076861e821f)))) (q (q (q (w 0xc940b9810f0c4a 0x4a41de81dc81db 0x81c07680010392 0xd1402880e90682) (w 0x2a41b2859702e6 0x2a40b980ac8153 0x2b602885fa8153 0xb2416285c70dc9)) (q (w 0xd0433282bf0582 0xfe405681430222 0x12cc09c40e98152 0x1812076c4a907ba) (w 0x3a430482bf0806 0x1834305848b0152 0x19b2074c00100a2 0x14a2087c26904be))) (q (q (w 0x1022088c3f902da 0x35c34b831301da 0x17bc13f8281071a 0x189430b860f0c36) (w 0x128c29186990d52 0x188c06685ff0e1a 0x57c08887310c3e 0x165c3b9842f06a2)) (q (w 0x193415b82c10592 0xfe415f810f0682 0x3a40548325022a 0xb041628746819b) (w 0x336066800081d3 0x3b610382090681 0x44616082c90ee5 0x165a09cc3110151)))))) (q (q (q (q (q (w 0x9040b9c2c90ef6 0x4076810f0682 0x14405480cd0bf6 0xd0412086cc843b) (w 0x2a415f8665019a 0x182212ac21d01da 0xc9412a821b0932 0x87409c848700a2)) (q (w 0x9a412f86888437 0x9540b9834084ab 0x9a40a4878282e7 0x5cc120825909ae) (w 0x1a0c135848701da 0xc9409c821d0436 0x2a605480cd068a 0x1582066c0510b35))) (q (q (w 0x14406681cf0e0e 0x2066c0a9015a 0xc8c2c181c50252 0x3340e6833f0c32) (w 0x1a076c0a90b3a 0x1b0c24381290e6e 0x3b42b18001039a 0x3b605480cd0b3a)) (q (w 0x6ec08987930189 0x72c15684290eb6 0x57c1df81dc818b 0x3a426280c50862) (w 0x1b0c24485ed098e 0x2a406680ed0396 0x1d52062c29b0002 0x72c0d140e98a1e)))) (q (q (q (w 0x4a606680a901da 0x3b406280e981d2 0x16f2062c0a9019a 0x4a400085c50276) (w 0x3b40e586c3059e 0x3a406280a9019a 0x31605480ed019a 0x3a610b83cf0685)) (q (w 0xaf2076c13b0a51 0xe3c09641298206 0x81c294812909fa 0x85c26283430366) (w 0x17b424483650a26 0x31422080cd0d82 0x2094c0010152 0xb7421583650342))) (q (q (w 0xb3c2de872305b2 0x1e3a09cc7870882 0x4e409441498e46 0x4a605480c5019a) (w 0xb6435341398622 0xf2c2de81b30e46 0x13141a1847904be 0x5ce2438441059e)) (q (w 0x4e40b982c50291 0x33409481b506da 0x4a605480c50882 0x90422f83a30a81) (w 0x4e622081cd0d86 0x1c8409c871b0369 0x1b0c1918441067e 0x3340628129039a))))) (q (q (q (q (w 0x155c39940c58152 0x5743a081550532 0x4a62448531019b 0x4e614c80330e65) (w 0x1d040728155045a 0xb3c33e836507fa 0x2b4094848902b6 0xe042214129818a)) (q (w 0xab4037815d06c2 0x4a4002800b0632 0x16f2037c0c50912 0xb3c141840f073e) (w 0x9a413184870222 0xb943d385448253 0x121c073809f094a 0x3423b80e0813f))) (q (q (w 0x18da070c15b0d96 0x1e405040e782b6 0x27c07081a701ce 0xa6c3c380eb0476) (w 0x1e41b280cc80f3 0x1e1c14d83430252 0x2b408880a900de 0x39408e406f818a)) (q (w 0x73410c87330272 0x2a4056815b00de 0x1e6188806f818a 0x1e9c25280df01e1) (w 0x43c1e581190b7a 0x8c41a1826904be 0x444167878701d2 0x27e24380a9018a)))) (q (q (q (w 0x129428580df0349 0x193410c807b0032 0x121c04f833f039a 0x2a403780ad00f2) (w 0xdfc2c04019818a 0x31400c86030002 0x1df400c406f80a2 0x66062806f0152)) (q (w 0x1d3436382db02fd 0x1104266815b0ee6 0x1ea43d887a680df 0x134c37b86d90276) (w 0x2b40c883bb0002 0x31400c844100de 0x1d8200cc0510152 0xd0c2498457030a))) (q (q (w 0x10cc220863f0c22 0x7f40fd80cb0856 0x6600c81f303e2 0x1460d684bb097d) (w 0x18f2037c3590001 0x11041f4820b03e6 0x2c203cc6b90d26 0x66418b407b8076)) (q (w 0x5042f4409f83be 0x18842c88573013e 0x22c12c804c813f 0x2b613282748153) (w 0x2062c3f90ed9 0xe9420880cb827e 0x13640c986df090e 0x1be243806e819b))))))) (q (q (q (q (q (q (w 0x13642c182570f2d 0xdc40c983e90c22 0x33636f871d019a 0x1e6a06fc5d30561) (w 0x932066c193019a 0x6e2070c3c704ba 0xe1409940e5839a 0x63439540e7890e)) (q (w 0x3ae24386ec81d3 0x12a078c1c90ee1 0xa1c026410f8042 0x12343ae4111807a) (w 0xfd435d411d87a6 0xfd420581308253 0x52626d86988273 0x5ce14a830909dd))) (q (q (w 0x5fe0ee82d503b5 0x20c6c6ff01e5 0x15c42d5861f01e2 0x686066854e8327) (w 0x62a0d3c1570361 0x8d4387418b80e6 0x2ba0d6c089011a 0x96426b41b1812a)) (q (w 0x80411987348373 0x6ee0ad83470756 0x1ba20fdc3f90b31 0x14b4111421982b2) (w 0x1d5c1a985ff020e 0x39c099850d019a 0x130c10c81fb026a 0x5e40a884870dce)))) (q (q (q (w 0x56c26780c902f6 0x56406381ef014a 0xfec2d6850c8193 0x8fc1dc40e78c5e) (w 0x1c140ec85bf019a 0x4340d981b70256 0x3b42dc412b818e 0x1224073812b025a)) (q (w 0x5e410c85850a1a 0x2940ad84cf02f6 0x77a052c0c902b2 0x3262ac8583079a) (w 0x322073c4ed0341 0x29403981790de2 0xefc3a1812c80e7 0x97405640a58002))) (q (q (w 0xd1c1d28528815b 0xfa414384168193 0x8d4041844d0056 0x14d423080cb0216) (w 0xc0bd8529074a 0x5e43788073001e 0x5e4378815b0192 0x32616182b48057)) (q (w 0x3c0bd81590149 0x2960bc86f100e6 0x179c09681070375 0x5ec0bc815b068e) (w 0xae03981130056 0x403981c30b39 0x7342ce4073814a 0x4015807301db))))) (q (q (q (q (w 0x324231402b814a 0x91c13a4073855e 0x158c04c807a814b 0x1142b1407b8b3a) (w 0x121c08c83148193 0x1bc40cb83008217 0x50409d856c8257 0x56608a86bc826b)) (q (w 0x1b8a0a0c1410ad9 0x620bdc4870286 0xec2071c48701c6 0x1b0c074817d031e) (w 0x13540ea817c81d3 0x5ec1ce4197890e 0x3ac0cb86b9064a 0x3ac37e40e981d2))) (q (q (w 0x65c370828481d7 0x121c3a786b1031e 0x132c24f85e3060a 0x1c6c26f81270b9e) (w 0x3ac00085e30b8e 0x5f20c7c00101d2 0x1d9a095c1910256 0x3ac09385cf0806)) (q (w 0x125438d812b01d2 0x3a62f185c709be 0x113c0c884c902f9 0xd243d0818f01d7) (w 0x4074c5e301d2 0x17840158180824f 0x4fc094402b8322 0x4ae0a284148253)))) (q (q (q (w 0x75a0c7c64f0b39 0x10aa0cbc1470332 0xfec1ed41b38882 0x6ee0ff81c4836f) (w 0x1c4a0dcc6e30371 0xdec11541c586fa 0x7ee069811a83ab 0x1a3205ec0bd0449)) (q (w 0x12340f0406180c2 0xa6100802883c3 0x6ea08dc3f10235 0x124422c41bb8406) (w 0x86e1f884c08433 0x115210ec48b04a5 0xa240144223847a 0x8960cc80068053))) (q (q (w 0x5ba00fc023003d 0x6423d4127824e 0x5be1b983710caa 0x121c36886e10019) (w 0x3ae07581268457 0x8b600080e90c5d 0x132411683bd0d39 0x40158191089e)) (q (w 0xac34e422d824e 0x18bc061855f024e 0x17840c08059045a 0x407481270322) (w 0xac06c80ea8057 0x3ec006402b8002 0x2061c44f0992 0x77c06185e1077e)))))) (q (q (q (q (q (w 0x49c0c8844f0992 0xae015800b001e 0x1452061c25d0495 0xe7c0db40d98cea) (w 0x42c29740e98456 0x104c315840e81d7 0x38613083e501c2 0xfbc1a480e90001)) (q (w 0x8141a4824d042e 0x85c1f740e9890e 0x121c1028349049a 0x8ac15380008217) (w 0x42e1a484870216 0x6f2093c0b30b39 0x60624383ff0df2 0x10fc11580c50001))) (q (q (w 0xd2407480610216 0xa8c2cf83c10402 0x42e195858881d3 0x5c00e8359011d) (w 0x12b200bc07505d6 0x23e0898487031a 0x121c0008017018e 0x42c23840c780c2)) (q (w 0x42e2ca85df0382 0x31c08581a30b05 0x82421f84a30a86 0x10cc19085df03fa) (w 0xd24151842b059a 0x8042cf8061042e 0xc1ec40618782 0x1dc1758221003a)))) (q (q (q (w 0xac0ad85830002 0xf04100848700c2 0x7607482a30b3e 0x82403b86af09b9) (w 0x18600e8321042e 0x1641ec81770119 0x4030843f0016 0xc842cf83c1090e)) (q (w 0x3a4151842b059a 0xb405c40618b06 0x2ca016c0a70146 0x47c20d408d83a6) (w 0x2c000838509ba 0x121c030802b087e 0xa8c19082170412 0x1372030c01d01d2))) (q (q (w 0xbc434f84ad01ba 0x7419081fd0412 0x7610b859f00c2 0x160c2bc81c90345) (w 0x7600e800080c3 0x42ee824f0a51 0x40439240a3890e 0x10c417083830712)) (q (w 0x28e12784870146 0x8ac063c5af0b05 0x1541b3806c81d3 0x433a822a80ab) (w 0x1562036c4870692 0x1d5c074810b827a 0x1194352824104c2 0x3a61a484870dc2))))) (q (q (q (q (w 0x56e24382d50629 0x1b840ad84f50455 0x10ec1a480e9090e 0x1b4000834901d6) (w 0x1e7c075800080db 0x741a4806d0892 0x3a637c80a680db 0x74071806b024d)) (q (w 0x74c243815d01d2 0xac000834901d6 0x1d4c115406b80da 0x1b4000806b00ee) (w 0x57c218406b8692 0x13d4232406d855a 0x82c22483a70de6 0x4fc00e843b0f3e))) (q (q (w 0x3841158001018a 0x121c1a4806b0dc2 0x8ac000813f0e76 0x1ae1a4848700d6) (w 0x2074c0fb0e79 0x344075c4870d8a 0x5e42328107024f 0xb7c17184310a76)) (q (w 0x3a4093415b803a 0xac26c40e982b6 0x14a421840e981d2 0x172c2b541278dd6) (w 0x123c2a784ed0f12 0xd2403585770ade 0x576243870082b7 0xa3c093415f8002)))) (q (q (q (w 0x173c3d0823f0e5e 0x1ac0ad815f0ea2 0x1bac0fd41278692 0x8fc3978001051e) (w 0x56e3a885cf0f42 0x3bc392817b0c31 0x40407d84e481df 0x1262077c48701de)) (q (w 0x77c30a86250656 0x56c1a480fb01fa 0x121c09380ef0326 0x3a403580a30692) (w 0x3f435280c681df 0x31e392810101f6 0x1a942ac87590b05 0x3ee13981070206))) (q (q (w 0x1e8426f832b03c1 0x3ea080c7510b9e 0x31e1a48101018e 0x3ee24380cb0ced) (w 0x173c11f8307087d 0xdcc07d87510022 0x31c07d87a10f3e 0x1e7c21983730892)) (q (w 0xd2403580e901de 0xa3c288406b803a 0x1e8437e843f0926 0x15d2063c7510022) (w 0x33424985930736 0x47c10940e98a22 0x3a4147843f0016 0x1d8430e40e9890e)))))))) (q (q (q (q (q (q (q (w 0x47c0b640ef8b52 0x13dc07740fb8016 0x3a624380e90002 0x13dc09980ff0121) (w 0x10fc16c82e3027e 0x3a42c4800101f6 0x5bc0638349090e 0x1e7c22083490832)) (q (w 0x5bc07540e980d6 0x3ae03583490832 0x121c10585d10f09 0xac0d2817c81df) (w 0x3ae07580e881f7 0x3407d818b0305 0x32c07dc7250a52 0x1ac0b782cf01d6))) (q (q (w 0x32e07483490832 0x110403c87210a51 0x7407180cb0daa 0xd2420c806b02de) (w 0x408586c480f3 0x1dc3a940cb890e 0x5bc06540e98002 0x3a41a4841900d6)) (q (w 0x3ae16c81648197 0x3ea080c0b50b39 0x5bc16780cb0f46 0x32e1a4841900d6) (w 0x186c311868b0c3d 0x13fc027843e81f7 0x28c21980fa820f 0x1ac065879f0882)))) (q (q (q (w 0xca4083411f80f2 0x172c14782b90422 0x195c32587030a3e 0x106414084570cbe) (w 0x1a6426d854f09da 0x15c40e78706820f 0x14e411181070b56 0x16aa083c6ef0bfe)) (q (w 0x9c406341278ec2 0x31e3cf84410002 0x56e240867b03b1 0x57e140818504d9) (w 0x17fc29c840108a5 0xe342d341658dde 0x73c0af81650812 0x128c291828102b6))) (q (q (w 0x49c07181850dde 0x11041678107030a 0x164a083c3490866 0x10640b78107018e) (w 0x1e7c22080a3023e 0xd2403580790196 0xf2408681ae80f3 0x4ec0ec81c108ea)) (q (w 0x1bbc24380010456 0xd2403580790f3e 0x189c0ec40c78b36 0xd2406381cf0456) (w 0x8aa063c07900d6 0x73c0d140cb8332 0x31c0658579020f 0x3ec1a4806b00f2))))) (q (q (q (q (w 0x31e3cf84330146 0x160a065c0e10435 0xac1a4822b01d2 0x5bc03c80cb018e) (w 0x121c1a4806b0832 0x6d407587a2818f 0x5bc03c80c70366 0x1e61a4841900d6)) (q (w 0x6cc3d182d90e45 0x1064035816f0882 0x1c2407640c78692 0x1e403580e308fe) (w 0x7e06d801e8197 0x121c37f8113019e 0xb8c0f8807900da 0x1e4030800105c2))) (q (q (w 0x1a1c25240db818e 0xb8c065842901b6 0x89c14640cb80f2 0x104420a83e90ba2) (w 0x4640c040db83da 0xc11081ff07d6 0x1ac0b7806e81c3 0x2037c3490832)) (q (w 0x1ba075c4870b66 0xfdc0ec406f81fa 0x7434f86110abe 0x10ac2188079018e) (w 0x403a808f01db 0x1e406587290146 0x3ac03e40fb80de 0x1b4065872901f6)))) (q (q (q (w 0x42c00040eb80f2 0x1532075c0fb01d6 0x7b4070869f0216 0x36a07dc481090e) (w 0xfa409f820b074e 0x120407d80db83da 0x72c2ce40fb890e 0x38c07d810b839a)) (q (w 0xd2420c806b02de 0xbac05180790862 0x400e80cb01d6 0x384321869e81f7) (w 0x28c071848101b6 0x7b407d8001090e 0x10c403780eb05d6 0x1ac0b780790196))) (q (q (w 0x36e00e83490832 0x15411480170441 0x3ec00080db039a 0x10ac03780eb05d6) (w 0x28c00e84870196 0xd2420c806b02de 0x42c035401780f2 0x1e4c047405580f2)) (q (w 0x61422b406f8142 0x31c03680ed0a0a 0xb64215843300f2 0xb7c00fc01f019a) (w 0x1bc0de811305ba 0x1b400b82d90e52 0x1e402a83490146 0x1be1aa872a80db)))))) (q (q (q (q (q (w 0x1bc03681c3003d 0x5c16e82df08d2 0x7e03c806b00aa 0x7fc1f5813f0de5) (w 0x121c062801f0606 0x5c0638079003a 0x38c03580550902 0x3942de40178002)) (q (w 0x1e400b85290eae 0x1064167806b02de 0x7638d80178692 0x7e09e84870a99) (w 0x6fa02ac15d0039 0xed4240406b80e2 0x121c2c1806b03a2 0x7cc00f80cf01c6))) (q (q (w 0x5c02a80fd01fe 0x138400e813d0cd6 0x160a02ac01d027a 0x7407f80fd00d6) (w 0xd24283867080db 0x33c243813300da 0x19ac00b81f3003e 0x15602a801d027a)) (q (w 0x160a036c679052d 0x33c15682eb00e2 0x3bc00f82010442 0x1541b681f307be) (w 0x4f4335801706b6 0xbcc2c1406f803a 0x1541ef80ef00de 0x4f400b81f306da)))) (q (q (q (w 0x1560008563003a 0x7424382f50001 0x5e00b805506ca 0x4ec27a801d0f5a) (w 0x400b801d090e 0x760388062802f 0x34a016c02d0165 0xac08340558736)) (q (w 0x1400b852080c7 0x1e61ad823680df 0x23e14a81730615 0xb4a050c32b0439) (w 0xcb424c40a389d2 0xddc0c484568167 0x3e40c440c587ba 0x1264059832f0732))) (q (q (w 0x150c29181870502 0x128c29b8453072a 0x31e00b84888167 0x158a065c279092d) (w 0x4f426c40d38056 0xac070c5d501b7 0xac2ea84a701a6 0x38e15481c681a7)) (q (w 0x147a072c4350239 0xd3418640eb8292 0x117404f40ed84ee 0x164c1dd858e81df) (w 0x1d3a07cc493092a 0x73c07dc1dd028e 0xb1c12d801a81fb 0x1d9422484470546))))) (q (q (q (q (w 0xd2407e802b0e9e 0x1d943a7401b8b06 0x6c07d815501ff 0x3ec2c1401b8b06) (w 0x1284071809e81f7 0x16040e084850bb2 0x3ec015857f0392 0x3f42ca848f0036)) (q (w 0x6e2bc85590b06 0x38e24780f90b29 0x17642ca84bd013d 0x153c1d881c1039e) (w 0x15fc2bc801b0b12 0x15f42c1802b01c6 0x38e24a85f68037 0x182a07cc48f0b9d))) (q (q (w 0x10c404f40fb8926 0x41e24a860881fb 0x137a085c4950b55 0xa3c051410d892a) (w 0x44e24786408147 0x476066819b01f1 0x1bbc369877705f9 0x43208fc0cd0002)) (q (w 0x33408f83bb0e5a 0x364377411f8002 0x36600083f905fa 0x364085c3bb0215) (w 0x366066811f039e 0x4360a1813b0219 0x366066800101b2 0x436066810d0001)))) (q (q (q (w 0x55c06a81c10969 0x43437783f50266 0x27a06ac11f0002 0x12e423a80d50f3e) (w 0xbf433984110266 0x408686ef07ea 0x47c01581cb01b2 0x47c0e7810b019a)) (q (w 0xeec07140d5819a 0x354066802b0bf2 0x3541dd810681ab 0x3ec066811f0396) (w 0x33408f81cb01aa 0x197206ac5df019b 0xe9407c40d9819a 0x334089811d05a2))) (q (q (w 0x197206ac0d901aa 0x408680d507ea 0x35624280cd819a 0x27a06cc2710df9) (w 0x36c2b1406f80de 0x3e607f855881c7 0x27a07dc0cd0d29 0xaa404f40ff8dae)) (q (w 0x42e217809e820f 0xd7a086c41906b9 0x1a7c04f41138832 0x47e20c82b4823b) (w 0x27a093c0cd08a5 0x3342034133855a 0x4fe066846e8277 0x1a6a0a1c419043d))))))) (q (q (q (q (q (q (w 0x106435f4149819a 0x56e20c833682ab 0x115a0aec0cd0945 0x3342ff415f819a) (w 0x5b6066869882cb 0x27a0b7c0cd0aa5 0x106419341738a96 0x5e61c8809e82ef)) (q (w 0xf820bdc49b013d 0x106438a417d8832 0x60e06683c48303 0x27a0c3c22f013d) (w 0x3340d741898ed6 0x58e20c81628317 0x2da0c6c0cd0bb1 0x10640b540b7819a))) (q (q (w 0x64611b809e82d7 0x90a00cc019013d 0x106406f4193819a 0x68e06681a681bf) (w 0xee20d2c0cd0ebd 0x106403941a7819a 0x2b620c80ac80e7 0xaba052c4190149)) (q (w 0x1b2404f41af8832 0x5e00b809e8367 0x27a063c0c7013d 0x334062407980f2) (w 0x2ce06680b2813f 0x150a062c0cd01d5 0x4f400640cd82ba 0x6d60ab814881d7)))) (q (q (q (w 0x14e02980a70169 0x112053c1850cfd 0xe6c3c740ab8156 0x17bc13882fe836f) (w 0x54408541bf8002 0x6fe0df857e82a3 0x2400780130b71 0x2400785b8838f)) (q (w 0x1b6009806c8397 0x174401384af0021 0x158c30c85830646 0x420e8c33d0026) (w 0x6b600981ad0332 0x19405780570d86 0x73c1498559007e 0xfe005833f03a2))) (q (q (w 0x174410580270099 0x23c0854057829a 0x107c038805b0b42 0x160058013000a) (w 0x168c00280670359 0x10402b82c90666 0x160058013064a 0x7fc1f482630211)) (q (w 0x15e2020c14d0776 0x156c02085a5000a 0x32002c03f0b3a 0x1060ef803f8332) (w 0x10427c80210a65 0x156c2d2814d0af2 0x1a020c0050b3a 0x9ec00a82250a4e))))) (q (q (q (q (w 0x15e02081cf000a 0x73c02b803f03b5 0x73c1f140578082 0x12a02bc0570082) (w 0x15ec2b18583004e 0x82c2b185d10ac6 0xcf419f80050396 0x1b0a002c0570082)) (q (w 0x1040028619039e 0x64402c8188800b 0x542020c17b01de 0x14b40b240578866) (w 0x5c409781aa80b3 0x8c044405b82ae 0x1b8c2bd828c8047 0xdbc1038203081e))) (q (q (w 0x1e02033c76306e2 0x1692047c1b30bb6 0x3be30c86c3039e 0x42630c819d0de1) (w 0xcbc09b809f0275 0x7241cb839503ba 0x12641a685a508a2 0xd8c2c581090cb2)) (q (w 0xac2fa862d0b82 0x186406880ef0b9e 0x27e329815d0a46 0x19fa084c1090b15) (w 0x18b42e083630166 0x196406885cf0bea 0x23c07781090302 0x194c30c802b013e)))) (q (q (q (w 0x7240ee406780ce 0xc401a80b0811f 0x1fc14840318b3a 0x27e1388000806b) (w 0xc03e8067001a 0x4140ef40038056 0x36033800c80fb 0x112a059c0670415)) (q (w 0x19c33c40d180ce 0x46033801081df 0x962003c067000d 0x19c0fb410580ce) (w 0x42e03381788213 0x1352097c0670645 0x19c367413b80ce 0x5460338756829b))) (q (q (w 0x46a0b8c0670329 0x19c2e8411b80ce 0x2a603380a882f3 0x8920bdc06702fd) (w 0x19c075417f80ce 0x60603381f481d7 0x1b20c4c067036d 0x19c01f406d80ce)) (q (w 0x1060338040807f 0x7ac0f38393034d 0x19c0a2856480cf 0x46a033c00107e6) (w 0x19c31a81e30252 0x7ac21140678bae 0x159202cc05903d2 0x9e41c5811b8256)))))) (q (q (q (q (q (w 0x1aac342827706f2 0x79c0f282d709ce 0xfc4033863103d6 0x164063c3f1018e) (w 0x56409c811a8253 0xfc409485fd022a 0x46e03380c70286 0x17f408a83c302b1)) (q (w 0x31c0a183f100b2 0x1662eb811b00ce 0xde413b80cb0765 0x5bc38686ab0a36) (w 0x7ac0f381e502ca 0x16431a80670c62 0x19ba02cc5d707ea 0x16431c81e703ca))) (q (q (w 0x183a02cc16d09b6 0x16602c85f10056 0x137a00bc0170695 0x1c40a640678332) (w 0x76099801c818f 0x2fa065c05909a1 0x15c0a4405980b2 0x2c001405782be)) (q (w 0x17ec0c685ee8007 0x16541078624817f 0x41c18e41158aee 0x43c01d85b88237) (w 0x158c2ce85830092 0x6c401e806c821f 0x16742b1802500ca 0x4a620e817b02a2)))) (q (q (q (w 0x158c2dc801f000d 0x5ec0b1401f8002 0xd2400b801f0056 0x6242ad41298252) (w 0xd2409481c30b3a 0x5040ee41298002 0x4071812b84e2 0x4ec012806c81c7)) (q (w 0x158c2ce8487007a 0x4095801f01c6 0x1c40c080a88267 0x14c2b1806501c6) (w 0x4c1a481290266 0x4095859d003e 0x9c03480b280a7 0x324057810104c6))) (q (q (w 0x2c01d8711021e 0x158c0718053001e 0x4243812b0b3a 0x14e138800c801f) (w 0x38e098802502a1 0x16742b1803b0192 0x43e0ab80508203 0x121c2b180db0201)) (q (w 0x14e00080530002 0x50413884870275 0x158a080c00104e2 0x1aa070c10101c2) (w 0x4243801f01c6 0x4042b1859d00a6 0x3a40df401f81c2 0x7342fd813b00b6))))) (q (q (q (q (w 0x16740e08001090e 0x3841a480170202 0x12dc007801f030a 0xcac25f40538942) (w 0x5742a18053022a 0x40430a81c101aa 0x3e1a48017001e 0x3c311819f0275)) (q (w 0x408080e1003e 0x6342c0400f890e 0x5c1d880f10382 0x6fc2ac83490af2) (w 0x400785830056 0x5e3ac874e801f 0x7e07c802b00c1 0x6e00f801b0b01))) (q (q (w 0x7e03a8003019d 0x1ac00f80ab0111 0x51c0cb80250332 0x170a00fc01b00aa) (w 0xfc0bf803d0d42 0x21404080450096 0x75c007802d00d2 0x7c2e781cf0022)) (q (w 0x1e82029c01b00aa 0xc9400f80530656 0x67433f86fc80a7 0x1c6c02081df030a) (w 0x14c0ee81cf0b9e 0x14e00f801b0056 0x55c0b380510df9 0x173c38d84d30082)))) (q (q (q (w 0x6fc00d81c1039e 0x774029801f0056 0x14614781928083 0x1bf4028810f01f9) (w 0x134c0ef871b033a 0x443d081610b9e 0x1040ee81c1039e 0x6c01581bf00a6)) (q (w 0x7e37d808f003e 0x7e00f81f90035 0x1d40bf8023000d 0x1c400180148047) (w 0x1f2001c01f0036 0x10600d80110332 0x54006803f00f9 0x6c00f80230082))) (q (q (w 0xfc3338088807f 0x7c00d80230006 0x1c00680148007 0x8e1228170802b) (w 0x156c00180650029 0x6a001c01b003e 0x112001c003013e 0x160a00ac04b04ce)) (q (w 0xc2b1401b8006 0x7c0108582803f 0x40c003401f8006 0x6ec05980150122) (w 0x7c03a808b00d2 0x3c004859d0b06 0x2010c0030ac6 0x542b18007027a))))))))) (q (q (q (q (q (q (q (w 0x160c01080ef003e 0x1e00180090ac6 0x187405a81c101c9 0x167401d85b50136) (w 0x25c18d40098ac6 0x16e200ac00f0556 0x1c0078015063e 0xba00ac0030b3a)) (q (w 0x16e4000874501d6 0x160c013859d000e 0x72c08480030ac6 0x1c2dc809b002a) (w 0x16ea00fc0030b3a 0x1c4032810901de 0xce400f80130043 0x158c2ce8583002a))) (q (q (w 0x63c08a40158006 0x167400782ab012e 0x3ac000401f8006 0x2cc0138045005f) (w 0xec018824500d2 0x7c31285b90676 0x158c2ce8583000e 0x7e00a81ef0006)) (q (w 0x5e409b83ed0c3d 0x9c023804504f2 0x91419a861d0166 0x16742c1803b0492) (w 0xc60f780030ac6 0x19404683390041 0x160c00380310b72 0x7bc00185630b3a)))) (q (q (q (w 0x5400f82b308d2 0x5600380030b3a 0x187200fc181052d 0x3c0924021818a) (w 0x3cc07f861c8063 0xcc187812d047e 0x1fc14580b104ca 0x3ac0228025004e)) (q (w 0x158c2ce803b0b06 0xce0b684f10002 0x2cc13185eb0161 0x3c14b85bb0086) (w 0x2fa01fc06500e2 0x1e4010404181a6 0x1c10682210082 0xbdc00a861504f2))) (q (q (w 0x41405c81c10162 0x1940e380ef04ce 0xbbc001859d0b06 0x41413380b100be) (w 0x1c4032803f01de 0x158c2ce8583001e 0x120a01fc003038e 0x2fc31281c1021a)) (q (w 0x6bc24c86810656 0xbdc00a8615001e 0x106001858305f2 0xb4043802f0191) (w 0x158c2ce803b0b06 0x42c07380c0805b 0x3dc0908058805f 0x6fc0c1818b01f6))))) (q (q (q (q (w 0x186c05b838d0432 0x36c06440438c46 0xa3c17780830002 0xb40e08043005e) (w 0x17ec13c800f0082 0x5e430f80150c2e 0x1c01f85b90076 0x41417b85630b3a)) (q (w 0x160c077826505f2 0x82016c003038e 0xbe30a802182e6 0x187400081170159) (w 0x834110802f018a 0x3440778265005a 0x18542c1827905ee 0xfc2dc81c7002a))) (q (q (w 0x5d2016c003000e 0x5a425b80bd01ea 0x6d409180d5018a 0x6fc05f81570346) (w 0x3c08f82e900ee 0x8400180150c2e 0x884059825d04ca 0x160c13c820d044e)) (q (w 0x71c00a86150bf6 0xb40018007007e 0xb9c14780328043 0x1854007801905da) (w 0x71c2b18179002a 0xc4003803f0b72 0xc2c1802d0042 0x3c016802102b6)))) (q (q (q (w 0x52c0644021802a 0xec2c1800d004a 0x158c2ce80070b72 0x160c00782a50006) (w 0x804102828b0006 0x6a40a940218042 0x18741a982bb0842 0x10d40d0852b0a32)) (q (w 0xda016c0030c46 0x187c20b83f1028a 0x84093868b0716 0xf4421a85630286) (w 0x189431180a1005a 0x185430d815d0a6e 0xb600185fb002a 0x10e421b849d0195))) (q (q (w 0x6fc0ab80d70842 0x151c10682110062 0x2ec1a983d507ae 0xda40b2870d071a) (w 0x91c00f85b8805f 0x167400383c7049a 0xeca00fc0030ac6 0xbe1a9823f005e)) (q (w 0x18741508775003d 0x18540a1838d005e 0x14640ae85230c46 0x17ec30d81a10a56) (w 0x187c00a801b0006 0x8040e2401f8006 0xf44000815507ea 0x18741a9823f0766)))))) (q (q (q (q (q (w 0x50c00281770436 0x186c0d085190c2a 0x9440758048800b 0xecc1e8800104de) (w 0x185430e8353047e 0xbe2ce8563007a 0x4bc01783e702a9 0x7c17982f701de)) (q (w 0x68428c802d000a 0xc2ce81c70c36 0x1600d8021002a 0x3200fc07100dd) (w 0xec016c047004a 0x1c2b1802f8b72 0x7c001859d0042 0x1a92002c01b000a))) (q (q (w 0x6d40c2807303aa 0x3c0b58077037e 0x37a00dc2f9000e 0x19415284430b76) (w 0x1c007801b00e2 0x160c17c85630b3a 0x17c3ca401b8006 0x19415282e90166)) (q (w 0x17ea018c00f00e2 0x5400280030036 0x16740178582800b 0x1c002801f0ac6) (w 0x1600180210b06 0xba402f81d3015d 0xc0328071001e 0x187c0a281b88037)))) (q (q (q (w 0xc19283fb0932 0x2cc01e801b0002 0x141528013025e 0xbdc2dd401b801e) (w 0xecc15c829e803f 0x13c428c830d061e 0x9bc1e8816d0342 0x1e430e8251047e)) (q (w 0x1854027800b06ea 0x18941f4814e805f 0x6340df85f30142 0xce00181c107a2) (w 0x5b426d84f101d9 0xbc019826f0472 0x185431182ef041a 0xbe402f805d0bf6))) (q (q (w 0xf401880b10172 0xb3c00f80b30036 0x4c01080150006 0x3c00282a500e2) (w 0x1674001856300ca 0x8401640058006 0x1c00285b90076 0x1600185630b3a)) (q (w 0x9402681030121 0x561e880a08027 0x1600180050b05 0x16e401381870521) (w 0x46c39380c70212 0x1c007809d020e 0x71c2b1859d0b06 0x2d200dc0050006))))) (q (q (q (q (w 0x1404c803b0032 0x254032801c803f 0x1400385b9023a 0xc0e3859d0b06) (w 0x158c3a2859c803b 0x89c18382e68043 0x91c07780b3008e 0x3401280210472)) (q (w 0x3c00f81cd0c4a 0x6c30a81c70b06 0x26408c85630076 0x14001859d003a) (w 0x1a400c807a803f 0x1400d8583003e 0x66001859d003a 0x7401d80390009))) (q (q (w 0x7e00185630b3a 0x8600282150039 0x3401280c3008d 0xec00c8021003e) (w 0x16742c1801b003a 0x1200cc0030ac6 0x52c088401b837a 0x29400a8614803b)) (q (w 0x187c072861d0046 0xbe40778623003a 0x640e3800f05ee 0x160c00680250132) (w 0x73431281c10ac6 0x56001859d000a 0x2941e880cd027d 0x7e21a80e50c3a)))) (q (q (q (w 0x6400f87230c45 0x160c012801d0c3e 0xc2ce8563001a 0x6431282050226) (w 0x1a403d401d8006 0x7342c1817d0226 0x40c064401f8b3a 0x158c2c180250126)) (q (w 0x89c01a80128043 0x7401080690166 0x6c0e081cd002a 0x167404c8563001a) (w 0xc0e380050b06 0x1d2419586148027 0x187c00c800f0012 0x67c1d440098006))) (q (q (w 0x4c01480090c46 0x8403482cb0166 0x189400a801d003e 0x158c00d81c1039a) (w 0x340058019038e 0xc2c1859d0132 0x260028215000a 0x9403581030151)) (q (w 0x1c403280b10022 0x1c00485b9012a 0x158c2ce8583000a 0x1b2002c003038e) (w 0xec01e85b90302 0x160c2ce8563000a 0x15a001c0070006 0x15e2002c16d0146))))))) (q (q (q (w 0x29c00b400780c6 0x164c00385590b2a 0x51c2ac40078b06 0x140c281df0e9e) (w 0x1c2bf85870b26 0x3e400785830056 0x37426c40058b06 0x1c06d84aa800f)) (q (w 0x119a003c5630002 0x1c30d800f034a 0x1c0808004800f 0x119c0d2861a800b) (w 0x400285ec800f 0x2400180068013 0x1e09a81de8007 0x2e2c682710ecd))) (q (w 0x1c0ce819b0e9d 0x1c033858e801b 0x86406c8592801f 0x1c006800f030a) (w 0x1b0400480010016 0x18001000a 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h15 h16 h31 h39 h44 h48 h55 h59 h61 h79 h86 h90 h95 h103 h112 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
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
  have u13 := (R u16 (R u15 (R u7 Z726 7) 15) 16)
  have u11 := (R u16 (R u15 (R u7 Z729 7) 15) 16)
  have u47 := (R u16 (R u15 (R u7 Z733 7) 15) 16)
  have u80 := (R u16 Z777 16)
  have u14 := (R u48 (R u16 (R u15 Z781 15) 16) 48)
  have u12 := (R u48 (R u16 (R u15 Z784 15) 16) 48)
  have u32 := (R u48 (R u16 (R u15 Z787 15) 16) 48)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2301766 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u98 Z1736 98),Z2872,Z4055⟩,⟨Z594,(R u48 (R u39 Z2019 39) 48),(R (R Z3227 u125 125) u128 128),Z594⟩,⟨(R u82 Z1000 82),(R Z2271 u112 112),Z3763,(R u82 Z1000 82)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2632,(R Z3924 u12 12),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z172,(R Z1795 u103 103),(R (R Z2934 u59 59) u61 61),(R Z4076 u32 32)⟩,⟨(R Z666 u79 79),Z2091,Z3339,(R Z666 u79 79)⟩,⟨(R u18 Z1077 18),(R Z2327 u125 125),Z3823,(R u18 Z1077 18)⟩,⟨(R Z1442 u90 90),Z2682,(R Z3950 u14 14),(R Z1442 u90 90)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R Z1877 u5 5),Z2992,Z4102⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2148 98),Z3601,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1216,(R Z2376 u112 112),Z3868,Z1216⟩,⟨Z1500,Z2732,Z4002,Z1500⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1937 98),(R (R Z3119 u123 123) u128 128),Z4158⟩,⟨Z952,Z2207,Z3716,Z952⟩,⟨(R Z1282 u90 90),Z2539,(R Z3902 u8 8),(R Z1282 u90 90)⟩,⟨(R (R Z1658 u80 80) u128 128),Z2779,(R Z4027 u23 23),(R (R Z1658 u80 80) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u98 Z1742 98),(R Z2884 u55 55),Z4061⟩,⟨(R Z612 u80 80),Z2056,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R Z612 u80 80)⟩,⟨(R u82 Z1011 82),(R (R Z2297 u47 47) u61 61),Z3774,(R u82 Z1011 82)⟩,⟨Z1403,(R Z2646 u123 123),(R Z3930 u12 12),Z1403⟩⟩,⟨⟨Z186,(R u98 Z1827 98),Z2948,Z4082⟩,⟨Z707,Z2102,Z3493,Z707⟩,⟨(R u18 Z1089 18),(R u48 Z2331 48),Z3831,(R u18 Z1089 18)⟩,⟨Z1452,Z2693,(R Z3956 u14 14),Z1452⟩⟩,⟨⟨(R (R Z403 u71 71) u80 80),Z1898,(R Z3015 u90 90),Z4129⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z2160 98),Z3633,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1226,(R u127 Z2420 127),Z3877,Z1226⟩,⟨Z1529,(R Z2748 u125 125),Z4010,Z1529⟩⟩,⟨⟨Z498,(R u98 Z1948 98),Z3177,Z4164⟩,⟨Z962,(R Z2219 u123 123),Z3722,Z962⟩,⟨(R u18 Z1299 18),(R u34 (R u18 Z2560 18) 34),(R Z3907 u8 8),(R u18 Z1299 18)⟩,⟨(R u34 (R u1 Z1668 1) 34),Z2793,(R Z4031 u23 23),(R u34 (R u1 Z1668 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u39 Z1752 39),(R Z2907 u128 128),(R Z4066 u32 32)⟩,⟨(R Z616 u80 80),Z2065,(R u63 Z3269 63),(R Z616 u80 80)⟩,⟨(R (R Z1046 u5 5) u23 23),Z2303,Z3791,(R (R Z1046 u5 5) u23 23)⟩,⟨Z1427,Z2655,(R Z3937 u12 12),Z1427⟩⟩,⟨⟨(R u65 Z227 65),(R u98 Z1837 98),(R (R Z2964 u123 123) u125 125),Z4091⟩,⟨(R Z719 u80 80),Z2111,Z3525,(R Z719 u80 80)⟩,⟨(R (R Z1179 u71 71) u95 95),(R Z2354 u14 14),Z3847,(R (R Z1179 u71 71) u95 95)⟩,⟨(R (R (R Z1473 u13 13) u31 31) u61 61),Z2700,(R Z3982 u23 23),(R (R (R Z1473 u13 13) u31 31) u61 61)⟩⟩,⟨⟨(R u1 Z426 1),(R Z1904 u103 103),Z3086,Z4144⟩,⟨(R u82 Z909 82),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3641,(R u82 Z909 82)⟩,⟨Z1235,Z2488,Z3883,Z1235⟩,⟨(R (R Z1547 u86 86) u90 90),Z2753,(R Z4017 u23 23),(R (R Z1547 u86 86) u90 90)⟩⟩,⟨⟨Z542,(R u39 Z1959 39),(R Z3200 u61 61),Z542⟩,⟨Z966,Z2252,Z3739,Z966⟩,⟨(R (R Z1363 u31 31) u59 59),(R u98 (R u82 Z2586 82) 98),(R Z3914 u8 8),(R (R Z1363 u31 31) u59 59)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R u127 Z2834 127),Z4036,(R u98 (R u65 Z1694 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1780,Z2912,(R Z4072 u32 32)⟩,⟨Z652,Z2080,Z3325,Z652⟩,⟨Z1069,(R Z2323 u125 125),Z3803,Z1069⟩,⟨Z1437,Z2670,(R (R Z3943 u14 14) u23 23),Z1437⟩⟩,⟨⟨(R Z244 u71 71),Z1852,Z2969,Z4095⟩,⟨(R Z723 u80 80),(R u34 Z2122 34),Z3585,(R Z723 u80 80)⟩,⟨(R (R (R Z1203 u8 8) u23 23) u32 32),Z2364,Z3860,(R (R (R Z1203 u8 8) u23 23) u32 32)⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z2726 u55 55) u61 61),(R Z3988 u32 32),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z446 65),(R u34 Z1916 34),(R (R Z3096 u44 44) u59 59),Z4150⟩,⟨Z948,Z2197,Z3684,Z948⟩,⟨Z1273,Z2513,(R (R Z3895 u8 8) u12 12),Z1273⟩,⟨(R (R Z1654 u95 95) u128 128),Z2762,(R Z4021 u23 23),(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨Z554,Z2011,Z3223,Z554⟩,⟨(R u18 Z985 18),Z2259,Z3756,(R u18 Z985 18)⟩,⟨Z1370,(R (R Z2615 u55 55) u59 59),(R (R Z3918 u12 12) u14 14),Z1370⟩,⟨(R u34 (R Z1729 u2 2) 34),(R u127 Z2847 127),Z4048,(R u34 (R Z1729 u2 2) 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1737 98),(R Z2880 u55 55),Z4058⟩,⟨Z600,(R u48 Z2025 48),(R Z3229 u128 128),Z600⟩,⟨(R u82 Z1007 82),(R Z2275 u112 112),Z3764,(R u82 Z1007 82)⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z2641 u123 123),(R (R Z3925 u12 12) u32 32),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z175,Z1799,(R (R Z2938 u59 59) u61 61),(R Z4077 u32 32)⟩,⟨(R Z667 u79 79),Z2093,Z3341,(R Z667 u79 79)⟩,⟨(R u18 Z1081 18),(R Z2328 u125 125),Z3826,(R u18 Z1081 18)⟩,⟨(R Z1444 u90 90),Z2690,(R Z3951 u14 14),(R Z1444 u90 90)⟩⟩,⟨⟨Z392,Z1886,Z2994,Z4117⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z2151 98),Z3613,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1217,(R Z2377 u112 112),Z3873,Z1217⟩,⟨Z1507,Z2733,Z4004,Z1507⟩⟩,⟨⟨Z455,(R u98 Z1942 98),(R (R Z3120 u123 123) u128 128),Z4160⟩,⟨Z953,Z2209,Z3718,Z953⟩,⟨(R Z1285 u90 90),Z2541,(R (R Z3903 u8 8) u32 32),(R Z1285 u90 90)⟩,⟨Z1659,Z2781,(R Z4028 u23 23),Z1659⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u98 (R Z1745 u66 66) 98),Z2898,Z4063⟩,⟨(R Z613 u80 80),(R (R Z2058 u103 103) u112 112),(R u63 Z3265 63),(R Z613 u80 80)⟩,⟨Z1021,(R (R (R Z2299 u13 13) u47 47) u61 61),Z3784,Z1021⟩,⟨(R (R Z1415 u12 12) u32 32),Z2647,(R Z3933 u12 12),(R (R Z1415 u12 12) u32 32)⟩⟩,⟨⟨(R Z189 u66 66),(R u98 Z1828 98),(R (R Z2959 u123 123) u125 125),Z4084⟩,⟨Z714,Z2103,Z3495,Z714⟩,⟨Z1159,(R u48 Z2332 48),Z3835,Z1159⟩,⟨(R (R Z1469 u31 31) u61 61),Z2696,(R Z3957 u14 14),(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨(R (R Z404 u71 71) u80 80),(R Z1899 u103 103),(R Z3016 u90 90),Z4131⟩,⟨(R u18 Z891 18),(R u98 Z2161 98),Z3635,(R u18 Z891 18)⟩,⟨Z1227,(R (R (R Z2430 u79 79) u103 103) u112 112),Z3880,Z1227⟩,⟨Z1530,(R Z2750 u125 125),Z4012,Z1530⟩⟩,⟨⟨(R (R Z509 u66 66) u90 90),(R u98 Z1949 98),Z3194,Z4167⟩,⟨Z963,(R Z2220 u123 123),Z3733,Z963⟩,⟨(R u18 Z1303 18),(R u34 (R u18 Z2561 18) 34),(R Z3908 u8 8),(R u18 Z1303 18)⟩,⟨(R u34 (R u1 Z1669 1) 34),(R Z2802 u86 86),(R Z4032 u23 23),(R u34 (R u1 Z1669 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1754,(R Z2909 u128 128),(R Z4068 u32 32)⟩,⟨(R Z617 u80 80),Z2070,(R u63 (R u48 Z3270 48) 63),(R Z617 u80 80)⟩,⟨Z1063,Z2307,Z3794,Z1063⟩,⟨Z1428,Z2656,(R Z3938 u12 12),Z1428⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1839 98),Z2965,Z4092⟩,⟨(R Z720 u80 80),Z2112,Z3546,(R Z720 u80 80)⟩,⟨(R (R Z1180 u71 71) u95 95),Z2361,Z3848,(R (R Z1180 u71 71) u95 95)⟩,⟨Z1478,(R (R Z2721 u55 55) u61 61),Z3984,Z1478⟩⟩,⟨⟨(R u65 Z437 65),Z1905,(R (R Z3092 u44 44) u59 59),Z4146⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u86 86) u90 90),(R (R (R (R Z2193 u11 11) u44 44) u47 47) u59 59),Z3644,(R (R (R u82 (R Z916 u66 66) 82) u86 86) u90 90)⟩,⟨Z1236,Z2499,Z3884,Z1236⟩,⟨(R (R Z1548 u86 86) u90 90),Z2755,(R Z4018 u23 23),(R (R Z1548 u86 86) u90 90)⟩⟩,⟨⟨Z546,(R u39 (R u7 Z1962 7) 39),(R Z3201 u61 61),Z546⟩,⟨Z967,Z2253,Z3741,Z967⟩,⟨(R (R (R Z1364 u11 11) u31 31) u59 59),(R u98 (R u82 Z2587 82) 98),(R Z3915 u8 8),(R (R (R Z1364 u11 11) u31 31) u59 59)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R u127 Z2837 127),Z4037,(R u98 (R u65 Z1695 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1781,Z2920,(R Z4073 u32 32)⟩,⟨Z653,Z2083,Z3327,Z653⟩,⟨(R Z1070 u86 86),Z2324,Z3806,(R Z1070 u86 86)⟩,⟨Z1438,Z2678,(R Z3945 u14 14),Z1438⟩⟩,⟨⟨Z275,(R u39 Z1854 39),Z2977,Z4096⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z2125 34),Z3589,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1213,Z2365,Z3861,Z1213⟩,⟨(R (R Z1496 u95 95) u125 125),Z2727,Z3992,(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z447 65),(R u34 Z1922 34),Z3111,Z4152⟩,⟨Z949,Z2200,Z3686,Z949⟩,⟨Z1274,Z2525,(R (R Z3896 u8 8) u14 14),Z1274⟩,⟨(R (R (R Z1655 u80 80) u95 95) u128 128),Z2767,(R Z4023 u23 23),(R (R (R Z1655 u80 80) u95 95) u128 128)⟩⟩,⟨⟨Z558,(R u48 (R u39 Z2013 39) 48),(R (R Z3224 u125 125) u128 128),Z558⟩,⟨(R u82 Z997 82),Z2265,Z3758,(R u82 Z997 82)⟩,⟨Z1381,(R (R Z2616 u55 55) u59 59),(R Z3921 u12 12),Z1381⟩,⟨(R u98 Z1731 98),(R u127 Z2850 127),(R Z4050 u32 32),(R u98 Z1731 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1739 98),(R Z2881 u55 55),Z4059⟩,⟨Z605,(R u48 Z2028 48),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z605⟩,⟨(R u82 Z1008 82),Z2276,Z3765,(R u82 Z1008 82)⟩,⟨Z1394,(R Z2642 u123 123),(R Z3927 u12 12),Z1394⟩⟩,⟨⟨Z184,(R u34 Z1811 34),Z2946,(R Z4078 u32 32)⟩,⟨(R Z668 u79 79),Z2094,Z3488,(R Z668 u79 79)⟩,⟨(R u18 Z1083 18),Z2329,Z3829,(R u18 Z1083 18)⟩,⟨(R Z1446 u90 90),Z2691,(R Z3954 u14 14),(R Z1446 u90 90)⟩⟩,⟨⟨(R (R Z400 u71 71) u80 80),Z1887,Z2997,Z4126⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z2154 98),Z3620,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1218,(R Z2378 u112 112),Z3874,Z1218⟩,⟨Z1509,Z2738,Z4006,Z1509⟩⟩,⟨⟨Z486,(R u98 Z1943 98),(R (R Z3122 u123 123) u128 128),Z4161⟩,⟨Z960,Z2214,Z3719,Z960⟩,⟨(R Z1286 u90 90),(R u34 (R u18 Z2551 18) 34),(R Z3904 u8 8),(R Z1286 u90 90)⟩,⟨(R u34 (R u1 Z1663 1) 34),Z2782,(R Z4029 u23 23),(R u34 (R u1 Z1663 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1746,Z2901,Z4064⟩,⟨(R Z614 u80 80),(R (R Z2059 u103 103) u112 112),(R u63 Z3266 63),(R Z614 u80 80)⟩,⟨Z1023,(R (R (R Z2300 u13 13) u47 47) u61 61),Z3787,Z1023⟩,⟨Z1425,Z2652,(R Z3934 u12 12),Z1425⟩⟩,⟨⟨(R u65 Z225 65),(R u98 Z1829 98),(R (R Z2960 u123 123) u125 125),Z4088⟩,⟨Z716,Z2106,Z3496,Z716⟩,⟨(R (R Z1176 u71 71) u95 95),(R u48 Z2341 48),Z3837,(R (R Z1176 u71 71) u95 95)⟩,⟨(R (R (R Z1470 u13 13) u31 31) u61 61),Z2697,(R Z3960 u14 14),(R (R (R Z1470 u13 13) u31 31) u61 61)⟩⟩,⟨⟨(R Z405 u80 80),(R Z1900 u103 103),(R Z3017 u90 90),Z4132⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z2163 98),Z3637,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1228,(R u48 (R u16 Z2450 16) 48),Z3881,Z1228⟩,⟨Z1536,(R Z2751 u125 125),Z4014,Z1536⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R u98 Z1950 98),(R Z3198 u61 61),(R (R Z510 u66 66) u90 90)⟩,⟨Z964,(R Z2221 u123 123),Z3735,Z964⟩,⟨Z1341,(R u98 (R u82 Z2577 82) 98),(R Z3911 u8 8),Z1341⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z2804 u86 86),(R Z4033 u23 23),(R u98 (R u65 Z1689 65) 98)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u39 Z1763 39),(R Z2910 u128 128),(R Z4069 u32 32)⟩,⟨Z650,Z2076,(R u63 (R u48 Z3272 48) 63),Z650⟩,⟨Z1064,Z2309,Z3800,Z1064⟩,⟨Z1429,Z2664,(R Z3939 u12 12),Z1429⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1840 98),Z2966,Z4093⟩,⟨(R Z721 u80 80),Z2115,Z3574,(R Z721 u80 80)⟩,⟨(R (R Z1181 u71 71) u95 95),Z2362,Z3854,(R (R Z1181 u71 71) u95 95)⟩,⟨Z1479,(R (R Z2722 u55 55) u61 61),Z3986,Z1479⟩⟩,⟨⟨(R u65 Z440 65),(R u34 Z1906 34),(R Z3093 u59 59),Z4148⟩,⟨Z917,(R (R (R (R Z2195 u11 11) u44 44) u47 47) u59 59),Z3665,Z917⟩,⟨Z1247,Z2511,Z3885,Z1247⟩,⟨Z1643,Z2756,(R (R Z4019 u23 23) u32 32),Z1643⟩⟩,⟨⟨Z547,(R u39 (R u7 Z1971 7) 39),Z3221,Z547⟩,⟨(R u18 Z972 18),Z2257,Z3745,(R u18 Z972 18)⟩,⟨(R (R (R Z1367 u11 11) u31 31) u59 59),Z2594,(R Z3916 u8 8),(R (R (R Z1367 u11 11) u31 31) u59 59)⟩,⟨(R u34 Z1719 34),(R u127 Z2841 127),Z4043,(R u34 Z1719 34)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1792,Z2922,(R Z4074 u32 32)⟩,⟨Z654,Z2086,Z3328,Z654⟩,⟨(R Z1072 u86 86),(R Z2325 u125 125),Z3808,(R Z1072 u86 86)⟩,⟨Z1439,Z2679,(R (R Z3946 u14 14) u32 32),Z1439⟩⟩,⟨⟨Z288,(R u39 Z1855 39),Z2978,Z4098⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z2134 34),Z3591,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1214,Z2374,Z3863,Z1214⟩,⟨(R (R Z1497 u95 95) u125 125),Z2729,Z3996,(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1932 98),Z3113,Z4153⟩,⟨Z950,Z2201,Z3697,Z950⟩,⟨Z1277,Z2537,(R Z3899 u8 8),Z1277⟩,⟨(R (R (R Z1656 u80 80) u95 95) u128 128),Z2768,(R Z4024 u23 23),(R (R (R Z1656 u80 80) u95 95) u128 128)⟩⟩,⟨⟨(R Z559 u79 79),(R u39 Z2014 39),(R (R Z3225 u125 125) u128 128),(R Z559 u79 79)⟩,⟨(R u82 Z998 82),Z2269,Z3759,(R u82 Z998 82)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2619 u55 55) u59 59),(R (R Z3922 u12 12) u23 23),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u98 Z1732 98),(R Z2855 u103 103),Z4051,(R u98 Z1732 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u98 Z1740 98),(R Z2883 u55 55),Z4060⟩,⟨Z606,Z2053,(R u127 Z3260 127),Z606⟩,⟨(R u82 Z1009 82),Z2281,Z3773,(R u82 Z1009 82)⟩,⟨Z1398,(R Z2645 u123 123),(R Z3929 u12 12),Z1398⟩⟩,⟨⟨Z185,(R u98 Z1826 98),Z2947,Z4081⟩,⟨(R Z670 u79 79),Z2096,Z3491,(R Z670 u79 79)⟩,⟨(R u18 Z1087 18),(R u48 Z2330 48),Z3830,(R u18 Z1087 18)⟩,⟨Z1447,Z2692,(R Z3955 u14 14),Z1447⟩⟩,⟨⟨(R (R Z401 u71 71) u80 80),Z1888,(R Z3013 u90 90),Z4127⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z2157 98),Z3632,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1225,(R Z2379 u112 112),Z3875,Z1225⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z2747 u125 125),Z4008,(R (R Z1521 u14 14) u32 32)⟩⟩,⟨⟨Z489,(R u98 Z1944 98),(R Z3123 u128 128),Z4163⟩,⟨Z961,(R Z2217 u123 123),Z3721,Z961⟩,⟨(R u18 Z1290 18),(R u34 (R u18 Z2557 18) 34),(R Z3905 u8 8),(R u18 Z1290 18)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z2787,(R Z4030 u23 23),(R u34 (R u1 Z1666 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u39 Z1751 39),(R Z2906 u128 128),(R Z4065 u32 32)⟩,⟨Z615,Z2064,(R u63 (R u48 Z3267 48) 63),Z615⟩,⟨(R (R Z1044 u5 5) u23 23),(R (R (R Z2302 u13 13) u47 47) u61 61),Z3789,(R (R Z1044 u5 5) u23 23)⟩,⟨Z1426,Z2653,(R Z3936 u12 12),Z1426⟩⟩,⟨⟨(R u65 Z226 65),(R u98 Z1836 98),(R (R Z2961 u123 123) u125 125),Z4090⟩,⟨(R Z718 u80 80),Z2109,Z3521,(R Z718 u80 80)⟩,⟨(R Z1177 u95 95),(R u48 Z2343 48),Z3842,(R Z1177 u95 95)⟩,⟨(R (R (R Z1471 u13 13) u31 31) u61 61),Z2699,(R Z3981 u23 23),(R (R (R Z1471 u13 13) u31 31) u61 61)⟩⟩,⟨⟨Z406,(R Z1901 u103 103),Z3071,Z4142⟩,⟨(R u82 Z901 82),Z2170,Z3639,(R u82 Z901 82)⟩,⟨(R Z1230 u86 86),(R u48 (R (R Z2456 u44 44) u47 47) 48),Z3882,(R Z1230 u86 86)⟩,⟨Z1542,(R Z2752 u125 125),Z4016,Z1542⟩⟩,⟨⟨Z541,Z1955,(R Z3199 u61 61),Z541⟩,⟨Z965,(R Z2222 u123 123),Z3737,Z965⟩,⟨Z1343,(R u98 (R u82 Z2583 82) 98),(R Z3913 u8 8),Z1343⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z2805 u86 86),(R Z4035 u32 32),(R u98 (R u65 Z1692 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1770 u3 3),(R Z2911 u128 128),(R Z4071 u32 32)⟩,⟨Z651,Z2077,Z3317,Z651⟩,⟨Z1065,Z2313,Z3801,Z1065⟩,⟨Z1430,Z2665,(R Z3942 u14 14),Z1430⟩⟩,⟨⟨(R u65 Z239 65),Z1850,Z2968,Z4094⟩,⟨Z722,Z2117,Z3579,Z722⟩,⟨Z1182,Z2363,Z3858,Z1182⟩,⟨Z1490,(R (R Z2724 u55 55) u61 61),(R Z3987 u32 32),Z1490⟩⟩,⟨⟨(R u65 Z443 65),(R u34 Z1910 34),(R (R Z3094 u44 44) u59 59),Z4149⟩,⟨Z926,(R (R (R Z2196 u11 11) u47 47) u59 59),Z3680,Z926⟩,⟨Z1248,Z2512,Z3886,Z1248⟩,⟨(R (R Z1653 u80 80) u95 95),Z2757,(R Z4020 u23 23),(R (R Z1653 u80 80) u95 95)⟩⟩,⟨⟨Z548,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3222,Z548⟩,⟨(R u18 Z981 18),Z2258,Z3749,(R u18 Z981 18)⟩,⟨Z1369,Z2597,(R Z3917 u8 8),Z1369⟩,⟨(R u34 Z1723 34),(R u127 Z2843 127),Z4046,(R u34 Z1723 34)⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),(R Z1794 u103 103),(R (R Z2933 u59 59) u61 61),(R Z4075 u32 32)⟩,⟨Z664,Z2088,Z3335,Z664⟩,⟨(R Z1074 u86 86),(R Z2326 u125 125),Z3813,(R Z1074 u86 86)⟩,⟨Z1440,Z2680,(R Z3948 u14 14),Z1440⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u39 Z1866 39),Z2990,Z4100⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z2145 98),Z3596,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1215,Z2375,Z3866,Z1215⟩,⟨(R (R Z1499 u95 95) u125 125),Z2730,Z3998,(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1936 98),(R (R Z3118 u123 123) u128 128),Z4156⟩,⟨Z951,Z2203,Z3704,Z951⟩,⟨Z1280,Z2538,(R (R Z3900 u8 8) u23 23),Z1280⟩,⟨(R (R (R Z1657 u80 80) u95 95) u128 128),Z2778,(R Z4026 u23 23),(R (R (R Z1657 u80 80) u95 95) u128 128)⟩⟩,⟨⟨Z593,(R u48 (R u39 Z2016 39) 48),(R (R Z3226 u125 125) u128 128),Z593⟩,⟨(R u82 Z999 82),(R Z2270 u112 112),Z3762,(R u82 Z999 82)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2620 u55 55) u59 59),(R Z3923 u12 12),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u98 Z1735 98),Z2859,Z4052,(R u98 Z1735 98)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
