import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s2575694 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 103916399648939) (lf 16644907208) (lf 136351656640566)) (node (lf 100615582834835) (lf 12027736550504451858498) (lf 16980549875) (lf 138555109113976)) (node (lf 106113677861009) (lf 696403) (lf 3277107) (lf 106113677861009)) (node (lf 11289920815357025861650) (lf 68725718605909) (lf 11678187544) (lf 11289920815357025861650))) (node (node (lf 109961364447366) (lf 68723839311917) (lf 1071986469458493610) (lf 12885729344)) (node (lf 828746454143238280) (lf 7181393995) (lf 68727329366077) (lf 828746454143238280)) (node (lf 100067236438150) (lf 122609976631495) (lf 3211591) (lf 100067236438150)) (node (lf 1515669) (lf 995415378645057692) (lf 100066027552796) (lf 1515669))) (node (node (lf 936845489248239752) (lf 35738222010417) (lf 16040943847) (lf 16241942642)) (node (lf 120409073885339) (lf 14832771277) (lf 3187075) (lf 120409073885339)) (node (lf 129205167022219) (lf 991317) (lf 3309923) (lf 129205167022219)) (node (lf 101167352037526) (lf 133056612294850) (lf 12885426211) (lf 101167352037526))) (node (node (lf 7748434236364146507923) (lf 1630403) (lf 134156727894226) (lf 136354072559706)) (node (lf 270363) (lf 102157552558725185994768402) (lf 3309861) (lf 270363)) (node (lf 130853696299178) (lf 122610379350171) (lf 1179683) (lf 130853696299178)) (node (lf 106115288719513) (lf 1071984270166999238) (lf 1425509) (lf 106115288719513)))) (node (node (node (lf 1204363) (lf 103366643826858) (lf 58830516477995) (lf 117660227125306)) (node (lf 118209782161559) (lf 963880284776317062) (lf 2039929) (lf 118209782161559)) (node (lf 352291) (lf 958549) (lf 3277113) (lf 352291)) (node (lf 12550824083) (lf 8389369933) (lf 10201096216) (lf 12550824083))) (node (node (lf 11476885643) (lf 11658900736126696652828) (lf 8389501035) (lf 136352327729216)) (node (lf 1946378259) (lf 129206375243915) (lf 68727262249020) (lf 1946378259)) (node (lf 3825541159) (lf 999917328870719638) (lf 3195211) (lf 3825541159)) (node (lf 2007189) (lf 14967070935) (lf 13087506460) (lf 2007189))) (node (node (lf 3422740499) (lf 35738154827808) (lf 884840) (lf 16913031292)) (node (lf 981886983818403986) (lf 8707854109071898132620) (lf 3285391) (lf 981886983818403986)) (node (lf 1053944579064422538) (lf 991257) (lf 3342697) (lf 1053944579064422538)) (node (lf 35737953558553) (lf 958565) (lf 15435874339) (lf 35737953558553))) (node (node (lf 10537345173) (lf 11953940565911115726914) (lf 2007157) (lf 16241279077)) (node (lf 1318945) (lf 133605092925651) (lf 3260711) (lf 1318945)) (node (lf 4362477613) (lf 122610245001371) (lf 12886081600) (lf 4362477613)) (node (lf 16711688377) (lf 1071983720075411622) (lf 16644423800) (lf 16711688377)))) (node (node (node (lf 10134560903) (lf 1548349) (lf 58830449360938) (lf 128655343566906)) (node (lf 1253401) (lf 860233) (lf 66528238960696) (lf 1253401)) (node (lf 1368103) (lf 14295916693) (lf 3350935) (lf 1368103)) (node (lf 133603213631667) (lf 139103053766869) (lf 10201374744) (lf 133603213631667))) (node (node (lf 86321394720907) (lf 12685107357) (lf 8389501005) (lf 14630469699)) (node (lf 3959644179) (lf 1679437) (lf 139104597410012) (lf 3959644179)) (node (lf 7046897705) (lf 999917328870719638) (lf 3277139) (lf 7046897705)) (node (lf 30790016974886) (lf 1859683) (lf 126454307012636) (lf 30790016974886))) (node (node (lf 5570453523) (lf 106115490054320) (lf 1990771) (lf 128657222615126)) (node (lf 121506840682651) (lf 1728595) (lf 3178773) (lf 121506840682651)) (node (lf 4094042157) (lf 51133398278171) (lf 3178869) (lf 4094042157)) (node (lf 35737953443865) (lf 56631493189671) (lf 16912449571) (lf 35737953443865))) (node (node (lf 1677910035) (lf 1679561) (lf 68727597867093) (lf 133056342933606)) (node (lf 270361) (lf 120410953375891) (lf 3309867) (lf 270361)) (node (lf 12886352016) (lf 999920078253801626) (lf 1179749) (lf 12886352016)) (node (lf 33539064487979) (lf 7047274537) (lf 12214362166) (lf 33539064487979)))) (node (node (node (lf 891803995751907463) (lf 33539064438813) (lf 130307900137643) (lf 12885450816)) (node (lf 101715631349911) (lf 15638012041) (lf 136905574121656) (lf 101715631349911)) (node (lf 100617059360903) (lf 5839151175) (lf 3260741) (lf 100617059360903)) (node (lf 1548467) (lf 139103053766813) (lf 136349643374616) (lf 1548467))) (node (node (lf 97317584773257) (lf 16980123837) (lf 139104127639757) (lf 15436636262)) (node (lf 102814874558611) (lf 14027432139) (lf 1139544861982818492) (lf 102814874558611)) (node (lf 1342130966025822242) (lf 991319) (lf 3244381) (lf 1342130966025822242)) (node (lf 100617327796375) (lf 106994141370980030466244642) (lf 138548935098396) (lf 100617327796375))) (node (node (lf 14161207443) (lf 581699) (lf 63228495937586) (lf 14630559834)) (node (lf 8117414157133615939724) (lf 63228026216531) (lf 3178789) (lf 8117414157133615939724)) (node (lf 131403519221931) (lf 50583642390554) (lf 3187075) (lf 131403519221931)) (node (lf 11511308769138242289688) (lf 56631426072614) (lf 1425475) (lf 11511308769138242289688))) (node (node (lf 5838659603) (lf 1630279) (lf 139104933028083) (lf 136355146301546)) (node (lf 4362346521) (lf 8043744303020015894674) (lf 3244337) (lf 4362346521)) (node (lf 63225610002451) (lf 6241869909) (lf 16644178040) (lf 63225610002451)) (node (lf 32989308665898) (lf 8121032745) (lf 12214640694) (lf 32989308665898))))) (node (node (node (node (lf 1138823) (lf 103916399583387) (lf 1925227) (lf 138550679928886)) (node (lf 118207768879251) (lf 127008023060679) (lf 16443662549) (lf 118207768879251)) (node (lf 105563922071704) (lf 6241820755) (lf 3309875) (lf 105563922071704)) (node (lf 12550856883) (lf 68725718605853) (lf 100065759117336) (lf 12550856883))) (node (node (lf 10403029131) (lf 68723839311901) (lf 1062978719843958954) (lf 126456722931776)) (node (lf 828750302635278472) (lf 12175328519691929477186) (lf 68727329235005) (lf 828750302635278472)) (node (lf 126455515504774) (lf 122609976631447) (lf 3293511) (lf 126455515504774)) (node (lf 2007225) (lf 1135028616763703452) (lf 102265050841116) (lf 2007225))) (node (node (lf 936845490254913676) (lf 35738222010401) (lf 16040943791) (lf 16643981379)) (node (lf 120409073868947) (lf 15906513101) (lf 3195139) (lf 120409073868947)) (node (lf 102266259726474) (lf 696345) (lf 3342691) (lf 102266259726474)) (node (lf 100617260679318) (lf 827491) (lf 1597475) (lf 100617260679318))) (node (node (lf 1243039678521843730) (lf 1663171) (lf 134156727894194) (lf 138553095848026)) (node (lf 270359) (lf 102158438002440724053245970) (lf 3326245) (lf 270359)) (node (lf 130853696299174) (lf 121510733373595) (lf 1425552) (lf 130853696299174)) (node (lf 136902151184567) (lf 1071984270166999206) (lf 15436464230) (lf 136902151184567)))) (node (node (node (lf 1597579) (lf 103366643826842) (lf 59380809351242) (lf 119859250413626)) (node (lf 118209782145171) (lf 1035937878814244998) (lf 8121131113) (lf 118209782145171)) (node (lf 417827) (lf 7852499029) (lf 3178813) (lf 417827)) (node (lf 16308986035) (lf 6241755165) (lf 13087473688) (lf 16308986035))) (node (node (lf 13624369291) (lf 12953559227) (lf 7315742797) (lf 138551351017536)) (node (lf 3959660571) (lf 129207314768011) (lf 68727262117948) (lf 3959660571)) (node (lf 3825606697) (lf 122060220809366) (lf 3244363) (lf 3825606697)) (node (lf 1499191) (lf 14967062742) (lf 117658213859356) (lf 1499191))) (node (node (lf 5570224147) (lf 35737886392352) (lf 7248609328) (lf 119861129461846)) (node (lf 981886983818403978) (lf 614471) (lf 3293443) (lf 981886983818403978)) (node (lf 3288703019) (lf 12691900401952093700120) (lf 3178861) (lf 3288703019)) (node (lf 66524816023607) (lf 1892455) (lf 15704342563) (lf 66524816023607))) (node (node (lf 117108525703317) (lf 1646787) (lf 68727597867123) (lf 16643981413)) (node (lf 2214830105) (lf 118211795902611) (lf 3309863) (lf 2214830105)) (node (lf 4362477609) (lf 999920078253867210) (lf 1597584) (lf 4362477609)) (node (lf 16711622809) (lf 1908841) (lf 16912859260) (lf 16711622809)))) (node (node (node (lf 13355786375) (lf 35738222026797) (lf 131407546245347) (lf 133053390143546)) (node (lf 2066179465188917542920) (lf 14027399367) (lf 16712106216) (lf 2066179465188917542920)) (node (lf 56628540153895) (lf 16443482325) (lf 3178821) (lf 56628540153895)) (node (lf 133602945163411) (lf 121510733455517) (lf 126454038577176) (lf 133602945163411))) (node (node (lf 112710479126669) (lf 16980091067) (lf 8389500973) (lf 14631329882)) (node (lf 6107127827) (lf 6241755211) (lf 139104597409980) (lf 6107127827)) (node (lf 1400875) (lf 712789) (lf 3293523) (lf 1400875)) (node (lf 30790016974870) (lf 63229100089443) (lf 128653330300956) (lf 30790016974870))) (node (node (lf 10403094675) (lf 106115490054304) (lf 63779392733266) (lf 133055269191766)) (node (lf 6936696433977169445004) (lf 50033618231379) (lf 3162391) (lf 6936696433977169445004)) (node (lf 7315267629) (lf 51133398212635) (lf 3309941) (lf 7315267629)) (node (lf 66524816023593) (lf 57181517660230) (lf 12215238710) (lf 66524816023593))) (node (node (lf 3691192343) (lf 1745097) (lf 13724918087124272316500) (lf 136354877866086)) (node (lf 532513) (lf 133605092909203) (lf 3326251) (lf 532513)) (node (lf 1466419) (lf 990912328639266970) (lf 15436218470) (lf 1466419)) (node (lf 33539064487963) (lf 66527500755017) (lf 13087719478) (lf 33539064487963)))) (node (node (node (lf 84122371432583) (lf 68723570860077) (lf 129207851638955) (lf 13087801408)) (node (lf 101715094462601) (lf 1663051) (lf 16712007864) (lf 101715094462601)) (node (lf 127005875364007) (lf 5839151127) (lf 3293509) (lf 127005875364007)) (node (lf 1466517) (lf 139103053717661) (lf 138548666662936) (lf 1466517))) (node (node (lf 114910844559497) (lf 139101174472861) (lf 16913375466) (lf 15704342595)) (node (lf 120407060603027) (lf 14832738507) (lf 1958111) (lf 120407060603027)) (node (lf 102816082649227) (lf 712729) (lf 3342685) (lf 102816082649227)) (node (lf 828762948696850582) (lf 133606435250403) (lf 1425443) (lf 828762948696850582))) (node (node (lf 12013756563) (lf 614467) (lf 134706483716275) (lf 126458467762266)) (node (lf 8117414155484147122316) (lf 50033618214931) (lf 3195173) (lf 8117414155484147122316)) (node (lf 131403519221927) (lf 50033282596890) (lf 3219847) (lf 131403519221927)) (node (lf 12953526455) (lf 128108608643271) (lf 1597614) (lf 12953526455))) (node (node (lf 47832446984211) (lf 5839069255) (lf 136905641320661) (lf 138554169589866)) (node (lf 88521223381137) (lf 8929188018558074372242) (lf 3309873) (lf 88521223381137)) (node (lf 63225878437907) (lf 6241869901) (lf 16912613500) (lf 63225878437907)) (node (lf 32989308665882) (lf 108807751456828358694338600) (lf 126456051843126) (lf 32989308665882))))) (node (node (node (node (lf 1204359) (lf 102816351084699) (lf 59930565173323) (lf 105565599039546)) (node (lf 100615582834823) (lf 118210990497927) (lf 139104933028053) (lf 100615582834823)) (node (lf 105563922071696) (lf 7852433491) (lf 3326259) (lf 105563922071696)) (node (lf 12282388627) (lf 8389369941) (lf 102264782405656) (lf 12282388627))) (node (node (lf 11476770955) (lf 11658630518499585654812) (lf 1071985919098699946) (lf 128655746220096)) (node (lf 828750302635262088) (lf 129207314784459) (lf 68726792364093) (lf 828750302635262088)) (node (lf 126456052375686) (lf 118211661586583) (lf 3342663) (lf 126456052375686)) (node (lf 1548437) (lf 1135028616763637916) (lf 105563585773596) (lf 1548437))) (node (node (lf 936845490254913672) (lf 35738154893360) (lf 16040911023) (lf 16644595832)) (node (lf 120409073868939) (lf 15906611405) (lf 3227907) (lf 120409073868939)) (node (lf 128654538793098) (lf 991305) (lf 3211625) (lf 128654538793098)) (node (lf 1515577) (lf 860261) (lf 14362001443) (lf 1515577))) (node (node (lf 86321931657363) (lf 1728707) (lf 134156727763122) (lf 15435874405)) (node (lf 221207) (lf 102158438020455122562727954) (lf 3162407) (lf 221207)) (node (lf 130853629149350) (lf 122610245066955) (lf 12214992950) (lf 130853629149350)) (node (lf 136901614297241) (lf 8781695141208057757862) (lf 15704899690) (lf 136901614297241)))) (node (node (node (lf 1597587) (lf 103366643761306) (lf 59380809351210) (lf 12483076154)) (node (lf 118209782145159) (lf 1646665) (lf 8121131065) (lf 118209782145159)) (node (lf 811043) (lf 14832804051) (lf 3277117) (lf 811043)) (node (lf 16308920467) (lf 8389369885) (lf 117657945423896) (lf 16308920467))) (node (node (lf 13624500363) (lf 106115557187741) (lf 7315742765) (lf 14362001475)) (node (lf 6107144219) (lf 981896882577490058) (lf 68726725247036) (lf 6107144219)) (node (lf 3288670217) (lf 118211594469526) (lf 3342667) (lf 3288670217)) (node (lf 31339772796951) (lf 761889) (lf 119857237147676) (lf 31339772796951))) (node (node (lf 3422773267) (lf 106115557171377) (lf 884784) (lf 14362124374)) (node (lf 981886983751221386) (lf 606278) (lf 3326211) (lf 981886983751221386)) (node (lf 4094009387) (lf 1794139) (lf 3244397) (lf 4094009387)) (node (lf 66524279136297) (lf 57731273482311) (lf 16241279011) (lf 66524279136297))) (node (node (lf 14295441557) (lf 1679555) (lf 66528306159701) (lf 16912449637)) (node (lf 4362346525) (lf 133605361361107) (lf 3162411) (lf 4362346525)) (node (lf 1369129474381414440) (lf 8191345281055680184474) (lf 14362476630) (lf 1369129474381414440)) (node (lf 136902151184537) (lf 8121032807) (lf 102266795671606) (lf 136902151184537)))) (node (node (node (lf 11208417415) (lf 35738222026781) (lf 130307900334283) (lf 136351925076026)) (node (lf 84122774184073) (lf 15638012103) (lf 136905574121656) (lf 84122774184073)) (node (lf 1324087979945549858) (lf 1098999269653364884) (lf 3195205) (lf 1324087979945549858)) (node (lf 133603213598867) (lf 139103053766861) (lf 128653061865496) (lf 133603213598867))) (node (node (lf 112160656171146) (lf 139100906021021) (lf 68726792233005) (lf 1597541)) (node (lf 6107389979) (lf 7315497035) (lf 139104597278908) (lf 6107389979)) (node (lf 58827831877675) (lf 8120885333) (lf 3342675) (lf 58827831877675)) (node (lf 30790016876566) (lf 106993846205060452603936802) (lf 133051376877596) (lf 30790016876566))) (node (node (lf 10403111059) (lf 106115489988768) (lf 63779392733234) (lf 136353804124246)) (node (lf 8117288054694580748428) (lf 63227757764691) (lf 3211543) (lf 8117288054694580748428)) (node (lf 7315365933) (lf 50583642456138) (lf 3342709) (lf 7315365933)) (node (lf 66524816023577) (lf 57181517660198) (lf 12483674170) (lf 66524816023577))) (node (node (lf 5838675991) (lf 1745101) (lf 13724936101522781798484) (lf 138553901154406)) (node (lf 2214830105) (lf 133605361344659) (lf 3178801) (lf 2214830105)) (node (lf 32439284424723) (lf 999919527894007962) (lf 15704653930) (lf 32439284424723)) (node (lf 33539064422427) (lf 66527500754985) (lf 117659958689846) (lf 33539064422427)))) (node (node (node (lf 110511187435657) (lf 68723570860061) (lf 1071986469458690250) (lf 117660629778496)) (node (lf 720660063086346376) (lf 6107537483) (lf 2072701) (lf 720660063086346376)) (node (lf 127005338427527) (lf 5839052823) (lf 3342661) (lf 127005338427527)) (node (lf 2007219) (lf 139103053652125) (lf 10469269532) (lf 2007219))) (node (node (lf 792721505079361672) (lf 16980091037) (lf 15906717900) (lf 15705071722)) (node (lf 102814874558603) (lf 15906480331) (lf 1949918) (lf 102814874558603)) (node (lf 129205167055019) (lf 8120885321) (lf 3318163) (lf 129205167055019)) (node (lf 101167352135846) (lf 128658297348290) (lf 12214255651) (lf 101167352135846))) (node (node (lf 14161240211) (lf 680003) (lf 134706483585203) (lf 128657491050586)) (node (lf 8117414157133615890572) (lf 63227757748243) (lf 3227941) (lf 8117414157133615890572)) (node (lf 131403384971431) (lf 122610379350227) (lf 10201727000) (lf 131403384971431)) (node (lf 12416639129) (lf 128108608413863) (lf 14362722390) (lf 12416639129))) (node (node (lf 5838921751) (lf 6912811079) (lf 16712114419) (lf 136355683172466)) (node (lf 106113677893785) (lf 8929206032956583854226) (lf 3326257) (lf 106113677893785)) (node (lf 11289668611578869858322) (lf 8389369947) (lf 85772107743256) (lf 11289668611578869858322)) (node (lf 32989308600346) (lf 136904835915977) (lf 128655075131446) (lf 32989308600346))))) (node (node (node (node (lf 1597575) (lf 846779546229620890) (lf 59930565173291) (lf 13087752250)) (node (lf 118207768879239) (lf 127008023044231) (lf 16980582645) (lf 118207768879239)) (node (lf 319523) (lf 761941) (lf 3211577) (lf 319523)) (node (lf 16308953267) (lf 6241820701) (lf 105563317338136) (lf 16308953267))) (node (node (lf 13624254603) (lf 11658900734477227884572) (lf 1941613) (lf 133053792796736)) (node (lf 1269787) (lf 120410282221707) (lf 68727262249052) (lf 1269787)) (node (lf 3288670247) (lf 122060220809414) (lf 3162443) (lf 3288670247)) (node (lf 2007229) (lf 1135028616360984732) (lf 10469531676) (lf 2007229))) (node (node (lf 1204243) (lf 35738154893344) (lf 7315726385) (lf 16912449603)) (node (lf 981870491076804746) (lf 14832738445) (lf 3260675) (lf 981870491076804746)) (node (lf 128655344099466) (lf 598041) (lf 3309929) (lf 128655344099466)) (node (lf 35737953558569) (lf 893029) (lf 14630469667) (lf 35737953558569))) (node (node (lf 117108257235091) (lf 1859779) (lf 133605831098546) (lf 15704342629)) (node (lf 2147696662) (lf 120410953392339) (lf 3211559) (lf 2147696662)) (node (lf 1450033) (lf 122610245066907) (lf 12483428410) (lf 1450033)) (node (lf 12953526425) (lf 1071984270166769830) (lf 16241770610) (lf 12953526425)))) (node (node (node (lf 106662426919046) (lf 102816283967642) (lf 59380809154602) (lf 126456320278586)) (node (lf 819738705199775878) (lf 598087) (lf 8121032761) (lf 819738705199775878)) (node (lf 1315106069726691362) (lf 16443416787) (lf 3326269) (lf 1315106069726691362)) (node (lf 102816619585683) (lf 105181121517887267174711324) (lf 119856968712216) (lf 102816619585683))) (node (node (lf 909820593553113227) (lf 139101174472891) (lf 68726792478765) (lf 14362894422)) (node (lf 50031738724379) (lf 1053954476615417994) (lf 139104664527069) (lf 50031738724379)) (node (lf 7046832169) (lf 122060220711062) (lf 3162451) (lf 7046832169)) (node (lf 30239992635415) (lf 753696) (lf 10469810204) (lf 30239992635415))) (node (node (lf 5570256915) (lf 869298094524989600) (lf 852016) (lf 126458199326806)) (node (lf 1286173) (lf 14027423944) (lf 3350935) (lf 1286173)) (node (lf 7315234859) (lf 51133398278219) (lf 3285391) (lf 7315234859)) (node (lf 66524279136281) (lf 57731273482279) (lf 16643981347) (lf 66524279136281))) (node (node (lf 1237015) (lf 1745091) (lf 68727329415253) (lf 128658296356966)) (node (lf 270365) (lf 133605361377491) (lf 3244331) (lf 270365)) (node (lf 106114751783057) (lf 999920078253867162) (lf 14630912090) (lf 106114751783057)) (node (lf 1531963) (lf 7047274569) (lf 105565330604086) (lf 1531963)))) (node (node (node (lf 13355901063) (lf 68723839311931) (lf 130307900334251) (lf 138550948364346)) (node (lf 88520954929289) (lf 13490512009) (lf 16712106168) (lf 88520954929289)) (node (lf 1324114368224616482) (lf 1761367) (lf 3227973) (lf 1324114368224616482)) (node (lf 1515699) (lf 121510733389981) (lf 133051108442136) (lf 1515699))) (node (node (lf 114908697043081) (lf 12953559197) (lf 110016824868412175078228012) (lf 15435874371)) (node (lf 10404369013426366930962) (lf 7315628109) (lf 139104060407996) (lf 10404369013426366930962)) (node (lf 1342104577746755618) (lf 712777) (lf 3211609) (lf 1342104577746755618)) (node (lf 30239925518358) (lf 106994141352965631956762658) (lf 136349911810076) (lf 30239925518358))) (node (node (lf 12013723795) (lf 106115221553312) (lf 63779392602162) (lf 138552827412566)) (node (lf 8117414157133615939732) (lf 63228026200147) (lf 3244315) (lf 8117414157133615939732)) (node (lf 97318524510375) (lf 50583642456090) (lf 3252619) (lf 97318524510375)) (node (lf 11511308765289750265880) (lf 57181517430822) (lf 12886327360) (lf 11511308765289750265880))) (node (node (lf 3691175955) (lf 116561924391106) (lf 13724936103172250566740) (lf 133056611369066)) (node (lf 4362346525) (lf 8929206034056162730178) (lf 3211569) (lf 4362346525)) (node (lf 63225878470707) (lf 1810525) (lf 16241524850) (lf 63225878470707)) (node (lf 32439015923739) (lf 8121032777) (lf 119858981978166) (lf 32439015923739)))) (node (node (node (lf 109960827576454) (lf 35738221912093) (lf 1071986469458690218) (lf 119859653066816)) (node (lf 828750302635278484) (lf 7181279307) (lf 68727329366109) (lf 828750302635278484)) (node (lf 127005875298439) (lf 47834259308566) (lf 3162439) (lf 127005875298439)) (node (lf 1548473) (lf 1135028616763703500) (lf 11678220316) (lf 1548473))) (node (node (lf 936836693155217544) (lf 1581121) (lf 16913375436) (lf 16241279043)) (node (lf 120407060603019) (lf 13758980237) (lf 3162371) (lf 120407060603019)) (node (lf 129204361715851) (lf 8120885273) (lf 3162467) (lf 129204361715851)) (node (lf 101167352135830) (lf 133056343859394) (lf 12482723875) (lf 101167352135830))) (node (node (lf 14161436819) (lf 811075) (lf 133605898215603) (lf 133055537627226)) (node (lf 2214813719) (lf 63228026183699) (lf 3260709) (lf 2214813719)) (node (lf 96768768688294) (lf 122610379350219) (lf 10470162460) (lf 96768768688294)) (node (lf 16711622839) (lf 127008828350631) (lf 14631157850) (lf 16711622839))) (node (node (lf 10256777044238889312274) (lf 6912925767) (lf 139104664576213) (lf 138554706460786)) (node (lf 106113677893777) (lf 1744981) (lf 3162419) (lf 106113677893777)) (node (lf 11289920813158002606098) (lf 6241869853) (lf 10200834072) (lf 11289920813158002606098)) (node (lf 32438948806682) (lf 15638249672) (lf 133053121708086) (lf 32438948806682))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10da341c2ef064d 0xf1c224844f02a6 0x96412f83d28d0b 0x41c08683d48d0f) (w 0x1a2e1a485928d13 0x2d4073468d87da 0x198430a80f30d1f 0x1a2e34586728d23)) (q (w 0x183a349c3bb07c1 0x138234ac65b016a 0x9a4087851b0a7a 0x1a660e281be8d2f) (w 0x10dc28b85570a99 0x4f40b2443784d2 0x21408c81c08a9b 0x91c10a85ac8d37))) (q (q (w 0x1a7e03781be8d3b 0x113a350c087065d 0x3a351c24b091e 0x156427f46a5832a) (w 0x13fe087817f09b2 0x912353c1cb0361 0xa4c19746a9842e 0x18ac11686168d57)) (q (w 0x8ec11a86048d5b 0x18bc00746ad8d5a 0x2ec05f800e8d5f 0x3a358c6070c16) (w 0x2e405e86b38c66 0x3a358c6b10182 0x186c00746b58c92 0x1ae6303800e8d6f)))) (q (q (q (w 0x32606580090191 0x32e131826506d5 0x3a35dc17303f5 0x72c32a46bd8be6) (w 0x70a35fc61d0bea 0xe5413b46c18236 0x17d419c8600872b 0x141c2ad84da8d87)) (q (w 0x7940df46c5821e 0x60426485008d8f 0x144c13444c989be 0x43c26784e28d93) (w 0x138e09d8164899f 0x125a365c479092d 0x8bc10546cd88fa 0x82c01482088d9f))) (q (q (w 0x98413283308da3 0x1b4e09e84208663 0x107a36ac47908c5 0x46c0b146d78776) (w 0x1b6e23c84928db3 0x6f236ec1a7092d 0x1b860ad86df8332 0x59236fc11b0dbd)) (q (w 0x8542dc46e38236 0x99c1f446e5842e 0xfb41eb46e784c2 0x19ac36281d68dd3) (w 0x138e25d84e28dd7 0x3a376c5db001d 0x4ec0b046ef8662 0x1bce175832a8de3))))) (q (q (q (q (w 0x1bd630780ab0b61 0x1bde11581830411 0x1be6040818f037d 0x1bee2ee83390bd1) (w 0xf237ec16702c5 0x67c10546ff804a 0x156425f4701832e 0x43c00084d90e07)) (q (w 0x19e40e586248e0b 0x130425f80008e0f 0x13062358456897f 0x1c260e481cb0b31) (w 0x1c2e2e981cb0bad 0x1092386c46b0955 0x92a387c0290056 0x11a425847118396))) (q (q (w 0x1c5609981648e27 0x1c5e23482110969 0x1c6630d81cb0c89 0x1c4a1c8c3910729) (w 0xdba1cac453084e 0x69c25847138186 0x8e425a471b896e 0x1c7e0bb81fa8e3b)) (q (w 0x1c86131826506e9 0x144c297c5590a5d 0x1c962ac85268e47 0x12b2393c22f0969) (w 0x73c31447298852 0x1cb617783748e57 0x1692397c4290899 0xa40b04731843a)))) (q (q (q (w 0x1cd602a832a8e67 0x189239bc1730385 0x68c24d47398842 0xecc312473b8926) (w 0xe54205473d8c46 0xfac2348492872b 0x1d061f5849a8e7f 0x5923a1c3ff0925)) (q (w 0x162c0074745827e 0x1d260b382568e8f 0x1d2e12b819f04a9 0x9a400087030a25) (w 0x65c0cc82528e07 0x111422183bc8e9b 0x5d60ba87048e9f 0x83a3a8c1910385))) (q (q (w 0x84425b47538322 0xe8c13a83a48eab 0x82c0cf81be8747 0xbbc19543a58322) (w 0x1d6618984608eaf 0x43a3adc4b50bd5 0x110436b44c98992 0xdd415d836e8daf)) (q (w 0x1d7e03a80e68ebb 0xefa3b0c19108cd 0x6140df43df87be 0x1d961be83548ec7) (w 0xaba3b3c29d0e05 0x1da61b7836b0056 0x11623b5c223048d 0xc523b6c41103ee)))))) (q (q (q (q (q (w 0x10a42054325864a 0x1dc607e82528edf 0xb4e16d82d30e05 0xf641e983f10229) (w 0xa8405683588ee7 0x6740d382088eeb 0x1de605580e68eef 0x118a3bdc37d06b1)) (q (w 0xfbc224477d8322 0x11840ce84668eff 0x1e0e24184608f03 0x1bc19647858776) (w 0x1e261a485808f0f 0x1e2e1298239087d 0x6ca3c6c48308c9 0x1e2c385878d02e6))) (q (q (w 0xcb404b85d304ea 0x1e1414587870f12 0x119204bc3ab0bb6 0x1e260d1870b832e) (w 0x23c196833f0bb9 0x167a3c5c5810012 0x3a407780a500d6 0x167c05680e68f1b)) (q (w 0x1b405280fb0f1f 0xb3c01f478d8f1a 0x3cc3c782750062 0x1e3404c81e70bae) (w 0x26c04b40998ac6 0x1e14145878b065a 0xcb43c380990bb6 0x1e1414585df0f16)))) (q (q (q (w 0x125a04bc3ab0bb6 0x26623d8465032e 0x17a404b83a90df5 0x83c2ea40978132) (w 0x1e2e04c86fa8137 0x1d4a017c031005d 0x1e1c07341418282 0x5042ea80b50f1b)) (q (w 0xcb20a0c3a90bbe 0x1e3e07885810112 0x25c2ed828b0282 0x1e3c053878c8283) (w 0x1e142ed828b0282 0xd341d54097812e 0x1e16077859e8283 0x94a04bc0970f15))) (q (q (w 0x3c42c0478b8476 0x119c20b820e8f1b 0x20c19644178d4a 0x175405384168f1f) (w 0x1604078868f01ce 0xa2c2ef87870f1e 0x176c04b800f0752 0x50a20bc0990df6)) (q (w 0x12ec23384250d4a 0x1e3c1dd84168f1f 0x1e0a04bc5db012e 0x167a04bc097082a) (w 0xdfc2f58415846a 0x105e1be875b06fa 0x11fc2f5837d094d 0xddc20b475b88d2))))) (q (q (q (q (w 0x1e3e1168770882f 0x11940cb806d0141 0x21c19680130eb6 0xea42ef83490b02) (w 0x9a2036c097084e 0x61c23240978a3a 0x17a403686fa8eb7 0xfb41e9406d8132)) (q (w 0x1e4e20984bc8f23 0x79c12b479588c2 0xc9c00b832a8f2f 0x1e0e22d8782802f) (w 0x1b43c1879308cd 0x125a036c06d0f2a 0x8140a1478383ca 0x5c14583268f27))) (q (q (w 0x1e6623484a68f2b 0x11223cdc5eb08c2 0x1e763a185e907da 0xdf42f1879b08b6) (w 0x9dc21c84270bd6 0x11923cdc5db00da 0x109c1be879b0f32 0x1b413b84390bd6)) (q (w 0xa43c947998bb6 0x1d0a3c9c467084a 0x11f4232479b88b6 0xec43c885e90f36) (w 0xea42ee827f0f26 0x177c1b583730976 0x178c16282bd0f32 0x1b62ed806d04ee)))) (q (q (q (w 0x1b43c9c3bb0f01 0x118c22e874280db 0x1b423e84bd0826 0x1e6621384488827) (w 0x178c20985e907da 0x1e6e23e87428827 0x1e723cfc07d01cd 0x17ac1be84a708d2)) (q (w 0xba42ef82770872 0x1b421385db0752 0x1bea209c4130bc6 0x175a209c4130f36) (w 0x1e7607480f304aa 0x6fa3d0c1e9092d 0x110425e47a380b2 0x10923d3c4130f4b))) (q (q (w 0x145c13441438286 0x1ea60cb84628a2f 0x104c1dd847d0d9a 0x1eb620083e08f57) (w 0x1b43d383210df5 0xeec22087ab0f5a 0x69c105406d8826 0x1e9e09083e88827)) (q (w 0x1e323d5c5db0f29 0x1ebe2ed800f0106 0x175c0f686dd0ee1 0x3bc07985810b3e) (w 0xdf43d8c3af01e2 0x17ac23c87428f67 0x1eac1d485df0f66 0x1d9c03d831e8f6b))))))) (q (q (q (q (q (q (w 0xb3419b833305a6 0x17842dd85d904fe 0x178c2ed82770562 0xfa03dc5dd0ba6) (w 0x3bc1d747b78036 0xe5c3ddc59f0f73 0x177c152836b06ee 0x1ed42ed827700f6)) (q (w 0x13ac1dc877280f7 0x9a428d853d0a82 0x16ec2ec83370666 0x100c228827f0bc2) (w 0x17742ed82770562 0x1ec0d585e30f6a 0x1dce23484aa80f7 0xd623adc47d0eb5))) (q (q (w 0x1ed40a047bd816a 0x149c151407b80f6 0x9a42898559059a 0x176419b83330283) (w 0x178c13f84030bc2 0x176c13b82b100f6 0x9a203dc7b50bba 0xec423045138a36)) (q (w 0xfb413f83d28a4f 0x1e041d885e30bd2 0x1ed63d585dd00f6 0x5b23d5c7ab0df5) (w 0xf540798433024e 0x1efe1d78449089e 0x9a428d853d09f6 0x1e041d883450682)))) (q (q (q (w 0xfb42f085d906fa 0x54c21b44fb8bd2 0x113c1a283410f83 0xfb42f085d90892) (w 0x100c2f182b10f87 0xac41d485df09f6 0xf4a27dc5e30bd2 0x146c29e85410772)) (q (w 0x9fc19e833504d2 0x11442f085bb0bb2 0x17a41f682b10806 0x1ed427d85dd0bc6) (w 0x1ee2ed827700f6 0x2d405684150ba9 0xcf63918268866b 0x6ca04cc09900f5))) (q (q (w 0x2643d5441580fa 0x146e3c885e289f7 0xab218ac06b0629 0x1c8e20f841d005a) (w 0xddc1be84b10bd5 0x1ed604c86fa8f57 0x112428e843104d1 0x1efc14784fd0a22)) (q (w 0x17842ec837d0a36 0x1eea27ec5e307da 0x12c41cd851b86ee 0x147617f84fd0bd6) (w 0x17a23ddc37d075d 0x13f42f5451d8a3a 0x1c8c1d8851d08fe 0x12ec3da83a90bbe))))) (q (q (q (q (w 0xbfc04c85e909f6 0x1b42ed807b04ea 0x266116820a80f7 0x3a23fc27f0599) (w 0x1e4c03d405780ae 0x13ee08883d480f7 0x13f60df80150379 0xefa28ec1e3092d)) (q (w 0x9841ef43bf84ce 0xbe613282f887bf 0xbf2144c2610511 0x98c15642fd84ca) (w 0xbde13282f6855b 0xa2a17dc26505f5 0x98c157428b84c2 0x1cb61d4872c855f))) (q (q (w 0x11d209cc1090271 0x96414044758792 0xa8e12d82a28503 0x11da1fdc3c507f5) (w 0xf2423944778792 0x606085818088e7 0x5f20bfc10b02fd 0x41c08a417d8216)) (q (w 0xb9612e82e4822b 0xb8a170c25d05c1 0x42409b42e384ba 0x45e0838116826f) (w 0xed21dbc10d076d 0x4341dc43b5821a 0x1bce04186f28773 0x1b7a27fc10b09fd)))) (q (q (q (w 0x173c37546df849a 0x1d9e12d87668dd7 0x2169c25d05a5 0x133400044cb8996) (w 0x130e2618000899b 0x2262c4c50001 0x13640874001898e 0x136626d810e898f)) (q (w 0x43a26dc4dd021d 0x138408744dd89be 0x137e28a8268821f 0x14fa134c51904d1) (w 0x156428f44e18ab2 0x134e2ac84d28a2b 0x13b2272c55909c9 0x156c29444ed8ab2))) (q (q (w 0x130e2ad84c28a33 0x137a26cc55b09b1 0x155c26244df8ab6 0x136e2ab84da898b) (w 0x13a228bc5570a2d 0x153c00044e98a9e 0x13762a784dc8003 0x148a134c54f04d1)) (q (w 0x14f4299451f8a7a 0x132e29e84ca8a47 0x13ca289c53d0a25 0x144428244f38a22) (w 0x143e288850e8a0b 0xeda266c5110999 0x97c1da43b784be 0xee612f83b8876b)))))) (q (q (q (q (q (w 0xed21dbc3c3076d 0xf0c1dc43b58786 0xef613383bc8773 0x3a288c267001d) (w 0x18d400745298b86 0x14f622187448a67 0x3a29fc639001d 0x16a4007454f8c82)) (q (w 0x1566322800e8aaf 0x3a2adc63d001d 0x93437046358ad6 0xd6c072831e849b) (w 0x1ed6150847e8dc3 0x112c25482410921 0x1f1610a82468f7f 0x118a3e3c2a106a9))) (q (q (w 0x1a5a3e4c2f900be 0x31a3e5c3f307ea 0x140a3e6c20b0052 0x2b43cf45038996) (w 0x1d6618687588f9f 0x1f46231830f08cd 0x13323e9c76f0bc9 0x88426747d580f2)) (q (w 0x1f6613d87028faf 0x702293c2d10a4d 0x133429a47db823e 0x1f7e0f382528fbb) (w 0x1a623f0c2d108c9 0x8bc25b469982e6 0x1f9606085d48fc7 0x1d9a3f3c2d106dd)))) (q (q (q (w 0x71412947e985be 0x1fb603780e68fd7 0x1a7a3f7c2350969 0x11a4229469f82e6) (w 0x1fce28985468fe3 0x1bb23fac0790ecd 0x1fde195801700aa 0x1fe61b5836f0056)) (q (w 0x8dc12947fb85ce 0x10cc21886968ffb 0x200621484488fff 0x12c2401c19f0969) (w 0xa6c1b54805887a 0xc7c16682d1100f 0x202e168832a9013 0x922406c469092d))) (q (q (w 0x78c24d480f842e 0x204e29082809023 0x1eaa19ac33506b1 0xcf417147ab8902) (w 0x20561bb871a867b 0x7f2140c2810599 0x43c2ea82110296 0x17842348417096a)) (q (w 0x114a20bc3770b76 0xd4c1da8417069e 0x14842a082810542 0xfe41fb84df0a26) (w 0x1784224844d07da 0x109c1bc837b0bb2 0x17a419c85e9102a 0xb7c2668524882f))))) (q (q (q (q (w 0xa843e388158502 0x205640a8354902f 0x15041da87e908a5 0x205c40a829d0a26) (w 0x1784224848b07da 0xce41a285bb0bb2 0xe7413b48158682 0x8ec25b88178736)) (q (w 0x3bc079859f0bae 0x205421388198bb6 0x8e412a481b875e 0x113c07981670bae) (w 0x206a40ec3ed075e 0x105e2f485df082e 0xa841ac80e1075d 0x207e03685e51037))) (q (q (w 0xd5240cc819075d 0x1104168841d0536 0x20621aac07b0776 0x105c2f385df103e) (w 0xf3422448198bd6 0x102c14082cd1043 0x109c03685e50542 0x1eac411c339068a)) (q (w 0xdec26f85210bce 0xd141a085d90bc2 0x177c2f484171032 0x204c16644178bd6) (w 0x91a3d5c34509be 0x11ac253481381f2 0x109c03685e71033 0x113c0958490904b)))) (q (q (q (w 0x144c087882787f2 0xd0425384330862 0x43a414c46b068a 0xf54219882b824e) (w 0xfb41dc8449089e 0xd5428985e30a82 0x1d941a28341053a 0x179c03d82d1104a)) (q (w 0x17642dd837d1052 0x1eb21aac5e50bc2 0xd542f443218642 0x209621484a686ab) (w 0x1a5a416c37d1051 0x11341fc83f702d2 0x20be1bc837b0892 0x17a4416834d082d))) (q (q (w 0x20c62f085d90b76 0x167c2c080fb0ac5 0x3a41d7837f0692 0x8ec0f387709067) (w 0x1c6c1d080f30bae 0x9cc13885eb069a 0x109c2f483490b02 0x17842ec85bb105a)) (q (w 0x17a440a83af1062 0x175c11d82548ee3 0x109c226882f02ce 0x167c1bb88330e36) (w 0x20b42f5877106fe 0x17842ec85bb0bd2 0xf54415844e8ee3 0xc9c02c82fc902b)))))))) (q (q (q (q (q (q (q (w 0x674105482d865e 0x20c614183e0905f 0xfb42f183bb0882 0x206c2f2844907d6) (w 0x207e213881f106b 0x1f0c3ce829d0669 0x178c1f6844f02ce 0x206c2f285eb0776)) (q (w 0x20742f14335875e 0xcd439184410f3b 0x20cc2f2841704e2 0x207c1a685db1036) (w 0x1dc42f386fb0bd6 0xfb440a43358bd2 0x105e2dd85e10bc6 0x105c1dd84410e45))) (q (q (w 0x10c428985410772 0x9c441a84270866 0x176c40d85e506aa 0xd141a685d90bc2) (w 0x1dc42f386fb0682 0x1a8219ac3350bd2 0x11043494355850e 0x1eac14182a10bca)) (q (w 0x11241f583ed0bc6 0x137c29083391046 0xdec2ec85e1068a 0x107220bc42706f2) (w 0x1a4e22085218776 0xddc20b823d096d 0xdf42f5837f0b3e 0x17a43b885e70df6)))) (q (q (q (w 0x2241974335866a 0x1dc62408462882f 0xb923e1c2b30599 0xaf415747dd8fba) (w 0x9dc176807a902b 0x3fc12a42ed8bb6 0x20760a5810e9037 0x175c40fc23904a5)) (q (w 0x1602411c0e901ee 0x3d441185d703ce 0x8f425a40f581ee 0x145c29c838e9047) (w 0x114c02882e08a73 0xaac3fb483388aa 0x1fde1d4836b06de 0x1bb241ac3a90979))) (q (q (w 0xdac1b882f1017e 0xa8c16648378752 0x1ebc043878c9073 0x1bb414186a08f1b) (w 0x176c15282ab04ee 0xd5441b47af8752 0x17842f187ab0536 0xd041d483170bb2)) (q (w 0xd561bb83490b02 0x1fdc35082f10dd9 0x20da41dc2ab0752 0x9e4197883b010e) (w 0xd541d985e51072 0x178428b852b0752 0x16041a283410bb2 0xe242ef83770692))))) (q (q (q (q (w 0x14bc419838d0b3e 0x17841c4846b0d92 0xd041a283170bb2 0x1eac29582a286ab) (w 0x20f61a083450a2e 0x167c13c86a1106d 0x1ebc41e838b0f86 0x178420187f705e2)) (q (w 0xd242c083170bb2 0x177c1d485e30ff6 0x10240ff47fb86ee 0x1754266817b08b2) (w 0xcbc14386ed018a 0xb4417880a70fda 0x1eac14d836b06e2 0x16ec2ec85e1012e))) (q (q (w 0xd141d4831706ee 0x10262f183ad0682 0x103c1fc851f1039 0xacc224844d0502) (w 0x1fec2f28409056e 0xd1418b85bb0bc2 0xcd42ef86fb0bd2 0x113c15b87c08813)) (q (w 0x1eae1f6851f8892 0x17a42ec85e10806 0xf4c13c832e8f83 0xadc159840a8ff7) (w 0x113c216882a903b 0x20cc24583d50892 0x207428986c90a5e 0x10243e085e50766)))) (q (q (q (w 0x16ec2ec85e106aa 0xd1419a86fb062e 0x1fe21aac5e90682 0x179a204c3a905de) (w 0xddc37d840906aa 0x15221aac3350bbe 0xa941764409899e 0x15261cc878485db)) (q (w 0xc9c3fb82830721 0x20c23c2c3a90bb6 0x10e4224827707d6 0x10e6220841d084e) (w 0x112421385490e35 0x10e41d884530916 0xb4417882e70f5e 0xd242c085db0f0a))) (q (q (w 0x1e7437d85e70bd2 0x17642f088290bd6 0x17a419a85df0b76 0x179c1aa83af01d2) (w 0x152623588248873 0xa0c1668391100d 0x1e161d4832704f2 0x8bc1cc803101b1)) (q (w 0x175c2cf8563018a 0x5dc07980ef0baa 0x3a4044878d0ba6 0x20dc07a859e8bab) (w 0xa0c16683910536 0x3d62ed8279050e 0x174c0d9848d08ad 0xcbc03780890baa)))))) (q (q (q (q (q (w 0x176c3c282d101ea 0xcd42ef86fb0752 0x17ac1d783490b02 0x179c21c85e50a92) (w 0x17ac3ce85e906aa 0x179c21c85e50a92 0xd541d780e90bd2 0x10e605f872c81eb)) (q (w 0xb34077829b0b3e 0xcac193878d04f2 0xd541d780f505de 0xcd42ef86fb0752) (w 0x1b4138843e81eb 0xf8a036c4410a42 0x83219ac3e9052a 0x3041054355845e))) (q (q (w 0x148415d87228bab 0x66410645218776 0x2f410645e9841e 0xdc402e82fa8df7) (w 0x1e1624684aa8e47 0x9123cec169021d 0x11c43ff81d302d6 0x292238c4ad0956)) (q (w 0x11223d7c253034a 0xa0c41647c18862 0xa6c1b847f784e6 0x201e15783708ff3) (w 0x1da417d800900ba 0x20ae0c881bc9053 0x20de226812f07f5 0xe5e1cb839304ed)))) (q (q (q (w 0x20f60e284690929 0x20fe26d84ef0271 0xcdc13f82b30281 0x1eba420c30708fe) (w 0xfea3d7c01d03da 0xa441c283890fe6 0x112422683af025e 0x210e1c683ae8fe7)) (q (w 0xdc4168829b0729 0x65c0e0439586de 0x1602423c1c3108b 0x71424b484983da) (w 0x714125484b848e 0x213e1bb83ae909b 0x116408f81790ba5 0xed402382dd0dda))) (q (q (w 0x47e36484e1097e 0x214616e8079063d 0x20240718841075d 0x12fa404c40304fe) (w 0x174c364845702f2 0xebc0468343093e 0xb44178878d0dda 0x20ec193832f0b02)) (q (w 0x114a420c27904fa 0x1c941da88390632 0xcdc24f86c909c2 0x1fcc21883af0666) (w 0xff4418431981e6 0x9dc17f811e9063 0xfa41f583fd0f82 0x17642f085db07c2))))) (q (q (q (q (w 0x26a08fc3cb0b76 0xb7422c817302f6 0x10c441b87c08137 0x132c25f85470d92) (w 0x47c1d8841b0136 0xaac166827904f6 0x178414d8369054a 0x100c24485bb0bb2)) (q (w 0xea42ee84410796 0x7a407487488137 0x107421387f3089a 0x47e24485d90bc2) (w 0x39c24f831b08a5 0x212412b427b875e 0x59c13d80e901e2 0x1e7a13dc449089e))) (q (q (w 0x7b42e9858101e2 0x9ec1f5849b03c6 0x114c0f4880c84f7 0x9ec053837305a2) (w 0xccc04d811f0762 0x17642f083190bae 0xf2c2f584030912 0xea42ee844101ea)) (q (w 0x26e2f385df0f4a 0x202208fc19d0929 0x9ee2ef85d90bc2 0xa6c15588410599) (w 0xa962dd85d90bc2 0x12942cf81fd0fc9 0x95a17fc0a7071a 0x16042eb831983da)))) (q (q (q (w 0xebc07480f101e6 0xdc4211813305fe 0x1f042138167054a 0x1cec1f58449089e) (w 0x177407a85e70bd6 0x178c1df85df04f6 0xac441c427b8136 0x1074262852b087e)) (q (w 0x9fc428847f0536 0x9ec25d83a90bba 0x176404d85e3077e 0x177c20185e70b76) (w 0x9ee1fe873a8137 0x16042eb87af072d 0x3c4079859f0ac6 0x176c1d780e901de))) (q (q (w 0x177c04d837701ea 0xa96391836a8137 0x147c1f584870925 0x17841d78307066e) (w 0x94a17fc49d0bb2 0x16042eb823b03da 0x3bc07880f30b3e 0x177417f849581d2)) (q (w 0x3d420187a50752 0xf343f88492893f 0xebc1a1851f07d6 0xcbc2c082d10f1a) (w 0x9e413e883b064e 0x178414d82ab059a 0x1dfa1e6c4030bb2 0x145c2a582910d0a))))))) (q (q (q (q (q (q (w 0x1f0c41c852b0e4a 0x1bc183832f04f2 0x29c24a80e7075e 0x20242ee83cd06e2) (w 0x127420185d90bc2 0x126a1e6c0f50bbe 0x175c1f584a583da 0x3c407984490b02)) (q (w 0x107417f84270a3f 0xea42ee847f0536 0x177c20183cd0976 0x127c2f183bf01ea) (w 0xbfe04d85df0bce 0xbfc1e6c3990a35 0x1fca04dc5df0136 0x12242ec85e10a3e))) (q (q (w 0x85c12342ff8796 0xcbc1ee81c0893f 0x3d417f85ea8a37 0xbfe2f285eb0852) (w 0x147e2dd85e1099d 0x25c1c2846f094d 0x11340a583f10a3e 0xa7c3bf840d0892)) (q (w 0x17642f087d30852 0xbfc2f185e50766 0x26c17fc5e70bd6 0x109c24384b08a3f) (w 0x151e39d83eb0892 0x12da28fc51f01ea 0xf3417f454b8476 0x26e2ef809b0a3e)))) (q (q (q (w 0xbfe24382330969 0x14b2152c29b0549 0x9fc4288839099a 0x131c2768136879b) (w 0x158e3d985ea8a3f 0x125a2ddc0f50136 0xb4419645d383be 0x8c40c1820a8bb7)) (q (w 0x1c8e05380e68d0b 0xdfc2cf84871045 0x12541d7459f86ee 0x3d404d85bb0b3e) (w 0x125640085e48137 0xb5c3f4459f87d6 0x1ec14a832685af 0x16ee23e85d280f7))) (q (q (w 0x1ee17783a900f5 0x1b61fe82ed00d9 0x39a176c2f508cd 0xaf41b545e580e6) (w 0x2143ed4725858a 0x1e361f588008e93 0x82a2cfc59f0bd5 0x62c23247af8322)) (q (w 0x200a3e9c47d0f67 0x158c07a47db86ee 0x124e23e84928ac7 0x177c249807b0b3d) (w 0x1ee07a809b0ac6 0x20e413f806d0bc5 0xccc19b85170a56 0x17642f084030f82))))) (q (q (q (q (w 0x158c2ef85eb01ea 0xfac03d85dd0136 0x124c2f583eb092a 0x133a036c0f50136) (w 0x1ec407a407b82a2 0x12560cf84b28927 0x11e424b87db0925 0x1b607a809b00da)) (q (w 0x13da04dc7c908c1 0x12143a140f589b2 0x11dc229448584e6 0x13de0e284988927) (w 0x12e2209c19d0825 0x19c0304517833a 0x5a40b584ce80cf 0xfd408983d48a57))) (q (q (w 0xfac0b3844a87eb 0x3fc129456384a2 0x144c2a984728b3f 0xcaa2f0c3090bb3) (w 0x129a2f1c2f30116 0x1f434745e18bc2 0x1ec60c684648bd7 0x82a3e4c3ed089d)) (q (w 0x121c24b46a58d4a 0x1f9624384b48fb7 0x11fa3f4c4810969 0x2bc1ab47f38536) (w 0x20261f5844e815f 0xdfc30182350b41 0x4ec106483786fa 0x21060ea86009077)))) (q (q (q (w 0x1092424c13d041d 0x87425648538776 0x215e099816090ab 0xfe43ff485983fa) (w 0x2c426643f787ee 0x217605984ca90b7 0x83242fc2150491 0x8d425b48618182)) (q (w 0x219609e820c90c7 0xf7a433c1990969 0x62c10443df88a2 0x107c15e82ac90d3) (w 0x8dc3ef486b884a 0x21be0ca820a90db 0x14e06c805301b9 0x21c60c5847d08c5))) (q (q (w 0x1dba439c48b094d 0x16c10445278a4e 0x1541ba405b841a 0x21de1ff873a90eb) (w 0x119a43cc2f10655 0xbbc3c0487b85de 0x21fe09d85e890fb 0x27a440c11b0381)) (q (w 0xa0c13b488380ca 0x48e09188468507 0xcba442c1770361 0x11ac2484887852a) (w 0x1cde08887369113 0x197a445c4290951 0xaf4212488d8766 0x4f4036488f883e)))))) (q (q (q (q (q (w 0x224e221806c9123 0x3c42c74895897a 0x223c21f841e912f 0x223e10b81f8887f) (w 0x226609b84cb09e1 0x226e2bb816f0c4d 0x227608c80850385 0xa2244fc1a308c5)) (q (w 0x9fc30e4289866a 0x67c10448a18c46 0x229618682f89147 0x12cc453c2c50879) (w 0x65c45148a9896a 0xdf41bf85b89147 0x22b63a784629157 0x22be2db83490af9))) (q (q (w 0x22c633083490b1d 0xb32459c37f0b45 0xbcc19548b58542 0xdd43ae82ae916f) (w 0x22ee08c81c29173 0x198a435c44310d5 0x22f645585ad071a 0x17ea45fc46b0ced)) (q (w 0x8ac12948c18766 0xb4e14e82d29187 0x12d4259813d114d 0x231e0d188a3118b) (w 0x592464c2330411 0x4f443548cb823a 0x1536221854c90d7 0x1532466c13d0849)))) (q (q (q (w 0x11a43f048cf802a 0x8ac46382528fc3 0x234e08e816291a3 0xdc246ac01502c5) (w 0x236615588d7817e 0x69c3bb80290415 0xfb422548db833a 0x237e00e809c91bb)) (q (w 0x942470c23510c1 0xa841ac48e3845e 0x20b4002828a91cb 0xddc25b48e785fa) (w 0x23ae2aa847491d3 0x3e607c81c90495 0x12f2476c3b307b1 0x1662126c253049a))) (q (q (w 0x1632477c3390676 0x23be47786550692 0x6f2478c2a10cf5 0x1bbc35748f3833a) (w 0x1b8e22286e28ddf 0xcaa47ac15b0979 0x111425e48f780ba 0x12f40ad825091f3)) (q (w 0xc9c14a879482b7 0x23f619d859491f7 0x57a47fc33b0b2d 0x110c25e49018266) (w 0x241609f81609207 0x15a2f2c0eb0bc9 0x241e105820d0276 0x24260f6822d04a5))))) (q (q (q (q (w 0x922485c0690149 0xf02486c21501ee 0x99c3a743c184ce 0x1a0e1d486828e9f) (w 0x15a2369c4430da5 0x3f4436490f81e6 0x242607e890890db 0xcaa45dc08d1175)) (q (w 0x110c48249118976 0x1da60658768920b 0x176219ec25d0679 0x42444c45d98792) (w 0x1ffe1e387fe9133 0x1f2a1fbc3c507ed 0x32c41447cb878a 0x107c01682ac9053))) (q (q (w 0x110429042ad883a 0x148607785b8883f 0xf52489c119108d 0x8e412849158766) (w 0x94248cc1db122f 0x9fc33a491b83b6 0x247e145832e923b 0xcd61f183350801)) (q (w 0x248633a83ed0d01 0xf02204c40907f5 0xfb433e4923830e 0xfb433c49258ce2) (w 0xa241f449278cde 0xa6c15087388513 0x24a6150835a8e73 0x24ae329846b0cad)))) (q (q (q (w 0x82a496c2a10821 0x154105492f8172 0x24ce04481be9263 0x114a49ac191113d) (w 0xe0c330493785b2 0x137428643838b6e 0x83401580c689bb 0xfb4248450d80b6)) (q (w 0x3d607a816c9273 0x5a49dc2ef08c1 0x2a4266493d85de 0x25060608370927f) (w 0x83a4a1c4691275 0x64410449458306 0x540c181be928f 0x252e29580969293))) (q (q (w 0xef43a7828707cd 0xd8e1b1850c929b 0xdd2286c4430849 0x22c0df494f8536) (w 0x254e08d81bc92a3 0x1f861ab87e10955 0x82a4aac1770365 0xb439649578466)) (q (w 0x6140de49598052 0x257605585ac92b7 0x25724afc3b30cb5 0x8bc104495d816a) (w 0x258e11784b292c3 0x16324b2c12502c5 0x165a4b3c07d00e6 0x2b42d149698692))))))))) (q (q (q (q (q (q (q (q (w 0x160c03a85f492d7 0xa6c207496792ce 0xea43ab496d884e 0x25c603e81b492df) (w 0x204a00cc2790031 0x4e40fc48138392 0xf24094810e92e7 0x20c043800e92eb)) (q (w 0x7ac0ef808e92ef 0x3a4bcc0090006 0x540d388db1262 0x6740d181bd037e) (w 0x12441e78884802b 0x25ee05581fa9263 0x1e024bec16f04a9 0x144a4bfc26704ca))) (q (q (w 0x1eac1d74981870a 0x144a4c1c341068a 0x15524c2c341068a 0xd0423a89878a56) (w 0x10ac4c249898922 0xe1404b49858892 0x14ac1d7898b8712 0x11ca4c6c4290efe)) (q (w 0xaac2124987930e 0x26061c48980931f 0x82a4c8c11b0669 0x73426749938312) (w 0x1c5638a840c932b 0xf524cbc0b90d5d 0x45a4ccc3ed022a 0x10da4cdc4c709ca)))) (q (q (q (w 0xd143ff499d856e 0xe342d5499f8682 0x2686108822d0e52 0xd14267898b0f09) (w 0x1e1412349a3848e 0x269e18082e2934b 0x223c0b4816b02e9 0x1714326862d101e)) (q (w 0x4cc30e85f501e6 0x26ae35f82469353 0x3cc24f49ad81e6 0x3cc10b89aa935f) (w 0x2ac2d549ab8c3a 0x26ce214840c9363 0x91a4d4c9a90c11 0x71436649b581e6))) (q (q (w 0x18744d589af136f 0x26e60b381609357 0x37c0d946a98d52 0x85c06fc24703f6) (w 0x17d432981770c3a 0x136c27789729377 0x223c079880f0296 0x71c10b85c50c9a)) (q (w 0x194c0bb861d1376 0x203a277c9ab0bea 0x193431680f3131a 0x25ce30e864f0b8a) (w 0x10a4400873f0951 0x1aa622286a88e7f 0x1cfa4c6c01d04ed 0x25cc35486bf042e))))) (q (q (q (q (w 0x18244d484ef0c3a 0x7ec0d680e689df 0x1cfe234888a8d53 0xbe623387d105f1) (w 0x110c456873f0ca1 0x15b239fc4bd0c5e 0x3fc3a547d182de 0x16ac4b9c7d10ada)) (q (w 0x26a627786090156 0x12ec4d487d110b1 0x1cfe30484ef0e7e 0xfc44d4c981021d) (w 0x26ae21488010efe 0x8742d5897309dd 0x57a39fc73f0c12 0x259c0db89738222))) (q (q (w 0x16ac0fc886d0266 0x194c0bb81fb0156 0x26ee30487d10bea 0x9444dec1c50365) (w 0x16ac43689670fa2 0x5dc4dd8211043a 0x1cfc30485f50ca6 0x21b42c6473f89de)) (q (w 0x26ee07780f10b56 0x12fa3d0c47d0f41 0x8744bd49bf8162 0x206e0b7881a9383) (w 0x5bc07f89bd04ad 0x21b44b3856d0bea 0x1cfc0b989c10b56 0x195a277c4ef0c12)))) (q (q (q (w 0x195a39fc4ef047a 0x1cfc42784ef0fd2 0x16ac0b3885e8e7f 0x26f6304861d0e7e) (w 0x8544e1c0ab10b1 0x26b24e2c61d0b56 0x8544e2874f0daa 0x13bc32b861d0b56)) (q (w 0x1cfe4de86090e7e 0x2ba3f4c23d0fd1 0xc1423b40af86fe 0x139627284c688ef) (w 0x1a3c4d6c077097d 0x1a9c093899a937b 0x1afa4cdc21302ee 0x5dc30e80df090e))) (q (q (w 0x195c41185f50ca6 0x266a4e2c60909de 0x195435f87111262 0x115430e85c50c9a) (w 0x121c2fa865302ee 0x195c10884b508d2 0x1cfc4e2860909de 0x194c0bb897a9263)) (q (w 0x16ac30e82150bea 0x24c6304873f1262 0x17d430486bf01bd 0x208a06fc1730c3a) (w 0x195c4e280df08f2 0x16aa06fc4ef1262 0x5cc06f882392f6 0x12d206fc6091262)))))) (q (q (q (q (q (w 0x24c406f8211033a 0x194a06fc4ef0cae 0x18240b981770e7e 0x2d40fd473f8bea) (w 0x208e41183990c96 0x18b40e389bd098d 0x18742fa85c50c9a 0x26f40b584c69263)) (q (w 0x92c2e2864d0c5a 0x16ac1cc864b1262 0x17d44118213042a 0x182439f80df0c3a) (w 0x187407984ef0cae 0x1cfe23c84b481bf 0x12d2411c7d101bd 0x3fc2b649318346))) (q (q (w 0x195c11d82551337 0x270a4dec0df09de 0x11d424849c38422 0x7ec2a9838702ee) (w 0xfb44c283af0d52 0x1114221864f0ca2 0x17d4326862d1386 0x26f42d580ab0caa)) (q (w 0x13bc06f88231376 0x23ba23ac2110c12 0x37c23a825103ce 0x8e432b44759046) (w 0xeba277c0df09de 0x1de42d5482386fe 0x9440f689671336 0x26ec3e884ef04aa)))) (q (q (q (w 0x177406f84750c12 0x11d64df84c681bf 0x1162277c1e904a5 0x23aa23bc45508ee) (w 0x1f82475c4cf0612 0x195a4cdc37d016a 0x26aa4d7c609135e 0x110c32889ab82d2)) (q (w 0x1e1447c84bd0c9e 0x1714326862d101e 0x3cc32a8609042e 0x2c4282817e8f0b) (w 0xd1442c888f1316 0x203c4d181670296 0x12ec10b80f3134a 0x1714326862d0f0a))) (q (q (w 0x19540e986090356 0x26bc2ee80df08a2 0xd144c547858cae 0x203c2548153099e) (w 0x18b407982170e1a 0x195430485c50c9a 0x74c3c2892b0ca6 0x1e1632b8655135e)) (q (w 0x24ae05a86bb1335 0x266e3c285bb01bd 0xd2e26f85370695 0x7f40fc804d09fd) (w 0x1dce3b9884a8a6f 0x25c151827d0599 0x203c32b42a38a5a 0x1b6432749a38c12))))) (q (q (q (q (w 0xe1429582a2935f 0x21641d780b50712 0x85c2e2864d0c5a 0x26bc0b384030bba) (w 0x182432b89a302ce 0x1942151c0df0bba 0x216632b82a30e5e 0x193c4d1c3b31365)) (q (w 0x58c0b0811b0266 0xa8c328885902ce 0x194c32b80df0bba 0x1dca151c61d1336) (w 0x26ac4074773842e 0x110c32786510ee6 0x1714326862d088a 0x195c30482a30bba))) (q (q (w 0x1874079861d0f0a 0x1a7e34f81fa8547 0x23ba24ac1a30929 0x37a3c2c0df03ba) (w 0x92a42cc7db03be 0x204357499b9312 0x5a427289989357 0x266c12583b302d6)) (q (w 0x1714326864f07da 0x266e32a80df0356 0x100c326862d1305 0x1a8a4c1c64f0caa) (w 0x260c36c89af82ce 0x127432a80df0bba 0xecc42b85369307 0x90426c84e71332)))) (q (q (q (w 0x6ac2e2864d02d2 0x18240e980df0bba 0x193c4cd89af0d46 0x10f226cc655093a) (w 0x84425a84b3073a 0x59c42f82490b56 0x6f44c883c108b6 0x37c08d86090db2)) (q (w 0x1e144c1865109b2 0x116e2ee82a30c3a 0x12ce24381991151 0x116e151885908b5) (w 0xf5a26cc1870ee1 0x121c45444e78222 0x1b661d984108a6f 0x116e30e80f308b5))) (q (q (w 0x1e723b8c4430bb9 0xfb412481d3130a 0x1774222864f1336 0x19542e2864d0c5a) (w 0x266c12086a28f0b 0x1e1432a85dd088a 0x1dc63b88651093a 0x84412381c50fb5)) (q (w 0xa8c22d861d0ee2 0xebc1bb87e48f0b 0xa8c22d87710f0a 0xa8e30e80f30c3a) (w 0x116e0cc819f0379 0x1ef23b8c27d07a5 0xddc3fc478586ee 0x37c0ed82a28f3b))))))) (q (q (q (q (q (q (w 0x16823f2c2a30ffa 0x140c0c047f98396 0x1a041be86608303 0x1bee09d86fa8a07) (w 0x2de26284d7016d 0x59c088816300d9 0x42c0268180898b 0x135e07487228303)) (q (w 0x15e2113c4dd044d 0xa6400f44dd8672 0x215e1be84aa8533 0x160a42cc2b90081) (w 0x161a420c7091082 0x125a384c7090e56 0xd5a243c48703d6 0x6fa18dc0e70636))) (q (q (w 0xd84105472b83ba 0x106440a4361896e 0xdf42b7402d805a 0x8c441744198af6) (w 0x20be32c8538902b 0xe1e1c58387012d 0x97431887c70c75 0x217e0c1872a8c77)) (q (w 0x17da4c1c0b50635 0xf824c2c64b00fa 0x125a1f0c26704c2 0xdec1d74815902a) (w 0x265e05e89969323 0x17b24ccc7d71315 0x1ac06a499b816a 0x8f406b43938726)))) (q (q (q (w 0x262a4ddc069135f 0x135403f49bd90b6 0x7740c389329387 0x24be0c7892e938b) (w 0x13f636884fd001d 0xfa4e3c3f7089d 0xb5c1ab49c98062 0x7ac36642d786b2)) (q (w 0x273613f83d89397 0x16da4e7c18b0415 0xb6422c47f98ff2 0xdf432e49d182ee) (w 0x1ab42d249d38cf6 0x275602e820a8d5b 0x1c0a362c6c503b1 0x3bc2d242d585aa))) (q (q (w 0x27661bf85a493af 0x1ada3bac37f0ee9 0x1dd42d149db817a 0x277e07785a293bb) (w 0x278633789390cf1 0x278e30789390c29 0x22a24f2c0ef0abd 0x40412a49e78472)) (q (w 0x27ae191809e93d3 0x1f7a4f6c22b0fbd 0x3bc3bc47df8472 0x26c64d8860893df) (w 0x31a4f8c4811151 0x161a063c20b0da2 0x15f2368c0f301e2 0x18524f9c0f101de))))) (q (q (q (q (w 0xd242ae49f58692 0x77c3ed49f78af2 0x166c1a4868093f3 0x27d64fa858493f7) (w 0x27f647783a91161 0x195a4ffc38d0b6d 0x1a02500c59b0676 0x3fc12b49ff93fe)) (q (w 0x2816078855c9407 0x167a503c33b0b25 0x3fc3f2459f8476 0x28261be87c68fcb) (w 0x282e30b80b50cc5 0x28364fa89ef115d 0x283e045808d0a21 0x2792459c8b30c15))) (q (q (w 0x2b43054a1190da 0x1d8e04087629427 0x23724e3c9c70899 0x15ec50ac5750852) (w 0x22fe21488be942f 0x19bc50cc46b1115 0x16b250dc6750ce2 0xe5250ec7790d1e)) (q (w 0xe342a44a1f8766 0x288e26e856c9443 0x1942512c3390ad9 0xcec30448fd91fa) (w 0xcec2d54a278b0a 0xea449e457d8afa 0x25d60838974927b 0xa8a429c44110a5)))) (q (q (q (w 0x12ec0b147e58fca 0x10261e284089453 0x267228fc1090a3d 0x18c4417499d878e) (w 0x5d60858174905f 0x201a1b1c3630419 0x22e417d830d04ea 0x201e0ed881e85f7)) (q (w 0x218240fc0750ef1 0x3ac3bc4861845a 0x28b6222806c9457 0x111419a4a2f897a) (w 0x1822519c11b1463 0x4f421f46098672 0x27fc1d74a358886 0x28e60ed87fc946f))) (q (q (w 0x28ee036816f1445 0x246a51ec0ff0af1 0xce432b4a3b9476 0x28960808a24947f) (w 0x1a0433c89ff0e51 0x84447780fd144a 0x27fe03689031476 0x95a512c16f0e95)) (q (w 0x27fc47781e1049a 0x13ec0de424d80da 0x27fe130832689f7 0x8ac10384d704a5) (w 0x6fc0de806f02ae 0x8ac12842078306 0x6f2103c20709af 0x81c0364a3b8306)))))) (q (q (q (q (q (w 0x2854345420783b6 0x1b40b781670af6 0x2906036816f0af2 0x18443bc82370b65) (w 0x6640df806f1002 0x286e1088a1b07da 0x24841d9819909f5 0x13ee33f867b0cea)) (q (w 0x1a5e1f883ef0d2d 0x4d422d811107aa 0x12b4206846f103a 0x19e421483b30952) (w 0x190c33586730c2a 0x13ec50d867d0b9e 0x95c12880e90422 0x23d40e0445b840e))) (q (q (w 0x116c0368a410112 0x1ca222dc1db049a 0x1062237c211117a 0x844394846f01fe) (w 0x84425484691276 0x23740b3825704a2 0x15ea237c24d0852 0x5cc4bd44fb82de)) (q (w 0x2ac34f48f59266 0x23d42cd869f9456 0x16e407e89fa91eb 0x95c128821111ea) (w 0x285227dc61709f6 0x270247ac16702de 0x1a7c2ca893302e6 0x16cc07f85748d3f)))) (q (q (q (w 0x95c12882110d3e 0x13ec237861111ea 0x81c1de824d00da 0x5bc2b9446f88b6) (w 0xdf432d44fb80da 0x1ca425484691276 0x10a427d82510422 0x93423786750cde)) (q (w 0x11be0ed845b077a 0x215425489430705 0x1ff21c1c5b7043a 0xe0c27dc1db147a) (w 0x19e42148615049a 0xef422d846f0d02 0x1122126c895040e 0xbbc1b543838ffe))) (q (q (w 0x936517824c88b7 0x1bda237c1e104ad 0x8bc25e891b02b2 0x288a34fc24d00da) (w 0x185237bc8ef0202 0x201c12646098c12 0xb4422c46f78dee 0x784499832b02e6)) (q (w 0x18442c283b30112 0x1fea3fec6130c1e 0x16543bc83b300de 0x1ba242ac8af0b2e) (w 0x70447ac2790222 0x24ee04481e1065e 0x24ec42a80ff0ab9 0x21561a480e907da))))) (q (q (q (q (w 0x784499819d13cd 0xd243fe88550d16 0x93403686f71206 0xe641ca47fd8d3e) (w 0x1cdc1ec4395814e 0xcbc168827908b2 0xe5445843d98656 0x22434780e7141a)) (q (w 0x18541d983d900de 0x1ff4339867d0cf2 0x1b437b89030d3e 0xef426c80e9049a) (w 0x201c126806d1206 0x2542126ca2f049a 0x9944ff4395831e 0x1a7e50b857289b3))) (q (q (w 0x25421ecc3b307b1 0xfb444446f78326 0xd2434589fb0b2e 0x20ac0ae87768e6f) (w 0x6443a788ad126a 0x20042ca415d92fe 0x1cdc247834913f6 0x5740364737912a)) (q (w 0x1cde39b87fd897a 0x203a415c46b10ad 0x25c1d688558a56 0x161c10b87c108e2) (w 0x1a342c8857f0b12 0xd041a289f513f6 0x11c612687370692 0x2002346c0890ddd)))) (q (q (q (w 0x188c315862507da 0x19c44a588dc8e6f 0x22fc3e085cd0c7e 0xd041e4848b08d6) (w 0x10a43df48bf868a 0x193c32883ed0f7f 0x24943df867691bb 0x14ac4c585488f7f)) (q (w 0x24cc0e2824b13c2 0x43412f83c302e6 0xb443df845308ae 0x22fc46e80890656) (w 0xf6212fc3450672 0x19fc51f867b0112 0x240c39b825f0cea 0x3cc39b425f849a))) (q (q (w 0x1b4126825f1206 0x1cde3fe825f88e2 0x18ac30f8a090c49 0x704295884c8f7f) (w 0x1f041e18111012e 0x1a1c34483d30dd2 0xdf439447fd87da 0x183c32d866f042e)) (q (w 0x213407987fc909b 0xcbc13c83450682 0x93419c82a30112 0x19ec45a86628ffb) (w 0x1b448187bf0ffa 0xbbc197827905a2 0xce415180890656 0x934238873704be)))))))) (q (q (q (q (q (q (q (w 0x11c620283d284bf 0x8d437d892f0d6d 0x169405c89da8e6f 0x63c00747bf81de) (w 0x2244d547fd8416 0x7440b89ae909b 0x10143d548bf80ca 0xfb41ad83570892)) (q (w 0xa8a46ec3450682 0x174497c3390656 0x21343a3493580aa 0x208c2d5493b80aa) (w 0x8cc10649438c96 0x23d4423494b8276 0x26ae04488f5865e 0xce41a482a30b0e))) (q (q (w 0x22450649af8c46 0x1a3c45849db80de 0x2786037808913ea 0x27fe3748111108d) (w 0x25c504c52b0d45 0x18dc332865b1322 0xcbc13c89ff0b92 0xd041a282a313c2)) (q (w 0x1db24f0c24d0672 0xbbc2ca85970766 0xdbc14d82ab05a2 0x27d41cc80e706e2) (w 0x23d4037808913b6 0x93419c82a30692 0xebc3ce82cc93b7 0x1a2c044832f04f2)))) (q (q (q (w 0x278419c82a313b6 0x1e764a5824d135e 0x252e221813f131d 0x1e76036879d04bd) (w 0x15343a8888d0cb9 0x1e4408883c311ba 0xcbc16882790dd2 0xce43f689430656)) (q (w 0x196a374c3ed0d0e 0x31437485b11046 0x1ba6053849d017a 0x1bc19c88f50545) (w 0x2236311875181ce 0x5a42d884cf070d 0xebc35180bf02d6 0x199431b85c913c2))) (q (q (w 0x934053888d0ea2 0x1b412f86e9068a 0x63c4ab46378f3a 0x1aba374c6b7031f) (w 0xe54007418f831e 0x1ff41088247038a 0x1ba419c818f09b2 0x22c47a418f849a)) (q (w 0x1ba434687468dd3 0x1a3619c83490546 0x2542374c0fb01a5 0x224497805f03ba) (w 0x14fc19c868b0546 0x97c126818f0d1a 0x24ec377418f8c6e 0x187a345c3390692))))) (q (q (q (q (w 0x134c03f468d93b2 0x19344c880e70d92 0xd041a2832b0c96 0xfb434383390692) (w 0xce432744d38356 0x1a1c48884bc8d0f 0x11c05380c309a6 0x18dc345805d00aa)) (q (w 0x24d434544d3831e 0x93431b84d3031e 0x134e07989d6831f 0x18de26980f30e6d) (w 0xa8a343c39906dd 0x1b4431b89ab0672 0x1a2e07986228c6f 0x3cc35b46378c6e))) (q (q (w 0x97c12686368ddf 0x187a0c7c18f00da 0x1efa12fc6251252 0x1a406a463781e6) (w 0x1b409d89448e6f 0x195419d86ea8e8f 0x5a40b581c5072a 0x1ff41088249048e)) (q (w 0x93431486450356 0xe560c787470ab2 0x113c1bd83790d2d 0x173c1248213075e) (w 0x934314866b0c86 0x19841ca86150ce6 0x1fd423f4697831e 0x1d1e1d78379066e)))) (q (q (q (w 0xa2c35582970081 0x1bc3a382a3065e 0x59c2bc80310d22 0x198441185b70d2e) (w 0x934314866b0b9e 0x1060c78673072a 0x9e4197806f0ef1 0xa6c23f82cd0546)) (q (w 0xddc30a85b706e2 0x14e442a80968d2f 0xc1c19b827f0f86 0xd1c4de4747875e) (w 0x1bc04480e70b32 0x1d4633586430b9e 0x6fc0cc819b01b5 0x85c12381c50ea2))) (q (q (w 0xddc30a824d0c52 0x19e450f867c8ea3 0xdc41b782ab05de 0x15e401887510d02) (w 0x1a5c06787470546 0x1041a683af06ee 0x18a433586430b9e 0xe5430a8673049a)) (q (w 0x12c19e4041831e 0x1d461cc85b68d2f 0x11fc3cec3330ecd 0x19ac2e78661066e) (w 0x1042ac80470f7f 0x1fd60c786730caa 0xe1a176c19305d9 0x1d1c1d7890d0a56)))))) (q (q (q (q (q (w 0x19543fa834d066e 0x18a433586430b9e 0xe5430a8673049a 0x202c1ab4395831e) (w 0x1bdc0d080608e8f 0x64e045819305e6 0xb343fac28d0ecd 0x198441682790516)) (q (w 0xebc17882eb060e 0xe5404581930656 0x173c0208559008e 0x1d1a020c18f0cd6) (w 0x19820c9c0e700de 0x2f406285b71046 0x1c0a1cac041031e 0x260c03c874786f2))) (q (q (w 0x173c33089910d22 0x185419b866b0c86 0x5a40b586ea9017 0x1d7c10a890d136a) (w 0x195440580bf0b6e 0x64a375c615014e 0x1041ca86eb014e 0x19840d5824d0c52)) (q (w 0xf6433c480b831e 0x1854347806f0cfa 0xf64286812287b3 0x19cc1df868f00de) (w 0x1bac30a80290056 0x6ac1268629072a 0x48e0c780410cc2 0x16641a380710e05)))) (q (q (q (w 0xdec0918691138a 0x173c330880b06f2 0xe54375866b0c86 0x63c12686290082) (w 0x1bc34c41238356 0xf6607389b503f6 0x18a430a85b7042a 0x48c05f8699849a)) (q (w 0x104053818f072a 0xc6e18d86548247 0x16dc330837f0326 0x156405380b90186) (w 0xe56020818f0246 0x264419b87470635 0x19ac32185cf0caa 0xcac3308047014e))) (q (q (w 0x48c2ac805d00aa 0x1a6218dc18f0082 0x15641ca831b0176 0x104053818f0246) (w 0x9340c7862901e6 0xbf4139891e8083 0x42c08684588247 0xc6e09d806c831f)) (q (w 0x1ff2091c1230655 0x17c3d143959076 0x190e0ce886680bf 0x187234cc2970141) (w 0x2ec37746eb81e6 0xecc4964747817e 0x1ff63ac839e8f47 0x24aa16ac2dd05a9))))) (q (q (q (q (w 0x22c4b7480b842e 0x215609d820e9077 0xdaa433c08b10f1 0xa541454879854e) (w 0x1da643c8768911b 0x1ca201ac035007d 0x136414148798446 0x10a420742838d06)) (q (w 0x194443c865691bb 0x1f9c26048f58b56 0x1c2638485ee8fcf 0x244633d88e50cc5) (w 0x24441ab87290cb9 0x24be05a8356923f 0x18a449ac3490b0d 0x250e07986249277))) (q (q (w 0x24ba4abc0f30c3d 0x8dc277498f85a2 0x26be07685ac9357 0x103c47281f50e51) (w 0x1f824dec2a10852 0x9cc1cf46bb8d76 0x2d435d47e184e2 0xeec16287fc93af)) (q (w 0x4e40ff47fd883e 0xcf404b805109e6 0x276e16583d293b3 0x18924f0ca111409) (w 0x2d435d88e5042e 0x86c4ec49ff86ee 0x24bc4958341053a 0x19e41a280b50f7a)))) (q (q (q (w 0xc5c31d89bd0cce 0x200231dc37708a2 0x19744ecc8250916 0xddc31d8a0d8cc2) (w 0x1ffc25088268c77 0xfb41a284490682 0x85c2e086190c46 0x202c31444a193ae)) (q (w 0x18ec1bb87fd0942 0x73408981b48943 0x28560b7806c93af 0x3f44fb4a1784aa) (w 0x1e241294a1b81fe 0xd5c10882d11436 0x1aee1d183770d76 0x1aea3c4c2cb0f21))) (q (q (w 0x1ffa250c4a1016a 0x13841dc83d5024e 0xd1422783410d92 0x100c22887c10892) (w 0xfb42e386590c62 0x198431d87fd0cb6 0x1ff44ff43b98942 0x1286148877087ab)) (q (w 0xcf231dc377131d 0x7fc18080510942 0xec409980b5125e 0xaec20e84210c46) (w 0x109c1e382170562 0xc4c25384ab073e 0x1e5425d874308d2 0xf544ff87e10c76))))))) (q (q (q (q (q (q (w 0xee42288377062e 0xeba1eac3b90f42 0xf561ea837712ae 0x8dc1d780e909dd) (w 0xe8c1dc83d506ee 0xf5607983ae8773 0x10861dc83770c56 0x3c4250c86d0b35)) (q (w 0xee421083a3075e 0xa843b743b986ee 0x129e14286a08843 0x1f1c33c83490b29) (w 0x1a8626983ae8c77 0x8f44f846bb86ee 0x20c04e47ff89a6 0x1ffc1dc492f80ca))) (q (q (w 0x26bc30f47ff909e 0x54c14e8436931f 0xd04224844f0f7a 0x188430c862907da) (w 0x242a14ec68b01e6 0x107c1dd84af0f52 0x255c368801d053a 0xe741cd8277051a)) (q (w 0x213c074890f09a6 0x12741bb87ff0806 0x1b441d7429d8772 0xee41bb829d090e) (w 0xe6e4f983ae853b 0xebc1cec0e90fbd 0xa741dc83770736 0x3a44be8a048737)))) (q (q (q (w 0x21b41bb83af083f 0xe6c03683b90476 0x66436a429d853a 0x9b4137839e8737) (w 0xa764bf829c8773 0x10de31587290c49 0x20943e384690a4d 0x2b42f244af8542)) (q (w 0x16642db86010a4f 0x1a9637d86a48f53 0xcf23efc0b9001d 0x3cc302433d8682) (w 0x26be3e386108fff 0xddc30884af0c2d 0x474200894c895f 0x1a9405c8510929b))) (q (q (w 0xeba4a6c94d0df6 0x8c44a649ff921e 0xc843c0494d895e 0x1b422288f9129a) (w 0xc8614e83a30fc2 0x150c279c4f3026d 0x8843b7840f076e 0x181415087290852)) (q (w 0x25361e586110c2e 0x82c50fc0a706ad 0x1f4c168845f0462 0xddc228894d06ee) (w 0xa1c08e83e888bf 0x1f7c3524a23888a 0x117c43846a58df6 0xa742288377129a))))) (q (q (q (q (w 0x112222fc3a30642 0xa1c08e83e707d6 0x10a411884450d4a 0x198c30585df0cba) (w 0xa1e1d1829d08be 0xc841f3ca0d0cc5 0x206c2b3432186ee 0x185c03687290422)) (q (w 0x344277445f8c22 0xddc22f822d139e 0xe8c14e82870642 0xc861bb89ae850f) (w 0x18ec4ff80fb0f6d 0x8441ea843688bf 0xc841bb845f0d4a 0xa741d1878105a2))) (q (q (w 0x1d641cf82c70582 0xb1e0368287077a 0x8b41ab80a7139d 0xa741bb8321058e) (w 0xef43c082d10746 0xb1e1bb83e7050e 0x12ba190c13b001d 0xa1c1de829d10e2)) (q (w 0xfbc2f043e7858e 0x10a432c86311002 0x11441bb839f0562 0x197433184890eb2) (w 0xef416383e70cb6 0xf543024287850e 0x27d2163c29d06ee 0xa741d182c710da)))) (q (q (q (w 0xb1415d86d28747 0xc3418987b28577 0xe8c14382bb073e 0xb1618687948577) (w 0x1f843cd82bb00d9 0x182a143c2870ffa 0x161215dc61113ba 0x206c036431381e2)) (q (w 0xeba1cfc23b0ace 0x5ac11340f781ee 0x168a1d1c24702d2 0xe7c14e83770f72) (w 0xb1e14e8287058e 0x27c21cfc9b90495 0xb1c35d8287046a 0x8d409e886887ab))) (q (q (w 0x1aec16383d500da 0x1f344b043d5850e 0x79c3c743e7845e 0xf5411789f0886f) (w 0x258222fc287058e 0x117c036813d0316 0xa1e1ea82c7050e 0xb1e25d816100d9)) (q (w 0xf563d78029128d 0x1c6422fc7870365 0x343b086bd04c2 0x119c0b980070016) (w 0x167a257c26704ca 0xe8422f8635038a 0x1af40b98479095e 0xee43b0846708c2)))))) (q (q (q (q (q (w 0x2c006826d0c0e 0x1c132826104de 0xa1e14e828704ce 0x70c45d808b001d) (w 0x60c45181be8117 0xa760df85fe8387 0xe86073868f12d5 0x113c22681550811)) (q (w 0xd0c1a380968773 0x77c479849688bf 0x177e0c28950895f 0x1ca22f0c7410895) (w 0x221c1ff463186ee 0x18ee03884cc8c6b 0x251235dc3a910cd 0x13c38146d38182))) (q (q (w 0x4c420443038606 0x1e5c0b785e68e07 0x3a407885970aee 0x22e23a0c0f30c4e) (w 0x1ada3c3c0c300b2 0x844318478f811a 0x1e6e08d83e88c63 0x1ab605a80ad0d59)) (q (w 0x19e23d7c2d906b5 0xbfc15147b38766 0x1c2642087088f6f 0x18ba3dcc177036d) (w 0x239c17b47cd89b2 0x1f7e16c831e85ef 0xe8650e83a10c15 0x11923f0c9b50d19)))) (q (q (q (w 0xc7a3fec1a70332 0x1b2420c35b0596 0x8b440d48679102 0x11600d8044910f) (w 0x228e35789971325 0x1f963f280ef0b55 0x94c0f380f10b19 0x1bac3f280e90456)) (q (w 0x21b415146eb8ada 0x1bc034809c8fcb 0x6c05386eb01ce 0x242a3f2c7e5132e) (w 0x6c07d80df0e02 0x228a3f2c0fb0fca 0x37c11887e50df6 0x110c1cf47e58bba))) (q (q (w 0x1ddc24b48a3827a 0x71406f85dd027a 0x9042f048e78d7e 0x10a424b84690952) (w 0x1afc0e288e70ca2 0x1eda2f0c6570c3a 0xebc35f85e106ee 0x17144d645e18dd6)) (q (w 0x5ac26381b50c5a 0x1934123824b02a2 0x18742f086eb0b8a 0x4044be45e18bea) (w 0x238a35fc9a10ada 0x195c0f387b78fa2 0x6d435fc9670d7e 0x17842ee85f501be))))) (q (q (q (q (w 0x7143db48e78ca2 0x26843e882508f6f 0x71432887b70cae 0x178406f85dd11ce) (w 0x4f43e881608f6f 0x37c2ee87b70886 0x15342ee45e18bc2 0x1ede2f0811101be)) (q (w 0x177437586bf01cd 0x29c3db865101be 0x1f4606f89cf0d7f 0x158a473c19d1151) (w 0x193c22283e30e02 0x195c214840d0766 0x1f4432983c111ce 0x1afc105820d0266))) (q (q (w 0x178408880df0bba 0x195a1f1c7b70ca2 0x1edc328822f1342 0x23d21f1c0df07c6) (w 0x158e2d58657071a 0x16342b687e50466 0x37c10882470392 0x100c30e85f50dd6)) (q (w 0x100c29b464f87c6 0x133c1c383ae8d7f 0x1c440b58169068a 0x18b42e2864d0caa) (w 0xf8c30e85f50dd6 0x3e2327c64f0d7e 0x1f942c681c90746 0x1714326864f0b56)))) (q (q (q (w 0x37c0f785f50dd6 0x15b424e83e30c3a 0xebc1a389a88747 0x163407c816b02d2) (w 0x195c2b1856d0fca 0x18b42e2864d0746 0xf8c30e85f50dd6 0x153432843a38806)) (q (w 0x17742f081110746 0x7a426b40df81be 0xf8e150840e8747 0x17dc2fe82d91251) (w 0x158e34e861e89af 0x1c122b6c7910c45 0x25a2d5c1fd026a 0x1b22e2c333066e))) (w 0x111402045dd910e 0x3b43e245e18976 0xbeb 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220456510832658),(10,134703195054263),(11,122060220809351),(12,747680010643497031),(22,15906463915),(23,7453250304037310570635),(26,62871669612204502599942280),(32,1117019166324744326),(34,7674638256168789745799),(41,8117414157133615882380),(43,873796744135131270),(45,103366643761299),(47,116010826260627),(51,64383048328715367900954771),(54,174),(61,15089887045795543580706),(69,64986920965243517535568010),(75,15052993570294320398402),(76,869297544366366874),(77,9003105606939157643476),(87,50033282474013),(91,27203266172774358056132626),(99,8043627195683594010770),(100,119859250954395),(101,122060556427459),(111,14362787926),(122,3689637072059050033186),(123,6174547997),(124,35737819283481),(135,1819509227992186914),(138,161631833489447),(139,161635054714919),(143,136904768422067),(145,599232500440088165882096926854),(155,163831125213227),(156,163834346438699),(160,262473514794783261430674669634),(161,71939757254709658328088714),(173,8191223666821565898919),(174,1094506113641406639),(186,30225580726326077036003368),(190,1378133375436873746),(191,1378164161762451474),(192,513446645296685083),(199,7718191139),(201,8191322693230567620634),(225,102816619511958),(259,12953542839),(275,307039355139028683867243692060),(294,136354341593271),(303,8634058116773456642074),(308,14794739153262386675778),(317,16711999689),(320,1468229559387766856),(321,73450766937270304405881036),(323,133605495619799),(324,8781690634858845749382),(325,126457260597382),(332,128102769434758),(334,8929052891873461289014),(337,117660630597718),(338,73148203431966121018425419),(342,8781713157805590659276),(343,128656552321162),(349,1053962172055650362),(354,69521425977623634031214786),(355,14966718634),(361,30226503189645946853589026),(362,284756435391235138336974192674),(363,34760307077116529012391962),(368,12470404365078758055954),(369,12470512451469814947858),(370,12470512453668838203410),(374,1094498968963309715),(379,73148498588877949735952584),(380,8966135553199758000274),(381,599233709365912283561411625098),(382,1089990970819895442),(383,139104932823227),(385,247616118444883924502450552859),(393,102264782405665),(394,9003002017000365203609),(396,1121502421899804825),(397,12550758539),(400,7158178969948368552070),(402,73752592532275843088703636),(408,122060220686486),(410,1117023564975587494),(414,299615947582657213401764790290),(421,297135835747199956538173702168),(426,1139516821147566234),(432,76473265958251212253388978),(433,8154375214670621786268),(449,37782769164066448843538466),(451,15052993575241854238749),(456,1139532216458084546),(457,66196547657538609962229900),(458,58639839069354977142194310),(459,995415927595483293),(461,1139547611231699133),(462,139101174177825),(463,8781438402483387301920),(464,981886983817396246),(465,136902151200944),(466,1094477526070411414),(474,194620672491619),(475,194621209362531),(476,36271538048522623486591010),(478,15705358563),(479,16242229475),(480,16242262243),(486,284758249370291901884415885346),(490,1094478076094898315),(492,6751801097942783492122),(495,124807925784691),(496,130857454854339),(497,59380809293866),(499,76472601740338977031028882),(506,544992186337779753),(507,37783396465973088802586658),(509,13282196222757367775272),(516,36271648864101101610532898),(521,16443203738),(522,47832514355250),(523,999917328065290393),(524,138553096011869),(527,869298093920813089),(528,68726658187355),(539,106115422724249),(540,8966104026352293486731),(543,1135037963753504938),(557,8966117539901095993546),(559,1837523628649365529),(567,869295345208918169),(568,4021872150410328367174),(569,1675405039932162132),(570,30225580726320028983771163),(571,13724936103172116332594),(575,6912925770),(578,139104932905173),(579,16980582553),(585,112434676557185976996888658),(586,16980476089),(591,562985691509096480),(592,1135013219506552856),(594,136904768495769),(595,999917328266371207),(599,16711606438),(601,139104932937907),(607,213859441066002),(608,563016481592983602),(609,216058464321554),(610,15972311079),(611,1747451633954258978),(612,282280554242609088729612304402),(613,222655534088210),(614,224854557343762),(615,1842027226129039394),(617,12886179873),(619,70730204047590304023756826),(620,14899929283),(621,1787984030600593442),(622,16644178007),(623,14499591248083033849922),(624,3187043),(625,1004405532986228875),(626,1328616868608802850),(627,91816201084998),(628,3285287),(630,3186987),(631,136902151209120),(633,224854020554795),(635,136905574121529),(637,1116998822742171768),(638,58639839069355527435075730),(639,34458075451054093767082002),(641,1135043460169924701),(642,3350835),(646,1058470170803429546),(647,3350845),(648,124804368777350),(649,14942313105852063088706),(650,3187015),(651,1139540462862303411),(652,3219787),(653,70428452388231530365247638),(654,136905573802167),(655,450391851527397416),(656,138548935098401),(657,3318099),(659,50031470288921),(660,80273610948643),(661,1842027227538399266),(663,3187027),(665,80273610948709),(667,139104932937916),(668,2515266406971510306941989988876316),(670,129204361674891),(671,1035908187906162790),(675,16980582620),(676,563016481593188444),(677,1139540462862344349),(678,129205167055014),(679,1089951383434608754),(683,702641815480746012),(684,1116972981198831736),(685,1053922586415644778),(689,65893541421332618342236192),(694,8486367031561879601216),(702,117658214400028),(719,1139516820946133137),(725,2170465435548075710081932770623506),(733,16712097975),(738,1837523629387644994),(745,16712106167),(746,986391685037965469),(748,36272091640008665385730114),(749,118210788769875),(750,106115422724241),(751,118209849516179),(752,1117024111509758086),(753,1094496769671618707),(754,30238516133913),(756,12550750362),(757,409875398806396960),(762,35738087784477),(772,136353804664890),(792,121508719468651),(794,1049465171914449046),(795,864793943195303969),(797,1842008533760155671),(801,16980345011),(833,133605361377478),(834,102816619405466),(835,9335052420824926757018),(836,6980165667),(837,126456722931745),(838,981890282352779328),(839,50031738748950),(840,9150566947541339349014),(841,1094504467595583690),(842,1035947773545725979),(843,282280555275775397087943393303),(844,7416487435122425118868),(845,828762948495417479),(847,9298212981915920572464),(848,12886179932),(849,66524815949856),(850,73449401725068867697614982),(851,544971292731129894),(852,2213875032562933694490),(853,999917328803635350),(854,7084400972809869197339),(855,963850593868234838),(856,707150362641645626),(857,981864992377716826),(858,1134987379708313724),(859,864771402066083904),(860,837749804301860922),(861,120410953146515),(862,819735405792378934),(864,1040432131183337622),(865,136353804632118),(866,297135834935421602510680637464),(867,1121496924475826326),(868,14315123807345938333762),(869,139104933011640),(870,16712097976),(871,1139516821147631770),(872,12886147105),(873,986391135013650589),(874,1139547611231699122),(875,1094504467595583658),(876,517972787932512298),(877,139104933011688),(878,16711655608),(879,8523265060698026549423),(880,409875400350056518),(881,127005875364010),(882,1134992872366907451),(883,130857387450534),(884,56825306493165181198278796),(885,14362001441),(886,95667310641286),(887,864771402066083873),(888,1071959527463968907),(889,999917329071677587),(890,1035930179346415643),(891,1094492919300546707),(892,842274297670213779),(893,846779546028187787),(894,130853629116465),(895,6494024117452704669832),(896,12550873242),(897,36271648864101102482980898),(899,9150639008432972570679),(900,1116998272919207993),(901,134156727763129),(902,563016481593065532),(903,1071985919098314891),(904,544971292731113504),(905,8191345281055680061587),(906,8781438400287250145378),(907,139102985822269),(908,1116999922856960055),(909,16980476124),(910,139104597278913),(911,517946946456313882),(912,122060489121946),(913,10402136086),(914,1067475172176052429),(915,1139544860908855483),(916,68726658138172),(917,100617260572822),(918,1094495120404332698),(919,8389484592),(920,7084252354570109820987),(921,1071953480082743435),(922,999917328870367379),(923,8117288054694580789388),(924,71939793995057819854397504),(925,2040040),(926,8634112159971199967296),(927,1139547611231649980),(928,16241279009),(929,136905574105288),(930,1071985915675852939),(931,8080538681735304495137),(932,1040432681274515591),(933,12953452704),(934,12953477280),(935,16040878255),(936,9335169515515353694236),(937,1094477526070542490),(938,139104060407869),(939,1094496769940316310),(940,133605831188693),(941,136905506832567),(942,999919527894032538),(943,47830903504921),(944,1094498968359362743),(945,101167351931027),(946,68725584314442),(947,30226503176130749723328530),(948,8634076146574324023435),(949,562985691307573277),(950,34760565358550211042435099),(951,68726658187338),(952,57181517660233),(953,9187041549242675453984),(954,7181393949),(955,16443203754),(956,32437740740630),(957,68725584248858),(958,1099011914909311159),(959,7248601161),(960,16309305554),(961,136905573720217),(962,121502142382139),(963,70730351788215666627207306),(964,66527366496331),(965,1139516820946157725),(966,15637389419),(967,64986847178252377344000064),(968,66527366496326),(969,133606435250386),(970,8486502191235264479426),(971,106114684551321),(972,1941608),(973,8781690634857772146863),(974,30226503189641548605440018),(975,47832447057946),(976,16712097985),(977,517972787932651562),(978,15772475614),(979,71939609680754869359984774),(980,9150404801464227528795),(981,2515318404382648894073937710350402),(982,9150657044280013029574),(983,517963990765748250),(984,134156727763091),(985,9150638968851158327395),(986,58830785044567),(988,517946396431925270),(989,8389353504),(990,50583642390587),(991,9150566911256314961938),(992,8389460045),(993,6241755206),(995,58830046847058),(996,8121016368),(997,299613227610234533880162254882),(998,14899765334),(999,409875398537773085),(1001,136905506832571),(1002,1842020080779804695),(1003,123617277192009961460531234),(1004,247614305093047990156351782930),(1005,16980582584),(1006,34457706651298202059554834),(1007,517963990765715478),(1008,8043645193033968222264),(1009,1139540462862344379),(1011,549711876443155174014816510002),(1012,139104530170013),(1013,106115489857593),(1014,10133700634),(1015,1139544860908806301),(1016,134697892724818),(1017,13623943255),(1018,60752212194323608551833618),(1019,8929264585249767743689),(1020,9150404801458388541468),(1021,8191322725117277823074),(1022,16309174461),(1023,105565598990369),(1024,8389484648),(1025,139104597278905),(1026,1139544861848600780),(1027,139101174423712),(1028,1908784),(1029,1094443435035205691),(1030,16711614581),(1031,562985691509030944),(1032,136904768495799),(1033,35738154885145),(1034,1121499123901767834),(1035,1139532215182966941),(1036,563016481593196636),(1037,869298093920854161),(1038,58830449516621),(1039,391845605321973785),(1040,59380540923975),(1041,6107168797),(1042,68727262240860),(1043,8121122857),(1044,599233709365916789913845137612),(1045,563016481593057340),(1046,8929224050653896802502),(1047,539779337260333621221463228444),(1048,9187550532427432255689),(1049,102158511920029105136517204),(1050,15973703895),(1051,6973711533054328791094),(1052,1486246157188956230),(1053,1094495120404177043),(1054,136904767873081),(1055,3911160127781303812130),(1056,409875400349663254),(1057,8388870173),(1058,100617327788182),(1059,12282282134),(1060,1058448728716075162),(1061,1121530451996409888),(1062,6752197464743073595478),(1063,1810464),(1064,63227757641747),(1065,1094503917571096746),(1066,842270998598467723),(1067,68727262109756),(1068,7564079397712027549832),(1069,1842008535437951003),(1070,1824007881293578267),(1071,102816619372694),(1072,986394433816969373),(1073,1139540462862295197),(1074,1058449279075868826),(1075,127005942538390),(1076,133603280773290),(1077,8670987648018593210506),(1078,12953297049),(1079,1094478076094660755),(1080,136905506963643),(1081,563016481123410012),(1082,8191340772507713200275),(1083,16711991496),(1084,563008783467946013),(1085,1094498968963571890),(1086,133605831172311),(1087,102816082509963),(1088,1040432681274695830),(1089,6789122481387425939603),(1090,517946396499173414),(1091,869297544165040273),(1092,563016481593163832),(1093,68727262240828),(1094,128108541304966),(1095,562985691509047338),(1096,15772115115),(1097,1958123),(1098,1925342),(1099,119856968712225),(1100,297269464196800530),(1101,1089968428347703360),(1102,824256600088977543),(1103,133605830893746),(1104,1035945574924869696),(1105,8670811983985437507616),(1106,995415378779332754),(1107,15906717917),(1108,139104597393596),(1109,138548934844507),(1110,9003105614084372316335),(1111,136349912072220),(1112,136354072821850),(1113,981886983817895994),(1114,7181393990),(1115,1094496769671348371),(1116,8634076146023963771018),(1117,968374537145409671),(1118,138553096110173),(1119,5131929998821941100668092343787657),(1120,8486321992267675230262),(1121,106115422945440),(1122,9335151482972755321003),(1123,1139514072368619695),(1124,139100771729578),(1125,1071983716652630151),(1126,8781708649256550097071),(1127,1058448728514551943),(1128,1139516821147607200),(1129,1071983716719779975),(1130,1071953480082710663),(1131,8191345281055142944907),(1132,8670969634721742692491),(1133,16443203723),(1134,68726657990698),(1135,7416311777694326096017),(1136,1139531114798727325),(1137,1139516821147680944),(1138,58830046847002),(1139,139103925928115),(1140,139104060145757),(1141,37481017459632088505712674),(1142,517972787932479526),(1143,16644751512),(1144,1135035757280059467),(1147,999917325179338899),(1148,15503966383),(1149,8597218688323167076546),(1150,128657222991978),(1151,133051108442199),(1152,96768768655403),(1153,15772401839),(1154,129204428857483),(1155,58639839069350577686372486),(1156,1121502422637977753),(1157,828750302903738504),(1158,35738087718941),(1159,12886081569),(1160,9298212975317508390938),(1161,100617059221639),(1162,517972787999858726),(1163,139101174431920),(1164,139101174423728),(1165,106115490046128),(1166,1135033558256771143),(1167,76170960693783435881709594),(1168,1135043460975263849),(1169,128658095661235),(1170,1117025763930816617),(1171,1117021365884239977),(1172,58829979664410),(1173,1094443435035164731),(1174,58830449500202),(1175,7932820613957418115208),(1176,139102986404025),(1177,968375087236792473),(1178,105563317805120),(1179,522480785270988887),(1180,66528238952504),(1181,136352327991360),(1182,133605361377415),(1183,1842008533760188443),(1184,8191345281055143190685),(1185,128655746220065),(1187,1094478076094898346),(1188,842274297670328455),(1189,1058470171944280203),(1191,999919527893614667),(1193,1040432681274720431),(1194,517946396499173398),(1195,119859653066785),(1196,1094495120404078731),(1197,101167352037523),(1198,119857236893723),(1199,8486484121854260568154),(1200,1139516821147631786),(1201,1139544861982597307),(1202,8781686107067412504710),(1203,117659959230487),(1204,133051108499570),(1206,130305751867434),(1207,133605361377430),(1208,47832514355238),(1209,96768768688167),(1210,1819518574713471015),(1211,968380582781444234),(1212,136901614035083),(1213,32989308665885),(1215,1990851),(1216,14942425704639981224002),(1217,414381199336103968),(1218,981902378725490711),(1219,297140974715023048831515631650),(1220,2515318406800537426775948436840482),(1221,15053106169082238533698),(1222,7822338328239730204809),(1223,981890282352754721),(1224,6107537440),(1225,103366643630227),(1226,123617129618052973334986786),(1228,2535548816574497813508442351271970),(1229,837769592356388891),(1230,307042076882487431396084695084),(1231,4612231013910112960546),(1233,563013182521401386),(1234,4612231004564197179424),(1235,1522279351986053138),(1237,136902150979741),(1238,1751936542622105623),(1240,963872585308356635),(1241,68726658187306),(1242,4362567736),(1243,16712097849),(1245,9335043381186522202265),(1246,563008783468159035),(1247,1751936542890541083),(1248,68723436568605),(1249,14462634693044667080722),(1250,133605092679833),(1251,4612231000166217678882),(1252,7674566196924947456136),(1253,16712097945),(1254,56631426211878),(1255,133603280773274),(1256,4243192539750297198647),(1257,1135035763588415581),(1258,950362888019001491),(1259,544992183451983894),(1260,68727597785180),(1261,57181517660235),(1263,102265050841121),(1264,12953190433),(1265,9150620990736599302200),(1266,10470162465),(1267,139104597393601),(1268,869298093987930257),(1269,67405547493827958780666004),(1270,106115422748825),(1271,3959660566),(1272,139104530284732),(1273,10470228001),(1274,136351925338170),(1275,16644243600),(1276,16980582583),(1277,138555109343356),(1278,136354408366170),(1280,138552827641980),(1281,869295894964707473),(1282,10201727009),(1283,126454038577239),(1284,15089981642829268795424),(1285,1135026965348057115),(1287,1022435325195247754),(1288,106113140916257),(1289,981886977240703003),(1290,12953460881),(1291,106115489857681),(1292,563016481593188412),(1293,136352395174045),(1295,85218325913682),(1296,563016481593188381),(1297,1040455773166362759),(1298,106114617442449),(1299,117660227665978),(1300,122607359090854),(1302,1958119),(1304,1117019716348928166),(1305,1117019716348993711),(1306,1135036313881764015),(1307,1135043456009175072),(1308,106115154313373),(1309,102816686727334),(1311,138552827412601)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575694,get4 s2575694 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575694 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18b630a81cb0c09 0x158e305898f0ac5 0xb92327c17703fd 0x131a172c31f0602) (w 0x11d40734655935a 0x84c0e386558caa 0x1a3a34ec2490496 0x3ec46f46bf80e6)) (q (w 0x1ede3bb84b48e0b 0x23323e2c0851099 0x111437647d18886 0x1f9607885928ddb) (w 0xbf23efc27f0fbd 0x243a187c497061e 0xeba426c0e9007a 0x12dc1bb880701d2))) (q (q (w 0x12ec41a8286900f 0x11841ae809a906b 0x8e4403409b8eb2 0x24640b3844c86bb) (w 0x11ba1aec35d084e 0x15e40b789fd0202 0x3bc3dd868088df 0xd7423784fb0b6e)) (q (w 0x95c0b789e488df 0x28e44f980e903c2 0x1caa0f0c06d01d2 0x7841d744fb830e) (w 0x28e407f857a83c3 0xd340f0837d117a 0x1eec30b41e186ba 0x61c1e08a328eb3)))) (q (q (q (w 0x46c4a984af0a7a 0x10fc34f480783b6 0x11bc0b3816f02ae 0x125c48d83bf06ba) (w 0x22040ce8199030e 0x76c25d81c1037e 0x11bc3e4857282af 0x20421aec16f02ce)) (q (w 0x20261ae81671012 0x3a419c89b101cd 0x94411b820708de 0x76c0ab806f1012) (w 0x202412881a70a3a 0x7844fe420783b6 0x69c10380890a3a 0x55c0ed880904a2))) (q (q (w 0x81e403800e83c3 0x12ec373895b0d36 0x11be0ed81e10236 0x254c0ce851d11dd) (w 0x11be0ed81e108de 0x256c237808d040d 0x55c0f0811b0dce 0xd720abc1db0976)) (q (w 0x94c0d386df092e 0x55e0ed815704ae 0xdf44c141db80da 0x81e4df80e683c3) (w 0xd5432180d106c5 0x352068c22f12c2 0xf741ff435d814e 0x1444132876086c7))))) (q (q (q (q (w 0x254c03643dd801e 0x147634384d288df 0x116a2eac2350ba9 0x11e4230445b8752) (w 0x26e41a809a88f3 0x1d8a075c0eb103d 0x111446946df83ba 0x1e1e0048786900f)) (q (w 0x23ea3cac4d90f29 0x9cc162480989b2 0x2046084883e858b 0xb52181c25d0605) (w 0x1224020425d84ba 0x9be13782c485ab 0x2152141c3a90505 0x76c12642c5818a))) (q (q (w 0x9364ae8a1283b7 0x76a14ac29506c5 0x69c0ad4363895e 0xd8c0368157092e) (w 0x15f20abc1db03c6 0x1b20adca011086 0x1cc2fb41db8236 0x1cc30141e38b1e)) (q (w 0x282c48843638b36 0x32401180dc8afb 0x72c4da4023819a 0x207e05a89288193) (w 0x656179819508cd 0x198a41fc8bd075d 0x364269485591e2 0x3cc31448cd81d2)))) (q (q (q (w 0x18b631685ec91a7 0x198246fc7bb13f9 0x72c24f40c98192 0x187a479c66111e3) (w 0x27ea47ac62b0f76 0x1eec1b148df91be 0x6c04e436383c6 0x1a403682310d4a)) (q (w 0xc8c23246a581f6 0x61c4a986c10346 0x246641a854691f7 0x1afc07381810365) (w 0x1c74340491b80e6 0x11f42408680928b 0x3c40e7891a929b 0x2546323866308a2))) (q (q (w 0x15ec4adc1011449 0x180c4a8859b00da 0xea43d089450e3a 0x4042bd471d906a) (w 0x12040d3825313f6 0x1c7638e847d0346 0x16da4a2c86d107d 0x254612a80ff0a4e)) (q (w 0x254411582370741 0x3c40398579142a 0x15e633086010b32 0x1d2c1a08167138d) (w 0x16242bf83af01d2 0x15e41a4858f06fa 0x15e638e83a90f42 0x1c7424e83a91289)))))) (q (q (q (q (q (w 0x28944f2471d8af2 0x1b4436871d01d2 0x6944f545798af2 0x190c25a8465033e) (w 0x134c1d4883f106a 0x120441f471d8af2 0x134c1d4871d0f43 0x25dc04f471d8af2)) (q (w 0x254619180a0928b 0x1ff44b5c4b5107d 0x15e426988350752 0x25440d2896a92fb) (w 0x134c41a83a912fa 0x67c4b549518af2 0x134c41a83a912a2 0x1c7401c87a10af2))) (q (q (w 0x1c762bc84d30752 0x66c23283230145 0x159a052c0a50352 0x15a62af8569121a) (w 0x69406347a18af2 0x62c23282f313d6 0x4140b383a90f42 0x25120d2c5790e3a)) (q (w 0x25fc2b481a911b6 0x1c740828167034a 0xbcc06341058af2 0x67c0cb84650f42) (w 0x59c38e81050346 0x20c03041058752 0x22cc4ae81fc80c3 0x8cc0b08133075e)))) (q (q (q (w 0xea425d84b50422 0x1b42bc84d3106a 0x15e43504105820a 0x4161d48105117a) (w 0x20fa0d2c2f30f61 0x134c08284810752 0x24d43d441058af2 0x1c244fd88af0ed6)) (q (w 0x4142bc84d31162 0x1ab41ab45698752 0x84438488b1136a 0x119410882d10fc2) (w 0x12742408643096a 0x20d41d487090ad2 0x212a2b4c1050af2 0x15a423e857909a6))) (q (q (w 0x168c11186168d43 0x62c06346ad8dca 0xea435082110d5a 0x15a423e81a51232) (w 0x161c29385a4818f 0x41406385ef0c3e 0x322063c5790752 0x198c3058217092e)) (q (w 0xea4082c5f70c3e 0x180c40585ec8ad3 0x1852372c6a70d43 0x23d437286811016) (w 0x15e41d48569092e 0x5cc41a80c70fd2 0x15a60cb818b033a 0x1314388880f0c29))))) (q (q (q (q (w 0x6740cb84bb092e 0x1fa40c588f50ad2 0xea42bc8835018e 0x185c262869c8dcb) (w 0x12ec37286470cda 0x62c47a8569020e 0xea441a80c70fd2 0x62c47a86a10af2)) (q (w 0x15e441a80c70fd2 0x3242fb45698752 0xea42b481048193 0x20d406387e90af2) (w 0x4160cb818b033a 0x412011c02301ad 0x6640c6802301d2 0x20d4063818b0336))) (q (q (w 0x1a9446f41058752 0xebc073806f0832 0x8c410580a712fe 0x20d406387e9020a) (w 0xd8c073418b8752 0x62c23e849703d6 0x414118820b014e 0xea406388350fd2)) (q (w 0x25340d280228317 0x1b240fe83450422 0x26b403480fb0266 0x10640b3806d02c2) (w 0x1afc073869d0b36 0x19b43158a0b0c2e 0xdec30186470ba2 0x62c25d837d06f2)))) (q (q (q (w 0x20d406387e90af2 0x26dc06441a58752 0x198c3058217093e 0x31c41a87e90c3e) (w 0x3260c583a90af2 0x32606481a5075d 0x68c019898d0149 0x1ff423280dd0906)) (q (w 0x1a448780e9020a 0x15e406486d112fe 0x8a052c835018e 0x27ac3528105833e) (w 0x25fc052832305e6 0x3a448786d100d2 0xea42bc80c70192 0x46403640a5906a))) (q (q (w 0x24140b3824a818f 0x1b4403688bb001e 0x7141798265138a 0x6fc0d18463077a) (w 0x2940ab81870646 0x16ec0ab89c51276 0x23ec03640c9814a 0x36a064c0c9014a)) (q (w 0x27dc1d080310e46 0x6fc27e806f141e 0x68c0d4897f0dee 0x1ff4232875b08ce) (w 0x61c4e286d10192 0xea441a80a502ae 0x1b7c34d800e814b 0x5dc33f40c983ba))))))) (q (q (q (q (q (q (w 0x36e0fe81ff042e 0x245a0c5c07d0bf5 0x37a0d2c16f03d2 0x10e2151c2a302ae) (w 0x144423342f38556 0xcac1b7805700aa 0x116c17780170556 0xfac2734323814a)) (q (w 0xacc12d814086c7 0x10e63a2800e8833 0x4ac2568153098d 0x2042231c249048e) (w 0xa8a241c1f90296 0x146a273c339127a 0x19e227ec08903ca 0x146e31285fd0e22))) (q (q (w 0x15a631187c90c51 0x15e613f83b30f21 0x27605181a10139 0x182c05680b50b45) (w 0x246c2cb464792ba 0x1a862ff865f0c7e 0x1a96073807d0ac9 0x1afe2c781c90c3d)) (q (w 0x17da372c8130c4d 0x15e432d46f79336 0x192e330865d0c96 0x200a38ec1e50e91) (w 0xcdc1c347458346 0xa1a3d0c3af0ed7 0x29445b47a98e5a 0x1f2614780968f63)))) (q (q (q (w 0x1f8639f819f0d95 0x200e05282e90655 0x202e30883b30c1d 0x1ada409c8c10bf9) (w 0x273a41ac083010e 0x8ac434483f8456 0x19d411185b09097 0x21e61c6887890d3)) (q (w 0x196433489370c99 0x2062326c3c90786 0x1641d248af86fa 0x6443b082f900ba) (w 0xbe608e83348323 0x74e0e9848f0705 0x11321c1c0851225 0x16821d2c4a900f6))) (q (q (w 0x10cc247c157132a 0x74c41383a50b4a 0x16742d783451316 0xe961c2846b0b4e) (w 0x1ab410d848f0b49 0x12742ce85af0b46 0x222c03d872e891f 0x24e41fc8833076a)) (q (w 0x1b242a0852f0922 0xce41a2898b1302 0x22ac1c28389074a 0x12742d3859d0b5e) (w 0x124203dc5b708d6 0x8921d2c46b07ee 0xe940e9848f03de 0x10cc21880970a1e))))) (q (q (q (q (w 0x16742d7870d1032 0x16dc1a083450b4e 0x27541f3407b80f6 0x29425e4225845e) (w 0x10c609981fe874b 0x16ca1cdc39b0e7d 0x1c2c24c40af815e 0x1266222879a891f)) (q (w 0x110c21f884b077d 0x24b42e5443f827a 0x22ea287c109021a 0x169e08c808d108a) (w 0xe962d385e10749 0xedc206810909b5 0x5b427a84f909c2 0x54409783c507da))) (q (q (w 0x5b6214872f1002 0x136e084810d0819 0x232a270c7750cbd 0x26227ac13d0886) (w 0x8443f540998182 0x17861cc894089f3 0xd6a385c99108bd 0x1cfe05980e70096)) (q (w 0x6023cdc9030bcd 0x73c07381b303e6 0x23423f5c63f00e6 0x34609e87d101a2) (w 0x19a42e682411311 0x21160f981b2904f 0x1c8a455c07301ce 0x179c09d85e90e82)))) (q (q (q (w 0x29c2f448b380de 0x197a45bc06f01ce 0x153c3c387410f76 0x213c38948c19166) (w 0x8d42da80ad0cbe 0x39c460867f120e 0x19042a7805500b2 0x1d04459806f0bce)) (q (w 0x1c4e3a083ae80b3 0x1f8c31387550491 0xdc414d840f084e 0x39c053871306ee) (w 0x22dc099867700de 0x16446a81670e82 0x9f445a40598bce 0x150420886c9076e))) (q (q (w 0x21741bc8353097e 0x173432f80b306f6 0xede33b86690c7e 0xdc433f829b11b9) (w 0x29c1bb83b700b2 0x19dc03780e70e26 0x1663a088b70266 0xabe15782bf10b1)) (q (w 0x29c00883b706e2 0x1bc3a0857701ce 0x1e1c1db42bf86ee 0x39c1d782bf0a9e) (w 0x22dc099805902b2 0x22cc03787410bce 0x15c02a884880b3 0x22cc02c88cf0a9e)))))) (q (q (q (q (q (w 0x7f202bc5e70c82 0x206c2bb4059842e 0x7f4108821d0b6a 0x1662f380590c4e) (w 0x5cc03781ad0539 0x22ac2cb41ad838a 0x92c0d680e6843b 0x59c0d6c62703fe)) (q (w 0xafe492844e853b 0x179c14e823f1135 0x7140f6821c853b 0x87614e821104a2) (w 0x84c34e816b0ca9 0x18fc2e6821d0c4e 0x1fb4363421d8cd2 0x1c40b584fe876f))) (q (q (w 0x189c33480e7035a 0xedc2cb85ff02ae 0x17fc0ab86270426 0x7fc0fe8173043a) (w 0x7f441382be80e3 0x164038867d124a 0xa443cc40718c4e 0x1e426687a0835b)) (q (w 0xdfc32f83a90ca6 0x19a431f85cd075e 0x1e442040ed81da 0x46c038421d85b6) (w 0x1e7c2ff816302ae 0x184c25d829d0bce 0x12dc0d6809680e3 0xebc1838377099a)))) (q (q (q (w 0x197c02482111322 0xea407381ff03fa 0x16433f80710ca6 0x19a431f85cd0c26) (w 0x109c431867e80b3 0xf8c2da837706fa 0xea432f84e111ca 0x165c42f85fe80e3)) (q (w 0x1c4329807500fa 0x4f433b80e700de 0x1662f3813300b2 0x1bc03e81c30bfd) (w 0x19fa038c05901ce 0x1eec1bb85b50fde 0x226c1d780ed0eee 0xea4073865f058e))) (q (q (w 0x1642f380710ca6 0xddc32181be80e3 0xebc33f81c50bfe 0x226c407824b0d3a) (w 0x39c03782c702ce 0x179c334863f0b9a 0x166038861300b2 0x1c625d81610bcd)) (q (w 0x7cc12481690ca9 0x19a431f85cd0c26 0x16407d87970c4e 0x8c410540758e82) (w 0x6dc0e3817300ea 0x58c08880a7036a 0x1e5c31384bb0bce 0x1d63a0805901f6))))) (q (q (q (q (w 0x35400e83970cbd 0x184c01886ff016a 0x17fc03486850192 0x29c2f3864100ea) (w 0x1c407d874100b2 0x15dc3a0805901ca 0x1d60c081b680e3 0x17fc03e81630222)) (q (w 0xea437886530192 0x2b4055865f0c26 0x190431f80710b6a 0x1d0402c84bb0bce) (w 0x714125862680b3 0x226a038c49b094a 0xfac038867d0d46 0x1d040b385e7089e))) (q (q (w 0x27e433e405980b2 0x3e40ea85ff00e3 0x25a403840ad8496 0x194c1d486a080e3) (w 0x2b4120807111fe 0x2b602c85970e82 0x6942ff87eb0cf9 0x179c056862702ae)) (q (w 0x15dc02c85970e82 0xea447f8652815b 0x3b61d7837d0cbe 0x1643a080ad0cfe) (w 0x19fc3a080ec815b 0x69437240ed80b2 0x15dc038867d0bfe 0x179c05680ed12d2)))) (q (q (q (w 0x1b0202cc0590b2e 0x1cfc2664071832e 0x2b645a87c90542 0x2b2076c0590f35) (w 0xc1c334863f0b9a 0x19dc3a083af06f6 0x18ec22f40ad81da 0xa44238877e81db)) (q (w 0x29c07380ed0696 0xb343e1829b06e2 0x19a431f85cd04f2 0x1d041d7830706ee) (w 0x1224056865f00b2 0x208440e40f98ce2 0x1b220d2c42b0f86 0x18fc2e6828f040e))) (q (q (w 0x1bc18387410cd2 0x6b602c80570c26 0xb3414d872306e1 0x3e4197806f035a) (w 0x19c40d283770ca6 0x2b432f84bd088a 0x1d041d786770bce 0xa9423f40f980b2)) (q (w 0x19c424280f9062e 0xddc2f384bd088a 0x197c02c8741075e 0x10144ed40ad815a) (w 0x15c103861281f3 0xb3413c832f00de 0x69422486c901f2 0x18fc2e68671124a)))))))) (q (q (q (q (q (q (q (w 0xd141d783070cd2 0x1d0433e83390ca6 0x19dc2f388f900b2 0x1cea02bc059015a) (w 0x19fc056c80107d6 0x222a07cc67700ae 0x3e433e848b02da 0x1cbc148898b0a56)) (q (w 0x19dc02b867f1002 0xebc334863f0b9a 0x15e02c879b0e82 0x16608c811b05a9) (w 0x3e60738845048d 0x18a20aec15d0979 0x161c0b6c1df067e 0x22c35b861d0102))) (q (q (w 0x46c30d86e3027e 0x22e4a986c102ae 0x22ec2c3816d0c39 0x1b044a9808b010a) (w 0x5b60c2808b82ae 0x46c19f84af0c51 0x175a0d2c1570c3a 0x186c21c815702da)) (q (w 0x161c1c184450236 0x5b60ab85d7034a 0x4fc0c2878f108d 0x22c08d81570dc6) (w 0x22e0ab85d702da 0x175c0b6c11b095d 0x111408d833502ae 0x55c2eb808b0782)))) (q (q (q (w 0x2564496861e830b 0x189450786e30266 0xcd41d886c10116 0x61c4a981df0236) (w 0x55c2eb8445030a 0x22c19f861c8117 0x7740ef85870c52 0x55c2eb818712a6)) (q (w 0xa6c3b6408b830a 0xdc4318820c830b 0x1dbc206829b0266 0x2dc07341a58852) (w 0x6fe1d98420835b 0x1c3438f835108ad 0xb320e1c46b02ee 0x9fc18f833705a6))) (q (q (w 0x9060268458840f 0xa761bc837b0d91 0x167a152c87b00ad 0xafe1cc823b1262) (w 0x161c07481a304a5 0x3cc2c3823701e6 0xbbc3a6846485a7 0xd041fb887285b7)) (q (w 0xcd62358491075a 0xcfe127816f0b01 0x16242bf8335038a 0xafc02b80e90b36) (w 0x166416d80f30b0e 0x3cc2c380e905a6 0x3cc2c380e909de 0x28140798587046e))))) (q (q (q (q (w 0x24ac02b42bf93e6 0x8ec38f859b05a7 0x163c05a841f0422 0x55c2c189f3057e) (w 0xb6e2c080f30b0e 0x59c24a84270899 0xd46074825304aa 0x23121bfc1a31151)) (q (w 0xede117884b0902 0x99e13382630fa1 0x219406283ab1205 0x13d400743f7845e) (w 0x99c06883bf07ee 0x8bc454813d00b6 0x1a9406f40d1876e 0x2344074816f02ae))) (q (q (w 0x8bc0ce820b014e 0x231c12840d181a2 0x346036822f01a2 0x15a1dbc89f00ad) (w 0x89439a43f788ce 0x12ec06886cf07ce 0x5d60ba81f8844b 0x279a1f3c3e10c71)) (q (w 0x14240ec44058902 0x10e608889008843 0x1892233c7b100ad 0x1712238c62b1432) (w 0x24fc3b5448b8faa 0x125424580e6892b 0x187431086190b82 0x169426983af0716)))) (q (q (q (w 0x3cc2c3448b814a 0x3a44d589f289c3 0x15060b7831889eb 0xb1a10ec0b30439) (w 0x120a163c1670266 0x15a241c12b02ee 0x7a43ed454f8dae 0xbbe17780568aef)) (q (w 0x15a0c3c18700ad 0x11f402b418d831a 0x1206240805688fb 0x15a230c46100ad) (w 0xeec02b446588ca 0xf0622883c08777 0x15a17ec45105f9 0xbd402b42e985d2))) (q (q (w 0x117622e805685eb 0x15a23dc47b00ad 0x1cb402b45818d9a 0xefe22883be8b13) (w 0x15a2cbc76100ad 0x1d6c02b459f8f02 0x1736228882c8b6b 0x1fda2ebc69300ad)) (q (w 0x1a0c02b45e788a2 0x184e22888288bff 0x15a2f1c5e300ad 0x21f402b45bb8b76) (w 0x189e43880568c33 0x15a318c86f00ad 0x22b402b463f8daa 0x194e49e80568c83)))))) (q (q (q (q (q (w 0x15a32fc77d00ad 0x25fc02b4669928e 0x19de3e980568ce3 0x15a33ec95900ad) (w 0x1b2c02b467f92de 0x1a4e42980568d07 0x15a350c9f100ad 0x114409142ed85da)) (q (w 0x1a9641d80568247 0x15a143c28700ad 0xf5402b445b88b6 0x1b2e4e7805687ab) (w 0x15a141c28300ad 0x114417d46cd8ea6 0xbde22882f685f7 0x15a23cc47900ad))) (q (q (w 0x1ff402b46d58db6 0x26e04d80568daf 0x15a187c451061d 0x1f8402b43dd87ba) (w 0xc8e19180568db7 0x15a372c7a900ad 0x114406d46f18fd2 0x296052805681b7)) (q (w 0x15a273c4e700ad 0x65402b42f385e6 0xe6e1cd8056832b 0x15a37fc83f00ad) (w 0x114432643a5874a 0x123e247805688a3 0x15a326c75700ad 0x64402b47139006)))) (q (q (q (w 0x5760ae80568323 0x15a202c40500ad 0x13ec02b472d9396 0x122e245805689f7) (w 0x187a02bc79300ad 0x83239ac6230f46 0x22e2318c6310642 0x724123474185de)) (q (w 0x1d4e1d9840c8e9b 0x1d561f1895f0819 0x207a3abc3e30bf9 0x33406c475b85a2) (w 0xfb448a405380a6 0x36607785b2819b 0x82a16bc34505ad 0x160a3b0c0d70336))) (q (q (w 0x3bc2d0476b81e2 0x1df607985ee8edb 0x1db63be886d0ed9 0x1daa04dc3bb0135) (w 0x127c301476b8eda 0x1c523b6c5ed0ed6 0x1c5617c811d0762 0xddc1c880f70b51)) (q (w 0x2c00686ee81ef 0x10d425645a9800e 0x12b64f0890e886b 0x1df6003800b0ddd) (w 0x1b23c0c0ef0aad 0x27cc368823b083e 0x1e3e07785ac8f0f 0xe763c3839d09a5))))) (q (q (q (q (w 0x194c35e80550c99 0x29422d836f0056 0x1dac1d7445b85de 0x1b222dc45b06ee) (w 0x1f0c0a0474f8e9e 0x17e41998337075e 0x37c1a6876b0be2 0x37a0a0c40308b6)) (q (w 0x5060a0845b063a 0xf9a2f8c3370ecd 0xf9e25d826b0802 0x3c144813f0781) (w 0x6c05146e78dce 0x1e4e0e582468ecf 0x19823cbc4710c51 0x1cc4315479b8542))) (q (q (w 0xa6c16647318d5a 0x1ec62d380408f53 0x9e013802b01a9 0x1a02015c2d1063d) (w 0x1ab430247c9947e 0x9c26946ad8e62 0x2544e4402781d2 0x1f4e17e82868e63)) (q (w 0x55c001886d011d 0x124423587c88fab 0xc0402787dc8fc3 0x13e073827f063e) (w 0x1ca4124830b130d 0x1b5c06b43019116 0x1b6a185c0bb05ea 0x252451d46d786ee)))) (q (q (q (w 0x120c40747dd83be 0xe72241c217093e 0x96416647e38732 0xef430c425984b6) (w 0x1fa610a897a84b7 0x1e9a37ec6fd0495 0x9437447a78882 0x96431d40258052)) (q (w 0x39c05984cc8c77 0x161c368870b0c76 0x1fae12c85c10c42 0x1b2a3f7c2311325) (w 0x1cf420847f78462 0xa1c36d47fd8806 0x208605283aa9007 0x176a413c2310cd1))) (q (q (w 0x20a61e9845904f2 0x9be173826f06dd 0x3c3e8811d077d 0xd208ec2670a9a) (w 0x4f42f440358206 0x19e17580668207 0x1d612c80750f3d 0x1dc2173c1c9093d)) (q (w 0xac413b42eb87e6 0x4344e685c887e7 0xbd42cf454d820e 0xbe41f3894b001e) (w 0xf9e25d83cb0776 0xea43b8c4dd0545 0x1bc3638564905b 0x2ac4f781730f3e))))))) (q (q (q (q (q (q (w 0x157c2bd85671382 0x20b44f283a90546 0x157a416c82d090e 0x20b42ae856701d6) (w 0x1502075c3a90546 0xb1c0fe45418202 0xb1e10a80ab0492 0x21fa2aec9ad0539)) (q (w 0x157e25d886b0e1e 0x96414e828f1169 0x19bc4d683af1077 0x196c1df868b0abe) (w 0x37c1d480a500da 0x19942e485fb0316 0x9643ec455f84b2 0x1e7c05381028fb3))) (q (q (w 0x21060c188c8907f 0x10540db84cb12e9 0xc7a422c25900fa 0xeba424c8ed035e) (w 0x171408b827f0f86 0x96426584cd09d6 0x1b0436380409097 0x29605285e28d83)) (q (w 0x22aec2590ab9 0x964265400184b2 0x133612c84cc8997 0x14e22f1c2590f55) (w 0x964134453984b2 0x144e12c851284d3 0x25a363c2590d91 0x96426f409784b2)))) (q (q (q (w 0x12fe12c84be89bf 0x1762261c2590985 0x9641e645d984b2 0x1b2612c885a879b) (w 0x1f2a3d5c2591131 0x96449f47cb84b2 0x216612c898090a7 0x26b242dc2591315)) (q (w 0x9644df485d84b2 0x219612c899c90c7 0x6021c3c259070d 0x96405b418184b2) (w 0x117e12c845e816f 0x19522d5c2590b55 0x96434e465584b2 0xd2e12c834a8d3b))) (q (q (w 0x1e822e2c2590b89 0x9640e947a184b2 0x1c2e12c870a83a7 0x267a23ac25908e9) (w 0x9640d6486f84b2 0x21c612c8998835b 0xa720bac25902e9 0x964076429d84b2)) (q (w 0xcd612c833481db 0x13a24ac2590929 0x18c4036404f84b2 0x18c60f782a284b3) (w 0x1f52126c0cf0499 0x1f4c45247d58012 0xbe622282f88fa7 0x9ba3a0c3a90e81))))) (q (q (q (q (w 0x3bc411426f8752 0xa5e14b803e90e7 0x21ee302871f0bdd 0x189430888f10cf1) (w 0x14e243ec67b0bfa 0xebc3e183370666 0x19b41a682c71133 0xea415181570c56)) (q (w 0x1b9c0c3489b83de 0x1c74440846f0102 0x12ec0f286e30236 0x226a38ec06d0752) (w 0x60c162489b923a 0x79434d86f9001e 0x226c32b489f80da 0x55c31580f30752))) (q (q (w 0x192444f86170e3a 0x6dc0bb85808e3b 0x3e434e81c5098a 0x174433685410c56) (w 0x195c301807d0c2e 0xea425d857b1402 0x166c2a0862a8b03 0x226e07880f30af6)) (q (w 0x125a2c0c06d0b02 0x227e0f584138826 0x195c03e80e7014e 0x180c0368a011136) (w 0x28022c0c3a90b02 0x16061d485810e3a 0x14842cd886d0c55 0x1f2232bc0f101e6)))) (q (q (q (w 0xdba2c0c3a90b02 0x12fc363471d85de 0x22ae1de859e9137 0x1eaa456c0f30c55) (w 0x24b4205814f829e 0x1f0c2e248b38542 0xee2460c4cd116f 0x113c12582490262)) (q (w 0x9fc42880b68263 0x139408a47df8fbe 0x139642e84c6822b 0x2042374c0690dd1) (w 0x5dc0fd864f0426 0x12fc14e48c5838e 0x232e25f84c6918f 0x234a467c3390dd5))) (q (q (w 0xc437748d18672 0x1b440748043008a 0x1e9a021c90f09a6 0x10a41f14045827a) (w 0x2356338800e87c7 0xcc41d480b50d65 0x6dc037807d0546 0x1ae40bb81330c9e)) (q (w 0x3c13083e90222 0x5221f4c511088a 0x14440d583e90f4e 0x50a1f4c00f04c2) (w 0x17cc24c81490882 0x98c130851107d2 0x1b20a1c8d5001e 0x144400782610932)))))) (q (q (q (q (q (w 0x98402285368293 0x10041f242338466 0x48609e84410242 0x51422285110f59) (w 0x9840a482330242 0x50c288800f04d6 0xf843c6855a8243 0x3c1308511008a)) (q (w 0x48435a81490286 0x4861f1855a808b 0x482022c6ed0089 0x1c84359806d04ce) (w 0x34438c41218976 0xfb425b82870922 0x8041368267087a 0x12ec390846108d2))) (q (q (w 0x48432484790c8a 0xf7435e83f7040a 0x99409980450a7e 0x486036800f0a22) (w 0x32c060839d109d 0x192415086330e42 0x156c1d989a30822 0x4cc090806d04ce)) (q (w 0x12ec022853f001e 0x48422181468243 0xcdc3ce412180da 0x9fc16c821d0dc2) (w 0x514385807e828b 0x5ec26184cd09aa 0x2d4347864f03fe 0x1e8c31e813d0d72)))) (q (q (q (w 0x3c29985290266 0x1acc022853f00da 0x13642e286ae80ff 0x156c150873f099a) (w 0x2644299852904ce 0x516359800f00da 0x5fc2f583310d5d 0x1bc02480010a02)) (q (w 0x1ae405a868f03fe 0x1acc2948133028a 0x1fe03f8821001e 0x5160ab816f12c9) (w 0x11409081478efa 0x1fc2b5800f00da 0x109c3a9407f801e 0x80c102836107ee))) (q (q (w 0x99409980cb06e6 0x210c32480f704c6 0x156c288855704d6 0x1b42b5814704ce) (w 0x11429f807f0242 0x213c1b940f7801e 0x99407b86b10293 0x1adc0f7834d04c6)) (q (w 0x484036856b028e 0x3de007804500fe 0x3da0a4c0a70291 0x484036856b028a) (w 0x162a07bc00f008a 0x17cc03781730e56 0x1e7c07381ff0ebe 0x52435c800f0266))))) (q (q (q (q (w 0x15ac0a3826304ca 0x3c090806d00fe 0x23b207bc04501ee 0x1bc19841458222) (w 0xea439080a701ce 0x15ac0a380f70d5e 0x114090806d00fe 0xa443814045801e)) (q (w 0x1c4440407f8496 0x19b41a2855c80e3 0x1c2a07bc37d0ba2 0x2cc2664121899a) (w 0x17e4385863b01ce 0x158409041478b7a 0x5bc50141498ae2 0x39c3f580b30292))) (q (q (w 0x1b40a380730392 0x206a0bdc1c50122 0x1afc036856f046e 0x5ee048817b0bee) (w 0x15bc330816f0745 0xe840e786bf00da 0x5fe04881e30bee 0x16bc2ce80b30241)) (q (w 0x51c039852701ce 0x1faa090c17b02fe 0x58c37e814902de 0x6d40d9811102f2) (w 0x2440a3806d00e6 0x1bf40b7861e8293 0x1b42b7811102c6 0x5240f185f7036a)))) (q (q (q (w 0x48604884bb0242 0x134409680630125 0x934058886308ea 0x54408c83950c16) (w 0x91c37e83430422 0x171c32c86330496 0x18e05381570c3e 0x198c231834710b5)) (q (w 0x196405b87db0426 0xea42e384cd097e 0x24c43f824c8127 0x132c08785df001e) (w 0x29c2e386590c66 0x75433081d1038a 0x187c25d80e700c6 0x484036811902ae))) (q (q (w 0x182a049c3a91042 0x2a405885ad0d0a 0x48407380a70126 0x198425783a91042) (w 0x39c036806303aa 0x4840ab861f0976 0x198a031c3a91042 0x3b41d7838913f2)) (q (w 0x19642e3806313fa 0xea441081210122 0x39c05984be80c7 0x11a42e940938c76) (w 0x42c08685cf08aa 0x264438586c70126 0x4661a383430692 0x4b61e283c70891))))))))) (q (q (q (q (q (q (q (q (w 0x208409080630232 0x55403f40638752 0x1b208cc44f089a 0x27e42cd412182da) (w 0xc3a0a4c58f0f76 0x126c446832d00be 0x1b404481e50d36 0xea441081210292)) (q (w 0x10c4405412180c6 0x217c0b089050c8e 0x28400f803901f6 0x3c1398311013e) (w 0xb4402f845905fa 0x7e34d84bb04ca 0xcb4145819b0d31 0x24cc34d8173003e))) (q (q (w 0x22403683a91042 0x187c05a8604803f 0x7e0ee801e8073 0x7c036808900e1) (w 0xd045048096803f 0xd144c8857f0b22 0x161c1d485990b1e 0x18c090801f02ae)) (q (w 0xd142a38598803f 0x1644073885d0d8e 0xc1c1bb89910afe 0xb3414788c680e3) (w 0x1c4090c0b306a6 0x15fc3dd83af0b36 0x1c62c1858f0b22 0x198c2d680fb1375)))) (q (q (q (w 0xddc36383890716 0x25dc3b34149860e 0x21fc19081c501f6 0x182c2f481b30b5a) (w 0x218c02381790152 0x3942b78149097e 0x18c00f807100da 0xea431980a71042)) (q (w 0x6da054c3af0242 0x5260bb869d098a 0x187c0a4889f0c15 0x1984072856f0a82) (w 0x29c09080a9068a 0x7c038806d0976 0xebc1d4882100c6 0x27c07d88bc8153))) (q (q (w 0xea424b81a9090e 0x1d4c140415583d6 0xacc15b81330cba 0x72c04b839f1146) (w 0x12ec0aa8661068a 0x18c00f807100da 0xebc18383171042 0x27b20aac3a90a4a)) (q (w 0x55430f81618202 0xea4031801f00e2 0x11a425a866280e3 0x1c7c22b82110946) (w 0xb84038860b02ee 0xea441083170ade 0x1bc1d7830706ee 0x1c629a80e700ee))))) (q (q (q (q (w 0xed41eb84c5089d 0xa44166834f0926 0xa7441d8345051e 0x150c2aa80710f76) (w 0x39c03b84cd097e 0xea441084bb0152 0x1d5a038c3af060e 0x12dc099813d084e)) (q (w 0x2a61bb88370f6e 0x115a0aac4c31385 0x12416f81fb0e2e 0x39c05485ed02aa) (w 0x17dc3dd81210c06 0x18c00f806d00e2 0xddc18b83a91042 0x125c2e74063875e))) (q (q (w 0x11540e2848d08d2 0x41c08685bd0362 0x1c61d488210216 0x7c038812d00c5) (w 0x18e0aa868e803f 0x1c642e83410d8d 0x1c7a054c341012d 0x18dc105416d8422)) (q (w 0x1407489ed0312 0x6c04e417b803e 0x27b4377809d810e 0x5ec00f80e9095a) (w 0x1bec4f684d282f7 0x1b400f80e902f6 0x5fe0b78a1082f7 0x1e120cdc0e904aa)))) (q (q (q (w 0x2401280230e72 0x1ef44748656804b 0x193c09987390ef6 0x109c01280c90ed6) (w 0x3cc05a861b089a 0x208425d816700d2 0x134c1d4895701d2 0x1b40cd87ff121e)) (q (w 0x9da012c01f02f6 0x27c38281a3062a 0x8c06b803300ba 0x5ec07483a900a6) (w 0x186c2698069121e 0x7c036819b106a 0x234c19a865680a7 0x1c140e281eb102e))) (q (q (w 0x1a448780e9013e 0x186c41a85c109a6 0x1b40cd83a91042 0x14e00f80f300a6) (w 0x9da0bdc70d11a5 0x2334160801d00d6 0x1ccc021884d01a6 0x14c00580090062)) (q (w 0x66c269890f004a 0x1b400f80e90976 0x3a439987368013 0x96269890f0062) (w 0x1b40bf80e90e95 0x195c41588d28087 0x69c11e819f092e 0x10c26989570422)))))) (q (q (q (q (q (w 0x7c1d488210012 0x14e07885988013 0x8ec2c281c30cad 0x208420f88870422) (w 0x28141d4889713e6 0x13d402981570ed6 0x1b400f80090da2 0x6ca004c01f01e2)) (q (w 0x7e0bb871f09f2 0x28140748237067d 0x1d12029c0f113e6 0x14c07882bf050e) (w 0x161407882da82ff 0x68c0cb84648337 0x35c1688a1e832f 0x3a414381a1032e))) (q (q (w 0x166c1be805313e6 0x3c415f858f02fe 0x14c116819a80a7 0x166a029c9f301e2) (w 0x8b411d85850386 0x2854127417f8422 0x27cc0bf8a0501d2 0x166a0cbc1570ed6)) (q (w 0x65c0e2833506a2 0x13d42cc805302fe 0x15fc0ab876b13e6 0x14e07882bf0b1e) (w 0x14a03dc07b0b71 0x5fe50a823713d2 0x119417782d30f1d 0x148407789df00f6)))) (q (q (q (w 0x69c0cc84970422 0x5fc02981e70472 0x3a402981e704a6 0x14c07481e71186) (w 0xa62029c0531422 0x24051832f0026 0x5fe02986d08147 0x3a40bf809d121d)) (q (w 0x2ec1b6409d80a6 0x1bba0cbc00905e2 0x274004819711ae 0x1ba20cbc05309a6) (w 0xbc09981f90422 0x1bbc01887ff02ee 0x243c36884d3013a 0x1aac01f402f80a6))) (q (q (w 0x24017876b0112 0xe5c00e803101d2 0x1b9448786d10efa 0x27437780bf032e) (w 0xe5a017c05309a6 0x3404180650e0a 0x134c3688197005e 0x195a017c053121e)) (q (w 0x2417880bb0a3a 0x9a05dc05309a6 0x22b4377839900d2 0x134c368809d0176) (w 0x1cba05dc02f00a6 0x7401e80bf82ce 0xa9c1c9894304ee 0x1b4407480310556))))) (q (q (q (q (w 0x98c029890f09a6 0xe5c00e892e832f 0x66c0cc80d68337 0x1bbc03282f100c2) (w 0x1b4404e80e9032e 0x98c029890f09a6 0x134c01780bb0e8e 0xcaa017c09d00a6)) (q (w 0x90c4aa40618012 0x17445f40bb8e3e 0x22d44a14197925e 0x250c00487a48333) (w 0xa2c4ab8279116a 0xbc0298293013a 0x2417483268337 0x68e00484168343))) (q (q (w 0x1bc186835d0175 0x3a4004832f064e 0x1b205dc06b0342 0xa4122816702be) (w 0x1a401180d50422 0x134c01886d101d2 0x72c0da8111121e 0x70e3b5806f11a6)) (q (w 0xee01d89791215 0xa84092854f1285 0x29c014835b02be 0x25416780d50586) (w 0x3a401d803d003a 0x243c26980310da2 0x255c0e1806d0077 0x27437786d10346)))) (q (q (q (w 0x1f4c2e682d1065e 0x66c0048053064e 0x1bbc01880bb005e 0x1ffc48784d3013a) (w 0x1b440cd81a30ed6 0x20c197403d80a6 0x1b44004819b007a 0x23dc06a403d80a6)) (q (w 0x1c1401b82770582 0x20c0748009125e 0x243c26986d100ca 0x66201bc0530b52) (w 0x4a40db40bb8bae 0x53445a8811024b 0x21ec0bb864f12aa 0xcac03780890ed6))) (q (q (w 0xe4310800905fa 0xb0c05d8053005e 0xa4c14582770572 0x255c3ff86d104f2) (w 0xdc2d4803d005e 0x143205dc053013a 0x1b41dd813f0536 0xe44ab825f06b6)) (q (w 0xdc377803d005e 0xc9c1688053013a 0x15b20afc0bb0012 0xec28688d30762) (w 0x1b409f829b0596 0xb440af825f06b6 0x24143832f064e 0xf4017803912ae))))))) (q (q (q (q (q (q (w 0x68c04e80370dde 0x173402986d10176 0xde01780090176 0xdc1398275059d) (w 0x1bbc4bb8882806f 0x224c20e82ad0552 0x24e40e288af084e 0xefc0bf809d01d2)) (q (w 0xbc2d4895709a6 0x14c469846b0d16 0x215a01dc053115a 0xecc3d1845503e2) (w 0x14c469846b1286 0x255c34588ad0076 0xee02987ff005e 0x115423684cf012d))) (q (q (w 0x68c3b5817707ea 0x10b43c8827904fa 0xfb434483b30856 0x65c194403d878e) (w 0x9c437789770516 0x2420e82ad0552 0x243c269809d01d2 0x102a05dc0530b52)) (q (w 0xf61d982a1007a 0x250c44987990175 0x255c1df83ed007a 0x1ffc01d868b11a6) (w 0xee017817f00a6 0xa2a01ec08308cd 0x3a4004832f052e 0xf43778031006e)))) (q (q (q (w 0xec269809d02fe 0xd5a05dc053121e 0x22b44ab82d106fa 0x7411e879500a6) (w 0x35406e80a7007e 0x1bbc01880bb0e62 0x2740748009121e 0xa1c02984d3006e)) (q (w 0x5fc01d803d005e 0xc3c404849a8077 0x2243b58955038a 0x274004812300de) (w 0xcac38282f6807b 0xf404180650de6 0x1b4448784d30012 0xec02987ff00a6))) (q (q (w 0x14c368872d005e 0x67c069403b8076 0x24195809f00ba 0xcc032808301d2) (w 0x24379800d04ee 0x17638f876a807b 0x19404187050079 0x14c2698053121e)) (q (w 0x126c14a8846807b 0x2ee04481a303ca 0x2439d84fd00b9 0xddc4ab80b502f6) (w 0x205c45687ff042e 0x1f3401782870bce 0x134c01d8009062e 0xb5c469405d80a6))))) (q (q (q (q (w 0x37602986210b82 0xa6c21383db0845 0x250c1ac8449064e 0xd5c4de813305a2) (w 0xfac27e876b0c9e 0x17401c80dd0e76 0xa1c2f38817115a 0x2418b87cd06ee)) (q (w 0xbc4ab87ff09a6 0xcaa02ec03b00a6 0x1ac17e89c9012a 0x1ac082809e812b) (w 0x24044832b05fa 0xf4269802f01d2 0x5b2035c05d00a6 0x25406a8023014e))) (q (q (w 0xdc01780e90012 0xf437780310ffe 0x14c48784d3013a 0x1ae035876b00ba) (w 0xb2204ac3250341 0x27c04a82770876 0x7411e81a7033e 0x8c014803f0d26)) (q (w 0xdc07480d5004e 0xbc00483170f9a 0xf437780310076 0x14c48784d3013a) (w 0x134c034806b00ba 0x7602986d100a6 0x8e034823101a5 0x14c36884d3017a)))) (q (q (q (w 0x8a013c0e9003a 0x3a401386ef0172 0x134c368801d013a 0x624033402380a6) (w 0x20c032870504ee 0xc401986ef0172 0x134c48785a90046 0x7404e80530da2)) (q (w 0x8e4368942803b 0x36401180f10b29 0x9e00481928047 0x8441288167089d) (w 0x11a433d838d0956 0x24242d987db07d6 0xbe25281ed092e 0x1de42ad87d50b65))) (q (q (w 0xcac00b806f0106 0x18440bb845705a2 0x125c234872d005e 0x55c2fe802303da) (w 0x1f542ad402f8012 0x2419580170106 0x13043c5867a8063 0x5dc07e803105a2)) (q (w 0xce0ab85fd0c22 0x86426584f10271 0x2ac03b864f0e3e 0x79c019403793de) (w 0x172c30880370b66 0xbc33c81570bfa 0x124201bc4370067 0x8c421403b839a)))))) (q (q (q (q (q (w 0x4c0f380a0807b 0x25dc2ad81a9065e 0x89401480c31152 0x12f411789610d9e) (w 0x18f40b9803d0cf6 0xdc2d980330012 0xcac16884568027 0xa4454897708d2)) (q (w 0x8bc00489610d9e 0x258c45387268053 0x19ea014c029033a 0x16cc0098029007a) (w 0x4e31e8033006e 0xd141a085e3075d 0x1a3c4c880708053 0x1bc3bc85b28067))) (q (q (w 0x1974177867f0062 0x199c2e583450066 0x19e40ab85fd0046 0xc63088013005e) (w 0x16cc1aa88430cf5 0x156c33e87d5018a 0xc401180870106 0x4e009867f0026)) (q (w 0xdec090807101cd 0x172c1a28031875e 0xde32e80230cce 0x17f401786790026) (w 0x1a3c308401382ae 0x24243e785b2805f 0x194401183390cf2 0x19740ab85fd0026)))) (q (q (q (w 0x194403e8023005e 0x19740ab85fd0026 0x1f401180e6805f 0x55c2fe80130ca2) (w 0x16cc07e89ba807b 0x184401e80a70156 0xe644f785b2807f 0x4c328807d007e)) (q (w 0x55c2fe8611005e 0x86c21a8268805f 0xfe0ec86c50a12 0x14e00983370ca1) (w 0x2440298125007d 0xbc33d8333047e 0x194403e861102ee 0x199c0ab85fd0026))) (q (q (w 0x86c465403f8b96 0x2c401f81cd0e1a 0x1844017867b0f3e 0x55c2fe80130ca2) (w 0x6cc2e586670046 0x17f403e861102ee 0xfe009865102ae 0x1712029c54100d9)) (q (w 0x194433385cb0d92 0x17f4011879f0026 0x1844009865102ae 0xbc33d803f0712) (w 0xfe1c485c4805f 0x1d8202ec023075d 0xe342d980fd045a 0xf4053805d06ee))))) (q (q (q (q (w 0x4c01780d10cf6 0x1b44ad85748027 0xc00882ae805f 0xb3413c832f011e) (w 0xdc41b7829b05e2 0x39c2ba80a702de 0x8c1d7837700e6 0x165447e81570bfa)) (q (w 0xea447e4011805e 0xa72008c02f0022 0x172c38583af0126 0xd1c32e80230cce) (w 0x1b4008802f0b2a 0x11ac25a867a8023 0xed2017c37708d2 0x89c4198885079e))) (q (q (w 0x144c2a1838706f6 0x21c408784cf0a46 0x172c0178491025e 0x18941a083450cce) (w 0x54410883390022 0x189428d8247075e 0xbe24481ab0022 0xeba01ec0790999)) (q (w 0x28042a383770f0e 0xeaa02ec00911de 0x13d427040658012 0x1ae380881480cf) (w 0x1dcc1ec86c910b5 0x16440ab8587042e 0x4a4425408f8afe 0x1e7c4aa81b70162)))) (q (q (q (w 0x23c2c1896702ee 0x242c6857f0b22 0x77c00a8496811f 0x23c513858b002b) (w 0x23bc2c6833700ba 0x1ac0ad40938012 0x24c2c1879f014e 0xcdc477808f144e)) (q (w 0x17424e80090b1a 0x23e00488ef00ce 0x1f6401e852f05c9 0x1dcc1c4885b0d8e) (w 0x161c10b83d90162 0xccc2bf859102ae 0xd3402e858d066e 0x23bc047806500ce))) (q (q (w 0xeba049c5850012 0x39c364809590b6 0x16442c2809312ce 0x1742c683370afe) (w 0x17600488ef00ce 0x11f41b38701092d 0x23bc032805d0cee 0x37a02ec08f0012)) (q (w 0x2431782a3002a 0x17400488ef0676 0x1b541fe8390802b 0x1c04209405d8db6) (w 0x171c027865a80cf 0x24e0538066811f 0x1b204ec2130491 0x4440da409f887e)))))))) (q (q (q (q (q (q (w 0xda43e840a18dfa 0x21c43a640b98206 0x34e37c800e817b 0x12ec37e81c509c6) (w 0x1d2406940d5802a 0x59c12581c509c6 0x18bc30e811b1452 0x5400480df0546)) (q (w 0x220404086e681a7 0x1bf40e286e30e92 0x46c00a80090976 0x1fe206cc06d0116) (w 0x3c24a89710fde 0x28c417c83af0222 0x182441f887f0782 0x19ac2e786290292))) (q (q (w 0x1f425d83390c8a 0x364361879f014e 0x34e036800901a6 0x1b1a06ec4870029) (w 0x16f42f688630f82 0xe5c06b41038bf2 0x203c356860701f6 0x35e0b381710492)) (q (w 0x5dc0bc88430359 0x58c08881b70216 0x69c0d4810301ae 0x1cec0f583eb092e) (w 0x29c1a680150976 0x37413d858101ce 0x45c26584ea81af 0x1b2401f85808207)))) (q (q (q (w 0x188430283af01ba 0x37c07380d70b82 0x39c05380670012 0x16f446083ae807f) (w 0xc7403e80790bf2 0x37c1998337007e 0x36403683ab0012 0x233c01fc0d30012)) (q (w 0x19e01f88d30012 0x1082069c0f30115 0x6dc094811709d2 0x54048817712aa) (w 0x1bac03e84890796 0x1aa06bc0f30012 0xeac06b87ff0182 0x34c3b580670012))) (q (q (w 0x217a01fc03f09a6 0x5400482a30f8a 0x52033c00901be 0x114212406b8192) (w 0x1ee2069c00d04c6 0x2e430440d780fa 0xfc1d583bf00da 0x1f0c1e640b98012)) (q (w 0x19cc06cc3af04fe 0x18c406ec54d0672 0xd34201803f0172 0x52205cc0090756) (w 0x188c33285fb0316 0x34a082c54d0976 0x1062069c4bb000e 0x9fc1d78333066e))))) (q (q (q (q (w 0x45e307860d08fe 0xa8c082854d01b1 0x100c08b8009007e 0x34c03582a3069a) (w 0xefc00483ab1296 0xbfa035c06d007e 0x1ac3e88a3506be 0x1b400483ab0172)) (q (w 0x211a035c03f077e 0xd8c25740b9828a 0x34e00a81e50936 0xb141d5411784fe) (w 0x1b400480670306 0x4ec06285e8824b 0x1143bb41398ab2 0x4e40c18783058a))) (q (q (w 0x20404283ab0672 0x2400a806d10be 0x4143074125824a 0x39a082c00901be) (w 0x6e406a40938126 0x19c42f8003058a 0x2431782a3002a 0x1602033c0090c3a)) (q (w 0x4c44fc852b10b6 0x19942e48673075e 0x1f0c12e40d58c46 0x19ac1d7827f063e) (w 0x4c619b83390b9e 0x2e433c4117822e 0x45c037831d01a6 0x19c19c833701aa)))) (q (q (q (w 0x2401f806b0756 0x22dc1d7406780da 0x19ac18e806b807a 0x2e619c81310b9e) (w 0x34e0f2811f0379 0xf4c25f83c50d8d 0x3643e188510766 0x3562a683af04fe)) (q (w 0x4c61998117866e 0xfc0828065069a 0x416004806701be 0x3542af80930ce5) (w 0x41419c8333066e 0x19c06f8065069a 0x24a033c03f0012 0x252c064409380fa))) (q (q (w 0x5403683ab0b52 0x24033803f077e 0x15e406988d28193 0x9fc4768111002a) (w 0xfc34580090dd6 0xf4c1f580671286 0xfc34583b304fe 0x19c4a180090dd6)) (q (w 0x38432740c98192 0x34c3e887fe81a7 0x11fc14d84250266 0x1bac1df806d0976) (w 0x1a2c00480c90ed6 0x1162069c067007e 0xfbc14f825d1092 0x9fc1e983c508fe)))))) (q (q (q (q (q (w 0x3243b586eb0a9a 0xfc34583b30012 0xfe03380d31286 0x198c30185eb0c2d) (w 0x3264ad882c80cf 0x52069c03f002a 0x31408e40e190da 0x8ac2f4805b06d2)) (q (w 0x19407080d3027a 0x2fc128405b807e 0xfc00a822b03ce 0x38406980d10b02) (w 0x54009800900ca 0x135a009c05b007e 0x4c036403f8f3e 0x10e02180148027))) (q (q (w 0x46c0ee81870379 0x1a8202dc013002a 0x1bc411e84810136 0x12ec050409b8026) (w 0x2fe10b83008143 0x198433987b50cf1 0x41600987f681a7 0xbd434982f90285)) (q (w 0xeec02b894b06ca 0x15e032806d0026 0x91c31682c70ff1 0x46e009848b09a6) (w 0x84408d411d8d5a 0x46c350811c8237 0x1b402d801300ae 0x15e00980150e5a)))) (q (q (q (w 0xf9a08dc8430b41 0x476032806d0026 0xce419983890bb1 0x7cc1d783371116) (w 0x1e7c4b881b70c5a 0x59c0b1811100fa 0x4c25d887d0e5e 0xa8c361858100da)) (q (w 0x1bba09cc0650012 0xddc38a80250616 0x1cbc4ec842902ce 0x3ec09c88d31286) (w 0x47404d85810ee2 0x2403280130976 0x54034806d00b6 0x4c00a872d00ae))) (q (q (w 0x15e03e8140804b 0xce42e7804f0ce5 0x1a61a6801300b7 0x26e03280090546) (w 0x13ea07dc72d0029 0x54012809b00de 0xce4151409b8026 0x26c00488d3023b)) (q (w 0x4e603e86c28137 0xd34009813b80b6 0x9400480650546 0x2415188d10136) (w 0x26e00980fa804b 0x71c1dc4025804a 0x18a426280a10492 0x1b0c19c80750b9e))))) (q (q (q (w 0x1b400984bb066e 0x49400480df03de 0x37c1e58139004a 0x4e01281250012) (w 0x24092809301bd 0x4e04d801280eb 0x37a049c03d0b89 0x180400481250672)) (q (w 0x192050c025024a 0x28403e801300d2 0x24012812501be 0x30408240138136) (w 0x94032801309a6 0x54064806c8027 0x52012c01300ca 0x9426e801302c2))) (q (q (w 0x55c00480df01c2 0x1d42d040258026 0x3ac06885811086 0x1b407080250a82) (w 0x4c0ab8065002a 0x2600980430012 0x17da009c0e507b1 0x1c200ac5a110e6)) (w 0x18542f68025868a 0x20ea021c9910c1a 0x1d6c195406590ba 0x34c0090bfa)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,26910933010),(4,223),(8,15705055338),(9,6751801097942783492119),(10,119858982518838),(11,122060220809351),(12,747680010643497031),(14,1761313),(15,58336574272455841167917078),(17,15704342561),(18,4464562467585581662231),(19,968324503526703130),(20,4575337524115909935136),(21,116004315774998),(22,15906463915),(23,70726625077493879454228512),(24,36573695802024426645766176),(25,299611716010184105282549071904),(26,515044718643770909864898936968),(27,1053962167693164599),(28,981890284365807643),(29,544999333566013481),(30,224855966629911),(31,70730204047590304023576602),(32,1117019166324744326),(33,614074481251185398891076124695),(34,94018043199622),(39,34458186293667913147875350),(41,136902150922385),(43,8670956103025092648983),(44,999899734335611001),(45,74961886831840756607746070),(46,9335174024612539809906),(47,116010826260627),(48,14430126230),(49,225331081232019938330347241490),(50,32342455442390869149499415),(51,76170370253907369942245408),(52,70730093367145103488409654),(53,3689740666394680492055),(54,174),(56,36573695734470432235208727),(61,1135043456009134108),(63,297137347494684701395385597984),(69,15503646784),(71,69521277921717156292329494),(73,450407796593410071),(74,1837537374155374624),(75,1837523629186318408),(76,986394433817034909),(78,292766414593695776),(79,1135036314150248635),(81,70427861921254147169108112),(82,118209782112370),(84,1837535175132151880),(86,16711131243),(87,8633778846318163804219),(91,3320675160739683721234),(92,1116955936419405856),(93,136903627563161),(94,20771215905378286051322624052652408857),(95,2535598340524221206903788348391456),(99,12282290311),(101,122060556427459),(102,544998784011919398),(104,139102583791803),(105,9150639029331210207319),(106,569487178489023498027394465824),(107,517961789863288870),(108,34760528487584460678905888),(109,76166569679625006266794010),(110,74961886836353152529915936),(111,14362787926),(118,450401746460811287),(122,3689637072059050033186),(123,9297703999837923893271),(124,2398342472750273396758),(129,459389154841870354),(135,1819509227992186914),(138,3689592033313728815138),(139,69517477842898376224047136),(140,36271538016997426094948384),(141,819740902477447200),(142,14362820729),(143,136904768422067),(144,450411096134926363),(145,569519521498012310903213572211),(150,101),(152,8486020244494430691360),(155,163831125213227),(157,614087780616202638885584035872),(163,819705163584634905),(167,59927276380178),(170,3173083193751229358098),(171,1581239),(174,999901933895802994),(186,30225359365397192051605544),(190,1378133375436873746),(192,62676055515163),(194,61357228578518425515024411),(195,12282388594),(197,1035927976699158551),(198,12013690994),(199,7718191139),(200,8338910223695779127410),(202,1017931725836279922),(209,118210789040281),(210,67103463504774005082906722),(223,563013182521401435),(233,37783396353364954901323810),(237,15503646887),(240,562999987039330336),(259,3800479689180522496022),(275,307039355139028683867243692060),(288,517967838720516115),(300,7158183480143924740210),(301,1053968771340492914),(302,34760307054594133097775138),(303,8634058116773456642074),(307,129205704024239),(311,1035948325248606362),(320,1468229559387766856),(321,8523382168583935721586),(323,121510666362994),(324,8781690634858845749382),(325,126457260597382),(337,14362820694),(338,1017933926738837618),(349,1053962172055650362),(354,986391134678147211),(362,1035949972367917177),(368,12470404365078758055954),(369,12470512451469814947858),(370,102158438020456770957393938),(371,4611978784842451255321),(372,118211795902578),(373,66527366496329),(374,1017933924591100018),(375,120410953375858),(377,8670956121169920614514),(379,69521425964111185747443827),(381,579423041849184339849221587059),(382,981901281160478835),(384,2535598340524221206903788415500320),(385,30226576958603994689978395),(393,102264782405665),(396,1121502421899804825),(397,12550758539),(400,7158178969948368552070),(401,8670960626972464005234),(414,299615947582657213401764790290),(421,36271464324609369694601240),(447,139103925928121),(449,100617059246215),(451,1837523629790265373),(458,58639839069354977142194310),(459,995415927595483293),(461,1139547610090799218),(464,981886983817396246),(466,1117010917370224754),(475,124257230536818),(478,15705358563),(479,15436898419),(480,15705333875),(490,846779546564911218),(492,6751801097942783492122),(495,124807925784691),(505,116561655906381),(506,544992186337779753),(509,13282196222757367775272),(514,139103925969010),(516,36271648864101101610532898),(522,47832514355250),(540,96768767647783),(552,119861129666661),(557,986406528108871734),(558,134704335839346),(559,224307083575321),(567,127005942538418),(568,76170960576705790703304764),(569,1675405039932162132),(571,13724936103172116332594),(572,1139547610090717298),(573,136905641074802),(575,6912925770),(577,309519770349819128640803627040),(578,139104932905173),(579,16980582553),(583,1121530463204819058),(585,112434676557185976996888658),(591,562985691509096480),(592,1135013219506552856),(594,136904768495769),(595,999917328266371207),(598,1179681),(601,139104932937907),(607,26105626642),(611,1747451633954258978),(612,282280554242609088729612304402),(613,27179368466),(614,27447803922),(615,1842027226129039394),(617,12886179873),(620,14899929283),(621,7248633891),(623,1769969634775760968),(626,3689596536913356144663),(627,986390582036209778),(630,3186987),(631,136902151209120),(633,224854020554795),(635,136905574121529),(639,34458075451054093767082002),(641,1135043460169924701),(642,3350835),(647,15704219683),(648,124804368777350),(650,3187015),(651,1139540462862303411),(652,3219787),(655,450391851527397416),(656,138548935098401),(657,3318099),(661,1842027227538399266),(668,307039356319764441765379637276),(670,129204361674891),(671,1035908187906162790),(672,1121502421832638609),(675,16980582620),(676,563016481593188444),(677,1139540462862344349),(678,15435751459),(684,1116972981198831736),(689,8043645209530870743096),(692,1117019164310503472),(694,8486367031561879601216),(699,16980582593),(700,544998784011919447),(702,9298212975321669402716),(708,986406529451376754),(715,1017928977057505394),(719,15168323698),(723,118209782341767),(724,13087801377),(725,264949393766436767773455761426),(730,136903292018802),(733,16711606386),(738,224307083665484),(742,8191336271657536372851),(746,1139531114798792861),(749,118210788769875),(750,106115422724241),(752,9335052420824390131869),(754,30238516133913),(756,12550750362),(760,30226503189646496609091602),(762,35738087784477),(767,120410953269362),(772,136353804664890),(777,579423041886100378984556101747),(780,124259512541298),(787,136904365793394),(790,9150449853955188408377),(794,1049465171914449046),(797,224852409786391),(799,1139547610090455154),(800,9003087574945777442930),(801,16980345011),(803,119859250954267),(805,74962034928281280326819930),(806,999919528229126258),(807,517946396431958042),(809,120410952753266),(810,30225322453888598540566560),(815,1099002566443196530),(820,846779546565165170),(824,1597554),(831,120410952876146),(833,139104932528242),(835,9335052420824926757018),(836,6980165667),(837,126456722931745),(838,981890282352779328),(839,50031738748950),(840,9150566947541339349014),(842,1035947773545725979),(843,282280555275775397087943393303),(846,30225543832837929415491616),(847,9298212981915920572464),(849,66524815949856),(850,986406528176250994),(851,544971292731129894),(852,2213875032562933694490),(860,837749804301860922),(861,120410953146515),(862,819735405792378934),(864,67102135298679848100348038),(865,136353804632118),(867,1747451636638908488),(868,224854087581723),(869,103366643630194),(870,842273747041992818),(871,1139516821147631770),(872,12886147105),(873,986391135013650589),(875,139104931954781),(876,517972787932512298),(877,139104932823154),(878,16711655608),(879,12282175635),(880,409875400350056518),(885,14362001441),(890,1035930179346415643),(891,981886985562406939),(895,106115422699634),(899,9150639008432972570679),(900,1116998272919207993),(901,1837523629655719961),(903,1071985919098314891),(904,544971292731113504),(905,118211795402866),(909,16980476124),(910,8191345281056015335538),(911,517946946456313882),(913,10402136086),(914,1067475172176052429),(916,68726658138172),(918,16711360626),(919,8389484592),(922,69521278273011672465014826),(926,8634112159971199967296),(927,50032745381907),(928,8634062633022300176498),(929,136905574105288),(935,1958115),(936,9335169515515353694236),(937,517973337956999210),(938,8486484121854327742506),(940,1135009366786129952),(942,999919527894032538),(945,101167351931027),(946,68725584314442),(948,8634076146574324023435),(949,12214255649),(950,9297996782740225589302),(951,68726658187338),(954,7181393949),(959,7248601161),(960,702641815480746017),(961,136905573720217),(964,66527366496331),(968,66527366496326),(969,544971293066715168),(970,1035949974516023496),(971,76171477274730071583096892),(973,1117012562409250891),(975,47832447057946),(976,1837523629387284509),(977,517972787932651562),(978,15772475614),(980,1663046),(981,31888790347794),(983,517963990765748250),(984,9150621010534453403823),(985,9150638968851158327395),(986,58830785044567),(989,8389353504),(991,9150566911256314961938),(992,8389460045),(993,6241755206),(994,824242854582894678),(995,58830046847058),(996,138555109851260),(997,36573880323514957748863010),(998,14899765334),(1003,123617277192009961460531234),(1006,136901748514951),(1007,284757342085487236225473667094),(1008,76171477184619046373228600),(1009,139103053766689),(1010,126454038577185),(1011,549711876443155174014816510002),(1012,35738087735325),(1014,10133700634),(1016,134697892724818),(1017,13623943255),(1018,60752212194323608551833618),(1020,9150404801458388541468),(1021,8191322725117277823074),(1022,69520318695538267999698986),(1023,105565598990369),(1024,8389484648),(1025,1139547609553887346),(1026,1139544861848600780),(1027,127005405601927),(1029,8634112156672665083962),(1030,16711614581),(1031,562985691509030944),(1032,477436539035803688),(1033,8634112154473641828406),(1036,563016481593196636),(1037,869298093920854161),(1038,58830449516621),(1039,58829979664443),(1041,6107168797),(1042,68727262240860),(1043,842273747042017394),(1044,64985297345479569671209010),(1045,563016481593057340),(1047,539779337260333621221463228444),(1048,9187550532427432255689),(1051,6973711533054328791094),(1052,1486246157188956230),(1053,1747455486003486811),(1054,136904767873081),(1056,139100771770538),(1057,8388870173),(1058,35364290204922199071277074),(1061,30226355403999982683160594),(1063,1810464),(1064,63227757641747),(1065,224852409819163),(1066,1135035763588563019),(1068,1824026575273435208),(1069,1837537374155546696),(1070,213858702868503),(1072,986394433816969373),(1073,213858971303963),(1074,37480722275694266527842348),(1075,127005942538390),(1076,9298194926832661831741),(1077,8670987648018593210506),(1078,12953297049),(1079,563016481189986338),(1080,309515236398254127075517857826),(1081,745501),(1082,8191340772507713200275),(1083,16711991496),(1084,68726657916957),(1087,102816082509963),(1090,517946396499173414),(1092,563016481593163832),(1093,68727262240828),(1095,562985691509047338),(1096,15772115115),(1097,1958123),(1098,1925342),(1100,37480390162240046243250204),(1101,3689727158896883417106),(1102,824256600088977543),(1104,1035945574924869696),(1106,995415378779332754),(1108,139104597393596),(1109,128658297208946),(1110,138551351017505),(1112,136354072821850),(1113,481939042305785874),(1114,7181393990),(1116,8634076146023963771018),(1117,968374537145409671),(1118,138553096110173),(1122,284758249259498832057036365850),(1123,3689767699539866959890),(1124,139100771729578),(1125,450384154677493778),(1127,14362288161),(1128,136352327458849),(1129,136352327729185),(1132,8670969634721742692491),(1134,68726657990698),(1136,1139531114798727325),(1137,1139516821147680944),(1138,58830046847002),(1139,139103925928115),(1141,37481017459632088505712674),(1142,517972787932479526),(1143,16644751512),(1144,4612230989720387510304),(1145,614084150554808991771926126624),(1146,1135026965750218784),(1148,15503966383),(1152,96768768655403),(1153,15772401839),(1160,9298212975317508390938),(1161,100617059221639),(1167,76170960693783435881709594),(1168,1135043460975263849),(1169,128658095661235),(1171,1117021365884239977),(1172,58829979664410),(1180,66528238952504),(1184,8191345281055143190685),(1185,128655746220065),(1189,1058470171944280203),(1191,999919527893614667),(1194,517946396499173398),(1195,119859653066785),(1200,1139516821147631786),(1206,130305751867434),(1208,47832514355238),(1209,96768768688167),(1210,1819518574713471015),(1217,414381199336103968),(1218,981902378725490711),(1224,6107537440),(1226,123617129618052973334986786),(1233,563013182521401386),(1234,4612231004564197179424),(1235,1522279351986053138),(1241,68726658187306),(1256,4243192539750297198647),(1257,1135035763588415581),(1259,544992183451983894),(1263,102265050841121),(1265,9150620990736599302200),(1266,10470162465),(1274,136351925338170),(1275,16644243600),(1276,16980582583),(1277,138555109343356),(1283,126454038577239),(1285,1135026965348057115),(1291,106115489857681),(1292,563016481593188412),(1293,136352395174045),(1296,563016481593188381),(1297,1040455773166362759),(1302,1958119),(1306,1135036313881764015),(1307,1135043456009175072)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2575694 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12fa03ac0091205 0xcf43e3409b8e7e 0x18543088339068a 0x282c4c8837d0c1a) (w 0x1392050c0b50166 0x1a74347821302d6 0x173c300817703f6 0xca059c0b50cd6)) (q (w 0x1fc2274033868a 0x1b400488f880ff 0x20bc13c87c28193 0x1bc10b8215065e) (w 0x91c1a283410546 0x182c19c83af01f2 0xeba070c0090396 0x133c22f40eb8712))) (q (q (w 0x1d403640fb81d6 0x49600484bc820b 0x39c36480eb0b89 0x5a40b586548273) (w 0x27403f413d8d3a 0x16dc0bb87e880ff 0xe1a04ec6150c02 0xd1405441418a56)) (q (w 0x223c2e840a981d6 0x1aa42fa41438216 0x39a0a2c0ab042a 0x1dc26641498d92) (w 0x1c74151415b8292 0x2be057865c82bf 0x48a0b0c81f0ac5 0x714036891300be)))) (q (q (q (w 0xcac16880af02c2 0x2415d83a100de 0x2be489806c80bf 0xca0b0c5a705a9) (w 0x51408485ad0b5e 0x191c15d809d0c9e 0x52c113409d8356 0x1c443c987a307ea)) (q (w 0x1854308860f1016 0x324305860d0b7e 0xeba04ec09d019e 0xdc20b1c4cf070e) (w 0x2405380ab0ea2 0x5c6168818482db 0x5ee0b3897300d9 0xde4351815310c9))) (q (q (w 0x18541d78449068a 0x1854307860b07da 0x5fe201849d0192 0x1b403789130081) (w 0x61600486910c02 0xa20b0c00902c1 0x4740b085fb0bf2 0x32424e818500da)) (q (w 0x2ce05986608313 0x64e431812d098d 0x49c0c989010c9d 0x59c1098111020e) (w 0x2cc38887930d4e 0x6240d5817700da 0x218c32c84c68313 0x100c0c44193816a))))) (q (q (q (q (w 0x243d8417f82fe 0x66609e8600832f 0x36403682a3032e 0x185433985cf0cd6) (w 0x67e1a684030337 0x100c24e860d0051 0x324307817f033e 0x37606e82a28343)) (q (w 0x3720d4c16100d9 0x4f42fd40dd82c2 0xa20d6c6650b92 0x3740d68029825a) (w 0xd34201849d00da 0x3240d0817f033e 0x67e0d4811c82ff 0x61606481ab030a))) (q (q (w 0x17b2059c0b30c29 0x2760bf849d013a 0x25c08a885d0291 0x5a40b5881d0d8e) (w 0x1a8c1a083b3020e 0x4b41d781ad019a 0x2cc1a2809d0312 0xa8a04ec0c9030a)) (q (w 0x19cc03681970172 0x14e2059c0c9033e 0xfd41a0816902c6 0x17b41a2881d0e22) (w 0x1844307880b075e 0x2e630685bf0c2a 0x20741c7815b0a75 0xecc1d78307028a)))) (q (q (q (w 0x173c33986790c02 0x5a40b5811482c7 0x17f42fc80cd089e 0x20a208ac3ed0d12) (w 0xa8c037802f0766 0x5dc0e583390366 0x58c0d683ed022a 0x5fc24e80b30172)) (q (w 0xbe04e834d0192 0x20aa04ec1671201 0x74c24840b3842e 0xfb42358341068a) (w 0x16fc30a86170c1e 0x19d401486808173 0xdf40cd41158806 0x65c0364163875e))) (q (q (w 0x17da0c2c0c902ff 0x61405986590906 0x3240b183390546 0x58c06e806c8167) (w 0x2e408a80b3069a 0x2ce01784030192 0x72c2de834503a5 0x85c4d28247070a)) (q (w 0x2e408a81630166 0x2ce201802f0192 0xeba05cc5050151 0x5f43c983f510e2) (w 0xbac22a80510172 0x183c405846b08a6 0x18342df86150c2e 0x4d4217840c80a3)))))) (q (q (q (q (q (w 0x1f240d189fa8173 0x1f8403785da81bb 0x5dc0e581b308b2 0x1e4413c80dd0c06) (w 0x1a0433d83b31242 0x1dfc42d40dd8cea 0x1ca42958429022b 0x19ac2e786730cf2)) (q (w 0x28642e5886e82c7 0x4ac0b1846b0952 0x37410b880f093e 0x2cc01780c900a2) (w 0x1462158448805f 0x2405383710071 0x188c01486288167 0x37601784030192))) (q (q (w 0xe6434381710165 0x29c01c80ab0b4a 0x17ba059c0090c0a 0xd14038806d02c2) (w 0x14431085c11142 0x15b431183ed0c4a 0x1cf431280b301ce 0xbc31480dd0c56)) (q (w 0x7cc3f340718192 0x11ac40c84a906ee 0x2a206ec009014e 0x9e40d140a9899a) (w 0x265409485ef07ae 0x216442d8587021e 0xce41a283490546 0xe1410d87cb0922)))) (q (q (q (w 0x170440c84a90712 0x43e23586050c42 0x25c4ca817f0bdd 0xd041a282a30866) (w 0x170419c810f0f82 0x188c49c83ed0c42 0x18a4038846b0192 0x4841d7402f805e)) (q (w 0x182c2df860d00e3 0x64c08986a6821f 0x1c443c9815103e6 0xfca089c0b50b8e) (w 0x1f143638713094e 0xd041a288b10546 0xb5400188630672 0x1bdc32c85c70c66))) (q (q (w 0x2d4330865b0226 0xbc064810f0012 0x43e427871c8007 0x44e01780090c12) (w 0xe6438e87f30545 0x19cc340816d0b6e 0x54600480ab014e 0x702087c009021d)) (q (w 0x4720b0c00900b2 0x29c0898151021e 0xe064802f0006 0xb52072c0e5009d) (w 0x19fc087c009011a 0x6c00c88b48227 0xb544fa802900b2 0x159c004860f0c2a))))) (q (q (q (q (w 0x182c073806f00da 0x5ac0b488ea8033 0x17b4316871113c6 0x1834001802f0032) (w 0x6606486150b7e 0x1efa00dc3a500d9 0x6c15180e700f2 0x19ac2e781990ce6)) (q (w 0x64001802f0192 0x17dc49485fc8037 0x92c04e81fe82a3 0x16445d81c502e6) (w 0x1bc00482d502c2 0x6c064806d01ce 0x6c08e80030032 0x17ec019865a80b3))) (q (q (w 0xce014812d0b92 0xb440a8881f01c1 0xcc20183bd0b3e 0x6c01780c900b2) (w 0x14d200cc0030032 0x193200dc2e3099a 0xce00480e700de 0x13342e2829f08fd)) (q (w 0x19ac2e786730cf2 0x243b4800e80b3 0x1060048040813b 0x1e4082805909ce) (w 0xce07380330546 0x1bc02cc67f0239 0x32401940e181ce 0xce00c8003005e)))) (q (q (q (w 0x180403e867f0545 0xbc00c805900de 0xc01980e700de 0xebc1bb83228007) (w 0x171c32c80a88033 0x1052019c0b50162 0x17b4316879f0302 0x12740504059805e)) (q (w 0xe0400d40a18c16 0xa84472873f06b6 0x16fc30586110142 0xc5c01781050006) (w 0x2860b0806c8037 0x7140ea858f0112 0x85c05a8661048e 0xc00d821707b2))) (q (q (w 0x2d401986608113 0x224304821707b2 0xdf401340338006 0x1bdc05a88f28113) (w 0x12403185f682c3 0x39c0fd86a90216 0x127c384809102c2 0xc18b801b042e)) (q (w 0x7842fb401b8066 0xa8c02c81610f3e 0x6e00180330036 0x392019c1130c29) (w 0x6c01982a3069a 0x32430785bf005e 0x16fc30680a88067 0x1bc33f82a300f2))))))) (q (q (q (q (q (q (w 0xbc001803301ce 0x22aa019c6150036 0x23408985590556 0xbbc352867f0b12) (w 0x3943394059814e 0x164151834d0b9e 0x16c03780a0811b 0xd3410b8247038a)) (q (w 0x16602c808d0546 0x16e1e483c70951 0x6c01780c900b1 0x13fa02cc0030066) (w 0x4ac024814b00b6 0x91c07381fb03fa 0x16410b81ab101e 0xce001802f0066))) (q (q (w 0x1660d9804d016d 0x16fc24e83a7019e 0x1d74137806f0bda 0x324177867f0e3a) (w 0xbc00d834d0006 0x2405380330c5a 0x1344eb84c8811b 0x1f412381b30442)) (q (w 0xbc001808d0546 0x183c30a85bf0c1a 0xcc31685ed0192 0x19fa046c0e7009b) (w 0x6c017808d00de 0x2343cf82a2811b 0x13601985ed009a 0x19fc04380830ab1)))) (q (q (q (w 0x23c41de87f905e6 0x91c22d8619028a 0x1f40274087842e 0x173c3398601011b) (w 0x1c2404382a3069a 0xcc0268217048e 0xbc00d80c90006 0x24447886c28123)) (q (w 0x85c1238709010e 0xc00d8033009a 0x231a001c0c9005e 0x97c1d783450096) (w 0x187c34786210b82 0x41430280390c52 0x2a4315401b8006 0xe6438e811c8067))) (q (q (w 0x2c42d280330012 0x18842e080a70156 0x6c31480e10c0a 0x3cc001c003005e) (w 0xbe02880968037 0x7437583390c51 0xe001801b0067 0x182a00dc16b0495)) (q (w 0x4f42fb40398eb2 0x20e2026c5c70cb2 0x137c14782911002 0x71c00d40878a32) (w 0x1744336813c8037 0x26e04d883a8123 0x16fc30883af0542 0x12142e640a18c1a))))) (q (q (q (q (w 0x1c2a054c28d0516 0x18c266881f0cce 0x48c195804705a2 0xc5c347806f0a1e) (w 0x169c05081ab0012 0x18e064810500da 0x24a05bc4cd0b89 0x414050868f1322)) (q (w 0xa8c16c8451031e 0x2a429c406380c6 0x2a600486590cc6 0x222c24f83eb1079) (w 0x2a2070c2171002 0xc2d3805f019e 0x2a608b82a280bf 0xecc40e80e100be))) (q (q (w 0xc1c03681050cba 0x18c305865b075e 0xa02fc0030192 0x10e202fc05f0b76) (w 0x1a7406d81b102ce 0x17440368177118a 0x2d404486030cda 0x121414682f680c7)) (q (w 0x1bc039832b0696 0xc1c01c80e70546 0x1c44c883af0f3e 0x18342df860b0bda) (w 0x1fd201cc0090912 0xbdc166818f008e 0xcac13c82d105fa 0xde40968485065e)))) (q (q (q (w 0xc2018063075e 0x11e004868f00de 0xccc03c818f0be1 0xa8c22882d90f5e) (w 0x13434780b5008e 0x17c06480030072 0x18e4c2808e808f 0x1eec1d786d70c2d)) (q (w 0x24430140cf8c16 0x36e14386db0f76 0x260c1bb86db00cd 0x36c033c2a303c2) (w 0x11c067804d019e 0x4f2023c05f0006 0x1a428780db825a 0xfc151868f00de))) (q (q (w 0xc01c804d016a 0xe6023805f0192 0x200c30b89a70ec9 0x1714151404d862e) (w 0x42668531009a 0x1844150873f1322 0x15f2026c60d0b7e 0x180c33685d100ca)) (q (w 0xe6c34780890cf6 0x13405a83bd050e 0x163a026c04d00ce 0x200c33182e70e5a) (w 0x19c03182a280cf 0xe4026860b0bee 0x17c0648003008e 0x11e1bb836c8073)))))) (q (q (q (q (q (w 0x19d410b80130271 0x1332009c54d0cca 0x18ec07383030482 0x1844405881d08be) (w 0x1ae42c2894b068e 0xefc35d85a70176 0x2a41d785bf0c1a 0x183c1d7806d060e)) (q (w 0xba026c34d0006 0xd1c337852b0812 0x2ec29f85931296 0x5ac0b4806d0b4e) (w 0x172403f83af060e 0x1aec1df84890cca 0x17e4fc8002805f 0xd1c407852b10b5))) (q (q (w 0x18e2e585950cf6 0x166c076814908bd 0xecc070881d0ba2 0xebc09680bb00c6) (w 0x18c4a5800e80c7 0x1aec1df85a700be 0xe4064804d005e 0xffa017c06d0006)) (q (w 0x121424d861304e2 0xddc0f2801300ea 0x17e00483af140e 0x9fc09687a11131) (w 0x3ac02d85c480c7 0x21442668063042e 0x17c036406384fe 0xbc151854d00c6)))) (q (q (q (w 0xe41a68003009a 0x18c3e6402f8192 0x18e400486070b86 0x32401c834d005e) (w 0xddc329809c805f 0x6617783af0032 0x13601c802f014a 0x13a02fc7c30125)) (q (w 0x1834307827f00d6 0x17c02740638a9a 0xddc36d801304fe 0x153403183af025a) (w 0x3241a6804d0546 0x4e0018039005e 0xe4009884f0195 0x16407340138012))) (q (q (w 0x1f7c26687a0805f 0x9fc03e879f10a2 0x18342df860f0bda 0x212c1e18476809b) (w 0x52405881290aaa 0x1f43cf80d7082a 0x2426c405982ee 0x85c02d813880bf)) (q (w 0x133202cc07d00b2 0x9fc07585c510a2 0x1642fd85f90c06 0x136151804d0a9a) (w 0xf02033c1190491 0x162034c0090f4a 0x151a02cc0d7020e 0x1fc2035c3af06ee))))) (q (q (q (q (w 0x243ca874305a2 0xd2c31d814880ff 0x2a60358002813b 0xb4440287250961) (w 0x2ee22a845908d2 0x4fc20d88750089 0x5c19383df02ca 0x39600483c10656)) (q (w 0x841cb82cf0069 0x154041836f0eba 0x252c00782f10656 0x2b42fe40218012) (w 0x1a44188a230042 0x180c2b2806d088a 0x4c02f80a90072 0xbc428840358006))) (q (q (w 0xf0422080e5100e 0x168c1bb816711b2 0x210c1d7806700da 0xf2c24485bf0c2e) (w 0x3e202ac0090782 0xc9c03783db09ee 0x11a416880090656 0xec40bb845508b2)) (q (w 0xa441fd405580aa 0x151401086111002 0x111451180871062 0x6c1d7806d070a) (w 0x183430b856701d6 0x17c1e5834d0912 0xc01c80a900aa 0x120c0484021806a)))) (q (q (q (w 0x174202ac403025a 0x42408685cb1366 0x8402a80db00bf 0x24a010c0a9006a) (w 0x180c09c803581d6 0x1562fc85ed0b7a 0x3ac033852b0b89 0x19e30685bf0c2e)) (q (w 0x84151805500b2 0x4c00184890796 0x3ec0eb40218152 0x21c09581690a0e) (w 0xebc40780eb070a 0x17b42de86030eda 0x1661a684890bf2 0x1a618380bd0695))) (q (q (w 0xebc034828d10ed 0x16fc30b80eb0036 0x16418b84890c1a 0x24407084828107) (w 0x13402c8083025a 0xc24480a90042 0x1d72010c0130072 0x123c23d82830e46)) (q (w 0x19fc2ff806f07b6 0xe4004861905de 0x17d2026c0030042 0xe6434185a1038a) (w 0x19c402e805480b3 0x4240a140838546 0x174033812d027a 0xf2c02682a30106)))))))) (q (q (q (q (q (q (q (w 0x4c01c86710912 0xe6a026c0030042 0x180a02cc5ed00b2 0x16f42fc8059006a) (w 0x15c1de845b0546 0x16f422d82a3009e 0x40a01ac34d0bf6 0x2c40db8129020e)) (q (w 0x12b202bc17712aa 0x166074825702de 0x19e4aa805d838a 0x20e4ef886d0625) (w 0xa8a043c3990a95 0xdc202ac61900aa 0x241cc808712da 0x1ca416880468123))) (q (q (w 0x7dc0fa829b08b2 0x17ec40989a30ede 0x4402a8009014e 0x55c30180c9077a) (w 0x160c18c8600808f 0x3b40b780ff07da 0x159408d880101d6 0x17e42fd806d0022)) (q (w 0x39c06481570b7a 0x11e0ab8603008e 0x15611d881b0ac9 0x24e0ab80ab0b42) (w 0x1d4c36c82b5016d 0xfc402885c48153 0x4d425f84cd098e 0x1e607380790152)))) (q (q (q (w 0x124054c0ed02a9 0x1d4c0ff8411056a 0x39c0ab85bd0bf2 0x12c1f888ca815b) (w 0x2de03784591052 0x7c42d583f10ff5 0x2b409a80b70092 0x17ec40980790546)) (q (w 0x55c2de85f90192 0x101400480e700de 0x1b400880470126 0xdf401382a2808f) (w 0x17dc37b860303c2 0x5402a8157008e 0x560ab804700da 0x7b42a080a30935))) (q (q (w 0x3f406e8673004f 0x19d437a85930852 0xb82023c2a30192 0x15622c8455060a) (w 0x1b2429a80470766 0x2d4037807d00e6 0x11e02f81770162 0x25d421681350ea5)) (q (w 0x132c02b83b308aa 0x17c0238955036e 0x19ca023c1770162 0x15e06485930e5a) (w 0x1f405a805f009d 0xa8c19c833b00ae 0x441de80470c32 0x11e064801500da))))) (q (q (q (q (w 0x1dfc36486590129 0x1a5450585c70852 0x32400880b5008e 0x19cc31a84a4808f) (w 0xfe401d40578012 0x164c263805708d6 0xecc15186650cea 0x12fc000853100aa)) (q (w 0x5dc327814d0212 0xa8c1a686190e3e 0x196c04486748077 0x24e266809480f3) (w 0x10a4044877f0cb2 0x9e03780268113 0x3f401380250d01 0x166c4c888730b72))) (q (q (w 0x17c04486630cda 0x39c03980770022 0x1dc039803b00f2 0x1e7c07382a300de) (w 0x1b400883bd008e 0x10f2012c0c9002a 0xe640438371057a 0x2405380c90dea)) (q (w 0xb44427836e804f 0x240bb83b308b2 0x11e05a804e8077 0x13e08480910b39) (w 0x1864151807d008d 0x29c055804f0076 0xee06483bd004e 0x191c11d881b0add)))) (q (q (q (w 0x112a01dc0b50076 0x7341fc8885024e 0x101c2c98057098e 0x14c402a83c30766) (w 0x53408484bf0002 0x186438f81770c9e 0x16c2023c2a3069a 0x196c2c9887310da)) (q (w 0x8a44118054809f 0x2174000850b0a62 0x193c1d9814d0212 0x1dc3cf871f02ee) (w 0xe1c417405581ce 0xfb41a08051099a 0x196433083af068a 0x167c168881f0b8e))) (q (q (w 0x13c02a82870736 0x1bc03b8073008e 0xec3cf80e70546 0x8fc00a8025093a) (w 0x1b400880c9077a 0x1f9443686f4802b 0x19a012c0c9002a 0x1dac00e86eb00fa)) (q (w 0xf444d9403b82ae 0x17420a897103ee 0x55c00e876b0dd6 0x154c2398824808f) (w 0x148c1d683330672 0x1bac03e804705ca 0xec05880b50ed6 0x148201dc157003a)))))) (q (q (q (q (q (w 0x4401d80f10942 0x96012801500da 0x2d406480270cb5 0x14d413f82e4804f) (w 0x255408580270d92 0x9402c81c5082a 0x1f403680b50162 0x5400e876b0dd6)) (q (w 0x1f400f402582ae 0x9e0f48058803f 0x71420a8173076d 0x1dac00e86eb00b2) (w 0x9400f83bd02ae 0x7437581570ed6 0x324036801501d2 0x233a00ac06d00ea))) (q (q (w 0x5e40a7401f803a 0xa6c22c84110816 0xddc1b7837105a2 0x17b405083af0c16) (w 0x5430881571016 0x9605380090192 0x182c2df80cf0085 0x182c031815e8077)) (q (w 0x18341d7807106ee 0x9400480a70b7e 0x1852012c0150192 0x21742a086c7068a) (w 0xebc2b38307103a 0x161430885bf0c1a 0x17b401280e700e6 0x54064880b02ae)))) (q (q (q (w 0x10c30c803a8087 0x94073879f0546 0x3240ab83bd0bda 0x54041806d002a) (w 0x140a00ac009112a 0xa02012c3af0672 0xeba01dc83b0a2a 0x1eec2fb40438dae)) (q (w 0x13e00480ba808f 0x1164168894f0821 0x2419740518012 0x166004837080af) (w 0xdaa02ec00906e9 0x2406540638012 0x5e004801680cf 0xb5203ac0091171))) (q (q (w 0x244a040838012 0x24600482fa810f 0x69204ac00905ed 0x240ae40a18012) (w 0x2ae00485e08147 0x1b2004c0090d81 0x14f403640ad82b2 0x2d643f806c8163)) (q (w 0x1b205bc86b00d9 0x190403640bb913a 0x32e45d806c817b 0x1b2067c39500d9) (w 0xb1403640db9296 0x3861c1806c81bb 0x1b2072ca3500d9 0x28c03640f184ce))))) (q (q (q (q (w 0x3e6190806c8147 0x1b2004c00900d9 0x743754027804e 0xf241e1845480db) (w 0x54010860481f7 0x188403e820681fb 0x23433a40ff80da 0x543ff408d8a9a)) (q (w 0x543ff80fc8207 0x25c1478838821b 0x5400141138a5a 0x1cf40598054822f) (w 0x41400a86230c4a 0x43400a8021093a 0x56c08a83ae80ab 0x188c31586250852))) (q (q (w 0x5401041158b82 0x5dc07d8055022a 0x1560828015021a 0x1b406b81071089) (w 0xb7422a80b902ee 0x1b40bb83b308b2 0x22b43f1804e8173 0x5dc4e889570172)) (q (w 0x250c34581030766 0x41400a805500da 0x19e4014866e80ab 0x187c0df86248053) (w 0x15205cc6230c56 0x12cc31f40558192 0x49206bc055020a 0x35e08b80d70e9e)))) (q (q (q (w 0x436412830908e5 0x43443882911001 0x122418087d70aaa 0x181430685bf022e) (w 0x6c3088055002a 0x185c00a8605020a 0x132081c10301ae 0xa4404b410d802a)) (q (w 0x2004075815b070a 0x18842e08103075e 0x41406b862b0c4a 0x86c07a4115802a) (w 0x2004397872907e2 0x18842e08103075a 0x35c08a862b0c4a 0x3d600a8623020a))) (q (q (w 0xcdc394821b0811 0x2004097806d075a 0x45c24481030e5e 0x45431586250b82) (w 0xf2c00a810501ae 0x23406f40f581ea 0x5401c834d0c32 0x3d406b80550356)) (q (w 0x5d2046c105077a 0x17c0b480bf1022 0x71c10b805b101e 0x40c02a808d093e) (w 0x35c07a81170912 0x15607a810d020a 0x15602a80f301e9 0x1b6a02dc01511e9))))))) (q (q (q (q (q (q (w 0x842f7405f914a 0xd2010c055002a 0x17bc0018039009a 0x2201ac055002a) (w 0x3b42c38783033a 0x2cc073806f015e 0x5400186210b82 0x35404e885a8013)) (q (w 0x18ac21487bb0efe 0xebc40e83070012 0x170404586230e7a 0xc24486250c42) (w 0x41407e8021002a 0x2600a80210026 0x216c151803d0291 0x200417682910032))) (q (q (w 0x170430283af00b6 0xef4312861b0c42 0x5408280130c56 0x22c0218009006a) (w 0xd400a80030026 0x11c30140038012 0x36c36f800e8013 0x38412e829f0c4a)) (q (w 0x1543b5806d077e 0xb442da80150c42 0x81c18f8957066e 0x1dac310847f01c6) (w 0x153413f86d100aa 0x4e03680150d16 0xf4c0de83eb023d 0x250c47683b30222)))) (q (q (q (w 0x9fc36881e5020a 0x45c03680150d16 0x6602a80030ed6 0x8604280c70381) (w 0xc3b581e50d05 0x2034445403580aa 0x1ffc01a88ad042e 0x4144a186d103ca)) (q (w 0x5400180550ed6 0x45c00180130032 0x3c05889228027 0x11bc01082890102) (w 0x7451681db10ce 0x5436881e50026 0x45c02a80030ed6 0xc00a85a88027))) (q (q (w 0x4e0f780038026 0xdfc47180ad0249 0x258200ac003045e 0xc117801511ce) (w 0x17541cc86428033 0xb2c2b640358006 0xe6314873d0ffa 0x1d4c213884f0e35)) (q (w 0xd140a083ae807b 0x19cc33285b10e22 0xb440c7803d0bf6 0x4cc01e404380ea) (w 0x39c0b484e4807b 0x172433287110036 0x29c01e85fb0ce6 0xe409980350086))))) (q (q (q (q (w 0xd624e80290266 0x17541cc802d0a2d 0xb600182350156 0xc6c08280190069) (w 0xb426940358006 0xb60828019006a 0x11241c3815309e5 0xd141f683af0ad2)) (q (w 0x188431180390b4a 0xd600984d30c52 0xebc1bb86431191 0xc47084d30006) (w 0xe1c2de852a8073 0xf61a281cb0d46 0x41400c802d0071 0xddc14d8086805b))) (q (q (w 0x19d42148819081e 0x5cc02883b30ce6 0xe600180c10132 0x10e33989a30d01) (w 0x19ec49387071111 0x1042023c5fd0cf2 0x19d2026c3b30f12 0x16e02680559086)) (q (w 0xe403d804301de 0x14201cc1330022 0xecc066802f035e 0x180c31586750396) (w 0x21c2017c013069a 0x17ec31186650036 0xbc4d185491432 0x1d4168818f068a)))) (q (q (q (w 0x10c02d807b0182 0x1a2a017c003008e 0xbc040c06d0af2 0xc6c01c80470086) (w 0xa017c0030266 0x5ec227403990c2 0x15602a83ed019a 0xe403d80ef146e)) (q (w 0x414016802f0022 0x11c43c98602810b 0x6c28f408b9432 0x88c4348603009a) (w 0x1ec01a80fb043e 0x83410480c102e6 0x11c017808b0422 0x11c04080030026))) (q (q (w 0x304421807a806b 0xd42f488d30d02 0xb40428003005e 0xecc028402d820a) (w 0x2642ee81730ae6 0x4cc00880030182 0x15ec080859a805f 0x29c10185e509de)) (q (w 0xddc208829b00b2 0x19d42dc83af0766 0xd600181330c06 0x268c026c8430b61) (w 0xbc099803500a3 0x41401380110aee 0x21742a8402f805a 0x29c16880e70926)))))) (q (q (q (q (q (w 0x104414d805900c6 0xebc1d98377060e 0xd630185d10cea 0x17a4001405180a2) (w 0x15ec029859a80b3 0x24a029c60300e6 0x210c2d085af00ee 0x18c3bf804c80c7)) (q (w 0x14c02881090852 0x15dc02c80a701ce 0x44013802f0072 0xbe0168489020a) (w 0xa026c1830005 0x31400140539122 0x206061800280c7 0xa042c0c10005))) (q (q (w 0x8b4001408d840a 0x26610480028127 0xa04ec20b0005 0x83c00140ad846a) (w 0x2c60098136815f 0xa059c31b0005 0x80400140bf845e 0x30e10180028183)) (q (w 0xa062c5970005 0x189c00140d7906e 0x2d605a800281b7 0xa070c0130f55) (w 0x238400140b7816e 0x3b632f800281c7 0x89a07ac6690005 0x33c00140fd8026)))) (q (q (q (w 0x4061ea8002819f 0xa081c6cb0005 0x1b340014087810e 0x43636980028213) (w 0xa088c5dd0005 0x175400140dd81ba 0x45e0ca8002822b 0xa08cc6ff0005)) (q (w 0x394001411b8d9e 0x27e04f800281cb 0xa08ec1910005 0x28400140d181a2) (w 0x3c607880028143 0xa051c0a30005 0x96400140f981f2 0x48e3ee8002823f))) (q (q (w 0xa093c8270005 0x210400140ab8156 0x4e00988b28007 0x1a4043827d0f51) (w 0x19ec42180eb0b66 0x3641d783770a8e 0x172c33786670036 0x4141a686250bfa)) (q (w 0x366017802d0912 0x21a035c06b0059 0x103c1d7829b06ee 0xd602880350852) (w 0xb424480d900d6 0x2ac45640518266 0x1a2c36c89a30536 0x4cc028802309a6))))) (q (q (q (q (w 0x44a028c02f020a 0xc1c1c58077099a 0x16405383af01ce 0x17f42e586670b66) (w 0x13a035c0e3069a 0xb2c1bb88ed035e 0x39c1d98411075e 0x164a027c059014e)) (q (w 0x39c039804f090e 0x1fa027c059014e 0x204c35e8057050a 0x1bc0408063009e) (w 0x13e02c80a701ce 0x18e07381310315 0x21e216814b0899 0x124025881308b1))) (q (q (w 0x21c070404980ee 0x18c06f804f0097 0x39c024806b069a 0x38c2698059014e) (w 0x19ec42185b2809f 0x18c025803480c7 0x124042804f0912 0x14402c80a701ce)) (q (w 0xd6082802d005e 0x22b404283b30141 0xd401184d30d16 0xb40178051009e) (w 0x2374340402d820a 0x2343a0402f8cf2 0xd3409d4035854a 0xef412d80db01be)))) (q (q (q (w 0x2792025c02d020a 0x4640618085142e 0x13e016804b01d2 0x9fc03a807d0055) (w 0x13c269868b010a 0x4143b5806d0166 0x7c2db402b8096 0x6ca01cc03901de)) (q (w 0x1f40b980330396 0x234c2698085015e 0x1dac036802b0072 0xef401680db0096) (w 0x134065402b820a 0x10400280b30122 0x1fb41bf81ba800b 0x14053808d0186))) (q (q (w 0x10a016c041018e 0x1ec03187c91442 0x1404680850196 0x160208133005a) (w 0xd4016c0bb11dd 0xef40208005030e 0x1601581050166 0x1ec03188790f91)) (q (w 0x84404280030f2e 0x55c04c80af0196 0x102001c04d0082 0xc0c382a5005a) (w 0x41401583bd000a 0x33c0ef86dc8007 0xc09180f90102 0x48c00740058056))))))))) (q (q (q (q (q (q (w 0x1405780dd0102 0xac026802b0006 0x84450c80a28007 0x21408a809d115a) (w 0x160ab88d309a6 0x234c0028579030d 0xc345806d0046 0x16082802b02ae)) (q (w 0x1d8c01080b30089 0x134c00281e5021a 0xac0ab80030da2 0x163d986728007) (w 0x1982007c0830ab1 0x1dd409683af007a 0x84405682470ff2 0x8624e80290e6a))) (q (q (w 0x4cc01088e70139 0x2d41df80b70032 0x1e8c4ab40218006 0x4cc01080230d16) (w 0x2d41df80b70032 0x19d2010c0590006 0xadc21485390f46 0xebc1a287550682)) (q (w 0x27da015c04301f6 0x16c03d886d0222 0x44021801f0086 0x3f200fc3bf01ca) (w 0x10a421686030036 0x16c045802b0216 0x1d541e380430172 0x2e4079801b808e)))) (q (q (q (w 0x840728133003e 0x1a7a00fc003077e 0x286c12a8a1702ce 0x8602a807b0126) (w 0x5a00fc01f00b1 0x34408f88a908ba 0x5e02980bf0236 0x1a343c980d70bed)) (q (w 0xb610880ad075e 0x188430f85c10061 0x40a018c3450bde 0x7c0018017005a) (w 0xebc03280e68067 0x18043308071006b 0xa4019866b0b9e 0xce029849d0006))) (q (q (w 0x8c34587b512ad 0xc00b803300da 0x5e02c8053003e 0xce06081a70179) (w 0xa1413b82b11135 0xd04037807700ae 0x72c35381b3020e 0x19e201cc345025a)) (q (w 0x2401c802f0f36 0x494019809d02e6 0x167c174811911ea 0x9406f811701f2) (w 0x14c1de8133003e 0x34a00bc003002e 0x5c036801f8672 0x5e02c800300a6))))) (q (q (q (q (w 0xac03c81af0199 0x94073805b01be 0x5400880430012 0x4cc0018017014e) (w 0x1e8c2fb401580a6 0xddc25c402b8bf6 0x111c24883af08d2 0xbe38881cb084e)) (q (w 0xbc33987a30cc1 0xa43aa87350056 0x30c00a801b093a 0xc00b813300a6) (w 0x224c38780b6802b 0x8428183ae8057 0xac00a80110032 0x460018017077e))) (q (q (w 0x6601688e70131 0x198407380490025 0x12740148019000a 0xefc0158015014e) (w 0x560088003002e 0x3840a5814d0491 0x6c05c80e70092 0xefc0158011002a)) (q (w 0x4600b80a70006 0x5600881050809 0xd0442e829f0d8d 0xd1401784db081e) (w 0x640b480e08033 0x1a5a00cc71100ee 0x54419c83411322 0x4b407380190bee)))) (q (q (q (w 0xa40168031068a 0xd43304019893a 0x4b400c85cf0c02 0x4400a849d0052) (w 0xc00b80a7020a 0x198c07b89108023 0x1dc1f686890112 0x224340401581ce)) (q (w 0x39c03b80150b9e 0x5401b8678802b 0x2401280df00f2 0x29c00181050022) (w 0x23440364011802e 0x54068809e802b 0x44036801f003a 0x214c29c40118006))) (q (q (w 0x207403f828d012e 0x19741d783b3060e 0x562e386590cb6 0x4b41d7850f0241) (w 0x41424e8015002f 0xc1c1708492802b 0xebc1d985510a62 0x196c32e885d0002)) (q (w 0x602485f70b8e 0x1214030828d0129 0x12241d783790696 0x2644073806f062e) (w 0x1cc0a34019825a 0x5407380010032 0x41424e8489062e 0x5606a865a8003)))))) (q (q (q (q (q (w 0x5416c818f00e1 0x114401f83370666 0x6082800101be 0x11e40c6880300bd) (w 0x4141de80010c7e 0x4a000c0030022 0x561d980138e7e 0x198c33a867b10aa)) (q (w 0x2c200cc3bf01ca 0x1dfc0a586c709da 0x268c214872f070a 0x196c32e80eb075e) (w 0x6600c87bb0cb2 0x23d200dc3bf01ca 0x1dfc1f880690222 0x10a4400856f0b5a))) (q (q (w 0x198c42183af01d6 0x12242e3865b0cba 0xeba00ec12d062e 0x174433d88550136) (w 0x7600e87bb025a 0x1e7c03e8017011d 0x414004801d01be 0x4400180010036)) (q (w 0x255c2e080fe8003 0x1dac01380f30d16 0x600880030002 0x43c06581731051) (w 0x196c32583b307da 0x52004c0410cc2 0xce401d40118542 0xd1400882a1075e)))) (q (q (q (w 0xa840094011825a 0x160048011000a 0xeba004c49d0052 0x16004800513a6) (w 0x8c345857911a5 0xc0ab800500da 0x402002c1050002 0x32c052800f034e)) (q (w 0x140c3811d01da 0x40018105077a 0x2609180f8800b 0x41400189f90031) (w 0x1b82007c001000a 0x255c13f82d90542 0x3c03680230d16 0x40ab8003020a))) (q (q (w 0x84445e891e801f 0x42407a8127014e 0x31405282d10012 0x4141de863f023a) (w 0x1400781870006 0x1c000c0c90002 0x1613280008007 0x2003c00b0001)) (q (w 0x98c0004009801a 0x362e180008017 0x2141bb8781075d 0x24001805d00ce) (w 0x140058001000e 0x20ec42e80a88007 0x264400b80e70e7e 0xa843da806d075e))))) (q (w 0x32431c80030c66 0x4b400680f10c7a 0x2 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h15 h31 h39 h44 h48 h55 h56 h59 h61 h79 h86 h90 h95 h103 h112 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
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
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u40 := (R u56 (R u48 (R u39 Z2019 39) 48) 56)
  have u108 := (R u44 Z2223 44)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u56 (R u48 Z3272 48) 56) 63)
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
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3465 u213 213)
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
  have good : Claims4 f s2575694 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1478,(R (R (R Z2699 u84 84) u114 114) u120 120),Z4048⟩,⟨Z541,(R Z1770 u3 3),(R u90 Z2998 90),Z4167⟩,⟨Z820,(R u44 (R u34 Z2119 34) 44),Z3559,Z820⟩,⟨(R Z1260 u26 26),Z2335,(R Z3922 u23 23),(R Z1260 u26 26)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1515,(R Z2750 u125 125),Z4071⟩,⟨(R Z615 u108 108),(R u39 Z1866 39),Z3195,(R Z615 u108 108)⟩,⟨(R (R Z964 u81 81) u84 84),Z2207,Z3644,(R (R Z964 u81 81) u84 84)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z2377 u112 112),Z3944,(R u90 (R u82 Z1328 82) 90)⟩⟩,⟨⟨(R Z402 u71 71),Z1617,(R u127 Z2843 127),Z4098⟩,⟨Z654,(R u98 Z1942 98),Z3318,Z654⟩,⟨Z1069,(R u48 (R u44 Z2235 44) 48),Z3773,Z1069⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2539 u81 81) u114 114),Z3987,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z455,(R u98 (R u65 Z1689 65) 98),(R (R Z2959 u123 123) u125 125),Z4131⟩,⟨(R u15 (R u7 Z726 7) 15),Z2086,Z3495,(R u15 (R u7 Z726 7) 15)⟩,⟨(R (R Z1179 u71 71) u95 95),Z2306,(R Z3898 u8 8),(R (R Z1179 u71 71) u95 95)⟩,⟨Z1426,(R Z2641 u123 123),(R Z4026 u23 23),Z1426⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1495 u95 95) u125 125),Z2719,Z4054⟩,⟨Z548,(R Z1794 u103 103),Z3071,Z548⟩,⟨(R u18 (R u1 Z836 1) 18),(R u44 (R u34 Z2131 34) 44),Z3585,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u90 Z1267 90),(R u48 Z2343 48),Z3926,(R u90 Z1267 90)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1526 u26 26),(R u56 Z2755 56),Z4077⟩,⟨(R u15 Z619 15),Z1888,(R (R (R Z3199 u61 61) u64 64) u190 190),(R u15 Z619 15)⟩,⟨(R u18 Z972 18),(R Z2218 u108 108),Z3663,(R u18 Z972 18)⟩,⟨(R u90 (R u82 Z1334 82) 90),(R u127 Z2420 127),Z3948,(R u90 (R u82 Z1334 82) 90)⟩⟩,⟨⟨(R u1 Z420 1),(R (R (R Z1630 u31 31) u64 64) u160 160),(R (R (R u56 (R (R Z2880 u40 40) u55 55) 56) u64 64) u184 184),Z4102⟩,⟨(R Z667 u79 79),Z1955,Z3324,(R Z667 u79 79)⟩,⟨(R Z1075 u81 81),(R u48 (R u44 Z2242 44) 48),Z3800,(R Z1075 u81 81)⟩,⟨Z1400,(R u34 (R u18 Z2561 18) 34),Z4005,Z1400⟩⟩,⟨⟨(R u90 Z497 90),(R u34 (R Z1729 u2 2) 34),Z2965,Z4147⟩,⟨Z777,Z2093,Z3503,Z777⟩,⟨(R u56 Z1197 56),Z2317,(R Z3903 u8 8),(R u56 Z1197 56)⟩,⟨(R u90 Z1433 90),(R Z2646 u123 123),(R Z4032 u23 23),(R u90 Z1433 90)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1500,(R (R (R Z2726 u55 55) u61 61) u181 181),Z4060⟩,⟨Z565,(R u44 (R u34 Z1813 34) 44),(R (R (R Z3093 u59 59) u64 64) u188 188),Z565⟩,⟨Z917,(R u98 Z2152 98),Z3613,Z917⟩,⟨Z1274,Z2361,Z3932,Z1274⟩⟩,⟨⟨Z275,(R u90 Z1532 90),(R u56 Z2767 56),Z4083⟩,⟨(R u15 Z630 15),Z1905,(R (R Z3224 u125 125) u128 128),(R u15 Z630 15)⟩,⟨(R u18 Z985 18),(R Z2222 u123 123),Z3703,(R u18 Z985 18)⟩,⟨(R (R (R Z1363 u31 31) u59 59) u155 155),Z2488,Z3955,(R (R (R Z1363 u31 31) u59 59) u155 155)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z1654 u95 95) u128 128),Z2912,Z4119⟩,⟨Z701,Z2064,Z3412,Z701⟩,⟨(R u18 Z1087 18),Z2283,Z3842,(R u18 Z1087 18)⟩,⟨Z1411,Z2610,Z4015,Z1411⟩⟩,⟨⟨(R u15 Z513 15),(R u98 Z1735 98),Z2977,Z4155⟩,⟨(R u48 (R u15 Z784 15) 48),Z2103,Z3524,(R u48 (R u15 Z784 15) 48)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u120 120),(R Z2326 u125 125),(R Z3910 u8 8),(R (R (R Z1234 u84 84) u86 86) u120 120)⟩,⟨Z1452,(R u56 Z2654 56),Z4036,Z1452⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z1508,Z2736,Z4065⟩,⟨Z597,(R u98 Z1841 98),(R (R Z3121 u108 108) u123 123),Z597⟩,⟨Z960,(R u44 Z2172 44),Z3637,Z960⟩,⟨(R u90 (R u82 Z1319 82) 90),Z2365,Z3938,(R u90 (R u82 Z1319 82) 90)⟩⟩,⟨⟨Z396,(R u90 Z1539 90),Z2787,Z4092⟩,⟨Z650,(R u98 Z1932 98),(R Z3228 u125 125),Z650⟩,⟨(R (R Z1046 u5 5) u23 23),(R u48 (R u44 Z2229 44) 48),Z3745,(R (R Z1046 u5 5) u23 23)⟩,⟨Z1381,Z2513,Z3960,Z1381⟩⟩,⟨⟨(R u65 Z447 65),(R u34 (R u1 Z1663 1) 34),(R (R (R Z2938 u59 59) u61 61) u185 185),Z4125⟩,⟨Z721,Z2076,Z3488,Z721⟩,⟨Z1159,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3866,Z1159⟩,⟨(R Z1420 u26 26),(R (R (R Z2620 u55 55) u59 59) u179 179),(R Z4020 u23 23),(R Z1420 u26 26)⟩⟩,⟨⟨(R u15 Z525 15),Z1746,Z2992,Z4160⟩,⟨(R u48 Z796 48),Z2112,Z3547,(R u48 Z796 48)⟩,⟨Z1251,(R u48 Z2330 48),(R Z3916 u8 8),Z1251⟩,⟨(R (R (R Z1469 u31 31) u61 61) u157 157),(R u56 Z2665 56),Z4042,(R (R (R Z1469 u31 31) u61 61) u157 157)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1481,Z2700,Z4049⟩,⟨Z542,Z1780,(R u90 Z3001 90),Z542⟩,⟨(R (R Z826 u79 79) u112 112),(R u34 Z2122 34),Z3560,(R (R Z826 u79 79) u112 112)⟩,⟨(R u90 Z1262 90),Z2339,Z3923,(R u90 Z1262 90)⟩⟩,⟨⟨(R u65 Z225 65),Z1516,(R Z2751 u125 125),Z4073⟩,⟨(R Z616 u108 108),(R Z1877 u5 5),Z3196,(R Z616 u108 108)⟩,⟨(R (R Z966 u81 81) u84 84),Z2209,Z3649,(R (R Z966 u81 81) u84 84)⟩,⟨(R u90 (R u82 Z1329 82) 90),(R Z2378 u112 112),Z3945,(R u90 (R u82 Z1329 82) 90)⟩⟩,⟨⟨(R Z403 u71 71),Z1618,(R u127 Z2847 127),Z4099⟩,⟨Z663,(R u98 Z1943 98),Z3319,Z663⟩,⟨(R (R Z1070 u81 81) u86 86),(R u48 (R u44 Z2236 44) 48),Z3774,(R (R Z1070 u81 81) u86 86)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),Z3990,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R (R Z484 u2 2) u26 26),(R u98 (R u65 Z1692 65) 98),(R (R Z2960 u123 123) u125 125),Z4132⟩,⟨(R u15 (R u7 Z729 7) 15),Z2088,Z3496,(R u15 (R u7 Z729 7) 15)⟩,⟨(R (R Z1180 u71 71) u95 95),Z2311,(R (R Z3900 u8 8) u23 23),(R (R Z1180 u71 71) u95 95)⟩,⟨Z1427,(R Z2642 u123 123),(R Z4028 u23 23),Z1427⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1496 u95 95) u125 125),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4055⟩,⟨Z554,(R Z1795 u103 103),(R u44 Z3085 44),Z554⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z2134 34),Z3598,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u90 Z1268 90),(R u48 Z2344 48),Z3927,(R u90 Z1268 90)⟩⟩,⟨⟨(R u65 Z238 65),(R u90 Z1527 90),(R u56 Z2756 56),Z4078⟩,⟨(R u15 Z621 15),Z1898,(R (R (R Z3200 u61 61) u64 64) u190 190),(R u15 Z621 15)⟩,⟨(R u18 Z981 18),(R (R Z2219 u108 108) u123 123),Z3665,(R u18 Z981 18)⟩,⟨Z1341,(R (R (R Z2430 u79 79) u103 103) u112 112),Z3950,Z1341⟩⟩,⟨⟨(R u1 Z421 1),(R (R (R Z1631 u31 31) u64 64) u160 160),(R (R (R u56 (R Z2881 u55 55) 56) u64 64) u184 184),Z4114⟩,⟨(R Z668 u79 79),(R u39 (R u7 Z1971 7) 39),Z3325,(R Z668 u79 79)⟩,⟨(R u18 Z1077 18),(R u44 Z2247 44),Z3810,(R u18 Z1077 18)⟩,⟨Z1401,Z2594,Z4007,Z1401⟩⟩,⟨⟨Z498,(R u98 Z1730 98),Z2966,Z4149⟩,⟨(R u15 Z778 15),Z2094,Z3505,(R u15 Z778 15)⟩,⟨(R u56 Z1200 56),(R Z2323 u125 125),(R Z3905 u8 8),(R u56 Z1200 56)⟩,⟨(R u90 Z1436 90),Z2647,(R Z4033 u23 23),(R u90 Z1436 90)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1502,Z2727,Z4062⟩,⟨(R Z586 u140 140),(R u98 Z1826 98),(R (R (R Z3118 u108 108) u123 123) u128 128),(R Z586 u140 140)⟩,⟨Z926,(R u98 Z2160 98),Z3632,Z926⟩,⟨Z1277,Z2362,Z3934,Z1277⟩⟩,⟨⟨Z288,(R u90 Z1533 90),(R u56 Z2768 56),Z4084⟩,⟨(R u15 Z631 15),(R u34 Z1910 34),(R (R Z3225 u125 125) u128 128),(R u15 Z631 15)⟩,⟨Z1023,(R u48 (R u44 Z2224 44) 48),Z3704,Z1023⟩,⟨(R (R (R Z1364 u31 31) u59 59) u155 155),Z2499,Z3956,(R (R (R Z1364 u31 31) u59 59) u155 155)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z1655 u95 95) u128 128),(R (R (R Z2933 u59 59) u61 61) u185 185),Z4121⟩,⟨Z718,Z2065,Z3422,Z718⟩,⟨(R u18 Z1089 18),Z2285,Z3848,(R u18 Z1089 18)⟩,⟨Z1412,(R (R (R Z2615 u55 55) u59 59) u179 179),(R Z4017 u23 23),Z1412⟩⟩,⟨⟨(R u15 Z518 15),(R u98 Z1736 98),(R Z2989 u26 26),Z4156⟩,⟨(R u48 (R u15 Z787 15) 48),Z2106,Z3525,(R u48 (R u15 Z787 15) 48)⟩,⟨Z1235,(R Z2327 u125 125),(R Z3912 u8 8),Z1235⟩,⟨Z1453,Z2655,Z4037,Z1453⟩⟩⟩,⟨⟨⟨Z172,Z1509,Z2745,Z4066⟩,⟨Z599,Z1852,(R (R (R Z3122 u108 108) u123 123) u128 128),Z599⟩,⟨Z961,(R u44 Z2174 44),Z3639,Z961⟩,⟨(R u90 (R u82 Z1322 82) 90),Z2374,Z3939,(R u90 (R u82 Z1322 82) 90)⟩⟩,⟨⟨Z398,Z1542,(R (R (R Z2801 u86 86) u114 114) u120 120),Z4093⟩,⟨Z651,(R u98 Z1936 98),(R u127 Z3260 127),Z651⟩,⟨Z1063,(R u48 (R u44 Z2230 44) 48),Z3749,Z1063⟩,⟨(R Z1388 u95 95),Z2525,(R Z3981 u23 23),(R Z1388 u95 95)⟩⟩,⟨⟨(R u65 Z449 65),(R u34 (R u1 Z1666 1) 34),Z2947,Z4127⟩,⟨Z722,Z2077,Z3489,Z722⟩,⟨Z1162,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3868,Z1162⟩,⟨(R u90 Z1421 90),Z2623,(R Z4021 u23 23),(R u90 Z1421 90)⟩⟩,⟨⟨Z528,(R u39 Z1751 39),Z2994,Z4161⟩,⟨Z814,Z2114,Z3550,Z814⟩,⟨Z1254,(R u48 Z2331 48),(R Z3917 u8 8),Z1254⟩,⟨(R (R (R Z1470 u31 31) u61 61) u157 157),Z2671,Z4044,(R (R (R Z1470 u31 31) u61 61) u157 157)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1490,Z2706,Z4050⟩,⟨Z546,Z1781,Z3003,Z546⟩,⟨(R (R Z827 u79 79) u112 112),(R u34 Z2125 34),Z3561,(R (R Z827 u79 79) u112 112)⟩,⟨(R u90 Z1264 90),(R u48 Z2341 48),Z3924,(R u90 Z1264 90)⟩⟩,⟨⟨(R u65 Z226 65),(R Z1521 u26 26),(R Z2752 u125 125),Z4074⟩,⟨(R Z617 u108 108),Z1886,Z3197,(R Z617 u108 108)⟩,⟨(R (R Z967 u81 81) u84 84),Z2211,Z3651,(R (R Z967 u81 81) u84 84)⟩,⟨(R u90 (R u82 Z1331 82) 90),(R Z2379 u112 112),Z3946,(R u90 (R u82 Z1331 82) 90)⟩⟩,⟨⟨(R Z404 u71 71),(R (R (R Z1628 u31 31) u64 64) u160 160),(R u127 Z2850 127),Z4100⟩,⟨Z664,(R u98 Z1948 98),Z3321,Z664⟩,⟨(R (R Z1072 u81 81) u86 86),(R u48 (R u44 Z2240 44) 48),Z3794,(R (R Z1072 u81 81) u86 86)⟩,⟨Z1394,(R u34 (R u18 Z2557 18) 34),Z3995,Z1394⟩⟩,⟨⟨Z486,(R u98 (R u65 Z1694 65) 98),(R (R Z2961 u123 123) u125 125),Z4141⟩,⟨(R u15 (R u7 Z735 7) 15),Z2089,Z3498,(R u15 (R u7 Z735 7) 15)⟩,⟨(R (R Z1181 u71 71) u95 95),Z2313,(R Z3901 u8 8),(R (R Z1181 u71 71) u95 95)⟩,⟨Z1430,Z2643,(R Z4029 u23 23),Z1430⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1497 u95 95) u125 125),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4057⟩,⟨Z558,Z1799,(R u44 Z3087 44),Z558⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2148 98),Z3602,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u90 Z1271 90),(R u48 Z2345 48),Z3929,(R u90 Z1271 90)⟩⟩,⟨⟨(R u65 Z239 65),Z1529,(R u56 Z2757 56),Z4081⟩,⟨(R u15 Z622 15),(R Z1900 u103 103),(R (R (R Z3201 u61 61) u64 64) u190 190),(R u15 Z622 15)⟩,⟨(R u18 Z982 18),(R (R Z2220 u108 108) u123 123),Z3670,(R u18 Z982 18)⟩,⟨Z1344,(R u48 (R u44 Z2448 44) 48),Z3951,Z1344⟩⟩,⟨⟨(R u1 Z423 1),Z1643,(R (R (R u56 (R (R Z2883 u40 40) u55 55) 56) u64 64) u184 184),Z4116⟩,⟨(R Z670 u79 79),(R (R (R (R (R u39 Z1979 39) u40 40) u47 47) u55 55) u167 167),Z3327,(R Z670 u79 79)⟩,⟨(R u18 Z1081 18),Z2276,Z3813,(R u18 Z1081 18)⟩,⟨Z1403,Z2597,Z4011,Z1403⟩⟩,⟨⟨(R u90 Z501 90),(R u98 Z1731 98),Z2968,Z4151⟩,⟨(R u15 Z780 15),Z2096,Z3517,(R u15 Z780 15)⟩,⟨(R (R Z1203 u8 8) u23 23),Z2324,(R Z3907 u8 8),(R (R Z1203 u8 8) u23 23)⟩,⟨Z1439,(R u56 Z2652 56),Z4034,Z1439⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1503,Z2732,Z4063⟩,⟨Z593,(R u98 Z1828 98),(R (R Z3119 u123 123) u128 128),Z593⟩,⟨(R (R Z938 u3 3) u23 23),(R Z2166 u108 108),Z3633,(R (R Z938 u3 3) u23 23)⟩,⟨Z1280,Z2363,Z3935,Z1280⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1536,Z2773,Z4089⟩,⟨(R u15 Z634 15),(R u34 Z1911 34),(R (R Z3226 u125 125) u128 128),(R u15 Z634 15)⟩,⟨Z1032,(R u44 Z2226 44),Z3706,Z1032⟩,⟨(R (R (R Z1366 u31 31) u59 59) u155 155),Z2511,Z3958,(R (R (R Z1366 u31 31) u59 59) u155 155)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z1656 u95 95) u128 128),(R (R (R Z2934 u59 59) u61 61) u185 185),Z4122⟩,⟨Z719,Z2067,Z3424,Z719⟩,⟨(R u18 Z1094 18),(R (R (R Z2297 u47 47) u61 61) u173 173),Z3849,(R u18 Z1094 18)⟩,⟨Z1413,(R (R (R Z2616 u55 55) u59 59) u179 179),(R Z4018 u23 23),Z1413⟩⟩,⟨⟨(R u15 Z519 15),(R u98 Z1739 98),(R Z2990 u26 26),Z4157⟩,⟨(R u48 Z790 48),Z2109,Z3545,(R u48 Z790 48)⟩,⟨Z1247,(R Z2328 u125 125),(R Z3913 u8 8),Z1247⟩,⟨Z1455,Z2656,Z4039,Z1455⟩⟩⟩,⟨⟨⟨Z185,Z1510,(R Z2747 u125 125),Z4068⟩,⟨(R Z613 u108 108),(R u39 Z1854 39),Z3177,(R Z613 u108 108)⟩,⟨Z962,(R u44 Z2179 44),Z3641,Z962⟩,⟨(R u90 (R u82 Z1323 82) 90),Z2375,Z3941,(R u90 (R u82 Z1323 82) 90)⟩⟩,⟨⟨(R Z400 u71 71),(R u90 Z1545 90),(R (R (R Z2802 u86 86) u114 114) u120 120),Z4094⟩,⟨Z652,(R u98 Z1937 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z652⟩,⟨Z1064,(R u44 Z2231 44),Z3756,Z1064⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2537 u81 81) u114 114),Z3983,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z450 65),(R u34 (R u1 Z1668 1) 34),Z2948,Z4128⟩,⟨Z723,Z2080,Z3491,Z723⟩,⟨Z1168,Z2303,(R Z3895 u8 8),Z1168⟩,⟨(R u90 Z1423 90),Z2630,(R Z4023 u23 23),(R u90 Z1423 90)⟩⟩,⟨⟨(R u15 Z531 15),(R u39 Z1752 39),(R u90 Z2995 90),Z4165⟩,⟨Z815,Z2115,Z3551,Z815⟩,⟨(R Z1256 u26 26),(R u48 Z2332 48),Z3918,(R Z1256 u26 26)⟩,⟨(R (R (R Z1471 u31 31) u61 61) u157 157),Z2681,Z4045,(R (R (R Z1471 u31 31) u61 61) u157 157)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z1494 u95 95),Z2707,Z4052⟩,⟨Z547,Z1792,(R u90 Z3004 90),Z547⟩,⟨(R u18 (R u1 Z833 1) 18),(R u44 (R u34 Z2128 34) 44),Z3582,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u90 Z1265 90),(R u48 Z2342 48),Z3925,(R u90 Z1265 90)⟩⟩,⟨⟨(R u65 Z227 65),(R Z1525 u26 26),Z2753,Z4076⟩,⟨Z618,Z1887,(R (R (R Z3198 u61 61) u64 64) u190 190),Z618⟩,⟨(R u18 Z971 18),(R (R Z2217 u108 108) u123 123),Z3661,(R u18 Z971 18)⟩,⟨(R u90 (R u82 Z1332 82) 90),(R Z2381 u112 112),Z3947,(R u90 (R u82 Z1332 82) 90)⟩⟩,⟨⟨Z406,(R (R (R Z1629 u31 31) u64 64) u160 160),(R u56 Z2872 56),Z4101⟩,⟨(R Z666 u79 79),(R u98 Z1949 98),Z3323,(R Z666 u79 79)⟩,⟨(R (R Z1074 u81 81) u86 86),(R u48 (R u44 Z2241 44) 48),Z3799,(R (R Z1074 u81 81) u86 86)⟩,⟨Z1399,(R u34 (R u18 Z2560 18) 34),Z3997,Z1399⟩⟩,⟨⟨Z489,(R u98 (R u65 Z1695 65) 98),(R (R Z2964 u123 123) u125 125),Z4143⟩,⟨(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),Z2091,Z3500,(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143)⟩,⟨Z1182,Z2315,(R Z3902 u8 8),Z1182⟩,⟨(R u90 Z1432 90),(R Z2645 u123 123),(R Z4031 u23 23),(R u90 Z1432 90)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R (R Z1499 u95 95) u125 125),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4059⟩,⟨(R Z559 u79 79),(R u44 (R u34 Z1801 34) 44),(R u44 Z3091 44),(R Z559 u79 79)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),(R u98 Z2151 98),Z3604,(R (R u18 (R Z900 u2 2) 18) u26 26)⟩,⟨Z1273,Z2354,Z3930,Z1273⟩⟩,⟨⟨(R Z244 u71 71),Z1530,Z2762,Z4082⟩,⟨Z628,(R Z1901 u103 103),Z3220,Z628⟩,⟨(R u18 Z983 18),(R (R Z2221 u108 108) u123 123),Z3697,(R u18 Z983 18)⟩,⟨Z1355,(R (R (R u48 (R (R Z2459 u40 40) u47 47) 48) u64 64) u176 176),Z3953,Z1355⟩⟩,⟨⟨(R u1 Z424 1),(R Z1653 u95 95),(R (R (R u56 (R (R Z2884 u40 40) u55 55) 56) u64 64) u184 184),Z4118⟩,⟨Z671,(R (R (R Z2058 u103 103) u112 112) u120 120),Z3328,Z671⟩,⟨(R u18 Z1083 18),Z2281,Z3823,(R u18 Z1083 18)⟩,⟨Z1404,Z2598,Z4013,Z1404⟩⟩,⟨⟨Z512,(R u98 Z1732 98),Z2971,Z4153⟩,⟨(R u48 (R u15 Z781 15) 48),Z2102,Z3521,(R u48 (R u15 Z781 15) 48)⟩,⟨Z1216,(R Z2325 u125 125),(R Z3908 u8 8),Z1216⟩,⟨Z1447,(R u56 Z2653 56),Z4035,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1504,Z2733,Z4064⟩,⟨Z596,(R u98 Z1829 98),(R (R (R Z3120 u108 108) u123 123) u128 128),Z596⟩,⟨(R (R Z940 u3 3) u23 23),Z2170,Z3635,(R (R Z940 u3 3) u23 23)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z2364,Z3937,(R u90 (R u82 Z1316 82) 90)⟩⟩,⟨⟨Z392,(R u90 Z1538 90),Z2778,Z4091⟩,⟨(R Z643 u5 5),(R u34 Z1922 34),(R (R Z3227 u125 125) u128 128),(R Z643 u5 5)⟩,⟨(R (R Z1044 u5 5) u23 23),(R u48 (R u44 Z2228 44) 48),Z3726,(R (R Z1044 u5 5) u23 23)⟩,⟨(R (R (R Z1367 u31 31) u59 59) u155 155),Z2512,Z3959,(R (R (R Z1367 u31 31) u59 59) u155 155)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z1657 u95 95) u128 128),(R (R (R Z2935 u59 59) u61 61) u185 185),Z4123⟩,⟨Z720,Z2070,Z3445,Z720⟩,⟨Z1156,(R (R (R Z2299 u47 47) u61 61) u173 173),Z3854,Z1156⟩,⟨(R Z1418 u26 26),(R (R (R Z2619 u55 55) u59 59) u179 179),(R Z4019 u23 23),(R Z1418 u26 26)⟩⟩,⟨⟨(R u15 Z524 15),(R (R u98 (R Z1745 u66 66) 98) u114 114),(R Z2991 u26 26),Z4159⟩,⟨(R u48 Z793 48),Z2111,Z3546,(R u48 Z793 48)⟩,⟨Z1248,Z2329,(R Z3915 u8 8),Z1248⟩,⟨Z1464,(R u56 Z2664 56),Z4040,Z1464⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z1514,(R Z2748 u125 125),Z4069⟩,⟨(R Z614 u108 108),(R u39 Z1855 39),Z3194,(R Z614 u108 108)⟩,⟨Z963,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3642,Z963⟩,⟨(R u90 (R u82 Z1325 82) 90),(R Z2376 u112 112),(R Z3943 u23 23),(R u90 (R u82 Z1325 82) 90)⟩⟩,⟨⟨(R Z401 u71 71),Z1606,(R (R (R Z2805 u86 86) u114 114) u120 120),Z4097⟩,⟨Z653,(R u98 Z1938 98),Z3317,Z653⟩,⟨Z1065,(R u44 Z2233 44),Z3765,Z1065⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2538 u81 81) u114 114),Z3985,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z452 65),(R u34 (R u1 Z1669 1) 34),Z2958,Z4130⟩,⟨(R u15 Z725 15),Z2083,Z3493,(R u15 Z725 15)⟩,⟨(R (R Z1176 u71 71) u95 95),Z2304,(R Z3896 u8 8),(R (R Z1176 u71 71) u95 95)⟩,⟨(R u90 Z1424 90),Z2636,(R Z4024 u23 23),(R u90 Z1424 90)⟩⟩,⟨⟨(R Z536 u3 3),(R u39 Z1763 39),Z2997,Z4166⟩,⟨Z817,Z2117,Z3553,Z817⟩,⟨(R Z1259 u26 26),(R u48 Z2333 48),Z3920,(R Z1259 u26 26)⟩,⟨(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R (R Z2696 u84 84) u114 114) u120 120),Z4047,(R (R (R Z1473 u31 31) u61 61) u157 157)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
