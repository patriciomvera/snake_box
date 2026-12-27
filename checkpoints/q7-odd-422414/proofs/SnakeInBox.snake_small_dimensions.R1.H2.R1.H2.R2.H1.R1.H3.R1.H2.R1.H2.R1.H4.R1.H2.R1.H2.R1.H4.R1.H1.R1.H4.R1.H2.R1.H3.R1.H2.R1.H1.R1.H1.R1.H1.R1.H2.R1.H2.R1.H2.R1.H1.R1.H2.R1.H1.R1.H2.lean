import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2538708 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 119860592590926) (lf 90119) (lf 90119)) (lf 132503030849709) (lf 14564360392) (lf 3309863)) (node (lf 13892706443) (lf 95509714816837451367415836) (lf 15101305049) (lf 3391835)) (node (lf 120409073868939) (lf 1663051) (lf 129207784521898) (lf 3383707)) (node (lf 11879653513) (lf 114912858284177) (lf 134706483601589) (lf 1335363))) (node (node (node (lf 11208302727) (lf 16241279062) (lf 11208302727) (lf 11208302727)) (lf 133602810945683) (lf 120960977551514) (lf 3424567)) (node (lf 1812127763) (lf 2621488) (lf 958565) (lf 3408231)) (node (lf 1286289) (lf 1053955576194228362) (lf 132507057873069) (lf 123154966773776)) (node (lf 129205167038635) (lf 63228026216531) (lf 1711436585663037532) (lf 16241680498))) (node (node (node (lf 1812062219) (lf 138553498501216) (lf 1812062219) (lf 1812062219)) (lf 170427993604118) (lf 123709890978005) (lf 3506497)) (node (lf 117110136283283) (lf 47834058006599) (lf 15504007367) (lf 3285391)) (node (lf 10773348927599370633250) (lf 52232238784583) (lf 132507057660081) (lf 704536)) (node (lf 12684992683) (lf 7852499029) (lf 3195139) (lf 138550143057966))) (node (node (node (lf 42333143965709) (lf 133057014022256) (lf 42333143965709) (lf 42333143965709)) (lf 103366643826842) (lf 8265136760400524181660) (lf 3440975)) (node (lf 50029725442059) (lf 5973286983) (lf 1080992019110461608) (lf 3375481)) (node (lf 56628540137479) (lf 44535523155985) (lf 134706483716307) (lf 10469687324)) (node (lf 96768768688294) (lf 12617996333166656897046) (lf 3522833) (lf 119859250413626)))) (node (node (node (node (lf 1335431) (lf 126457662455886) (lf 1335431) (lf 1335431)) (lf 132503030800529) (lf 52232909905947) (lf 3309867)) (node (lf 113811198697607) (lf 139100906021037) (lf 1859683) (lf 3539291)) (node (lf 51129237069837) (lf 50033081278475) (lf 62129722712109) (lf 3506559)) (node (lf 25841543503883) (lf 132506252353741) (lf 1135041811574325428) (lf 1335382))) (node (node (node (lf 11208417415) (lf 15369715802) (lf 11208417415) (lf 11208417415)) (lf 1482805) (lf 53332555817037) (lf 3359035)) (node (lf 5570453523) (lf 680003) (lf 2007269) (lf 3178857)) (node (lf 15033663632) (lf 6241787981) (lf 139104396091565) (lf 128652524994576)) (node (lf 129205167022219) (lf 102158438020455122562727954) (lf 139104664527069) (lf 102266258800686))) (node (node (node (lf 5033385995) (lf 16107044965) (lf 5033385995) (lf 5033385995)) (lf 1531963) (lf 139103053766869) (lf 3195205)) (node (lf 47830433718291) (lf 56630151012359) (lf 1908841) (lf 3457393)) (node (lf 1417385) (lf 12322848423038629232654) (lf 132506990543024) (lf 1875992)) (node (lf 15906250925) (lf 14832836821) (lf 3293443) (lf 704566))) (node (node (lf 25839664226315) (lf 1548349) (lf 6510338135) (lf 3211601)) (node (lf 10537361547) (lf 5973286921) (lf 59930565173291) (lf 3473785)) (node (lf 127004935774343) (lf 53331750412305) (lf 16309182643) (lf 15369207836)) (node (lf 1450033) (lf 1777753) (lf 3424537) (lf 126456320278586)))) (node (node (node (node (lf 89070240874630) (lf 138552290541646) (lf 89070240874630) (lf 89070240874630)) (lf 32439284441139) (lf 12765570287405265141786) (lf 3440943)) (node (lf 10035244958226898321416) (lf 851282596235411612) (lf 106994141370980030466244642) (lf 3440993)) (node (lf 12684861595) (lf 120410416455883) (lf 68727060930605) (lf 9663963152)) (node (lf 32438747488267) (lf 123709085524113) (lf 206715971502168) (lf 15033720928))) (node (node (node (lf 13745036271623) (lf 133055537627226) (lf 13745036271623) (lf 13745036271623)) (lf 12685058227) (lf 51133398229021) (lf 3506491)) (node (lf 12013756563) (lf 1679561) (lf 1612345848116297798) (lf 3359083)) (node (lf 417827) (lf 14832738507) (lf 1974385) (lf 10469212184)) (node (lf 8633913990596238000266) (lf 119860996235410) (lf 139104597410012) (lf 119858445107246))) (node (node (node (lf 10403045515) (lf 16912449637) (lf 10403045515) (lf 10403045515)) (lf 1414163272303001626) (lf 139103053766813) (lf 3342661)) (node (lf 47832446984199) (lf 113812943986823) (lf 7047274537) (lf 3359091)) (node (lf 1876141) (lf 113813078204559) (lf 64329148424243) (lf 16241279000)) (node (lf 1360113478899417126) (lf 16443416725) (lf 3449251) (lf 1876022))) (node (node (lf 9731956875) (lf 8389107771) (lf 6376054863) (lf 3342675)) (node (lf 120407060603019) (lf 15638012103) (lf 1630361895557480490) (lf 3375485)) (node (lf 1035923583015338118) (lf 62127843385361) (lf 8389566579) (lf 133051376877596)) (node (lf 7583703087) (lf 6510288981) (lf 3522845) (lf 138550948364346)))) (node (node (node (node (lf 2617434119) (lf 1876054) (lf 2617434119) (lf 2617434119)) (lf 63225610002451) (lf 120410684874907) (lf 3277107)) (node (lf 11879456911) (lf 21475328048) (lf 1089999767986790562) (lf 3162467)) (node (lf 1269911) (lf 120410416439435) (lf 110016824868412175078228012) (lf 102264245534736)) (node (lf 90068884478223274941366282) (lf 8855378520966094717072) (lf 2072701) (lf 15704809578))) (node (node (node (lf 9740205152083657170950) (lf 126458870415456) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 16443154581) (lf 68725987057741) (lf 3375425)) (node (lf 1220629) (lf 1876173) (lf 15638257891) (lf 3506539)) (node (lf 1466531) (lf 14027432077) (lf 1657386792527921200) (lf 442392)) (node (lf 7315267629) (lf 5973385299) (lf 1139544861982818492) (lf 126455514972206))) (node (node (node (lf 13624369291) (lf 138553901154406) (lf 13624369291) (lf 13624369291)) (lf 103916399648923) (lf 123709890863261) (lf 3342663)) (node (lf 1261056275853262856) (lf 1035941177416278150) (lf 132506789404873) (lf 3277173)) (node (lf 30239724216359) (lf 113813011087502) (lf 1666395090623021106) (lf 95667980976156)) (node (lf 97318524510375) (lf 52232641470487) (lf 3383707) (lf 16241279030))) (node (node (lf 11745239183) (lf 8389107765) (lf 1585320401457348696) (lf 3473751)) (node (lf 12550627467) (lf 14027399305) (lf 129207851638955) (lf 3473789)) (node (lf 10920940892388331929608) (lf 132505178595533) (lf 8389566517) (lf 442403)) (node (lf 3288670225) (lf 53332287234073) (lf 3260709) (lf 15033172035))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 123159127523406) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 97318524493969) (lf 1794139) (lf 3424553)) (node (lf 113811198697611) (lf 103916399665309) (lf 15101305041) (lf 3440987)) (node (lf 8043618171440365453450) (lf 50033081294923) (lf 1941613) (lf 3408255)) (node (lf 15637815465) (lf 132506252353743) (lf 139104664330421) (lf 13825064995))) (node (node (node (lf 10134610055) (lf 16912449622) (lf 10134610055) (lf 10134610055)) (lf 133603213598867) (lf 120410617757850) (lf 3473719)) (node (lf 3422740499) (lf 21475328048) (lf 1876195) (lf 3424615)) (node (lf 1843357) (lf 1053962173263995018) (lf 139104127639757) (lf 9664503824)) (node (lf 102816082649227) (lf 50033618214931) (lf 1711436585663037500) (lf 16912449571))) (node (node (node (lf 2885804043) (lf 15435874405) (lf 2885804043) (lf 2885804043)) (lf 1396146124410372118) (lf 123709890977997) (lf 3522881)) (node (lf 116558702747794) (lf 56630687899719) (lf 15504007335) (lf 3375473)) (node (lf 1384611) (lf 12322848423588720623686) (lf 132506789224625) (lf 14630469656)) (node (lf 11611234445) (lf 14564368595) (lf 3219847) (lf 12482723894))) (node (node (node (lf 918820095555379338) (lf 138554572243056) (lf 918820095555379338) (lf 918820095555379338)) (lf 103366643761306) (lf 9298154428528259072156) (lf 3457359)) (node (lf 50031738724379) (lf 7047028807) (lf 1049465172316979368) (lf 3408249)) (node (lf 88859811084653856798556166) (lf 53331750412361) (lf 134706483585203) (lf 119857237147676)) (node (lf 96768768688270) (lf 12617969311018801217558) (lf 3162391) (lf 123157785346106)))) (node (node (node (node (lf 1204363) (lf 128656685744206) (lf 1204363) (lf 1204363)) (lf 797232803100295312) (lf 12765570287955625001034) (lf 3391789)) (node (lf 13892968591) (lf 139100906021021) (lf 63229100089443) (lf 3318163)) (node (lf 10478020865789331144716) (lf 58829174300683) (lf 68726792478797) (lf 3539327)) (node (lf 58827026571307) (lf 123709085556881) (lf 1990887) (lf 14630469667))) (node (node (node (lf 13355901063) (lf 126458467762266) (lf 13355901063) (lf 13355901063)) (lf 4094074931) (lf 68725987057755) (lf 3391803)) (node (lf 10403111059) (lf 811075) (lf 1892455) (lf 3211625)) (node (lf 1335331) (lf 7315529805) (lf 8855504637150434525356) (lf 131951059927056)) (node (lf 6862972516324592599178) (lf 133605361361107) (lf 139104664527037) (lf 11677491246))) (node (node (node (lf 5033517067) (lf 16108003440) (lf 5033517067) (lf 5033517067)) (lf 33539064487979) (lf 121510733455517) (lf 3227973)) (node (lf 30238247673863) (lf 98530627489893313900199942) (lf 7584161895) (lf 3482023)) (node (lf 1482921) (lf 114912858300615) (lf 132506722107568) (lf 15435874328)) (node (lf 15906349229) (lf 16443449557) (lf 3326211) (lf 14630469686))) (node (node (lf 43433863553039) (lf 4094124085) (lf 6510338127) (lf 3162451)) (node (lf 12550643867) (lf 7047028745) (lf 1630362445917470794) (lf 3506553)) (node (lf 127005338427527) (lf 62127843434513) (lf 133605898215603) (lf 126454307012636)) (node (lf 3288719405) (lf 6510288983) (lf 3522841) (lf 128655343566906)))) (node (node (node (node (lf 1105927) (lf 14630469718) (lf 1105927) (lf 1105927)) (lf 63225610018867) (lf 121510733439179) (lf 3457327)) (node (lf 10035389073414974177288) (lf 1135011022429913244) (lf 133606435250403) (lf 3490145)) (node (lf 14832345243) (lf 129206509478091) (lf 62129722466349) (lf 10939924496)) (node (lf 58827831894059) (lf 132505178546321) (lf 25233883240) (lf 15435874339))) (node (node (node (lf 22541129293831) (lf 138553095848026) (lf 22541129293831) (lf 22541129293831)) (lf 16443154611) (lf 68725718605853) (lf 3522875)) (node (lf 14161240211) (lf 1745097) (lf 1612345848116297766) (lf 3391851)) (node (lf 811043) (lf 15906480331) (lf 62129722695761) (lf 286744)) (node (lf 3020251149) (lf 133055135768722) (lf 139104597409980) (lf 123156980039726))) (node (node (node (lf 11476787339) (lf 16913309820) (lf 11476787339) (lf 11476787339)) (lf 1414163272302936090) (lf 139103322218709) (lf 3162439)) (node (lf 10256777027746147745798) (lf 127007083520135) (lf 7584161865) (lf 3391859)) (node (lf 1876149) (lf 114363102478534) (lf 1666395641519816786) (lf 16912449560)) (node (lf 1360113478899417102) (lf 9003002018649834406036) (lf 3482023) (lf 15435874358))) (node (node (lf 9731956871) (lf 68723570860085) (lf 1843297) (lf 3359063)) (node (lf 120409073885339) (lf 13490512009) (lf 130307900334283) (lf 3391869)) (node (lf 1384489) (lf 62128917192721) (lf 7852679253) (lf 138548935098396)) (node (lf 62125695688721) (lf 53332287332377) (lf 3178789) (lf 13825065027)))) (node (node (node (node (lf 4764917767) (lf 15435874390) (lf 4764917767) (lf 4764917767)) (lf 92487031319405306755432466) (lf 120960977617098) (lf 3391797)) (node (lf 14027202705) (lf 21475328048) (lf 827491) (lf 3309923)) (node (lf 1269903) (lf 129206509461643) (lf 110016824881924623227781164) (lf 113259361976336)) (node (lf 102816082665643) (lf 8855446076609772716176) (lf 68727329366109) (lf 16107044899))) (node (node (node (lf 92368641532038) (lf 128657893703776) (lf 92368641532038) (lf 92368641532038)) (lf 9002857885867424759956) (lf 53332555702301) (lf 3408193)) (node (lf 15944596496403) (lf 1876181) (lf 128108608643239) (lf 3244397)) (node (lf 1859747) (lf 15906611405) (lf 1657386792527724592) (lf 12482723864)) (node (lf 7315365933) (lf 7852433491) (lf 3129438) (lf 128654538260526))) (node (node (node (lf 13624500363) (lf 131957099724906) (lf 13624500363) (lf 13624500363)) (lf 103916399583387) (lf 139103322218653) (lf 3244363)) (node (lf 1269787) (lf 126457260597382) (lf 132506789404841) (lf 3309941)) (node (lf 56628540153895) (lf 1712209) (lf 16443662563) (lf 10469425180)) (node (lf 97318524510351) (lf 47834326425623) (lf 3326217) (lf 16912449590))) (node (node (lf 13892722831) (lf 4094009373) (lf 1585320401457348688) (lf 3490135)) (node (lf 14698111115) (lf 15638143177) (lf 129758144512202) (lf 3506557)) (node (lf 11879653543) (lf 114912858316945) (lf 112434676543674628493180980) (lf 1335350)) (node (lf 7583703081) (lf 6510288921) (lf 3309861) (lf 16107044931))))) (node (node (node (node (node (lf 1138823) (lf 13825253454) (lf 1138823) (lf 1138823)) (lf 132503030849705) (lf 52233044189267) (lf 3522857)) (node (lf 11745222791) (lf 139100906021045) (lf 15101272273) (lf 3473755)) (node (lf 1286173) (lf 58829040082955) (lf 68727060930667) (lf 3441023)) (node (lf 1400875) (lf 123709085573265) (lf 1135041812513980596) (lf 13825761358))) (node (node (node (lf 11208351879) (lf 123159932829786) (lf 11208351879) (lf 11208351879)) (lf 837768498751226002) (lf 1810525) (lf 3506487)) (node (lf 5570224147) (lf 581699) (lf 1908965) (lf 3457383)) (node (lf 1843345) (lf 1679437) (lf 139104127639725) (lf 15369109520)) (node (lf 129205167055019) (lf 63228026183699) (lf 1711436585662906428) (lf 16912769148))) (node (node (node (lf 5033287691) (lf 15436914790) (lf 5033287691) (lf 5033287691)) (lf 1515700) (lf 139103322218715) (lf 3547567)) (node (lf 1237015) (lf 56630687948871) (lf 15503777959) (lf 3408241)) (node (lf 1417379) (lf 12322848423588720623630) (lf 132506990739664) (lf 15033171992)) (node (lf 15906218155) (lf 14832804051) (lf 3227907) (lf 548918))) (node (node (node (lf 918828892453707914) (lf 138554706460786) (lf 918828892453707914) (lf 918828892453707914)) (lf 846779546229620890) (lf 9298167940976408625308) (lf 3490127)) (node (lf 50031738707979) (lf 7047094345) (lf 1080992018976014504) (lf 3424633)) (node (lf 96218610196615) (lf 62127843434569) (lf 16309313747) (lf 123155772080156)) (node (lf 96768768655502) (lf 12617996333166656798742) (lf 3211543) (lf 12483076154)))) (node (node (node (node (lf 1335435) (lf 131955220676686) (lf 1335435) (lf 1335435)) (lf 1080961228892078224) (lf 12765570287955625000986) (lf 3359023)) (node (lf 7600842263877932630150) (lf 139100905971869) (lf 106993846205060452603936802) (lf 3375457)) (node (lf 10478164998020038606868) (lf 58829979607051) (lf 68726792478765) (lf 9663873040)) (node (lf 32438613270539) (lf 132505178579089) (lf 1982694) (lf 14631067738))) (node (node (node (lf 13356032135) (lf 128657491050586) (lf 13356032135) (lf 13356032135)) (lf 7852236853) (lf 53332555816989) (lf 3440955)) (node (lf 12013723795) (lf 630857) (lf 57731273482279) (lf 3309929)) (node (lf 319523) (lf 7315628109) (lf 9298226494919463764140) (lf 133050571571216)) (node (lf 8633913991695816810658) (lf 120410819158163) (lf 139104664395965) (lf 113261375242286))) (node (node (node (lf 11476770955) (lf 16241279077) (lf 11476770955) (lf 11476770955)) (lf 32439015923739) (lf 139103053766861) (lf 3260741)) (node (lf 47832447000599) (lf 98531217785703672605851654) (lf 62129454243913) (lf 3506545)) (node (lf 1876137) (lf 114912858300559) (lf 1990771) (lf 15704342552)) (node (lf 8707709976289488486540) (lf 14564368533) (lf 3350935) (lf 15033172022))) (node (node (lf 43433863536651) (lf 4094124077) (lf 6376087639) (lf 3277139)) (node (lf 14698127515) (lf 14027399367) (lf 1630362445917470762) (lf 3187075)) (node (lf 783718705347707014) (lf 62127843418129) (lf 1099011914909499570) (lf 128653330300956)) (node (lf 3288719401) (lf 53332287348761) (lf 3391773) (lf 131953878499386)))) (node (node (node (node (lf 4764803079) (lf 15033172054) (lf 4764803079) (lf 4764803079)) (lf 32439284424723) (lf 121510733439131) (lf 3522863)) (node (lf 10035389090457605750796) (lf 1135011022429847708) (lf 1053968771944571042) (lf 3514795)) (node (lf 14832607389) (lf 129207314784459) (lf 68726792233005) (lf 95667175669776)) (node (lf 58827026554891) (lf 132506252353681) (lf 25233883224) (lf 15436374118))) (node (node (node (lf 22541666230281) (lf 15033213024) (lf 22541666230281) (lf 22541666230281)) (lf 12685058197) (lf 68725987057749) (lf 3277117)) (node (lf 14161436819) (lf 1876169) (lf 1612345848116068390) (lf 3441003)) (node (lf 1368227) (lf 14832771277) (lf 62129454063665) (lf 1335320)) (node (lf 7315234859) (lf 133055538421906) (lf 139104597278908) (lf 11677769774))) (node (node (node (lf 13624270987) (lf 128658296356966) (lf 13624270987) (lf 13624270987)) (lf 1414162721943142426) (lf 123709890928797) (lf 3211591)) (node (lf 10134634630) (lf 127007486173319) (lf 7584161833) (lf 3424627)) (node (lf 1026919682631073954) (lf 114363102478478) (lf 1666395641519816754) (lf 10469269532)) (node (lf 1360113478899384334) (lf 52232775721043) (lf 3514795) (lf 15704342582))) (node (node (lf 96216999387271) (lf 68723570860061) (lf 12986944728738600517712) (lf 3408215)) (node (lf 12550627475) (lf 14564335817) (lf 130307900334251) (lf 3416479)) (node (lf 3288670247) (lf 101553901283135817486237712) (lf 7852679221) (lf 11677319203)) (node (lf 3288702993) (lf 5973385241) (lf 3195173) (lf 704579)))) (node (node (node (node (lf 4765048839) (lf 15704342614) (lf 4765048839) (lf 4765048839)) (lf 102816485367955) (lf 990912328639266970) (lf 3359031)) (node (lf 7674638247921714299016) (lf 2621500) (lf 860261) (lf 3342691)) (node (lf 1237135) (lf 129207314768011) (lf 139104396091627) (lf 9664380944)) (node (lf 96218878664843) (lf 1728595) (lf 68727329366077) (lf 16107462768))) (node (node (node (lf 1138699) (lf 131956428636256) (lf 1138699) (lf 1138699)) (lf 170427993702438) (lf 68725987057693) (lf 3440961)) (node (lf 29139004497941) (lf 125358554317000) (lf 15638257863) (lf 3309933)) (node (lf 368681) (lf 1695823) (lf 1657386792259289136) (lf 548888)) (node (lf 90673421238059478307651596) (lf 6241853525) (lf 3162371) (lf 131953073193006))) (node (node (node (lf 15944059559947) (lf 133056611369066) (lf 15944059559947) (lf 15944059559947)) (lf 102816351084699) (lf 139103053717661) (lf 3359055)) (node (lf 32437539397651) (lf 126457663250566) (lf 128108608430249) (lf 3342709)) (node (lf 30239724199943) (lf 53331750412365) (lf 16443662547) (lf 102265050841116)) (node (lf 97318524477583) (lf 52232641372183) (lf 3457297) (lf 113262180548666))) (node (node (lf 113811198713999) (lf 8389107757) (lf 1585320401457315920) (lf 3539287)) (node (lf 14698373275) (lf 15638012041) (lf 129758144512170) (lf 3539325)) (node (lf 11342766217) (lf 123709085573321) (lf 139104664576213) (lf 12482723875)) (node (lf 7583703057) (lf 5973286937) (lf 3326245) (lf 16241279043))))) (node (node (node (node (node (lf 1204359) (lf 15369617486) (lf 1204359) (lf 1204359)) (lf 132503030849681) (lf 51133398278219) (lf 3244331)) (node (lf 13892706439) (lf 103916399599773) (lf 123709823844560) (lf 3490139)) (node (lf 51129237069845) (lf 58829979639883) (lf 62129722712141) (lf 3473791)) (node (lf 32438747504683) (lf 132505178595473) (lf 1103514964915290292) (lf 704547))) (node (node (node (lf 13355835527) (lf 14630559834) (lf 13355835527) (lf 13355835527)) (lf 1089970077883973778) (lf 53332555817045) (lf 3522871)) (node (lf 5570256915) (lf 614467) (lf 1941733) (lf 3506535)) (node (lf 15100780689) (lf 6241755211) (lf 139104396091597) (lf 126453501706256)) (node (lf 129204361715851) (lf 102157552558725185994768402) (lf 1711436585126035516) (lf 11677384750))) (node (node (node (lf 2885902347) (lf 15705350250) (lf 2885902347) (lf 2885902347)) (lf 1515688) (lf 123709890977949) (lf 3178821)) (node (lf 30238247673875) (lf 47834057990151) (lf 1044962122311188646) (lf 3441009)) (node (lf 1482915) (lf 12322848423588720590862) (lf 132506990739632) (lf 827416)) (node (lf 12685025453) (lf 16443416787) (lf 3285391) (lf 13825065014))) (node (node (lf 1171471) (lf 102816283967642) (lf 6510338139) (lf 3539279)) (node (lf 10537361555) (lf 7047159881) (lf 1925227) (lf 3449251)) (node (lf 127005338443943) (lf 62128917192783) (lf 16309313715) (lf 10469810204)) (node (lf 96218677297294) (lf 12617996332616565440534) (lf 3277079) (lf 15369453626)))) (node (node (node (node (lf 1335443) (lf 133054732320846) (lf 1335443) (lf 1335443)) (lf 1466419) (lf 12765570287955624935450) (lf 3408175)) (node (lf 44531361898505) (lf 139100905906333) (lf 106994141352965631956762658) (lf 3408225)) (node (lf 10478164998020038606860) (lf 99739700883462732043010058) (lf 68727060930637) (lf 85771570872336)) (node (lf 58827831877675) (lf 132506252353737) (lf 7852597337) (lf 15033172003))) (node (node (node (lf 7305658333200028598407) (lf 131956025983066) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11363716799950764785684) (lf 51133398294557) (lf 3473723)) (node (lf 14161207443) (lf 11953940565911115726914) (lf 57731273252903) (lf 3342697)) (node (lf 352291) (lf 14027432139) (lf 9298240007367613317292) (lf 138548129792016)) (node (lf 8633859947400709554314) (lf 133605361344659) (lf 139104127525053) (lf 11677646894))) (node (node (node (lf 13624254603) (lf 16242221170) (lf 13624254603) (lf 13624254603)) (lf 1414163272303001642) (lf 121510733389981) (lf 3293509)) (node (lf 47832446984211) (lf 127007486189767) (lf 7047274569) (lf 3539313)) (node (lf 1482925) (lf 114912858267791) (lf 64329148555315) (lf 16107044888)) (node (lf 1433647) (lf 16443482325) (lf 3416479) (lf 827446))) (node (node (lf 43433863536647) (lf 4094124061) (lf 6376087631) (lf 3293523)) (node (lf 120407060603027) (lf 14564270279) (lf 1630362445917274154) (lf 3219847)) (node (lf 1035920284480454790) (lf 62128917192777) (lf 2007157) (lf 131951865233436)) (node (lf 3288719377) (lf 5973401625) (lf 3490077) (lf 133053390143546)))) (node (node (node (node (lf 1543626759) (lf 827478) (lf 1543626759) (lf 1543626759)) (lf 63225878470707) (lf 121510733373595) (lf 3211569)) (node (lf 10035389090457605750792) (lf 1135011022027194524) (lf 1089997568963535010) (lf 3539297)) (node (lf 8117414155484147122316) (lf 129207314800843) (lf 110016382146554406048989228) (lf 9664118800)) (node (lf 58827831861259) (lf 8265082710607389065360) (lf 25233784920) (lf 15704342563))) (node (node (node (lf 40133852274697) (lf 15369764960) (lf 40133852274697) (lf 40133852274697)) (lf 16443220149) (lf 53332555767837) (lf 3350935)) (node (lf 7748434236364146507923) (lf 1745101) (lf 1612345298024710182) (lf 3457387)) (node (lf 1400995) (lf 15906513101) (lf 1657386792527921232) (lf 11677319192)) (node (lf 4094042157) (lf 1744981) (lf 139104060407996) (lf 15369355310))) (node (node (node (lf 11476885643) (lf 131956831289446) (lf 11476885643) (lf 11476885643)) (lf 103916399648939) (lf 139103322218701) (lf 3260743)) (node (lf 1261056275853262868) (lf 113263121064070) (lf 108807456308923179341512744) (lf 3539315)) (node (lf 1368103) (lf 114363102445710) (lf 1666395641519685682) (lf 10940022812)) (node (lf 1360112928808026126) (lf 52232775720983) (lf 3547567) (lf 16107044918))) (node (node (lf 113809185431687) (lf 4094074909) (lf 12986944728738600517712) (lf 3424599)) (node (lf 14698111123) (lf 15638077641) (lf 130307900137643) (lf 3441021)) (node (lf 7046832169) (lf 123709085573325) (lf 8389566549) (lf 11678277678)) (node (lf 7583703085) (lf 6510288969) (lf 3227941) (lf 14630469699)))) (node (node (node (node (lf 10134560903) (lf 16107044950) (lf 10134560903) (lf 10134560903)) (lf 133603213615283) (lf 120960977617050) (lf 3408183)) (node (lf 1204243) (lf 21475328048) (lf 893029) (lf 3359079)) (node (lf 10335993998) (lf 981897982156300426) (lf 132507057873101) (lf 119856431841296)) (node (lf 129204361732267) (lf 50033618231379) (lf 68727329235005) (lf 16241279011))) (node (node (node (lf 2885787659) (lf 133055940280416) (lf 2885787659) (lf 2885787659)) (lf 170427993702422) (lf 68725718491165) (lf 3473729)) (node (lf 46731190542357) (lf 1630279) (lf 15638257831) (lf 3342701)) (node (lf 434221) (lf 44535523139599) (lf 132507057856689) (lf 13825064984)) (node (lf 11879686315) (lf 7852466261) (lf 3187075) (lf 133052584837166))) (node (node (node (lf 24740957921293) (lf 138554169589866) (lf 24740957921293) (lf 24740957921293)) (lf 103366643826858) (lf 139103053652125) (lf 3408207)) (node (lf 32437539397643) (lf 1646665) (lf 132506789159081) (lf 3252619)) (node (lf 56628540203047) (lf 62127843434573) (lf 16443662515) (lf 113260167282716)) (node (lf 96218744414351) (lf 12617996333166656897094) (lf 3490065) (lf 12482953274))) (node (node (lf 11745222795) (lf 8389107741) (lf 1585320401323098192) (lf 3359067)) (node (lf 120409073868947) (lf 8560262142083443769480) (lf 129758144315562) (lf 3359103)) (node (lf 15637749927) (lf 132505178595529) (lf 139104664576181) (lf 12483584058)) (node (lf 91882494582086001678942224) (lf 15034163412) (lf 3162407) (lf 13825130574))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x219e39081f30f65 0x1c52434c49f0a31 0xd0a435c1fd03e2 0xaf2436c36708d6) (w 0xbb41aa486f85ea 0x21ac29e487186b2 0x21d6380869e90e7 0x1b9c30848778c72)) (q (w 0x21ee265883890f3 0x1d3a43ec7010c71 0x220641e887f87f6 0xa84321c5d70c85) (w 0x221637386e49107 0xa842c988878c7a 0x222e37386c69113 0x7f4150488d8dca))) (q (q (w 0x2246380860c911f 0x1b94449c6e70d21 0x165444bc47d112b 0x226e26585909133) (w 0x22762ec86ff0b75 0x165244fc7010dc1 0x1bfa450c5d10dca 0x16ec34688a38e02)) (q (w 0x1b82453c47d114b 0x1c0431448a990ea 0x22b62e986a49157 0x228c37048af896e) (w 0x226c458c5bb1147 0x22d637085929167 0xa8445bc87d0c19 0x22ee44f861c9173)))) (q (q (q (w 0x106a45ec3fb0e81 0xcbc43748bf862e 0x1c04361486f86ae 0xaf2461c6ff1183) (w 0xba1bdc37b0702 0x1aea17cc34d05f2 0xabc28c864b0dbe 0x177e34a85de8a33)) (q (w 0x74235dc1a503cd 0xfbc3a248c582be 0x23260f882a0918f 0x232e417842d0edd) (w 0xd62466c7090b75 0x9bc3b748cf857e 0x234e1b9847c91a3 0x204a46ac08b03c9))) (q (q (w 0x209246bc46708d2 0x236646b881508da 0x21ca437c86f06b1 0x64c0e948db8996) (w 0x237e1f588bc91bb 0x88c00848e188fa 0x9c414d48e38272 0x14dc460869e91cb)) (q (w 0x165c44685389183 0x23a628284cb11cf 0xbb416c83790579 0x78c02a84fe85b3) (w 0x23ae0cf82010a42 0x23b60e081c50b65 0x1512477c8ab0c71 0xc5c3b648f18a3a))))) (q (q (q (q (w 0x13ea479c7630ebe 0x1bd434748f58a3a 0x1e24008468f8de6 0x1e9c04587c691ef) (w 0x1f0403f801091f3 0x1a5434948fb8f4a 0x198a47fc64111fb 0x1a5433249018d96)) (q (w 0x24162e886209207 0x241e37986f50c75 0x1c0433f4909853e 0x18c2485c68d0cff) (w 0x1bd431545d58baa 0x17562ea8686921b 0x243e3f1828b1081 0x208a3c6c78d0021))) (q (q (w 0x42488c83308da 0x1e4400849138f4a 0x1dfe3bf8010922b 0x17f415785cd0ca1) (w 0x24661be82bc922f 0x246248dc45708a6 0x1c142dd49198886 0x115c22982bc923b)) (q (w 0x11341888420923f 0x1ec404588009243 0x11bc23888129247 0x184e2e98612924b) (w 0x200a493c63f03aa 0x42494c9150102 0x11a43c487ff0102 0x11c440a492b9252)))) (q (q (q (w 0x24ae495892d88d6 0x24be401808b0f65 0x11a43ff808b0f5d 0xddc15e4931925e) (w 0x1f2423687ca9267 0x20642368828926b 0x3dc07d8010926f 0x11c43c488131273)) (q (w 0x1c0430e493b88de 0x165445d8240927b 0x221c2ca493f8f9a 0x250e49e86389283) (w 0x12a42d849458482 0x1b9c33b4947894e 0x252e38086729293 0x16541f2894d8dc2))) (q (q (w 0x1dee3bd8010929f 0x18524a8c6cb0e0d 0x252433046158bae 0x113415e495387ca) (w 0x255e1f587c892ab 0x252c34649598f9a 0x257637a86f292b7 0x47a4afc87d0ce5)) (q (w 0x22c0f149618116 0x86c2e3861892c7 0x1e240aa421b8bf2 0x191c15746199032) (w 0x129c25485b292cb 0x214c3d2815492cf 0x5042e685fc8f4b 0x17f6057841e8b9b)))))) (q (q (q (q (q (w 0x47a4b4c8ff053d 0x11a43ef496b81fa 0x3d43c6496d8fc6 0x7824b7c0fd01f2) (w 0x1fc08f4971834a 0x424bac0f912e7 0xa8a4bbc0f901ea 0x187a4bcc7cd128a)) (q (w 0x1b842ca497b921a 0x25fe493829e92fb 0x1a024c0c7010cb9 0x260e33a86818dea) (w 0x2616408838310c5 0x1dca43cc8790c41 0x1bfa4c3c27104de 0x21f62dd829f10fa))) (q (q (w 0x9bc3b5498984fe 0x9bc3f7498b8fd2 0x9fc3e0498d8ee2 0x1ddc008498f8eb2) (w 0x1e163c280109323 0x20c4c9c1a303c5 0xb6616c854a932b 0x15242a382f709c5)) (q (w 0x1c2634a8708932f 0x266617a82fb0a95 0x1eba4cdc5d30d91 0x10cc412499d87d6) (w 0xbfa4cfc7651082 0x13fa4d0c37f09b2 0x14ba4d1c1c10396 0x1ac24d2c4a7066e)))) (q (q (q (w 0x22342cb49a78e02 0x26ae16a83569353 0x1d9413a819304a5 0x36c07e80ed0fc6) (w 0x91c0a58244935b 0x15b42b7893e848b 0x162c41c849502be 0x91e3e688370f22)) (q (w 0x168a4d7c1ef0541 0x249c15049b189d2 0xd2c2a2492783de 0x26d637386d49367) (w 0x78419b81c50a59 0x20f43d9854b0a8e 0x132443d815702be 0x1b8430f8593047a))) (q (q (w 0x1b4436985d90b9e 0x20e424588370aaa 0x26de42085711076 0x26e61ac832f0645) (w 0xc824ddc7010da1 0x26f620f84230662 0x14c4dfc0d5023d 0x270e483829c9383)) (q (w 0x271e13f89c58b4a 0x16924e4c15f124d 0x26ec36149cb920e 0x273e44a847e939b) (w 0x1b824e8c6e10b2d 0x1bda4e9c24f1156 0x275637285a50ba2 0x21824ebc3fb0e7d))))) (q (q (q (q (w 0x12f427149d98a92 0x14b24edc4a505e2 0x162c41049dd894e 0x1b8a4f0c81b13bf) (w 0x7943d949e392ba 0x279e0ab815f13cb 0x9424f4c6390539 0x27b614e89eb91de)) (q (w 0x25b413889ef842e 0x236408f80db01fa 0x83c13387de93e3 0x75c11e81850326) (w 0x8f24f9c60d0c3a 0x64c0eb887990f2 0x7040d749f5842e 0x27e6130826713ef))) (q (q (w 0x236440180fd0102 0x27e24fdc79108e2 0x25de040808712ee 0x984133805313ed) (w 0x200c237882493ef 0x1e444fb897701fa 0x27f637685bc93ef 0x27fe0a080030be6)) (q (w 0x164a500c18b032a 0x27dc3f14a038992 0x73c033883f13ea 0x15cc2ca4a05841e) (w 0x13c418282af07e6 0x179c00180d3032a 0x170c2e386470b82 0x194c32a86570b7e)))) (q (q (q (w 0xa94171801b0596 0x90425984b7093a 0x1b8435986210d46 0x18442ec85cf0ba2) (w 0x11a4235860d0c1e 0x46c13341958916 0x75c4b68185041e 0x19c4fa8219032a)) (q (w 0x281423488210262 0x202c4bb87ea832b 0x1e6442e846b042e 0x83c0e781951076) (w 0xc161fd8594832b 0x17643a0856f0dc2 0x3dc1d789f30ada 0x125404080870022))) (q (q (w 0x207440c87890ffe 0x2364496806708d2 0x16541eb82408b8f 0x174437086210bcf) (w 0x1834308856f0bb2 0x64c1d781d70ada 0x20404387e3122a 0x205440189f7092a)) (q (w 0x171c3c888371076 0x83c0ca892d11b2 0x6560e784ab00ce 0x24a232bc4ab136d) (w 0x200c4fb8223010e 0x195c41f8929925a 0x73c41d81930fc6 0x18440ea81e903ae))))))) (q (q (q (q (q (q (w 0x65411e86210ba2 0x88c3ef465780ce 0x64c2e380810022 0x20743c487ff010e) (w 0x152a2e3c46908d6 0x1324211881f069a 0x1c74259839d03e6 0x3f403d848b0ab2)) (q (w 0x7a446c87ff1042 0x1a9430f85cf0da6 0x11ac0ea86230ba6 0x75c32b85c708d2) (w 0x8f431085d10c22 0x171e2558067032a 0x25b24dbc4691039 0x75c4db81930b8e))) (q (q (w 0x8f431085d10c22 0x65632b8067032a 0x24ba2e3c6f50da5 0x11ac4984657925a) (w 0x6560ca86578cae 0x6560ca815f0cad 0x187c2ca83d7047d 0x1b4c2ec85cf0dc2)) (q (w 0x22ec2ca46578da2 0x155c1ec83d5047e 0x27ec3f143d58cae 0x22c1ea820f042e) (w 0x24b440a88030ae2 0x210441c858b107e 0x22c4bb43d9832a 0x11ac3c487ff0fbe)))) (q (q (q (w 0x83c10b865788d2 0x1522497c46913c2 0x13a440f81d303d2 0x11fc2d083730a06) (w 0x107c2118425069a 0x1a442aa8557073a 0x174430686d10de6 0x1b8c37285d90b9e)) (q (w 0x1c7403385950dc2 0x21c47b80f700f6 0x11a423587ff0102 0x11a42358931117a) (w 0x278440e882311b2 0x6541ec892f08d2 0x24be2b8882289d3 0x11a4274897793c2))) (q (q (w 0x1f220cac19507b2 0x6543e6819508d2 0xf662a6858c832b 0x13a60e988b7053d) (w 0xa4dbc1ef04e2 0x27824fbc5bf0b7a 0x281e0af8a05842e 0x352504c2ed05b5)) (q (w 0x8fa505c0050016 0x1b12506c5d90c3a 0x282c08f46c592ba 0x28460158356941f) (w 0x17f607b85fd023d 0xf52509c0fb141d 0x155a50ac2170ae2 0x184c0e84a178ae2))))) (q (q (q (q (w 0x22ec2cb4a198c5e 0x7bc4f248bb8482 0x48448a87210052 0x9fc1308765015a) (w 0x18e4150829d04d2 0x284c120861d0bb2 0x236407e811f018a 0xd64504835493cb)) (q (w 0x286e2ec89e89413 0x33450ec2410c3a 0x27943f182710e8a 0x27963e6881513ce) (w 0x179a4f3c1bf0361 0x85c41f856d0ade 0x18a43728251041e 0x18f42ec85d10c3a))) (q (q (w 0xd6420c829f0c72 0x36c3e68157005a 0x179e07d80f7122a 0x57c0c98a191359) (w 0x279c2f381e70f66 0x1f3441d879101f6 0x179e138824903d2 0x55c0af81e70f65)) (q (w 0x31450989e712f2 0x92413885e7023e 0x200c40a879111b2 0x179e0f487cd125a) (w 0xa0c41e820502a9 0x26c27781290a0a 0x1e441ac83570602 0x4542324979906e)))) (q (q (q (w 0x245415882b30bfa 0x6144bc802b05b6 0x1ecc13382610336 0x90411f815f041e) (w 0x18e42ec861d0d62 0x47c0628a130542 0x7a42f387e301fa 0x654255849513ca)) (q (w 0x210441b879111b2 0x1f3449688031076 0x20f44d984c68bcf 0x140c28284c90842) (w 0x168c2c98157084a 0x1bcc37282410b4a 0x17642e785d10c3a 0xa7431c863b0c7a))) (q (q (w 0x1f8c07e826104d2 0xf54062820f042e 0x20fc24c857113e2 0x1f342f388390b16) (w 0x20dc3c888d9032a 0x200c40a883b1082 0xd40bc45e7925a 0x34c301871d09a2)) (q (w 0x17942e8809b0282 0x18f412083570be6 0x55c01685bf0b86 0x16f42e0829d03d2) (w 0x1ebc00181e303ce 0x64c0c7819713c2 0x85c1088215030a 0x1874314825104a6)))))) (q (q (q (q (q (w 0x4c3c387f5102e 0x16f61388a1b0f92 0x16fe0f389e703c9 0x3dc00885bd12d9) (w 0x207406d80fb01fa 0x24b43ff88230f12 0x23640ca85e708d2 0x55c4f381e68b7b)) (q (w 0x9243c482411426 0x8fc50387ae8b83 0x176430e82410b82 0x17060f4829f0c72) (w 0x170e4f0815f0f5d 0x8fc0ab821703ca 0x18e42ec861d0482 0x170613885c1053a))) (q (q (w 0x17963b081210e39 0xa74150827f03de 0x8fc30e85d90c72 0x1e243d789f9041e) (w 0x26b6134829c92f3 0x2b42ec82610c72 0xa412080d50c3a 0x207a4d9c0c502ae)) (q (w 0x169c0948505040e 0x27961348425022a 0x4a4102828302a9 0xd5c282809b103e) (w 0x23dc180802b09de 0x9844f285fd0842 0x1ac4379823f041e 0x18ec2ec85cf0c3a)))) (q (q (q (w 0x6fc0f482a10c72 0x26cc0f381e5030a 0x284c2e087df12f2 0x16f408f80c50f92) (w 0x20643c488230ffe 0x23642f38469103a 0x79a0cac195125a 0x16fc2dec135026e)) (q (w 0x1706477829c8b7f 0xa742f3c8ef04a5 0x2102477c2710d63 0x107a4bcc81108d6) (w 0x16c13349e581fa 0x27c61bf82bc93cf 0x75a503c21704a9 0x175c3194a1982be))) (q (q (w 0x13ec28185a68baf 0x1d8424b843d04ea 0xd6416a88191046 0x15c42d24a1b88d2) (w 0x1d7c21e8275143f 0x4450d897992f2 0x11ac0ca80f701da 0x169250dc8d90a9a)) (q (w 0x25e2510c43d04ea 0x286c46c831701da 0x4dc235819500ae 0x25e631485d90de2) (w 0x25e408f80c5047d 0x18ac2e7861f042e 0x286e24484fa92f3 0x6ac4bb81c50aaa))))) (q (q (q (q (w 0x73c0eb815f062e 0x65446c89310ffe 0x61409b846908d6 0x173c30782170492) (w 0x18b42e886d50c56 0x18b64bc805300ce 0x18b412782711045 0x18b60c28469042e)) (q (w 0x13ec1a984c1092d 0x454232833b066a 0xf141d980b504c2 0xc5c07e84230842) (w 0x236440c87ff0fbe 0x25e6234846b032a 0x273e1fd89cf0609 0x904511c0c5023d))) (q (q (w 0x4dc3168978944b 0x18b623487c90a9a 0xdfc1aa80871255 0x71419d852f057a) (w 0xebc1d5856509f6 0x65418b84230842 0x140c50d84b0944f 0x11fc51085a70b1e)) (q (w 0x173c34686f10d42 0xd6c314862b0bb2 0xd641aa8253057e 0x1d84043843d04ea) (w 0x3dc076896d11ee 0x289c06d80fd00ae 0x208c3ff8821062e 0x61423581951032)))) (q (q (q (w 0x2364234862d13c2 0xc5c24b85008c5b 0x1a86407884f0f42 0x1ebc50dc15f096d) (w 0xb42ec81e70d3e 0x169c1ac86f1057e 0x1d8447b8275010e 0x3b407d842512da)) (q (w 0x108c20d80fd01ee 0x13fc24485650a06 0x208c3ff83170a02 0x1f2425588d90d42) (w 0x11a4235819513c2 0x10942d046a18c5a 0x3dc2ec84210de2 0x21c2aa892b0da2))) (q (q (w 0x25dc3e48359042e 0x125c28184ab0982 0xc5c28084ff0912 0x1e2441187ff12f2) (w 0x11a423581951032 0x18b6350854d0c5a 0x1a8609d84a3092d 0x2362368c43d0b41)) (q (w 0x83c43c462d8c5a 0x15c02c850090f3 0xc5c496880292f3 0x18a40c282529443) (w 0x792314c5d903ce 0x7140d589a50a82 0x28a618b8358934b 0x269628089a509f5)))))))) (q (q (q (q (q (q (q (w 0x28ae31688ef1081 0x169c0af88af0df1 0x13fc0f385030f66 0x106c2128a2b030a) (w 0x269424484970aca 0xafc01682d51072 0x200c18b835906aa 0x20dc3c88195125a)) (q (w 0x1f343f188d91082 0x24b440180870c5a 0x1f8c3b2891504ea 0x3f407b80ed01f6) (w 0x36c46c862d1082 0x14c02a8500892f 0x1f8c50a87cc8df3 0x2d440a884104ce))) (q (q (w 0xc5c21183af107e 0x21c4958497032a 0x18b446c892d1006 0x13ec2608352915f) (w 0x454232833b066a 0xf5410b87e304c2 0x205442087cd0ae2 0x20fc1d680b50842)) (q (w 0x65418b8423075e 0x200c043892b11b2 0x269624b862d125a 0x6ac232811504c1) (w 0x1a8427d81c50676 0x2d41d688af134a 0x24ac2118421075e 0x22c04383170102)))) (q (q (q (w 0x1e440ca892d1006 0x119624b88d90c5a 0x24b41d98a271005 0x18b441b811f015e) (w 0x108c21083c508ca 0xeca457c8d9092e 0x22bc05785010aca 0x6542118421078a)) (q (w 0x125c232811f11b2 0x65431688d91442 0x200c23487fe832b 0x24b446c831708cb) (w 0x18b64a1823c892f 0x2742457c8950b2d 0x7cc29e49a58996 0x15bc1824a2186e6))) (q (q (w 0x132c2cb4a278b66 0x28b628e84fc9457 0x16c2517c5d30c7d 0xb40f24a318ade) (w 0x27b613789ec9467 0x28d62db83cf08c1 0x1b2251bc1a503c5 0x28e61508a2f945e)) (q (w 0x28d42d94a3b8a76 0x15bc13485b4946b 0x28fe4bd823c947b 0x27b2520c51d0b61) (w 0x27342ac4a43842e 0x7cc4e6c2170a76 0x1c7441087c9103e 0x20f443389cc948b))))) (q (q (q (q (w 0x291423487cd107e 0x25b4260835306b6 0x122435085030a3a 0x65428084ff04ce) (w 0x236424b8423073a 0x291645c81d2939b 0x154a433c83d10ce 0x1b4c23f8a210b1e)) (q (w 0x17642e7868d0d86 0x7cc0e9860d0c1e 0x11a438e8821103e 0xd4c1ad837f10ce) (w 0x128c35082bd0982 0x108c1ce89210912 0x125c2108449084a 0x6aa369c8d9032a))) (q (q (w 0x13ec29285af04c2 0x2d44e681850da6 0x24c4495800f075e 0x22c03d84230842) (w 0x19c08d8081010e 0xcf446c8497032a 0x4451981aa8da7 0x10842fe8a1301fa)) (q (w 0xaf41cd84490136 0x129c292851d0a46 0xbb428084fb026e 0x2552433c35906aa) (w 0x255620d892b8892 0x128c260858d0aca 0xd641aa82ed10ce 0x236424b81950da6)))) (q (q (q (w 0x1b4e49c8422892f 0x125c232c92d08c9 0x23dc2348914892f 0x161c47648678056) (w 0xf2c2c348ed829e 0x288629585b2939b 0x28ce14e8943047d 0x154c518c5031461)) (q (w 0x23b647681ae948f 0xc14212856f0b69 0xfec34686e108fe 0x292e07f841e9493) (w 0x107c131844911d9 0x25ee4bd824e91db 0x18bc526c6cb0d6d 0x64c50384f1149f))) (q (q (w 0x16c2503c83f0fc6 0x78a528c5b7046e 0x78a529c1c50392 0x16dc0e0c1c1038e) (w 0x5ec0f14a5594a6 0x5ec014816e94af 0x79a52cc1e303ce 0x94252dc5bf00ae)) (q (w 0x140c2d84a5d842e 0x298637a86b294bf 0x106a51fca3f04a9 0x16c2531c4490756) (w 0x113419b841b0aba 0x28fa532ca63057a 0x206c3d7815f0326 0xb416a821714b6)))))) (q (q (q (q (q (w 0x3ec07e88f712da 0x20742fe842101b6 0x20645328821092e 0x11941aa835905da) (w 0x13b251fc19511b2 0x293e0c98253149e 0x20644958a3f0f91 0xd5417688d9032a)) (q (w 0x293a51fc46506b2 0x296c41c87b30916 0xb416a82690a06 0x444b685b50b62) (w 0x36c07d80fd078e 0x106c2fe84210766 0x20ec532892b107e 0x28fc2348791106e))) (q (q (w 0x6541ac835505da 0x28fe23288d9092e 0x15342458a070f99 0x36c41c8a3f0602) (w 0x125c41d8a5b0f66 0x281e46c811f01fa 0x16d42b682310449 0x20fc532c57d149f)) (q (w 0xaf407e8419140e 0xb54168811f092a 0x125c0ca8867005a 0x17f400888370622) (w 0x236423283190f22 0x299415e4a07947e 0xc4408f82f90832 0xd5c18c85fd0022)))) (q (q (q (w 0x140c35984ee85f3 0x15bc30f85b10b9e 0x1d141f7893f0482 0x64c0af82f9018a) (w 0xc040ca85bf0f66 0x20ec46c84650632 0x20dc24a87cd140e 0x20e451f8791092e)) (q (w 0xbe64b684690b16 0x1a7c12083dd0969 0x164c37085d90c3a 0xaf41bf883d10f6) (w 0x1064527856f0afa 0xbe40ab8029023e 0x17f40088311032a 0x281c1ab88d90632))) (q (q (w 0x20dc24a87cd08ca 0x20e451f8791092e 0x14aa17cc4690b16 0x27e42d8837f14aa) (w 0xeac2b4855d057a 0x65417c80fd083e 0x28fc18c8311092e 0xd5c41b879111b2)) (q (w 0xbe62328469140e 0xa2429583870251 0xf1c2da85b1121e 0x92407e841f0766) (w 0xf762fe88370b32 0x18bc12782170f99 0x64c27786b70ba6 0x14ac2a081e30f66))))) (q (q (q (q (w 0x9a428181cb0362 0xc040ca85b50b62 0x236451f83190622 0x125c41d88370f22) (w 0x25b42328a0706ae 0x243e1e383b28d3f 0x1f34527c21707a9 0xf7434f856f12da)) (q (w 0x28fc1888a0706ae 0x20fc24b88d908ca 0xbe6234819505f2 0x91c0ab85bf0f65) (w 0x157c3a283ef127e 0x104c18c84970b1a 0x119408f856f018a 0x236451f82f9082e))) (q (q (w 0x293c41f424788d2 0x11a43e682470b16 0x2882123c56f12da 0xd5c0a7823106fe) (w 0x125c0568867044a 0x20dc49583190622 0xbe420b811f032a 0x236451f84690f22)) (q (w 0x15b21eec24708ca 0x4a234fc58b092a 0x281e1ab893f8702 0xf7434f858d059e) (w 0x1e4424b8413048e 0x11a441b892b08ca 0x65417c8451147e 0xdfc1ab424791b2)))) (q (q (q (w 0x714433852b07bb 0x16bc1308263015a 0x119418c8311092e 0x65423488371256) (w 0x28fc17c8417023e 0x281a510c24711b2 0x20dc49580ad10ce 0xc6420b811f08d2)) (q (w 0xbe42288465147e 0x272503c8d9032a 0xd5c17981290406 0x55450389f9127e) (w 0x16cc144828500ca 0x119418c8311092e 0x20dc49584510f22 0xbe420b819508d2))) (q (q (w 0x288412388d9147e 0x2b4119822680cb 0x1942d682610abe 0xbe420b811f048e) (w 0x23640ca84690f22 0x15042954065947e 0xd6c5068a48848f 0x2b443383570e82)) (q (w 0xc640ca8261041e 0x47c3e480c5102a 0x119446c8a3f01fa 0xe0449542f380ca) (w 0x15a41ab841f0252 0xc64056822710ce 0x1e2407e811f1032 0x119446c8a3f00ca))))))) (q (q (q (q (q (q (w 0x654179828b050a 0x26cc10181e485f3 0x186417c89f90252 0xbcc14482850516) (w 0x65407e811f0f92 0x119451f8319092e 0x80e032878911b2 0x55c10b85bf0b85)) (q (w 0x243a179c241047e 0x17f420f85b50aba 0x9a4137876108a2 0x18742ec8639053a) (w 0x25b424b819505e6 0xc643e480c50406 0x19451f88d908ca 0xd5c1ad8a4885f3))) (q (q (w 0x20540ca88670b87 0x236423283190e82 0x18742ec8065147e 0x13bc2818a2690cf) (w 0x1acc30e85d90dc2 0x170a49fc61f0b9e 0x64c3d78a59059e 0x17f4495893f030a)) (q (w 0x2054180819510ce 0x25b440c8497103a 0x11943c487410406 0x17640328a3f11b2) (w 0x18ac12945c38c3a 0x187c2e185cf04d2 0x16fc3d7819305e6 0x36c07b80110052)))) (q (q (q (w 0xc6406287c905f2 0x207446c8465147e 0x25b40328789092e 0x140c2db42f38406) (w 0x13bc2e1c26905f3 0x219e359862b04a6 0xd5c0aa824714a1 0x29540f1802d02ca)) (q (w 0x6140c987af14b6 0x24fe3c48819103a 0x281e2b783050e81 0x1adc27785030b62) (w 0x9a4129862f0ba6 0x219c2e786e3102a 0x1e2407b8011127e 0x105c23283110632))) (q (q (w 0xbcc08f80db11b2 0x19440e820312da 0x65451f8301092e 0x174c50385b48ba7) (w 0x24fc43385cf0dc6 0x36c07b84170022 0x80c4b682f3023e 0x19440a881d0f12)) (q (w 0x28fc18083110632 0x125c0ca88d908ca 0x1b5437386b480cb 0xe74281855309d6) (w 0x108420f85b70602 0xc1410b89d28407 0x208432b81930f92 0x24c420f83af016a))))) (q (q (q (q (w 0x125c40e8815125a 0x1e24043801101ee 0x236403284650102 0x174e26c854485e7) (w 0x273c1ad8373103e 0x1b8438089f28c5f 0x206c3e4830502be 0x109449585af0c5e)) (q (w 0x19c0ca826905e6 0x125c40e892d1262 0x3dc03d871d1032 0x2043c480870022) (w 0x205446c806508ca 0x136424c84c685e7 0x57c40d858b059e 0x176440f89f302ae))) (q (q (w 0xc144e786e106e6 0x2074496893100ce 0x21c00880f7092e 0x1c7440a80810f12) (w 0x1094032846500f6 0x65446c88191256 0x268440d462f8f92 0x80c01d852b0916)) (q (w 0xaf41ff814b029e 0xebc1d685871042 0x107c2db85b506a2 0x2074179862f0842) (w 0x248403d8819092e 0x1e24043801101ee 0x23640ca80650102 0x55c263420388ca)))) (q (q (q (w 0xaf429589f509b2 0x2d41d681cb0cae 0x125c20f85b50b62 0x24b4032893100ce) (w 0x23640ca80f71242 0x5f426342f388ca 0x5f64d084d90076 0x564317c15d1401)) (q (w 0x176430689f303a6 0xdcc0f9847f0d1a 0x24ac1ff817d103e 0x65417984250892) (w 0x2074496893100ce 0x27c3c387f5102e 0x204043801101ee 0x119403d871d11b2))) (q (q (w 0x27842ba856f00ca 0x126440a83fb0406 0x1e2424b88190b16 0x10820bec81b0f92) (w 0x5f41a882cf1256 0x3dc40c81951036 0x2043c480870022 0x5f646c806508ca)) (q (w 0x65421084510251 0x4446c80f700f6 0x11940408789010e 0xa2c09442f380ca) (w 0x6140c987df04c6 0x20744968931032a 0x4407b807b092e 0x11940408789010e)))))) (q (q (q (q (q (w 0x8f21ffc8d900ca 0x1a7a23fc5d10c42 0xebc0af8a1910f2 0x19c24588210f92) (w 0x2074496893111b2 0x21c0088819092e 0x19423280810f12 0xffc0be82030ade)) (q (w 0x183c50c87c88407 0x80c27886b30b9e 0x5f4179830107fe 0x24c424b881d00ce) (w 0x5f63a08065125a 0x1512101c0fd04cd 0x7a42a542f38a06 0x183e1e785b687ff))) (q (q (w 0x191c32bc6ed0cd5 0x1a7c2b785948cd7 0x8f4120820f07ae 0x17642e886e10c42) (w 0x64c50c860d0c22 0x163449483af12da 0x125c41d883700ce 0x21c3c88011039e)) (q (w 0x2364232808108d2 0x194498815f0956 0x11a43e6817d08e2 0x26b4476469f82fa) (w 0x125c0ca89fb016a 0x11c449881cf106e 0x1e4400880f70b16 0x1942328081010e)))) (q (q (q (w 0x11a434f883911b2 0xb3c26346b382fa 0x16d42cb892b0992 0x55c2b7826907ae) (w 0x27d41ea824f047e 0x1884359896d042e 0x17642e886390dc2 0x19c0ca860d0c22)) (q (w 0x20fc41d84711262 0x20dc24b858b0932 0x236403284650f22 0x11a434f88390f9a) (w 0x7bc0e945d182fa 0x11c449880670ba2 0x194232807b0e42 0x1746315817d08d2))) (q (q (w 0x187411e81730c5d 0xf542ec81550aea 0x83c10e86390512 0x25b44fd86b304c6) (w 0x1e3c0ca81850326 0x20ec41b88350ff2 0x11c449881cf092e 0x3dc2c5883f013e)) (q (w 0x20404387910022 0x1f3446c806508ca 0x5f4234869f1072 0x656066874480cb) (w 0x1acc4b68217047e 0x17442e7861f0c76 0x162c3e6883f00ca 0x5f4234869f1072))))) (q (q (q (q (w 0x5f62b8881080cb 0x121a232c4411231 0x22c4c844978706 0x4dc4fc45cf810e) (w 0x7bc39545d184ce 0xfbc2cb45d98f7a 0x73c0f885d88c1b 0x176643585d88c23)) (q (w 0xd6230ec5050b4d 0xa408f461f810e 0x141429d4621810e 0x18be37386a28c57) (w 0x106a34fc4430579 0x22c1aa46b38886 0x165444f865c8d6b 0x15240c184e28d6f))) (q (q (w 0x131c2c646d58a8a 0x1e461e282bc8f13 0x165234fc4410d3d 0x291c27547f987de) (w 0x21e649e86c290cf 0x24ca44fca4d09dd 0x22c1ac48d986fa 0x24661c1835291db)) (q (w 0x24a63c6846d11ed 0x191a39ac7350021 0x24b6157800313fa 0x2ec01bc0370062) (w 0x2fe06b80d9017e 0x24c6108821513fd 0x16262d682370b11 0xaf20a1c1430021)))) (q (q (q (w 0x11bc3e345ad871e 0x11bc3a149338f96 0x11b43ff493f8e7e 0x201a4b6c9251002) (w 0x23da4d0c81908e2 0x5024e7c78508e2 0x9a42db4917922e 0x27ce1e585b093a7)) (q (w 0x27d640584711039 0x27e638e84710e35 0x27ee3d684710f5d 0x27f640f84711019) (w 0x1f82503c15f1035 0x1d82506c7df08da 0x20aa50cc81301c6 0x1ec2510c81b08da))) (q (q (w 0x1d0a513c7af08da 0x1d2a51fc74108da 0x11b44174a4782be 0x128c24a4a49903e) (w 0x293e05780d4892b 0x1b324b4c96908f1 0xc5421046cd8d2a 0x27ac14f4a65889a)) (q (w 0x299e18b835293d7 0xa82534c4450b69 0x1f024a1c23f1286 0x86c0a04a6b8b6a) (w 0x29b613a82528437 0x228e2dd88a30b29 0x229423c4a6f8ae2 0x29ce340870294e3))))))))) (q (q (q (q (q (q (q (q (w 0x36253ac5bb0816 0xc244964a77806a 0x1641904a798606 0xa7253dc41f0836) (w 0x158c2c34a7d84fe 0x250414e45638466 0x14b619d852c9283 0x156253fc0fd04c1)) (q (w 0x99a540c4f1049a 0x3f42118a8389f2 0x2a1e28284ea950b 0x2a261d1839f1259) (w 0x7a4545c4c90a95 0x16b2546c2a10b2e 0x72429645ad8712 0x97a547c54b0a8a))) (q (q (w 0x165a548c233046e 0x225e26583fb112e 0xd5252bca5703cd 0x1a4a549c05900a2) (w 0x14743e046cd8d9a 0x2a5e0668736952b 0x11e254aca950f79 0x14da449c6771126)) (q (w 0xd8c23e4a9986ce 0x11f41b387bc9537 0x1c043e0868d0a3a 0x16ec53886ff0856) (w 0x1a6c24884b0953b 0x9a408b8758953f 0x2a862d085a30866 0x1c262dd87090cf5)))) (q (q (q (w 0x1c0c2dd4aa387ca 0x238c0e281aa954b 0x1f041458758954f 0x29ac554c42b085a) (w 0x10ac5384a6b8856 0x29ae2128a6a9557 0x1c0e37986f50e05 0x2a52328c651055d)) (q (w 0x11e423e842b06ce 0x19ec54b83e4952b 0x1cda556c8cd0d2a 0x12242804aaf87de) (w 0x16ec4a886a49563 0x1a963de84cb0962 0x1bd437183050e6d 0x140c21585a10de6))) (q (q (w 0x25460e28ab08de7 0x132c25888a90b2d 0x47a454c7b90f7a 0x241c2d34ab18102) (w 0x230646084b0920f 0x1682559c6950df5 0x1f0421584750d1e 0x2a9a347c56f0afa)) (q (w 0x2a9e2b3850100a6 0x9a412f82710f51 0x1a4c34a86fb0b4e 0x14743e0842b08ea) (w 0x15b427a807b0736 0x11cc4ce868f154e 0xd6415b85030eee 0x1a3e16d835306b6))))) (q (q (q (q (w 0x156c29781c50a01 0x165a37dc2b70afa 0x1b2436586e9155e 0x1ef426586c98a6e) (w 0xd6c34787b31232 0x1ebc51382db06a6 0x1a3e3d887b90a06 0x230254ec46f1539)) (q (w 0x19ea553c4cb06ce 0x1c0c2d34ab58d2a 0x4941cc47038b76 0x2c0d54ab7890e) (w 0x16d41188257044a 0x14040e2852f123e 0x122445442578ada 0xadc3db877704ae))) (q (q (w 0x11bc1628aac84af 0x1a3c3d687af155b 0x1a3e3d387b90f62 0x16ec12a85d70e15) (w 0x1ebc557868e84ab 0x1bca347c7770da6 0x1b4e2be87c10ade 0x132c44d888d0a6d)) (q (w 0x2a82379c7b90f7a 0x25e402786651566 0x1eb418f82c50686 0x121c1ad86f30706) (w 0xadc28186d30f66 0x1ebc27983010f72 0xf2c2b78a270f62 0x15f43e083cf07a2)))) (q (q (q (w 0x26fa027c7af155e 0x1914313466580aa 0x16ec11f870b0c4f 0x1cdc446c0cd0de7) (w 0x2ace3d787a71543 0x2ae62b6820f144e 0x2aee34784f3009e 0x1c0a49cc7771271)) (q (w 0x15b447187a904ea 0x109422583cf0eb2 0x2af449c841e957b 0x2c42b64abd93f6) (w 0x1f04224857d083e 0xc5c18e8011157a 0x1ddc34784f31576 0x9c1a9468f8a06))) (q (q (w 0x229423a4abb86aa 0x2aec55fc35b157b 0xd6415f88c09583 0x2aec1ad839b00ee) (w 0xb1455340778996 0x1ecc3de80770f5a 0x230655d87ac80ef 0x253a369c6d30f61)) (q (w 0xb1439b83ef019a 0x1b4c3d984970f5a 0x1edc0278a270df6 0x15bc3d787a70f72) (w 0x1d62027c3cf0796 0x1c0407686f10da2 0x1f0428185bb0dfe 0xfbc06689528da3)))))) (q (q (q (q (q (w 0x121c1ad87370686 0x27ec16286d10f66 0x107c18083170f5a 0x15f41e7804f0836) (w 0x1e9c3dc856f0796 0x1b3423a404f8f5e 0xd9c46046cd8a6e 0x6ac53586cd06b6)) (q (w 0x132c2448501038a 0x140c3bb87bd00ee 0x1b463d980050f72 0x10ac5608a9d0f59) (w 0x2674368851d0f82 0x1a3c3d7804f144e 0x1b463d887b3056e 0x15b4369c20f1541))) (q (q (w 0x1e9c36884f30df7 0x1b46513804f0f5e 0x1b2c460c7070b75 0xb1430f87ac929f) (w 0x1ebc3dc8257057e 0x95e368868f009e 0x1eb230fc3831575 0x1ee412b861f155a)) (q (w 0x1ec434787af0f4e 0x95e3d78aaf0da2 0x13c12b84f31571 0x1dc4a8852e84af) (w 0x1de3dc85030f6e 0x159c280825d0355 0x9d412f87a88c3f 0x15b427a870304d2)))) (q (q (q (w 0x19403b85210c3e 0x112c22087c10eb2 0x108c20d8a63084a 0x1415b85030eee) (w 0x95c347804f0f5e 0x15b44fd86d280ef 0x95c03b84f3062e 0x162c3d387af009e)) (q (w 0x1de03d8714809f 0x95e1a98abb05b5 0x10ac4ce83670d99 0x187e200848689eb) (w 0x1eb426584f50f66 0x106c51382570f62 0xcec19985030f72 0x1f0428f87bd066e))) (q (q (w 0x1edc02782bd0a46 0x1a3454a404f8b16 0xb141ef86730e02 0x230c2dd44f58f5a) (w 0x1a6437686468d1f 0xd942bb8491055e 0x1a9c29b889b0962 0x1c0434a86c30dc2)) (q (w 0x132c1ef86730cf6 0x132c2584647858a 0x19dc44585368cf7 0xb1432383df06be) (w 0xaba1afcaaf0996 0x27ec1af46478c96 0xcdc12b87c10f5a 0x1dd43d583330a46))))) (q (q (q (q (w 0x1ee428184e70f6a 0xf821afc7bd0f5e 0x1c04339864b952e 0x1ebc3d3899d134a) (w 0x1b22366c7b90f7a 0x1b343d9848706b6 0xeac1e183c5144e 0x1ef4265835f057a)) (q (w 0xe74281854d0f6e 0x1ebc2c587b9009e 0xd6c180825686bf 0x1a3434184750816) (w 0x19cc33b87010dce 0x10ac3d787a70c96 0x1ebc3dc899d09ea 0x192e4c7829c89eb))) (q (q (w 0x19cc09187010c72 0x1eb41628aaf07be 0x289c27a87b3092e 0xeac1e183c50f62) (w 0x147428f87c1057a 0x162c3dc87af06be 0x13e3db804f073a 0x2a2453c80cf07cd)) (q (w 0x2364189825686bf 0xc5435944f5857a 0x13343458a9e8d07 0x5c0018a890b92) (w 0xf7c1f283090746 0x1974339886d068e 0x1a3434a87010d4e 0xb1423484750d26)))) (q (q (q (w 0x49443946b386ce 0xe7c00b8a79099a 0x1b0c1ef83e50746 0x1b9c33b86ff0e02) (w 0x198c1a383430e0a 0x133616287070d96 0x1b261f2895b08e9 0x1462327c64f055d)) (q (w 0xe7c53c45198372 0xf7c26780190746 0x19cc25884b70686 0x1a5438086a70cba) (w 0x11d436486930d1a 0x19ac15743a3858a 0x1a54343466b8752 0x1a1e08084228ce7))) (q (q (w 0x1ee2353c8b30f79 0x1a9c3dc46a58d4a 0xd5a364caaf0d4f 0x11d41ad837300ee) (w 0xafc37f87010d1a 0x10ac3de86a50b76 0x1b461c186d48d9b 0xc7a369c4490b61)) (q (w 0x1c0e27e84fb00b6 0x1dde215869108f1 0x21ce2cb88870539 0x294267835d0cd5) (w 0xf941ef84b10686 0x1b2c33b86a30cc6 0xb1438287070dce 0x22fc22087b28cd7))))))) (q (q (q (q (q (q (w 0x222e3d78a2708d2 0x15f4459c4530b61 0x25462d887c09187 0xe8c4a9c4250856) (w 0xe8e3da87750f56 0x1a924adc8a508f5 0xadc20187030912 0x298e3dc87ad058a)) (q (w 0x18cc0c2820f049d 0x122432284fd0ada 0x9d42dd86a50e16 0x3b407e87590f52) (w 0x298c3d88441083e 0xb1402788b30f82 0x18ce3dc87af0f5a 0x584184830306bd))) (q (q (w 0x12c425b8343099e 0x1b2c33b86a30cc6 0x16ec38287070dce 0x1eac20187030912) (w 0xadc3d387b50eea 0x1ebc3d682c5076e 0xc264a786628607 0x110420d83010686)) (q (w 0x1b541ad83030f62 0x1edc3d682c50c66 0xc0e02787af0f72 0xd7e2dd8a730819) (w 0x16ec37f870113a1 0x132c3d78aaf0c67 0x22fa331c7b90f7a 0x1b4433146778882)))) (q (q (q (w 0xc0e02787b70606 0x1c0c1b384890745 0x1bea331c4030f5a 0x198c3d386cd0912) (w 0xc0c3d9899d0f7a 0x13c3dc87af056e 0x16cc13488728cc7 0x1ef426586630f82)) (q (w 0x1ecc4ce87b9009e 0x2e41e946638606 0x7a426485468d47 0x2af2368c2a10b2e) (w 0x1edc36a835b0856 0xc0c3d9899d0cc6 0x1bac3684705809e 0x11d434986950c82))) (q (q (w 0x1c143e085b1084a 0x1edc33186d506b6 0xc0c3d9899d009e 0x1b4616286a48cc7) (w 0x2aca375c7b90f5e 0x1224382c56d041e 0x2afc12b46eb8dd6 0x1eb445f8317084a)) (q (w 0xc0c3d9899d0dd6 0x11d2375c6630f62 0xc04346841b084a 0x16ec37f866b0e02) (w 0x15343da87ab0912 0x1ebc4ce87b1076e 0x1ea2335c7b90e0a 0x1a543188a8514da))))) (q (q (q (q (w 0x6142b380db0d26 0x13ec21184750eb2 0xc5c212844b09fe 0x1f0433587ad117e) (w 0x1bac36a835b0da6 0x1ecc4ce86630f62 0xc0e02787b70606 0x1334376836512c9)) (q (w 0x1a942bb84910d32 0x1dd43d585bb0d4e 0x1ef43dc82c50f6a 0x18c648f85b0899b) (w 0x139c266caaf0999 0x1b52331c7ad064a 0x1a0c3d886630b5a 0x153427a86310f82))) (q (q (w 0xc0c15e87af009e 0x1b343e046638f6e 0x13ec19a84890b62 0x1acc3d6831304ae) (w 0x1ed43ba87ab12a6 0x1ef419287af09ce 0x1b443d6466b8f72 0x106c244833504ae)) (q (w 0x19ac3d8831509f6 0x1ec2335c7af0f72 0x13ec20d84890746 0xde419783350f5a) (w 0x267433586d506b6 0xc0c15e86630f66 0x1ee4027854d0f6e 0x222c27a43038f5e)))) (q (q (q (w 0xe8e3db806513f6 0x1ef43dc838511b5 0xb141a1466386b6 0x1b1c33187ad0cd7) (w 0x164c37286e70cc2 0xf2c1e7848706b6 0x1ee43de84cb0ade 0xcc4197861e8cc7)) (q (w 0x1ebc3db8663057a 0xc0c2ad84fb0602 0xd0a331c04f0746 0x1eb41628aaf0d6e) (w 0x198c36a835b0706 0x15bc3d787b90f6e 0xc0c2ad84fb0602 0x21b2331c04f0746))) (q (q (w 0x1ddc3e04693858a 0xc5c15e87b10afa 0x198434987ad0626 0x1edc44d86e50dce) (w 0x11d2349c3010ade 0x3b43468759087a 0x107c1a1865d0e02 0xc043d6831f058a)) (q (w 0x1ec445087768cbb 0xf3c3e0865d062e 0xd6c19782bd0afa 0x267434987bd0daa) (w 0x13ec02d86630f66 0xc0c2b7855b09fa 0x1ebc3dc804f0f6e 0x47a181c58b0746)))))) (q (q (q (q (q (w 0x1c241ef43a3811a 0x125609d84948cbb 0x5c20b6c13502d9 0x12a42c34171826a) (w 0x126609d84988b0f 0x6aa113c139044d 0x4dc0d641ab826e 0x6c609b81b0835b)) (q (w 0x5ba0d7c137035d 0x12a42c2416f826a 0x89609c82248b0b 0x1382295c4a70a55) (w 0x129427244e1894a 0x14be253852e89cb 0x173a271c4a509c5 0x12a44e645cf8102))) (q (q (w 0x158e25485628cc7 0x6622c4c3cf0b11 0x127426b4199825e 0x15ee250857a89af) (w 0x146a153c2a7061d 0x127c28b430f893e 0xea615483a88a2f 0x58a1d3c2a9074d)) (q (w 0xa941664163825a 0xb2e15282ca859b 0x1232247c133091d 0x4cc248448d8266) (w 0x91e25382468923 0x284a28dc5bd14b1 0x235c47045bd8102 0x1a960978a008d27)))) (q (q (q (w 0x2a22353c4671555 0x172400146b38552 0x172e2e580028b93 0x502001c5c50005) (w 0x17d40a045c58be6 0x17d62fb81408be7 0x5022fbc5f90281 0x180c0bc41418bf6)) (q (w 0x5e630281788bf3 0x8ba0dec60b0379 0x1924157422f8c36 0xabe32682ae8bf7) (w 0x17b22ddc70b0b75 0x1bd40de45ed8dea 0x8be37a822e837b 0x17e22f4c6e70bd1))) (q (q (w 0x1b2c2ee45f98dce 0x17be34a85ee8bbb 0x17aa2f0c6450bc1 0x19142f845eb8c8a) (w 0x5e632281788be3 0x194a301c6ed0d31 0x1bb42f146058dda 0x17fe37685fe8bc7)) (q (w 0x17ea2f9c6ef0be5 0x1b7c00145fb8dde 0x17d636f85f48007 0x17da305c6df0c8d) (w 0x1b0415745f78d82 0x186e345866e855f 0x193a2e4c68b0b91 0x18dc2ed46458d16))))) (q (q (q (q (w 0x172e31b85ca8bb7 0x4209ac1350021 0x4ec0084147828e 0x4ae09580108277) (w 0x4209bc1370021 0x51400841398272 0x18de3c08010828b 0x42323c7950021)) (q (w 0x1e7400846498f42 0x193e3ab80108c9b 0x42329c7990021 0x240aa40118e26) (w 0x3600681548013 0x123a007c00f02a9 0xaac24641558556 0x123e1558490891b))) (q (q (w 0x12320aac49b02a9 0x126c247448d8936 0x12462518498891f 0x162224cc3c70ac5) (w 0xcdc12345638952 0x102c2cd8536848f 0x230436486811336 0x125c3de84cb154a)) (q (w 0x13ec381835b0602 0x18c43e08565090e 0xf1c3d88a270f5e 0xaf41d583c50786) (w 0xc0c1ce804f0f6e 0xafc1a945898f72 0x1ec436a84cc8b37 0x27ec3d68315065e)))) (q (q (q (w 0x1ebc27a84fb0f82 0xc942ae85650c62 0x15343db8589056e 0x1336181804f09ce) (w 0x13322c4c02d0269 0xc1c33544cd8b16 0x1f02337c7ad0cd7 0x14dc28185050c62)) (q (w 0x13343dd87b70996 0x1a2e340865e8c63 0x1a561ad83830cdd 0x7240a484e30a95) (w 0x1ade36a869993ba 0x230448086950d91 0x1ee43d887af144e 0x2409c46c1890e))) (q (q (w 0x18c43de46c9801a 0x1b2e1ad83890c63 0x19ba366c26f0539 0x2a92337c35b06ee) (w 0xc1c53a46d18d02 0x1b9619d85488dbf 0x494373c86b0541 0x133c26889168dd7)) (q (w 0x1bb602b81ae899f 0x1bbe00580b30ba1 0xd5a37ac89d0c71 0x25341f046ff8b9e) (w 0xc4412b47018b2a 0xd6c34a86308e0b 0x1ec43d784cd0f76 0xf3c37d4631944e)))))))) (q (q (q (q (q (q (q (w 0x1ebc3d38495078a 0x133451387b7057a 0x15bc1e586c08d2b 0x1bea360c4cd0f76) (w 0x1b0431884870786 0x227446086c31202 0x1e9c3dc84950d2a 0x289c3db82bd0f5e)) (q (w 0x21ac51c4631899a 0xe0c1c287bd11b6 0x1ef234ac7b906b6 0x1b842cb84cb151a) (w 0x8fc482893d0c7a 0x1cdc2b680cd041e 0x1a5424383e90796 0x29ec3d784950f72))) (q (q (w 0xaf422083ab099a 0x18c63d386310f6e 0x5841b280410d65 0x14dc1a4840f0816) (w 0x1b0c4808673096a 0x227446088cd0c5e 0x132c18382c5123a 0x1f043de87ad0a0a)) (q (w 0x247c19a86d504ae 0x1edc212833b0662 0x1e9c3dc87750f6a 0x289c31883250f5e) (w 0xc9626687bb0f62 0x2304480866f0c3d 0xadc3d787b9064a 0x1eec3d88a270c62)))) (q (q (q (w 0x149c36a4325899a 0x157434786ca86cb 0xcbc1bb841b13f6 0xc94221861f0886) (w 0xc963dc8631056e 0xd5c1a980550645 0x152c0e489dc899b 0x72c29546318a8a)) (q (w 0x1a3e459866f8b6a 0xe1434ac86b0a75 0x9f42e646c186b6 0x9c4517829e8d97) (w 0x21ac1b58a3a8df7 0xa82383c1270e2a 0x241c14f470b8dea 0x1d5e15b84008e27))) (q (q (w 0x238a184c3090689 0x165a3bbc2631526 0x13243c0c2a1110e 0x1e562a4854503d2) (w 0x3400780091321 0x1e762ec887c8f33 0xa9a3abc757090d 0x1e72025c4ed0096)) (q (w 0xa9e0928123131e 0x106a3cec39d083d 0x162c19247a1865e 0x263c4e58a7c864b) (w 0x15c422a8759084a 0xc943df84530f82 0x1c0222ac7b7057a 0x3d41134701819a))))) (q (q (q (q (w 0xa72436c26304be 0x190c15148738dea 0x1416d83569137 0x22ce19188a180aa) (w 0x169246bc455156d 0x15c4219827f1212 0x14040e2852e91b7 0x271a484c4fb11c3)) (q (w 0x1b024a7c5710866 0x18e4361829f0b86 0x170e1c2886b113a 0x4d24a9c0cd07c1) (w 0x1c043d349cb804a 0x9fc4ea8594939b 0x21ca4e8c5710866 0x27563e085b504d2))) (q (q (w 0x190c500c2690545 0x135c2e586ae9427 0x28ee28e87029473 0x1b8414e8a3d0b29) (w 0x296633e894b0c86 0x29641f080cd0f4d 0x2abc39b8a6f0f82 0x191435e4a598742)) (q (w 0x135a0ddc1bb0a2e 0x1eba28bc5f30d56 0xc943df845514b2 0x275653789d48d57) (w 0xa9a52cc0fd0841 0x121c46b87bd0b86 0x2aec4c842a788aa 0x250220cc4191526)))) (q (q (q (w 0x263c2e1c73707de 0x235e2cc85710246 0x16c4134856f0b85 0x235c3e0851d0b6e) (w 0x125c19287bf14f6 0xfbc4ea45c388aa 0xaf42e183c70e6e 0x115419287bf0f6e)) (q (w 0x1aac3d882a70f5e 0x1e9c10b888c854f 0x1cdc20f80fd0f52 0x1ec415383c30f5e) (w 0x11543db82bd0d56 0x1e9a153c3250f7e 0x3f43ac87a91486 0x289c20f80db0246))) (q (q (w 0x140c4a845c38f7e 0x266c2ca86c10ae2 0x223c31e863f110a 0x1cdc38a87bd07de) (w 0x1ebc4fd8125092e 0x1efc24385c3078e 0x1f0452f84ea8b87 0x153c31c8571134e)) (q (w 0x9bc4f6829d1282 0x1d6418083250f7e 0x3f407687bb0f52 0x106c20f888b01b6) (w 0xf0c1e58a2713f6 0xc9415385c307d2 0xa9e22a87b7057a 0x1156288850f122d)))))) (q (q (q (q (q (w 0x142e285850d122d 0x2502287c2711281 0x1964166451184fe 0x196633785b08b87) (w 0x2422337c86b0e15 0x14842a346ab862e 0x235e138887c9117 0x24261508a2f0a79)) (q (w 0x1ef24a8c2370b6d 0xa9c1c583890cde 0x297e11b85868cdf 0x1b9a337c66f090d) (w 0x1d643218a63824e 0x236a4a7c94f0b76 0x11642a4875903d2 0x1ef41c484870676))) (q (q (w 0xc943df82a7129e 0x1f0422b866e88b3 0x11663d882a708b2 0x151426488b10b21) (w 0x16da337c5710a3e 0x13ea458c5b114be 0x1edc3cc494f8662 0x109455485b68f33)) (q (w 0x117422f82bc94bf 0x27ce1e489f288bf 0x2a042084a6d9162 0x29d628285a094e7) (w 0x29c253cc1750281 0xbb42a24a81933a 0xbdc2a34a8585e2 0x186c34d4a898a92)))) (q (q (q (w 0xf9400b8348952b 0x124c27d42c7858e 0x147427787ba952f 0x149c53d4a9d8a06) (w 0x5c2e54a9f8a3a 0x1161a38343008a 0x2a32550c1e90541 0x247444285bb0c86)) (q (w 0x19c2553c99d06b6 0xf9405283a9008a 0x2a9c23e404587be 0x19c646688fd133a) (w 0x107a553c3330641 0xd9c4534aa981da 0x267433887bd1557 0x154c05483a68ce3))) (q (q (w 0xcb428c4aad8aaa 0x146626585370a7a 0xc9e196832709d5 0x2ace14e88ff08f1) (w 0x108253ac57114e9 0x161a55bc101063a 0xa240d74ab98466 0x16c0d74abd84ce)) (q (w 0x2b060798260957f 0x1512561c26f12d1 0x8c41134ac586b6 0x2b261338ac784c6) (w 0x11d626588af08e9 0x22be17a82fb11e1 0x11d421389a90a31 0x2cc1d944758996))))) (q (q (q (q (w 0xc5434189a98842 0x29ba341c2b70886 0x1edc2d6848707d2 0x2b2e15986710f66) (w 0xe2422c83e90cdd 0x1a0c33887b3054e 0x19c43d982a70f7e 0xa9c1c4875688b3)) (q (w 0x1ec41d086de8cdf 0x1eec33784250886 0x19c43d982a708b2 0x1efa22cc7bf0f5e) (w 0x2abc2ca466f9596 0x140c2d086f7110a 0x16341c784d90a8a 0x1ecc3d7866f084a))) (q (q (w 0x11643df85710ce2 0x33455144598f82 0x1ee43d3866f858a 0x121c1f487370b16) (w 0x29f237bc325071e 0x1d643abc5bb0c86 0x1ebc3e086f7088e 0x1bde33887b308b2)) (q (w 0x162c39b866f0f71 0x48c231466f87d2 0x1ebc3d3866f090e 0xc941c782b30562) (w 0x1bdc33887b308b2 0x1cdc1f78a6e88b3 0x2d4377466f8f82 0x1efc33787ae8def)))) (q (q (q (w 0x1d642ce87068cdf 0x1ecc4518a7d053a 0xfa42dd86430ce2 0x121c1c886e68b3b) (w 0x16ec32187c10b3a 0x19bc19284590f7a 0x192a2cec6710f66 0x190c33887b3088e)) (q (w 0x118a325c59d0b76 0x190c2ce864b14c6 0xac422c87bd0b76 0x1ecc33783250566) (w 0xe2415344598ce2 0x18c21c7c487071e 0x155a2cec2b109b2 0x149c458464b873a))) (q (q (w 0x23044cd86948cdf 0x1b9e19084208d2b 0x29ec1d9800b0166 0x15bc1348a688e0f) (w 0x16ec32188a3053a 0x2a8e2b788a294c7 0x1ecc1c783e913aa 0x190c37549d58ce2)) (q (w 0x2754557c7bd0b76 0x27563df86710f66 0x23c438184d90d41 0xe843d74acb8a3a) (w 0x11143d884250dbe 0x116433887b313aa 0x1bac3d94acd8f7e 0x1ef42dd86430ce2))))))) (w 0x120c56687bb1596 0x275448f8457088a 0x1ecc22c833d0f6e 0x6eb8ce2))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696149510),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(27,16617053857904989653505839888341221385),(34,31243321877580584061201579937868077580969868541986),(37,7343049349592778218679346689310795),(39,8966185102140568354862),(50,1835103),(59,932340789974253584),(95,381132868086438622483239765877504878977034),(149,80273610948643),(154,91819019944070),(155,94018043199622),(156,98416089710726),(157,124804368777350),(160,14905419600110310195234),(161,92918531571846),(162,95117554827398),(163,99515601338502),(170,194621209362531),(177,10847144907794660253702),(182,95668787273862),(183,126455112851590),(184,126455515504774),(188,15975348768584749072392),(190,1135020363647705166),(202,1008859098928046103),(204,10994736874783114616842),(213,837765199746654346),(214,1053944579064430763),(215,1053937981860438154),(216,1053944578930204810),(221,2271899778577775247328590166507581),(222,126034501461787381667807244),(224,103915594293390),(257,120409074057386),(269,2312442300355490579888528234397714),(274,102266662445202),(275,133052988022930),(279,15385107008019447037972),(290,185),(291,1067481768574460076),(298,423370803921633306),(299,1035942277397692616),(339,1013422079767593006),(343,14794739153262386675778),(355,846851935645522180025751257095),(357,12027664488512367419398),(358,12027736546106405347334),(364,596757225119620152176533700742),(377,132506722107501),(380,139102986403949),(385,8966176081197418266670),(386,206715971444761),(388,423382350740144142),(391,13429788193594314162220),(402,1094498417932353582),(403,1630361895557636173),(431,423388948615282714),(434,76473450457222095885148360),(445,1026937277300465809),(455,8892344074404938235950),(465,62266099870727869073277062),(467,12470404365078758055954),(468,12470512453668838203410),(490,4280162591290404823090),(492,1884275),(494,1085481323140268174),(511,132506722107441),(524,542281515718759107548736012334),(554,20771479616325677961960456857401491490),(556,1135002769917861934),(559,1139536064882999453),(562,8412728729038447321295),(570,1382800027553107178917339192855339232878198850),(575,231450889044006),(582,194620672491619),(583,194621209395299),(584,16242262243),(586,15705358563),(587,1085491220020134095),(588,16443400371),(614,8634058125577939419334),(615,2129908054257763068531062230843426),(619,13282160193960348811304),(624,131957033582760),(625,128108541313192),(626,131957033337000),(628,270242369075757070),(634,71032878431577794735104200),(645,20771398481735503198137239968799850530),(647,68727262085179),(648,68727262085149),(651,2271889873848535090615370251567138),(652,500916249433730844048614312445708524388418),(653,1035924132972388494),(661,1080994218401956012),(662,9298226494919463903404),(663,1135039063399170220),(689,16443482301),(701,13724936101522781667380),(706,138554908754100),(707,134706416484532),(708,109412615340170),(717,114363102478407),(718,9298244509318174605513),(726,1085492869623087313),(733,3539038),(734,14698537099),(735,8633913992245169733770),(736,2580540),(737,15053002574194771812358),(738,14315123789751604543522),(739,3416435),(740,14942159955973048975366),(741,15089733908562725388294),(742,15089887040847405711394),(743,113809252540462),(744,8633918497494601515146),(745,1085497268072218825),(746,2842939),(747,3547451),(748,131953073455153),(749,3350793),(750,3481873),(751,3514641),(752,3547409),(753,3186967),(754,5771591696),(755,1445688469694529562),(756,3449113),(757,3547417),(758,3416349),(759,3514653),(760,3547421),(761,14499591230488700059682),(762,14647165183078376472610),(763,14794739135668052885538),(764,15532626910815719833608),(765,14499591248083033849922),(766,120960977100942),(767,3186983),(769,3187043),(770,3187015),(773,14647165200672710262850),(774,206715166056473),(775,1139545411738575036),(776,131951059410991),(777,3481903),(778,3547439),(780,98967590600790),(781,3318099),(782,14020088508102268911676),(783,1013430876666200264),(784,113810661916807),(787,3547447),(788,124828047983311868127567898),(789,13577366650333239574576),(790,176475307655206),(791,3449191),(792,9298244509318241714380),(793,6980091992),(795,80273610948675),(801,3547457),(802,14942313105852063088706),(803,1035908187906162790),(804,1089951383434608754),(805,1666447868389384242),(806,1080944184179867760),(807,702641815480746012),(808,15052993570294320398402),(809,1053922586415644778),(811,3187027),(812,9335151511563212128460),(814,423386749323591750),(817,134706416525492),(818,914315396550582406),(821,826976288808761382545797021775),(823,9335142504912773611725),(824,783679667785293870),(825,3514715),(827,8670983144970466771151),(829,1612350795918622790),(831,3383643),(832,3416411),(833,1090000317541212365),(835,986403780672577675),(837,2842959),(839,626471413208890032881827225804),(841,193528677015632),(842,6420115518126920810576),(844,623994626325274099665864327368),(847,1026944424931451080),(848,16242229475),(849,9003002018649834405909),(850,2170465435547780508135207559380998),(851,68725987041368),(853,76171182131347190535807180),(856,32989308600346),(857,2028466291749516060052333485178886),(858,114363102478511),(859,623994626214575619725585907912),(861,1058448728514674830),(864,111229477380745186622972012),(866,3121521),(868,8412526043962317013138),(869,123617277192007761833295906),(870,21475319837),(872,2842718),(873,1139544861982810325),(874,8892393619499203035336),(879,3948026620722459328591),(882,1085489020191482032),(883,70730278001249820706291850),(885,1089966773644156974),(886,1053937981860438171),(887,8634026588833729331347),(889,51680737902614),(890,2629726),(891,1053958323832209555),(892,129207784038539),(893,202868284416048),(895,936862535235289134),(896,35062317153074704929972249),(897,8707921672962785788108),(898,8486488676587890385096),(899,73148646153823889913397452),(900,2809950),(901,770096),(905,563009333223718960),(922,80273610948632),(939,8389378077),(955,601701730873113600380110192774),(957,80273610948662),(959,837749804301860922),(960,6980042800),(962,927821796849270862),(964,1089998668340707494),(966,981864992377716826),(968,1026942225236984008),(970,132506990542936),(972,810743601982406702),(974,120960977158227),(976,990912328639324365),(978,1135006073687965820),(1020,206715971362841),(1075,7505387898412235848170025041674314),(1076,13429788191944845393964),(1077,95667176218673),(1078,1089974476467503274),(1079,8412692695292820635790),(1080,113813011112078),(1081,770108),(1082,3383655),(1083,2941249),(1084,3023159),(1085,1035951067181686880),(1086,6308724784),(1087,131948912320601),(1088,131956428636249),(1089,3547184),(1090,3449209),(1091,3088705),(1092,7785480240),(1093,1085496718383251629),(1094,423386197420032025),(1095,21475762193),(1096,3383599),(1097,1544788004811014232),(1098,3088737),(1099,4169428084752600662041),(1100,522470889397878864),(1101,29058629680),(1102,3383390),(1103,1914089222441615402),(1104,8486439136441965019275),(1105,7785398360),(1106,2891870),(1107,53332622901328),(1108,72544035462831874014494766),(1109,3383611),(1110,3481959),(1111,1139543212648243401),(1112,1139543762471190740),(1113,579425459663903088503338655944),(1114,27649802344),(1115,2629935),(1116,2482224),(1117,468422743449452566),(1118,6510288982),(1119,1058466873409683663),(1120,3473502),(1121,1139544312227045589),(1122,11142297321521979711530),(1123,123151745491031),(1124,21475762223),(1125,8855419025868775497821),(1126,3506270),(1127,113813010628679),(1128,1080949679992578107),(1129,12987016787982040104977),(1130,113811266068646),(1131,68725785452592),(1132,1026944424327389391),(1133,563013181447208989),(1134,11142315338119512449038),(1135,794713),(1136,76171182140359338062610634),(1137,1094477525801844870),(1138,175930249535536),(1139,508966138500808752),(1140,4612194984016065790000),(1141,1085496714558021771),(1142,113813011087535),(1143,68723436503066),(1144,1139543212648366288),(1145,7490080713748104462364),(1146,1139543212648317130),(1147,80273610948694),(1148,78620316319790),(1149,9297816617319285096494),(1150,3514721),(1151,2892097),(1152,3481935),(1153,3514703),(1154,3449143),(1155,1445724207111176252),(1156,62129386946608),(1157,2892123),(1158,3416379),(1159,134706416476306),(1160,138553095848031),(1161,1134987379708313724),(1162,1008886590141939808),(1163,2028448957264014187371642338213922),(1164,1085491219147604166),(1165,9335079445721964486863),(1166,3440734),(1167,1139536065151606984),(1168,1139531116141191322),(1169,981863339888590894),(1170,14630510671),(1171,25841073528846),(1172,981864992377716831),(1173,1139536064883155144),(1174,2028448957264014187361744988487686),(1175,138546317779030),(1176,16616688732438838669006218255830958086),(1177,119860592631862),(1178,14630510646),(1179,15369715807),(1180,986383986308726830),(1181,85221144518735),(1182,3383607),(1183,119860592631832),(1184,7785349180),(1185,30239925600278),(1186,176475307556886),(1187,16980418780),(1188,3449175),(1189,3383639),(1190,3088727),(1191,1062978719844114637),(1192,1139545411738632373),(1193,103366625961301253300871193),(1194,9335079442422691348680),(1195,6510288950),(1196,15033114678),(1197,53332622934096),(1198,3416445),(1199,2810177),(1200,113811198787734),(1201,113811266068650),(1202,14315123807345938333762),(1203,16980418748),(1204,3579091739248066789424),(1205,120409073827982),(1206,14631419999),(1207,102814740168794),(1208,1058448728581857446),(1209,96217603424395),(1210,102816082477195),(1211,138546317672534),(1212,129207784136843),(1213,1400652473420890154),(1214,27649802328),(1215,270242369075724302),(1216,3383631),(1217,2842967),(1218,9298172437973059895374),(1219,138548934582331),(1220,68725785362461),(1221,1035930179346415677),(1222,1089973374874959933),(1223,1135002774078464046),(1224,783706608773414958),(1225,842269899086741643),(1226,932347939015483531),(1227,8892393619499202773160),(1228,132505715417264),(1229,3481969),(1230,95664021905454),(1231,9298167939323382202461),(1232,15369617503),(1233,129206173802669),(1234,226506979467352),(1235,3383659),(1236,8929215044004196540618),(1237,1040445877024571527),(1238,2621629),(1239,21475221521),(1240,114852565071884586276323371),(1241,842264949875204151),(1242,3449203),(1243,4611951756646744727566),(1244,70730204169238078947442826),(1245,3383667),(1246,8634062630277010899082),(1247,84672194396294),(1248,770200208474726534),(1249,3121212),(1250,68727262117948),(1251,68727262117917),(1252,463901001343180814),(1253,91819019985034),(1254,430838195988465410369825128473),(1255,927821796849270879),(1256,563013181447536669),(1257,139104060407869),(1259,113256207949902),(1260,8929287095548503801968),(1261,15637995688),(1262,1135037413930401964),(1263,15503081558),(1264,7651246166),(1265,3121529),(1266,120960977617083),(1267,914333540640047243),(1268,3375164),(1269,270248416591085594),(1270,32438948700186),(1271,517946946456313882),(1272,8892357580805304344780),(1273,139104060383445),(1274,128656685744223),(1275,14351864145614343323654),(1276,113259362115600),(1277,113261375381550),(1278,131955220676703),(1279,2028404384168011861222355525255174),(1280,21476384816),(1281,25234841716),(1282,459414444951658547),(1283,1035875196986581031),(1284,1035941727305842822),(1285,1237131),(1286,119859250454586),(1287,10335928459),(1288,936862532081139847),(1289,29059686448),(1290,4612203984617176784951),(1291,1666400589322010674),(1292,981870486445580315),(1293,13208332681418425950255),(1294,32989040132118),(1295,1711436585595797564),(1296,126458467762271),(1297,10335928343),(1298,1396200556410101798),(1299,119858445148206),(1300,1058466322848465038),(1301,206715770167384),(1302,1139543212648317098),(1303,3023169),(1304,139102985822317),(1305,32989040230422),(1306,76473265962754263198695580),(1307,1058448728581857422),(1308,18611321846558736760168833117537255430),(1309,76473450479738995181469900),(1310,139102985822269),(1311,14630510616),(1312,1139544862318485724),(1313,517946396431851546),(1314,26391433527310),(1315,1035858154019414040),(1316,131956025983071),(1317,990912328639144083),(1318,3481963),(1319,14161207430),(1320,139104060407989),(1321,130303873360014),(1322,1139531663749259406),(1323,96218677321870),(1324,120960977551547),(1325,8633913992245169840270),(1326,11585073225236054728730),(1327,626468993401625645455355109422),(1328,3416427),(1329,1139534415480471640),(1330,1139539913039519898),(1331,1058466322915647686),(1332,1139544861244612796),(1333,73751374862455614747664430),(1334,1139543762471190745),(1335,68727195025496),(1336,53332622934104),(1337,503678057627796674783938580335646133010491),(1338,14020088509202183315548),(1339,10330573020586223779857),(1340,122105197364106410166902818),(1341,8634067138824709456076),(1342,21475860509),(1343,120409141239986),(1344,783679667785400366),(1345,8670992143371883397274),(1346,132506990485703),(1347,13356005721448725102666),(1348,132506990485680),(1349,132505111232617),(1350,1693529397926690904),(1351,76171219020335037466517712),(1352,134702725243050),(1353,114363102093451),(1354,2908499),(1355,1094504467595583690),(1356,13577312604388730871887),(1357,12986944728738332008521),(1358,896345061893104036624434839594),(1359,76473450488742895968469198),(1360,2621617),(1361,16442441816),(1362,3407966),(1363,1067481768373346442),(1364,120960977617053),(1365,508960090515767375),(1366,916177787583101432530488442964),(1367,1080987617304756270),(1368,113809789468811),(1369,436900847076180028),(1370,3514711),(1371,1058466873409495179),(1372,134706416484531),(1373,114363102478471),(1374,626468389012561405766419038346),(1375,1053953924913266859),(1376,986391685037965469),(1377,29319919527920163071852573),(1378,132506990739537),(1379,8929066403223441719442),(1380,1089973925570625682),(1381,5132048865549338324706838818947273)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2538708,get4 s2538708 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2538708 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x228c4eaca3d0539 0x116451ec5bb0c86 0x19c43d9838f07d2 0x140c4e9829e871f) (w 0xd6c1c8869510d6 0x190c22c86eb064a 0x1ecc1c787bd0b76 0x19c43d984870ce2)) (q (w 0xe3c1f48a3c871f 0xe7c2bd438f88b2 0x17dc3dd86d90dbe 0x17640fa822d11e2) (w 0xa8414e84c902ee 0x1c541f788a30b2e 0x1dd43da81250e6e 0x2214212854d0b32))) (q (q (w 0x120c2dd8643123a 0xe3c22287b10dd6 0x1ebc33887b308b2 0xe7e28e8794871f) (w 0xaf222cc39d1551 0x1d62225c44f0896 0xc04433444f8242 0x19c620f8421073a)) (q (w 0x106a34ac51f0a89 0x268c2db46d99352 0x9c414e46eb8a4a 0x268e077841e90cf) (w 0x26a629282890b6d 0x274e292828f0b6d 0xa9a554c1bf0415 0x14f2566c2b3056e)))) (q (q (q (w 0x16b447846fb8df6 0xa341478798959f 0x65c1d285ca851b 0x297c32887a914e6) (w 0x1eac3da8429084e 0x13ac28184f10eea 0x1e661388968874b 0x109421689d30eb1)) (q (w 0x1a562d6869493a7 0x24b6070842f1259 0x10b42da828d0eb1 0x162c24a4a73884a) (w 0xcec199841a95a3 0x2b5619a82bc95a7 0x166a56bc5290b65 0x38c227459b8602))) (q (q (w 0xf7c2cd840a889f 0x1b622cdc94b0cfe 0x95a56cc8bf0786 0x22fa56dc35305de) (w 0xc4436c4add8786 0x2b860e281aa95bf 0x7fe0ff85f30c2d 0x17ce1e783c7117d)) (q (w 0xb3230bc3ed12a5 0xb361f083df0036 0x2b724a9c05306a9 0xb3c1a94add8792) (w 0x126624c85b895c7 0x108420cc0b30831 0x233a2dcc317117e 0xe7405983df0b9e))))) (q (q (q (q (w 0x233e18b88bf0842 0x1952572c89508f1 0x56c25946558bf6 0x2a043d94ae789a2) (w 0x2ba62a8823e9503 0x19722cdc3a10b35 0x12c543465d857e 0x2a1e18d83548097)) (q (w 0x2bae259801d0595 0x27c2576c3330a89 0x27cc15e49f186f2 0x1a62577c51d115e) (w 0x8c411246998666 0x2bb65768630844b 0x99a34cc6990da9 0xcc43c84af18446))) (q (q (w 0x15742b285b109f6 0x13e3db8303009e 0x16d42b68259083d 0x233a3c8c57d0756) (w 0x1ecc23e868d1296 0x2a0421285b906b6 0x107a2dcc38f0f5a 0x65c27848cf875a)) (q (w 0x1bbc28787a895e7 0x314107811f0b9e 0x252c4dd83e10aae 0xe743d7857112fa) (w 0x3b42108317083e 0xe3c3d687b1084a 0x10ac21e87590f7e 0x26743d987c11502)))) (q (q (q (w 0xebc4d146ef8f66 0xf7c15f86fe9347 0x2ad423e835b08b2 0x1ebc44e88cd0d1a) (w 0xe3c3d686ef1346 0x10ac3d8843d0eb2 0x2a0421287b30f82 0x11663d987af07d6)) (q (w 0x13ec27e831b0355 0x6ae28e89d314be 0xa7c208844f10d5 0x1a5c34686430cfe) (w 0x181438482cc889f 0xe3c3d587b512ca 0xdbc23e46978742 0x9a43d4844f0d2e))) (q (q (w 0x10a421285b514d6 0xe843d98a81084e 0x273439b444f88b2 0xd4c180844f0ade) (w 0x1ec43df87af0742 0x1ef4255838f0f5a 0x259430282cc889f 0xb342698596859b)) (q (w 0x10a421384ab1296 0x1ed43d5838f1502 0x1ebc1d0868d0f7a 0x1a4444287bf0f62) (w 0x1ecc227835b08fa 0x1efc3d783a10cba 0x7a4500444f8f62 0x136c36b85470c86)))))) (q (q (q (q (q (w 0x16dc2b7828d0aa6 0x6ac28e8a410912 0x10b43ac8425089e 0x1ebc1d087b31502) (w 0xe3c3d687b10f7e 0x1ec1ab444f88b2 0x1c54377c2bf0d2f 0x11f446983df06b6)) (q (w 0x2274466868d156a 0x113c35081ab0f7a 0x2a0422c838f0f5a 0x1efc3d783a10f66) (w 0xdbc166444f8f62 0x23343468ab508fa 0x1eac3da87bd113a 0xadc3374709871e))) (q (q (w 0x280426d83fe8cdf 0x25f42b785b514e6 0xf7c33e894b0c86 0x109433784cd057e) (w 0x10a421384ab0e12 0x1ec41d0844f1502 0x1ecc22c87af0f7e 0x165a1ffc38f0f5a)) (q (w 0x22141ef82cd05c6 0x11f434686911296 0x12ac3d587b506b6 0x109c214838f07fe) (w 0x1ebc1d087b31502 0x172a166c7b10f7e 0x28c32883a5061a 0xf7c2ac801b0586)))) (q (q (q (w 0x19cc53085c707c2 0x122c4668aa5156a 0x113c3dd82cd0f72 0x11643ba87ab0f6a) (w 0x1ecc54084270852 0x1ec43df87af0742 0xb0e3d987af07d6 0xb0c3d9899d0b71)) (q (w 0x65c4ff42cd8f5e 0xb8e07b85ce832f 0xd5c1d2c35b114d 0x1ecc171893905aa) (w 0x2a04212839d083e 0xffe161838f0f5a 0x227434688d300ed 0x1de1c787ad0f7a))) (q (q (w 0x152c0b6c17b02d9 0xeb415e84d9098e 0xb8c20f85cf010e 0xd4c18883570f6e) (w 0x10943d9835700ee 0xe3c3d682c31502 0x1ebc32e82cd0922 0x26743d983a507fe)) (q (w 0x15143de40778f66 0xafc25884c90a66 0x13ac1ad83570a06 0x2984317847d05c6) (w 0x2274552891d0d1a 0x22fc18087bb0916 0x10943d9841b083e 0xb0c1c787ad1502))))) (q (q (q (q (w 0xb8e3df80770f72 0x11f4338835b0831 0x2a943468a610b8e 0xffe3dd848b113a) (w 0xffc16185b90f5d 0x2a0421287b305c6 0xe3c3d682c308b2 0xb8e3df80770f72)) (q (w 0x12c21ffc3370579 0x195c556858f15d6 0x1ed41fb89650c0a 0x18bc19383eb0f56) (w 0x2a9448e8a610b8e 0x1ecc16687bb0916 0x1ee4161838f0806 0xb8c1de87bf00ee))) (q (q (w 0xdfc47840779502 0x1584146830309be 0x6ac28e8a410b6e 0x6ae2168759084a) (w 0x1c5424786ef1151 0x25941ad83730c06 0x13c3dc82df08ea 0x139c0d587bd0b16)) (q (w 0xe3c3d687ab0f6a 0x116403b854d0b32 0x2a043d884270852 0xd9415e404f8f66) (w 0x228415b83228357 0x242146c2570356 0x1acc01c8043007e 0x3440f484d1153a)))) (q (q (q (w 0x165c1ba8407019a 0x19a41ef83e50a96 0xafc54282f10bb6 0xb7c26686510bf6) (w 0x28ac3de828d0562 0x2214530847d06b6 0x2a942ef8ab511fa 0x1ee43d788cd123a)) (q (w 0x1edc027858b0f4e 0x1eb43ba87ab0f6a 0x10a403b8459071e 0x1ecc54087b1084e) (w 0x14aa021c7b3133a 0x14d4150404f856e 0x221431c847d0b2e 0x233448e889d11fa))) (q (q (w 0x248420c841a8123 0x162c03b40d18622 0x34619b80d0851b 0x15b405882590449) (w 0xb4437f4225883e 0xaf421083191322 0x8941d583af0832 0xe3c3d680d10f6e)) (q (w 0x1ecc1d285b10b6a 0x16e424a8a81084a 0x10c3d7845900ee 0x1ecc4ce8aa3051a) (w 0x1de1d083e08087 0x2502068c3a107bd 0x22744d242258ae2 0xa36091804284b3))))))) (q (q (q (q (q (q (w 0x2b7a161c5d504a5 0x1d5c3e042cd8886 0x10a146c28d0eb2 0x247c33742e3955e) (w 0x10c14687b7054e 0xbbc45784cc854f 0xb8c15383038562 0x1eb40218acd11b2)) (q (w 0xa9e14687b7071e 0xd5c27e80991551 0x137c17885490d42 0x247c567851d09b2) (w 0x2b3446c82a7090e 0xb8c02187b7051a 0x1c2a04cc38f0f5a 0x1334178854b03d2))) (q (q (w 0x115c17180990623 0x23641538487123e 0x1edc1c787ad159a 0xe7a04cc043051a) (w 0x23643d7873707de 0x1eb417187b7159a 0xc441468043071e 0x26419282b105c6)) (q (w 0xe3c3d68acd11b2 0x298a04cc0430f6e 0x264222848707d2 0x1edc56688d9051a) (w 0x10e1c787ad0086 0x2662c584950ad9 0x29ea146c57f0b65 0x111424b42a78786)))) (q (q (q (w 0x15e42bb845485c7 0xa405781348623 0xd962158798864b 0x74a1bac0e70ef5) (w 0x10f44b4438f830a 0xfbc39c439f84fe 0xef60d28266874b 0x101e26984d508a9)) (q (w 0x99a1bac0e906e9 0x4843ad44198352 0x116638b842d089f 0x2aca23aca2f0c55) (w 0x7b42e2453387f6 0xcac187453583d6 0x1586135829c861f 0x99a2dcc0fd0845))) (q (q (w 0xd5a2eac2630462 0x343bd45df8a82 0x1bf22fdc7d1001e 0xda438b465d9106) (w 0x19c607982628cd3 0x5b601281dd02d9 0x98a2fdc0090bf5 0x150c0f24691834a)) (q (w 0x5bc0f346b3897e 0x8c42da46ef94ae 0x1a4e34987cc8dff 0x106a384c31715b1) (w 0x107a38ac4210166 0xd5a1e4c3c90786 0x15b42c647578116 0x26e43ab4759892a))))) (q (q (q (q (w 0x13242a387d68eeb 0x260c1ef47998a06 0xf2c20047a98822 0x3d43bd47ab8ada) (w 0xccc18f47ad81f2 0x17ea3d8c50109fa 0x88c13045fb8fa2 0x1e0626587808f67)) (q (w 0x13140b747b583e2 0x1ee601580d48f6f 0x23823ddc17f02dd 0x6ba249ca970926) (w 0x7823dec25f01f2 0x2c412f486b82ce 0x71c2a440b184c6 0x23e403c86689107))) (q (q (w 0x24ac20f46698f4e 0x22a610b85549143 0x234e0a48201132d 0x71c470c231052d) (w 0x24e61378a329243 0x4e24a2c9450541 0xf1456a497d815a 0xbb44c1c4230842)) (q (w 0x26761378a1c9323 0x30e11d83cd0185 0x23921e6c1a31591 0x79a4d1c1fd08ea) (w 0xa7a4d2c137026a 0x3344ce49b984de 0x140457084fa939b 0xd644c8835493a7)))) (q (q (q (w 0xa9432a82ca9323 0x155e2e385568cab 0x742500c2170479 0x126c4ff48b7916e) (w 0x72c29742ab8556 0x26de0c989b6945f 0x297e07b80af023d 0x99a531cabd04c1)) (q (w 0x18e41078891071e 0xe3e0f888c91286 0x1a1c1d983c50841 0x278e4f185a294d7) (w 0x20e2539c3c50765 0xb441ee4a8182be 0xaf41d588a087bb 0x18c41788356952f))) (q (q (w 0xd6c5454a9d86fe 0x844139824e9517 0x2a8e066894484e7 0x49438f8a3f03de) (w 0x26aa557c46d00ca 0x15bc3514ab3810e 0x12141f7859501ae 0x17a41da88d90906)) (q (w 0x18f42c58ab3110a 0x3340af82a11442 0x24dc0038935155e 0x1c7c0f78a3f12da) (w 0xed62368065024a 0xbac2e585c307c5 0x165c06c80690aa2 0x9a41f781d31282)))))) (q (q (q (q (q (w 0x22142f48831030a 0x99c13088911296 0x83c31c863d0b16 0x5744a182a11442) (w 0x249455780cd02be 0x7bc51f87f70f16 0x11b403281250e3e 0x27c236896f0f96)) (q (w 0x85c2c5883080d3 0x3340af89431442 0x1a45068935155e 0x28fc0f783b51252) (w 0x11b403281250e3e 0x20c42b8883280d3 0xed610b893885d7 0x14ec4fb85130b89))) (q (q (w 0xdb401880bd0176 0x144e05f80d901ae 0xd541ac837d05b5 0x1418d85c380ca) (w 0x18f4442860c8637 0x1c7c0f78a3f0542 0x1324032846d024a 0x2abe17882da8d47)) (q (w 0xab405d80311471 0x2fc06b80d90a26 0x12ac5498a2314ee 0x11b43fb878b104e) (w 0xab61f78081007a 0x13bc275818b0555 0x2f405d803105e6 0xc0451180d701b2)))) (q (q (q (w 0x20b452485c31526 0x288418d84cb09a2 0xf4002878b055a 0x1d8c4b680690102) (w 0x269c1f786a30246 0x18fc4cd85e90c72 0xa8431e88850c1a 0x11b4092871f03de)) (q (w 0x2442018c065147e 0x140c188803d8b62 0x135426986c100d3 0xc41c184831492) (w 0x266c30685950ade 0xa8431e863f110a 0x1c7c51f81ef07de 0x1e2c4138065024a))) (q (q (w 0x25b40e7846d0fee 0xaae17782da8063 0x162c2b684f90eb1 0x8944a088310ade) (w 0x1d8c51f827f07de 0xd5423680650246 0x2494018892312da 0x9040ab81e708da)) (q (w 0x31453e8639127a 0x25f449480af126a 0x25b451383570056 0x1d8c49280311246) (w 0xab623680650246 0xadc22b83331161 0x283413381a50646 0x4641aa8831076a))))) (q (q (q (q (w 0x24d406282ad1222 0x248c1ab802b12fa 0x1940918763124a 0x25b40188a2708da) (w 0x9bc2b78940855b 0x69427c8a0d0ada 0xb6c1f782b10646 0x2bc156858b0a36)) (q (w 0x1d8c015892912fa 0xd540328a3f0246 0x248c4b68a2706ae 0xab6492846d0062) (w 0xa740ab86290c71 0x20c2179c26f139a 0x13c424387ab0916 0xcc431c83b1134e))) (q (q (w 0xc8c24a82a1056e 0x9740d281e9105a 0x28840f381e5030a 0x3d455982d1005a) (w 0x1d8c1798a0d12de 0xd5c0328a3f0246 0x36c4b683550602 0x11b449182ad023e)) (q (w 0x1f2c0188a27124a 0x164507425d88da 0x2494491835504ba 0x976236896d0062) (w 0x1f2a156c3ef0f01 0x7f451f81571546 0x25b412e83831492 0x19423681250e3e)))) (q (q (q (w 0x134c2b7806885e7 0x266c30685950a76 0xa8431e863f110a 0x6fc106817307de) (w 0x7f417981e703ca 0xd6c1c184831492 0x49438f8a3f04ba 0x1fdc0188a271246)) (q (w 0x19423688270f16 0x27fa018c96d124a 0x140202ec05d00be 0x14f2034c4fd0666) (w 0x2a043e6425d86d6 0xc54221842085e7 0xc6e29084fc8623 0x98a275c0fd04c5))) (q (q (w 0x144e03484fd145e 0x213c00680090c91 0x34004877e8a7b 0x15243eb45c38fce) (w 0x1a8e1ad836b0c53 0x782345c68b0689 0x340048137026a 0x78402889ca8d83)) (q (w 0x3c2e1405183c6 0x10cc2db87da8b87 0x2c4028477f884a 0x1b0600786c08f03) (w 0x66c3c0c78104c5 0x16cc1e785868f57 0x164a492c5b71247 0xcdc4ee49cb93c6)))))))) (q (q (q (q (q (q (q (w 0x51a19bc5470a96 0x4da4e6c07f010a 0x7840f2819d010a 0x2b942ca419d8402) (w 0x27fe05a842293c7 0xa2429289231351 0x248e144886c8a4b 0x161a1d8c3c50761)) (q (w 0x704131460f8c1e 0x183c2c24a0d8336 0xda41b9880c8b0b 0x10ac21687728c1f) (w 0x28be2d6854a9447 0x1d7244bc373112d 0x1dfa51cc7e3085a 0x14742a34a778a06))) (q (q (w 0x2af606580be9503 0xd12566c3070685 0x25f408f4ad5860e 0xe8e4be83a295b3) (w 0x288c3b1843d1065 0x5f60be880e9447 0x1da56fc57110b9 0xcec29548939126)) (q (w 0x2b960d287b095c3 0x2bae2c58491098d 0x118a3c4c4910f11 0x267a231c2b10566) (w 0x694568499f9446 0x1ecc05980b10ada 0x16cc57085b49447 0xec620a83b095a3)))) (q (q (q (w 0x5ac0f244158ada 0x18b6316829a95c3 0xe2e1c583910579 0xe46011802903c9) (w 0xcd448f892b08c1 0xc6a22fc3cf08be 0xd9c23d431b833e 0x79402981b095eb)) (q (w 0x2be6265853895ef 0xa2c3384afb83e2 0xacc2d6859c8ce3 0xba400a803895fb) (w 0xda404b847d068e 0x14744a88a40802b 0x16cc22f85b68073 0x11bc1838308812f))) (q (q (w 0xc262d6848685d3 0x103a22fc51d0b65 0xe4c15e4951860e 0x2c06079841e95ff) (w 0xd96239806506c9 0x22ac0e9804104a5 0x13b2020c1931122 0xfbc3804b038326)) (q (w 0x2c1618b83548e03 0x2c1e1c2807d06a9 0xa4e149814f0529 0x139214ac3ef0e75) (w 0xfbc39a42f785ee 0x231e1f588c689cb 0xe6245ec8bd1029 0x1c1a584c2b3056e))))) (q (q (q (q (w 0x3ec09a4b0b865e 0x231c45e4b0d81ee 0x79402981e0917b 0x60c0bf81e480a7) (w 0x2a761588a9c961f 0x2c46158832310e1 0x9824c9c07f1325 0x25f2589c0f5043a)) (q (w 0x2c5613082630346 0x1b0c21282f90a75 0x83c2b7823a85f3 0x43412885a50172) (w 0x9d42f6890d12ba 0x2c5e14885b6921b 0x14b2123c1c9048d 0xb43db452d894e))) (q (q (w 0x1b4e2be86d28f6f 0x1da364c00f0d91 0x11bc335407788da 0xbd617a83028cd7) (w 0xb1a181c14f0a49 0xac438242c788e2 0x115624f84548a4b 0x101a382c46d0f51)) (q (w 0x11243c84407893a 0x133e24e84ce8893 0x185a00ac46b0029 0x11b4068446988d2) (w 0x185e2358af481a3 0x234a111c2231445 0x2c1e6479182a2 0x1b7e23786de879b)))) (q (q (q (w 0x1dd23d4c2b11595 0x11b42cd48d38116 0x166e137887c88db 0x288e26185670d41) (w 0x170a55cc55f1571 0x271c3f845c38fce 0x2bd6212841e9597 0x264258cc48b0965)) (q (w 0xda43974b1b862e 0x7140d84b1d9022 0x2c7e27b805b038b 0x712590c8750969) (w 0x27720e2c1e100a6 0x1a742474b238562 0x2c862648b20964b 0x2c9e25284a70a8d))) (q (q (w 0xb6a591cb2309c5 0x2cae4698b299622 0x142596c05b1411 0x132c42c4b2f80ae) (w 0xf141cc84869663 0xf721ccc2b3056e 0xdac40143dd810e 0xe843824b338e42)) (q (w 0x2cd60448a108e0b 0x14be27e80690a5d 0x205259bc00f1349 0x2ce641f882500ee) (w 0x13c2497c92f1041 0x6943c04b3b860e 0x2ae0558260967b 0x16da376c6ed04c1)))))) (q (q (q (q (q (w 0xe842a94b3f8a52 0x14a42c28ad69683 0x2d0e265825c8b0b 0x2d16427857110a5) (w 0x3c48985710a79 0x2d1e5a28009001a 0x24006800f0275 0xdac4074b498946)) (q (w 0x15c44304b4b8e5a 0x17dc31a4b4d90c6 0x18d61d287c88bef 0x9825a7c48b0cf5) (w 0x1724ffc0ff13fe 0x43c08680bb017a 0x43607984208177 0x18aa343c31d0d0d))) (q (q (w 0x1da30ec61d0d8a 0x13c2c346c587de 0x13f2027cad1124a 0xcda2c3c52f0392) (w 0xe7457a4b239646 0x2d4607f805095eb 0x22ea022c2c50089 0x8fa45dc3ef019a)) (q (w 0xa141304b53842e 0x29d42c5875096ab 0x2d6613f829e96af 0x2d640f981250e19) (w 0x10945ab86fd0c86 0x119451f41f380ca 0x13bc18086b516b7 0x2d640f481e3030a)))) (q (q (q (w 0x1cdc32189a70116 0x2d5c0f986fd0de2 0x141403284250e92 0x1cc42238a3e83e7) (w 0x7ce032874d03e6 0x1bf6032874916b5 0x299c57e81f30e9d 0x111415e8753059e)) (q (w 0x1bf451f84410886 0x16320f9c0650e92 0x6140c9873b15e2 0x1c3413f81ef09d2) (w 0x21c03d87370e6a 0x1d343a980670116 0x9fc0fe87128dfb 0x4943a7870d0a0a))) (q (q (w 0xc643a686fd153a 0x7cc2128417062e 0x110415e84470e62 0x11143a984430e92) (w 0x14143a641f380ca 0x140c2a284ff0e9e 0x61431d895d0b4e 0x9fc0f784e9053e)) (q (w 0xbc4033807b0e1a 0x1ad41a983550e6e 0x111c398842503e6 0x110c3a48441057a) (w 0x28fc03284450ea6 0x1920f9c0650906 0x11c43a046fd8906 0x7ce0f987138e7e))))) (q (q (q (q (w 0x1d24006800f0e69 0x194a5abc7490012 0x211c007800d0012 0x3c004813696b7) (w 0x34004878496bb 0x1f1a5afc807001e 0x7825b0c80902be 0x1e325b1c157030a)) (q (w 0x2d963278915085a 0x3400780091229 0x940d881e2922b 0x2b543e34b67800a) (w 0x340084ad58faa 0x245641b891496d3 0x3400780090c8d 0x3c29e4b6b908a))) (q (q (w 0x2db604281e68a7b 0x7425b7c8b70535 0x11c0cc4b71830a 0x23925b9c24f04a2) (w 0xb0c2074907920e 0x2dd60b281e48587 0x48c3b08275120d 0x10940f48a850a06)) (q (w 0xbc42a582ef0612 0x20642d68919057a 0x1b2e13c86ca96ef 0x19425bcc1cb0f01) (w 0x140221ac439086a 0xfdc54d4b7b863a 0x2dcc09e81629537 0x2d4c10b8a010032)))) (q (q (q (w 0x58a5bec8ab127a 0x24bc2c94b7f8032 0x2e0e45e88a29703 0x2e1614482850c31) (w 0x22a6410892f1151 0x1c525c3ca4d09d9 0x14cc3a04b89862e 0x2e361d784229717)) (q (w 0x29c25c7c08311ed 0xc5c55d4b91917a 0x2e5604288f69727 0x2e1e2828b871181) (w 0x18625cbc3950a91 0x2dda5ccc2050402 0x2dde1c182570566 0x2df25cdc08911ed))) (q (q (w 0x11c2e486010c12 0x27142b7856c96fb 0xbec24b84250826 0x149435b8b770c62) (w 0x9c42cc88190706 0xc645cd4b77892a 0xaf41778adb10de 0x1c72292c8190a4a)) (q (w 0x104c4838b0703fa 0x23642928487084a 0x15bc04c83af0756 0x207c28284cb1396) (w 0x139c138881916ee 0x48c50c49079036 0x79c52b87b6960f 0x2dde5838253030a))))))) (q (q (q (q (q (q (w 0x94406280db12c1 0x85c49e88ab16a6 0x28400c8b7c9737 0x2d4c5008251049e) (w 0xa7431c893d1156 0x2c145bb4b7d842e 0x1bea5bbc08b0eae 0x1c7440f84cb03fa)) (q (w 0x2ddc1ad83850706 0x18e4455889d00ca 0x1bee40d8271053a 0x1bbc002802d11a5) (w 0x94c0c28b7783ce 0x1944838b07960e 0x22c13888ab113a 0x9c44f486fb103a))) (q (q (w 0x17404a46fb8fbe 0x2b9c25883410592 0x1524244858f03d2 0x15e4281856d0f2a) (w 0x169c3b085ad0ade 0x10942238441138a 0x24ec04f83af083e 0x21403f871d11ee)) (q (w 0x205c3fa806700f2 0x257443a87871032 0x19431f85dd0c76 0x25614e8639113a) (w 0x2fc1fa83fd0ca1 0x7a42e281bd0a2a 0x79402e85cb13ee 0x28740ab816102b6)))) (q (q (q (w 0x93406f811f018a 0x18f42f4863b01b6 0x8541088271053a 0x25042b780c2817f) (w 0x2b9c02e40c387d2 0x15b405c84890216 0xc241d5858107a6 0x32c48684250186)) (q (w 0x47c120861901ee 0x146c0ab817b0402 0x94c0c281e703c6 0x9143b08293017e) (w 0x494091871d0e82 0x1e1c40c88170fea 0x21d4455893d0b32 0x254032863b0bda))) (q (q (w 0xa7431c889d12da 0x9c440d86fb0ffe 0x1f243ef82150422 0x31406d811e80bb) (w 0x25402e823f04a2 0x25b4455893d0ffe 0x9c414e8639113a 0x1bec3e4881b0fbe)) (q (w 0x2560fe825c80bb 0x25405fc1250e39 0x19402e881f0996 0x18e431f889d1336) (w 0x206c3ef8271053a 0x1762c586fb0ffe 0x2560c281e903c5 0x257412789b11151))))) (q (q (q (q (w 0x18e431d88ab1376 0x1e1c3fa8b7d053a 0x25dc410821704e2 0x163425581cf0b32) (w 0x1763ef87c900ba 0x1944b6808b160d 0x2272061c8ab113a 0xadc16640df92da)) (q (w 0x19445e88a68217 0x10cc409417b902a 0x9760328872849b 0x662164c27108e6) (w 0x109427385a7036a 0x23dc05a841f137a 0x2584303808500fe 0x640628003023e))) (q (q (w 0x286406e823d047e 0x73c3c387f50ec2 0x48c02380db041e 0x22ac4ae8251049e) (w 0xa7431c863b127a 0x83c3e482c9102a 0x1763ef827100ba 0x3762dd864310cd)) (q (w 0x280a0dac4db1501 0xb262d885470ade 0x14e2166ca891255 0xd0626585931462) (w 0x192a28ac5ff0b89 0x14e6534841f0ade 0x18e409180651139 0x48c0324581853a)))) (q (q (q (w 0x48c0328b828b1f 0x17441185b50ade 0x39607282548c97 0x16062c082690c95) (w 0x1f7c2c0859b0ec1 0x81440f464b83d2 0x47c50583208df7 0x63c0cb48738842)) (q (w 0x9441298013042a 0x1ffc43980db1276 0x165c4e6852509a2 0xf0c06183e9075e) (w 0x4a440e8099090e 0x14742a085270c96 0x140c57c881f040e 0x1fd42c585b11036))) (q (q (w 0x1744118787102e 0x18f444286391156 0x1f2414c863f1336 0x7a43ef876104de) (w 0xa4411882370452 0xc820cbc1c70b02 0x83403f83330a3a 0x49408f85b10842)) (q (w 0x36c50c80c500ca 0x29745cd8b530b76 0x52c11b81971042 0x17441181c70522) (w 0x18e4455893d0c86 0x1d8413787c90532 0x65e0f487df0b02 0x72430c8af90df5)))))) (q (q (q (q (q (w 0x16dc40d857f0a06 0x8de0f4858b0b6a 0x36c50c853900c9 0x208410b8a5d0b76) (w 0x1744118197046e 0x18e44dd88ab0c86 0x1f2414c863f1336 0x1f7c2c0876104de)) (q (w 0x52c0b7419783d2 0x72c0e28b670522 0x17441182c90a3a 0x16ea11bc1970b02) (w 0x7f41a0429980ca 0x207c14c81250e3a 0x208c2c5881b046e 0x18f4442864300ba))) (q (q (w 0x9bc14e863f1336 0x8de3ef85810ec2 0x85c5008b63049d 0x24f445582371042) (w 0x9bc3e4829d0c72 0x65c3ef85810ec2 0x207c184825c832f 0x18f444285930996)) (q (w 0x15f44a0829d07d2 0x162c2da881b0ade 0x9bc02e88231032 0x65c3ef85810ec2) (w 0x25b406d8538846f 0x22745cd8a5d00ca 0xa7431c88ab1376 0x65c11b8821042e)))) (q (q (q (w 0x9bc02e88230f92 0x65e3ef85810ec2 0x205411bc0651721 0x109402e882308b6) (w 0x22f45614299832e 0x65c2128065102a 0x7a43ef82990ec2 0x56c26885f88593)) (q (w 0xe2fa80030066 0x181c0cc84e70185 0x6cc2c5881b0006 0x20841088215007e) (w 0x29741298251021e 0x18ec31e88ab0bda 0x286438e89b90c72 0x7a41648445024a))) (q (q (w 0x1f243c388170fea 0x109402e8823039e 0xa643b0826f032e 0x2e2c40a40038fbe) (w 0x9bc0cb842500ca 0xce3ef82990ec2 0x94c0c2896301bd 0x286414e86391156)) (q (w 0x1744118033088a 0xa643b0826f032e 0x256a001c0030fbe 0x64c2474033885a) (w 0x5c00d81d7096e 0x14d430185e301a6 0x9045008211042a 0x37201fc15f047a))))) (q (q (q (q (w 0x17641187df00ca 0x171434d848f15cd 0x61c00b89f70b92 0x21d40e882410322) (w 0x84410a8891127a 0x18b44bf8639042e 0x30e0af827111ca 0x172a05fc1ef017d)) (q (w 0x574050869d0322 0x2d4c52e848d049e 0x208445482171402 0x206a069c7870fea) (w 0x26ec06980dd8b16 0x239431c893d1156 0x1e1c02e80bf0186 0x9c427387f5102e))) (q (q (w 0x1f2400187af1046 0x22dc47240c38fbe 0x208c0af80bf01a7 0x2c0a06fc81d0326) (w 0x171434d850d02aa 0x85c10a89f70b92 0x269c020824f04e6 0x18e40ae81591156)) (q (w 0x64c13888e501a6 0x30c40e80df017e 0x1f243c388170fea 0xc411805d0f5e) (w 0x25ec11e40418fbe 0x30e0ac823c80bb 0x2b9a069c1931039 0x85449885cb164a)))) (q (q (q (w 0x65e540881e81bf 0xc1453883c10af5 0x173436e803f07f6 0x280412581d103da) (w 0x189c442862f047a 0x57c2dd891d0c2a 0x37401fc26b04da 0x1664032881504ba)) (q (w 0x1f2400187af0082 0x37640b87870fbe 0xe9c2e4819101c9 0x15542ac8573014a) (w 0x39630d8aa50b8e 0x5ec464830f09dd 0x95405085c90092 0x1afc072848d0326))) (q (q (w 0x5042e285cd0c06 0x189c50080c302ba 0x16ec3798a610c86 0x3744108217154a) (w 0x1e1c40b87f5007e 0x166400187af0f92 0x9b440a80650082 0xfe3ef825d04d6)) (q (w 0x57c57d88790479 0x132426581968093 0x6c0ea84b503d2 0x5e06f8241002e) (w 0x50424685750aa9 0x14742a4401b8d36 0x207c38e83950187 0x3760f481f103de))))))))) (q (q (q (q (q (q (q (q (w 0x224449e8875002d 0x2dbc31c8191030e 0x1fd440e80dd0536 0x5e0af8787102e) (w 0x5c0c980bf16dd 0x374069401782be 0x5a02ec62d00ba 0x5e0af805d042e)) (q (w 0x34e0f781270e39 0x92c06988b903a1 0x5c137876102be 0x1474024881e81a7) (w 0x742024c5b70a06 0x12440e8193017e 0x34c11e86230c26 0x9a4137876108b6))) (q (q (w 0x281400bc15f002e 0xc3d78041007e 0x2782024c7df0f92 0x6440c385c90036) (w 0x8fc128824f0142 0x18e449e88ab1376 0x1fd440e80dd0536 0x57400b8787102e)) (q (w 0x93a00bc05d02b2 0x12400b81930b82 0xc3d78041007e 0x1d82001c7df0f92) (w 0x1f7c001826f0246 0x2cc20a4003807e 0xe3457f40178ada 0xfe24585588037)))) (q (q (q (w 0x1062a48a89012d 0x15ea024c3930ba5 0x1762c98597077e 0x1dca05fc4df0579) (w 0x285a069c7710ae2 0x1a9c3e540dd8742 0xa0c14385fa81bf 0x5ee0cd833681cb)) (q (w 0xf9a0c3c08903c9 0x2b820c8c2a50552 0x7e415041978112 0x6ce2fb82808333) (w 0x286a0eac27f0ebd 0x2240f34211858a 0x1c6c1b3872a84bb 0x37c3ed42738c1e))) (q (q (w 0xa060068b5c81bf 0x14f214cc6ed04bd 0x1ac274429b909e 0xa2459f42a583de) (w 0x16c27b8aa68553 0x1cbc215871e8593 0x1dbc13f8862861f 0x10ec21b86508683)) (q (w 0x102c05389f6871b 0x1bc036833f081e 0x128424e8590814f 0x169419581ba867f) (w 0x3c5b441bb8b42 0x9bc387432b8012 0x10560f8870a8727 0x12da21bc3eb0b2d))))) (q (q (q (q (w 0x1414406443b858a 0xa0c30c448d9016 0x24007864c896b 0x1fec48b450d801a) (w 0xa02292c79b1092 0x14f60c18539837e 0x522b9c15f1631 0x1e3200ac38d0bb6)) (q (w 0xe36007800d0012 0xe32286c84b0a19 0x1c94195438d9052 0x16061fd87528657) (w 0x22022c8c3fb0e75 0x11e423d89d706ce 0x98a239c8a508e6 0x12342d345c181d6))) (q (q (w 0x28e43f045c79022 0x178e2828ade8bb7 0x9ca2fac1370a01 0x2bf22fbc35b06ae) (w 0x11bc5664603856a 0x183e15c86948c0f 0x2a6a055c0ad0155 0x2c9c4cb446b88d6)) (q (w 0x18b6229868e8c37 0xe622c2c14f0b09 0x2c9c16c43998786 0x119e233889285b3) (w 0x2542053c46f014d 0x15f4316464b88de 0x11623880448c5b 0x1b9a347c05514d5)))) (q (q (q (w 0x26f41d983c5056e 0x207c5a687f88d2b 0x6fc0d746bf8e9e 0x1bee4ae8a748ddb) (w 0x121a347c00b0d1d 0xa543ef47fb888a 0x6460c887f48fbf 0x21ce40e83ef0e99)) (q (w 0x21e640d83ef0e95 0x1912449cb230c35 0x1604420437186e2 0x12cc00e8654914b) (w 0xdc61b683708967 0x18a32ac1db06a9 0x2bdc0f040638672 0x18641f589148673))) (q (q (w 0x2f605e822e9153 0x1082117c1370a5d 0x119a45bc31901f6 0x9a42744467885a) (w 0x22e61338261030a 0x232607a80eb0c9d 0x107a483c1a716f5 0xf4408b490d88a2)) (q (w 0x1bd44d7404d809a 0xf4602d8952822f 0x237201fc3a1007d 0x1bd63a6870d03de) (w 0xac415c83330da9 0x6aa46ec4cd06a6 0x1e4248ac2b706f2 0xc7453547918a42)))))) (q (q (q (q (q (w 0x24ee08a81289263 0x298a498c00b1261 0x16bc16649518272 0x1bfe11986fe859b) (w 0x2cea4a9c055023d 0x1104373497b8916 0x1944de83b3056e 0x1cfa373c007000a)) (q (w 0x27b43ee497f855a 0x265e00184710ebe 0x26e21ccc3990765 0xab439d49b18bce) (w 0x1d4a4e6c7ed0fd2 0xb5435049d7855a 0x1418b8a2913a6 0x286613f8224940b))) (q (q (w 0x20324f5c98713d5 0xbaa50ec82f08de 0x1d72175c17d08de 0x257c1f14a319596) (w 0x26921f1c3ef0542 0x261c4e2495f8116 0x132c4844a319462 0x19448f84869473)) (q (w 0x223c1c9871894bb 0x11041d94393853a 0x29ae03284230842 0x53c0e5866314d1) (w 0x14aa331c44514da 0x111453686630e12 0x233a085c0650216 0x11c439f452b81ee)))) (q (q (q (w 0xe661cc80648cc7 0x1c26238897f1011 0x1a6634c84a515d9 0xc5c34c82fb15d9) (w 0x15c451848cf95b6 0x244c324813704ce 0x2bbc46e497f8272 0xaae17a82ab122a)) (q (w 0x237625284a70a89 0x203c4088a190ebd 0x194091800308e2 0x28661f78002922b) (w 0xc3318915922a 0x20cc23788108cc7 0xc64549841c9463 0x29d60408a86883b))) (q (q (w 0x1a6c32d81550095 0x18ac21f83710c16 0x269c4ae899b0b8e 0x18ec31f84d30aee) (w 0x89447389410c72 0xfbc13f81fd111e 0x49439f875f13f2 0x25b420180650246)) (q (w 0x27d43f9880513fa 0x12e2388811091a 0x5563af846f0ec5 0x29ea246c9c30b45) (w 0x27542c945c78f42 0x1b3c3638643110a 0x13f412d85b68c17 0x1a6e0af89448cb7))))) (q (q (q (q (w 0x1f0a363c1fd1211 0x1f5438b87a7136e 0x1e8603281250fb6 0x48c5a683411281) (w 0xbac28848e780ca 0x290c3ee49b79462 0x60008abc9387 0x214c5a285110ed1)) (q (w 0x223c1b584748a23 0x1d7c387876d03fa 0x1924eac76f0ee6 0x84c05e47fb8ff6) (w 0x1e2c4188455017b 0xff421984d50fee 0x26dc2d2859307ea 0x18ec4ae827f05d6))) (q (q (w 0x24cc53e863d110a 0xeac53d45a59462 0x1a7c30f4933856e 0x187e03289a112da) (w 0x27e4156c1fd0559 0x194092804b0e7e 0x187a025c47113fa 0x1944d0869f1266)) (q (w 0x7f43844a8792da 0x15b4279879513fa 0x3f44cb8003041e 0x27e420d841f01b6) (w 0x4941d583cb0b16 0x121c30f83e90246 0x25b403289a10d3e 0x11c44084a87950e)))) (q (q (q (w 0x187c15b82a69537 0x26844b6869f090e 0x270c3af42a780ca 0xc238880f0f8e) (w 0x48c20f80db01fa 0x25b403284870786 0x270e1f7873e8c3f 0xa9c341861f0579)) (q (w 0x26844b6869f150e 0x51411742a780ca 0xd40ad85f8845f 0x132c0fe83fd08aa) (w 0x288436a8a491456 0x15dc2d3858b0a06 0x2574442892f0af2 0x9fc31d863d138a))) (q (q (w 0x1c7452e882314fa 0x24dc3c387f50ec2 0x48c2128031126a 0x19424381f3024a) (w 0x104c2c5825688ab 0x28cc288820f0ada 0x1da406683ef04fe 0x12a440c87d110a6)) (q (w 0x11543fd869f0946 0x194243812303e6 0x1b545244455854e 0x22142d38a2b0a06) (w 0x9fc31d863d12ba 0x48c3b0843314fa 0x24dc22a83e900ca 0x244451080311026))))))) (q (q (q (q (q (q (w 0x1419145118b16 0x292457782ab04ae 0xa7431e88851456 0xadc2be85b504d2) (w 0x2884288891f0802 0xfa415380650b16 0x1d82155c93708aa 0x1446032812313a2)) (q (w 0xd5455d808111ed 0x11541f485108bf3 0xc415588211026 0x1404352881c8c3f) (w 0x13a4493818502ba 0x27c03384c103de 0x17e41aa8353144e 0x205c3fa89350d6a))) (q (q (w 0x2a4c50744c18062 0xd46266832306a2 0x27dc033818909d1 0x50411e811f02c6) (w 0x2b400089650c02 0x99c1b68371041e 0x3d426981fd0a76 0x13dc4948a49013e)) (q (w 0x13041a88a7515de 0xa9c2c684ab1566 0x28fc40b87f50f0e 0x29b428183b7056e) (w 0x49438e81230ec2 0xaac41089410aea 0xa24142861902e6 0x266c2f48639127a)))) (q (q (q (w 0x18f444285970c7e 0xf2c2da8269053a 0x244448f80030802 0x24d403289370c3e) (w 0x62622a83e90062 0x296c2ec89eb1399 0xb6c01688cf041e 0xc1ab858b0eb2)) (q (w 0x107c06d80fd0236 0x62456e81250246 0x10041e583c3054e 0x170a155c45500ca) (w 0x244c0a380fd142a 0x1dec0a288f70286 0x2acc295841f0c92 0x115420083c3083a))) (q (q (w 0x624153869f0556 0x1a7c155858d00ca 0x1d62155c0650312 0xd5c118814705aa) (w 0x14a407e811b0522 0x14ac32c88a10b6a 0x2b744f983c30796 0x22dc0918401056e)) (q (w 0xa9c03282ab088a 0x10020c4c18908aa 0x62622a81890576 0xa9e407846f1061) (w 0x9a42ac84090175 0x61426380b10912 0x87436481d309ba 0x22444dd85ed041e))))) (q (q (q (q (w 0x22e40ab815902ba 0x249c49486390c76 0x19c08d89af03de 0xd5c5138a750606) (w 0x162c4f08757099a 0xac425582cf1566 0x1e1c409896d056a 0x24d451f88170fea)) (q (w 0x118c092871d0ec2 0x10940c480650246 0x27220acc0310006 0x1ad44388a2700ce) (w 0xc4092871d126a 0xa24130415d80ca 0x238c3ab820b01ea 0x30c17884df1252))) (q (q (w 0xc400188f107ba 0x15ea155c065024a 0x1af436d8869027e 0x28ac57c83bf06e2) (w 0xdb4442899b0b26 0x132c51c863d0c7e 0xaac52481fd111e 0x5741a884e714ea)) (q (w 0x564510858d0a9a 0x25b415884630b32 0x48c0c488170fea 0x19401881250e3a) (w 0x1444279803c827f 0x206c4f08ab9098e 0x249c4e488b902ae 0x289c033811b03de)))) (q (q (q (w 0x1d5c266835306ae 0x121c1f482fb05de 0xac4092871d027e 0xc409896d0566) (w 0xc449a818900ca 0x4fe0fe861c807b 0x5661b5827f0c39 0x48c03f808512fd)) (q (w 0x34a0aec065084a 0x34e2d385a104fe 0x8ba155c1fd1471 0x142c2d3422f8276) (w 0x205c411815b12ba 0x18ec4a287870fea 0x18d41f7887907ea 0x8a413487950542))) (q (q (w 0xa04130852d03d2 0x146c2df819d03ca 0x137c0f9842505be 0x3140c482b5151e) (w 0x67608e81191416 0x18343e4869b13c1 0x7bc4d7863d110a 0x15a4192819d13f6)) (q (w 0x282c08c89bd075e 0x27d409289f9018a 0xf40f9858b0a9a 0xad40328a8f0992) (w 0x55c45d419d8312 0x273c238802f0f8e 0x3dc07d811b0006 0x11c4001430381fa)))))) (q (q (q (q (q (w 0x249c1a8c8b916c2 0x273c04289fb03de 0x162c4de83af0ad2 0x15a41a8436d80ce) (w 0x27ec21181ef124e 0x19c1b6897300aa 0xbf40ce8303023e 0xad454784c905e2)) (q (w 0x7cc2c5812513f2 0x676032803d0312 0x7f43ff81591045 0x48c4fe804b13aa) (w 0x27d4032812513f2 0x180c0ce858c82b3 0x194212818902b2 0x1aec34d89fa82b3))) (q (q (w 0x18343e4800313c2 0x676150863d110a 0x7a40f781e513f5 0x7c17f84c9033a) (w 0x31406a87b90052 0x69450c879485fb 0xea181c51b09ee 0xee2a582ff0302)) (q (w 0xec0f784c90339 0x108c18189fb02e2 0xbf400383af05ba 0x6240628119023a) (w 0x19409289f9007a 0x19020b8c58b0a9a 0x26740ad80bb0bde 0x2024066827f14fa)))) (q (q (q (w 0x1f1c408875f0fba 0x11c400988050fe6 0x265c00189cf0262 0x48c06d80fd01f6) (w 0x7cc212812513f2 0x159421140fb80ca 0x27820adc31d0df2 0x2d8423887c91392)) (q (w 0x273c04289fb124e 0x3ec08f806702b6 0x162c2a6812513f2 0xfbc3ca40fb80ca) (w 0x1ecc2b6800309e6 0x88405b82350472 0x23426f8791001e 0xb7408f84230076))) (q (q (w 0x1c00580f7075e 0xad42c5817101f6 0x120401e81250312 0x3e0ac806503e6) (w 0x1c243ff8b4313c1 0x266c0fe854d0b16 0xee4fc888f0c7e 0x27f405bc065024a)) (q (w 0x208a007c00f01f7 0x1974069415b9536 0x174c2a5850303d2 0x280c17f417189b2) (w 0x1ee417e801f0ae2 0xa940be419d81aa 0x69413489fb138a 0x56c1338261030a))))) (q (q (q (q (w 0x474056819c82fb 0x476032812513f2 0x8c40e9818509d5 0x3f40ae822713f6) (w 0x25c20aec0670cc6 0x144c13184c31242 0x57400383a3034a 0x22140be811d12d6)) (q (w 0x223c31c863d1122 0x16340b889fd03fa 0x3c33180fd1262 0x109424081f302b2) (w 0x4944fc81230312 0x3e0ad803d00ca 0x12c0fe88e913c1 0xfa417d863113fa))) (q (q (w 0x27e415889f5090e 0x12e0ad8065024a 0x4763b084710ebd 0x107c27b856904cd) (w 0x172a0acc0fd0842 0x40668939042a 0x17c0de818d0e7e 0x1f7440484cf0ca2)) (q (w 0x11c43f987830f8e 0x169c21f81590006 0x15dc2bc850303d2 0xcfc2cb85450a96) (w 0xfa417d89fd1282 0x12c2c58487016e 0x27e40c482df0a9a 0x9fc007803d024a)))) (q (q (q (w 0x17a4442863b12ba 0x48c08e8a7d0c7a 0x232000c06502b6 0x297c025c0b5077a) (w 0x3f420f83b3000e 0x1b643318707063a 0x62415982b10002 0x3c01e8065024a)) (q (w 0x10845cc8abe8003 0xc07e8b5504ce 0xf8a007c065088a 0x1cfc0668aa3095e) (w 0x3c23887c71012 0x7a431e88850b2e 0x9a40e58999053a 0x15a453486590b62))) (q (q (w 0xac453d839d0aba 0x162c1f48065088a 0x2dc57789fc801f 0x3e15a82b1001e) (w 0x1f1c39f8aa30ffd 0x18fc4cd853b06d6 0x27f40ab81fd111e 0x140c28e84f3098e)) (q (w 0x1b6453687070b1a 0x27e415982b1001e 0xbec0328445024a 0x62400087fb05de) (w 0x101c2cb4001807a 0x18f44ae88850b4e 0x29f42bb85790c76 0x203a007c3ef1282)))))))) (q (q (q (q (q (q (w 0xa0acc82108e2 0x22143ac860d11c6 0xa744e2863d0ade 0x1c3a0aec1f3084a) (w 0x263c3ad876b1392 0xd4c209815d04fe 0xbc403380810116 0x2a3c3018a9d0992)) (q (w 0x11140928123056a 0x41ee803d00ca 0xebc0a1415d8312 0x46c29084230416) (w 0xb3c1788a8505b2 0x299c5828a750d6a 0x19409282b3062e 0x62400083dd007a))) (q (q (w 0x1f044e4885882e3 0x19c04587db0e5e 0x5c43018a9d02ba 0x111409280010312) (w 0x25820aec03d00ca 0x105c4d28759015a 0x1ad416883190826 0xf40c4808b0eae)) (q (w 0x2b643ac41718002 0xd5c209841705a2 0x401e818910e2 0x250c066800282fb) (w 0x19320c6c20f11c6 0x18dc095864f001e 0x15b41d784130bf2 0x17640be8087031a)))) (q (q (q (w 0x48c4e2856f02e2 0x5740f98425024a 0x42c584950b7a 0x1daa095c065007a) (w 0x9fc1a08761055a 0x1f5a0b8c0650246 0x1f143bc875b001e 0x1094091812b0f92)) (q (w 0x3e0ae806503e6 0x48c13f81710e1d 0x4ea095c065024a 0x29d455d811b171a) (w 0xac418b8b050d56 0x5c601e80010312 0x7cc2c5812b001d 0x194222815d02e2))) (q (q (w 0x7f44eb400f807a 0x208c397885910c6 0x162c092815d001e 0x3e01e8065088a) (w 0x443bd89c90c8d 0x46c20f83af0b9e 0xbbc4378067010e 0x162c00788b7090e)) (q (w 0xf40c482b50566 0x3e03281250002 0x178c28288730b29 0xe3c3f840d381a6) (w 0x21943e080cd076a 0x48c3ed88230ee6 0x221435f80d300ca 0xa8431d863d12ba))))) (q (q (q (q (w 0x180c20b80670bb2 0x299c3ab835306ae 0x48c0008189059e 0xf42228425024a) (w 0x3c2c6806503e6 0x1cdc37a873a81a7 0x251431c80cd1122 0x176400187a10542)) (q (w 0x107c4cc86f70216 0x131c0ab813502da 0x124417d8065024a 0x46c040808700ce) (w 0xad415982ef10de 0xbbc53387570b1a 0x62400780d3090e 0x60328001007a))) (q (q (w 0x1f1a007c27f0919 0x1f7201ec7c908e2 0xc23880cd076a 0x5243db4081807a) (w 0xaaa069c5bf0362 0x2085c00106b6 0x11d4447412b8dfa 0x576000835b03fa)) (q (w 0x2cc40ae810b10a9 0x41ad81fd1212 0x18b44a388d882db 0x194000838306ee) (w 0x5f60718a4282e3 0x5020c4c10b0e49 0x2f63228269017a 0x1414091800f0ec1)))) (q (q (q (w 0x25b41c18a491222 0xc440e800100ca 0x223a0c6c03112ee 0x132c29b86cf0c86) (w 0xd6c4888505031a 0x1c741c18a49103a 0xc4032896d070a 0x2f404b418d8002)) (q (w 0x14ec28185090a0e 0x24244cd84d309aa 0x7f43b0863b0c7e 0x28fc2b78123111e) (w 0x18b448f88210cb2 0x1c7446c83b7031a 0x1fd440b881d1492 0xd6c49b89350f0e))) (q (q (w 0xe141c183770062 0x4032896d06fa 0x6360d186ee817b 0x676396815d10b9) (w 0x18ac13881fd0e31 0x1ba44ae899b0b46 0xd6c2b885950dc6 0x4fa0dec5050002)) (q (w 0x212c15e413f84fe 0x29ac33289ce83a7 0x198c07e852b0dce 0x16b405e812b1266) (w 0x7ce00089a100ca 0x29ac11389e7139d 0x20407e82850dce 0x29a4091811d0e26)))))) (q (q (q (q (q (w 0x7cc2e3852b121e 0x1942d6893302b2 0x268409580bd0002 0x4940ae89f883e7) (w 0x7cc4fe89f500ca 0x25042c58878842b 0x16c42db856f04d2 0x266c29d85031162)) (q (w 0x223c08581fd0c7e 0xd6c09289f91612 0x56c03281f313fa 0x7ce0958001042a) (w 0x83c1d5856f0131 0x9fc51988e71282 0x1dbc3a780cd07de 0x1f5c40f80bd0246))) (q (q (w 0xddc1be838303a6 0xcf40008065130a 0x3f43f6421583e6 0xf1c1ea88a1042e) (w 0x5c432c88610ade 0x212c3eb81d3042a 0xddc09580bd103e 0x1940f9837d0706)) (q (w 0x28543f541d38002 0x7cc1c2819d037a 0xc0e9800100ca 0x132c2c58726842b) (w 0xd6c282815d0a6e 0x162c0b6415d8002 0x18fc4cd815d0e52 0x7cc1c281230726)))) (q (q (q (w 0x5760e9800100ca 0x85414a8a150339 0x403281f3070a 0x1f5210ac00303a6) (w 0x8540ce8635037a 0x403281f3070a 0x21920aec15d03a6 0x5b44a182170b16)) (q (w 0xe1439781d303fa 0x7cc00080650fe2 0x5743ed8003019a 0x21120aec15d0ea6) (w 0xeac2c582bd0312 0x60c5ba85d882db 0xd6c26482f71212 0x5b43c441898002))) (q (q (w 0x297c06a83250312 0x10841a6834b023e 0x22dc0ae80fd083e 0xe0c1bb812b017a) (w 0x1940f9837d070a 0x2d4a0aec1d30002 0x1ce43a8873b07ae 0x24f444287f90b2a)) (q (w 0xe4c00186390c7a 0xf1c450812301fa 0x196446c81710ade 0xdf40e9815d128e) (w 0x7cc1bb8383070a 0x2f400080650256 0x5765058952817b 0x27f42d683ab07a5))))) (q (w 0x40328485016e 0x17a406b80b91342 0x29f4287863d0ade 0x4741f7803d019a) (w 0x11c43ee815b0b1e 0x1c4c095896d0006 0x5bc915007b 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1704031),(1,1523798),(4,1026919682631073927),(6,1026919682631073931),(7,68727262248989),(8,657604719695413264),(10,2158003674857811199545077173846992892750257682380247670798),(11,9003105606939358675099),(13,1085492868750647441),(24,14630510679),(25,436900847009005597),(27,16617053857904989653505839888341221385),(28,1139543212648267957),(29,1094487968813293663),(30,1135040710586089567),(31,111829881547431942942285874),(32,9335137998564903846064),(33,11677712430),(34,3813882065134531181969828853543102339344777250),(36,1085497268072161425),(37,39050352474696093418911725460313424006),(38,606657118029074885454175879307),(39,76473487395749536770457772),(40,792729753094414482),(41,96768768655499),(46,13873626950668336824372),(49,941338093692231818),(50,1835103),(52,129207784546474),(59,12618090910408166268950),(64,7600896291127320354841),(72,62128917299288),(74,96216797290539),(75,9335115476167445512380),(76,1099011915446370482),(83,64640729236572871077548868048787881999),(85,103366643605651),(88,103366643761299),(91,1135020368278052889),(93,3166841946425577600608726120151796729356886022),(94,1917023),(95,8892380107599735521449),(97,1139543212648169648),(104,12618090910408166268998),(105,70729503089362892556976266),(110,13651153627726515724338),(111,1135026959375073334),(114,851283145185796150),(125,133606770589791),(133,62129319960593),(134,990912328102273181),(139,6308618257),(142,113260167421980),(149,1810527),(154,91819019944070),(155,94018043199622),(156,98416089710726),(157,124804368777350),(159,37783101309053563100700689),(160,14905419600110310195234),(161,92918531571846),(162,95117554827398),(163,99515601338502),(170,981897978934190108),(172,133054732320863),(173,138552290541663),(174,13624361099),(177,10847144907794660253702),(183,126455112851590),(188,15975348768584749072392),(189,623994626214584604382704558251),(190,517963988886544413),(195,932341891634348167),(198,8486344543253510054022),(200,188022797131798),(202,1008859098928046103),(203,1040445325188653191),(204,21475172369),(213,76473450457222096153608392),(214,1053944579064430763),(215,1053937981860438154),(216,1053944578930204810),(217,2515266397298923014271456770277404),(218,9335137998015349260457),(221,517249969260297448407461202620828797698114),(224,103915594293390),(226,8744810635517526139046),(234,927827293534535741),(255,2271877479334687806636249575604240),(257,120409074057386),(264,108202661326189092844003375),(269,2312442300355490579888528234397714),(273,9003105586046356021395),(274,68727194976316),(275,133052988022930),(279,9298240006262598221958),(283,15033180252),(290,185),(291,130307833077937),(294,981853444485333021),(298,423370803921633306),(299,1035942277397692616),(300,62129319952472),(302,932341341542989959),(313,1080977169931051089),(320,1026919682631098536),(326,1139544312226742453),(329,138551150198940),(332,8633923006042299809964),(333,1089970077414260850),(338,355817359065563153),(339,1089990970416447583),(340,1139543211641364653),(343,14794739153262386675778),(353,232760536037143348928926007322),(355,103375480398456633684475911),(356,130305953980587),(357,12027664488512367419398),(358,76473450448211049077776560),(364,72846340956976084891861126),(369,9335137992516986142927),(372,481935193277063182),(373,9298249004120030486623),(377,1035951066040360999),(378,9335137988668561154249),(379,131957033410728),(380,124528694319546960622256176),(386,206715971444761),(388,8892357587952868196564),(391,9298140877039728304144),(392,1058469622188712090),(397,1085496717980590253),(403,1630361895557636173),(405,810742502202146832),(411,9298244509318241452204),(412,8633913992795529773222),(431,423388948615282714),(434,4612122917624927969328),(442,86322065752118),(445,1026937277300465809),(453,1026944424327389329),(454,981883686357368922),(456,96768768532615),(460,73148867474213226526408799),(463,4612122919274195320861),(466,5973401654),(467,12470404365078758055954),(468,12470512453668838203410),(472,121510196109458),(474,517946396431851542),(478,1058448728716075162),(484,120411087610010),(486,1089973925906169995),(488,114363102224523),(492,1884275),(494,132505044328583),(511,1067478470241165512),(522,7584071727),(524,1058448728715903115),(538,123315045737123898500644930),(539,206715166138455),(541,13208332681419566997542),(548,9335147000265996673211),(549,1026942225773822109),(551,9731227676),(556,436900297252978704),(559,1139544862318485692),(562,8412728729038447321295),(563,34760196392146838866862102),(564,12618009843415447429145),(565,193520556695625),(566,1022601344229814078840305811543),(569,1080977166776909916),(575,231450889044006),(582,68727262249020),(583,194621209395299),(584,16242262243),(585,76171292834334579537576138),(586,15705358563),(587,1085491220020134095),(588,9335115471769533120691),(601,487301631484064890391735115939970007236679),(602,6973711527561804357718),(614,8634058125577939419334),(615,259998541189180248672323338274),(619,13282160193960348811304),(624,131957033582760),(625,128108541313192),(626,657601420891725911),(629,120409141239978),(634,71032878431577794735104200),(646,1080962878159519856),(649,76171182131347188388020378),(650,10884029392041627942946),(651,2271889873848535090615370251567138),(652,500916249433730844048614312445708524388418),(653,1035924132972388494),(658,594245071879327059109264850984),(663,9298240006267967209642),(665,436900847075950617),(666,14315123789751940145186),(668,1026919682966642856),(670,1049464069583937707),(683,1878064824006098994),(688,21475319861),(689,16443482301),(697,108203104088588605979025455),(704,138546787393625),(706,1139543762806472877),(707,9298240006267967250602),(708,109412615340170),(711,1286239),(712,102261091672122),(717,51681006321693),(718,9298244509318174605513),(722,5111766448993292807410104509112345),(726,1085492869623087313),(732,120410617757883),(733,3539038),(734,14698537099),(735,8633913992245169733770),(736,103366643761309),(737,837768498281513018),(738,14315123789751604543522),(740,14942159955973048975366),(742,15089887040847405711394),(744,8633918497494601515146),(745,1085497268072218825),(746,102816485294234),(747,3547451),(748,131953073455153),(749,8265123232005697019962),(750,3481873),(751,8892398110452433166478),(752,3547409),(754,5771591696),(755,1445688469694529562),(757,3547417),(758,3416349),(760,3547421),(761,1103511116020621519),(762,8670987639219748421766),(763,8855328947281171587153),(765,98967590600758),(766,120960977100942),(767,3186983),(770,3187015),(771,12322906976431257542726),(773,202876875669608),(775,8892389116998885998797),(776,131951059410991),(777,3481903),(778,3547439),(779,1585329197751697487),(780,98967590600790),(781,1085497268004847784),(784,113810661916807),(787,3547447),(788,1062963873080803382),(791,3449191),(792,9298244509318241714380),(793,6980091992),(794,729142),(801,3547457),(802,14942313105852063088706),(803,1035908187906162790),(804,1089951383434608754),(805,12765628834750780792858),(806,1080944184179867760),(808,15052993570294320398402),(809,1053922586415644778),(810,7674777890848593273003),(811,3187027),(812,9335151511563212128460),(813,76473266012298258220015771),(820,644068078464188462),(821,100949254004974105169363023),(823,1139543762806735053),(824,1139531114798727325),(825,3514715),(827,8670983144970466771151),(829,1612350795918622790),(831,3383643),(832,3416411),(835,1058466323049701515),(837,12802463769505168965646),(839,8929210522808490254475),(840,1058449279075868826),(841,1585390228767113270),(842,73148646149313139567640714),(843,114363102445713),(844,76171219020333936612565192),(847,1026944424931451080),(848,16242229475),(849,8707655880860848537617),(851,68725987041368),(853,76171182131347190535807180),(856,32989308600346),(857,8892380109248801398926),(858,114363102478511),(859,623994626214575619725585907912),(861,1058448728514674830),(864,8412526042313250930856),(866,12618090910408098652182),(867,62129386946577),(868,1026919683100868776),(869,15089999657227509891106),(870,21475319837),(872,2842718),(873,1139544312226996437),(874,8892393619499203035336),(876,1089992070801293514),(879,481935743771099215),(882,1085489020191482032),(885,1139539913106604205),(886,1053939631262097546),(887,1035924132972314758),(889,51680737902614),(891,1053958323832209555),(892,129207784038539),(893,15385147570656690135132),(895,139102986346675),(896,4280068011299847987225),(897,8707921672962785788108),(898,34759975017706604842237978),(899,73148646153823889913397452),(901,770096),(905,13825204248),(906,120960977551507),(922,80273610948632),(939,114363102445743),(940,1099006967375610034),(954,70730204160225930346872970),(955,601701730873113600380110192774),(957,80273610948662),(959,8707709930654252056605),(960,846779546095444138),(962,927821796849270862),(966,981864992377716826),(970,132506990542936),(972,792695114384089142),(974,120960977158227),(978,1135006073687965820),(980,626470808782878213465190285513),(981,846779546095444141),(982,102814740168758),(984,8670987648019868237962),(985,1094478076094660755),(986,62129319903279),(987,13356040359),(988,13355901074),(989,128108541042822),(990,70729097265498520043225243),(1007,12482977850),(1020,206715971362841),(1075,21475860539),(1077,1040428282691272873),(1078,1089974476467503274),(1080,113813011112078),(1082,3383655),(1083,2941249),(1085,1035951067181686880),(1086,6308724784),(1087,131948912320601),(1088,131956428636249),(1089,1085497266528559277),(1090,3449209),(1091,3088705),(1092,7785480240),(1093,1085496718383251629),(1094,423386197420032025),(1095,21475762193),(1097,76171219020333934464827560),(1098,3088737),(1099,4169428084752600211473),(1100,522470889397878864),(1101,29058629680),(1102,3383390),(1103,1914089222441615402),(1104,9335079442422691332250),(1105,7785398360),(1106,138553498501209),(1107,53332622901328),(1108,1008905284121591897),(1109,3383611),(1110,3481959),(1111,1139543212648243401),(1112,1139543762471190740),(1113,579425459663903088503338655944),(1114,27649802344),(1115,120960977592459),(1118,1835097),(1119,1058466873409683663),(1120,3473502),(1121,1139544312227045589),(1122,11142297321521979711530),(1123,15033114711),(1124,842258351731556380),(1125,8855419025868775497821),(1126,3506270),(1128,1080949679992578107),(1129,8634058125027579388042),(1130,113811266068646),(1131,68725785452592),(1132,1026944424327389391),(1133,563013181447208989),(1134,16175112400),(1135,794713),(1136,1135011021960085660),(1137,1094477525801844870),(1138,175930249535536),(1140,4612194984016065790000),(1141,1085496714558021771),(1142,113813011087535),(1143,68723436503066),(1144,1139543212648366288),(1145,7490080713748104462364),(1146,1139543212648317130),(1147,80273610948694),(1148,78620316319790),(1149,9297816617319285096494),(1150,3514721),(1151,2892097),(1152,3481935),(1153,3514703),(1154,3449143),(1155,1058470171944280203),(1156,62129386946608),(1157,2892123),(1158,1139531116342124698),(1159,134706416476306),(1160,138553095848031),(1163,2028448957264014187371642338213922),(1164,1085491219147604166),(1165,9335079445721964486863),(1166,3440734),(1167,1139536065151606984),(1168,1135011021960126620),(1169,9335142475223274987690),(1170,1139543762470928564),(1173,1139536064883155144),(1174,136128400889713847613745612530154444308486),(1175,138554706403414),(1181,123160134918288),(1182,3383607),(1183,119860592631832),(1184,7785349180),(1187,16980418780),(1188,3449175),(1189,3383639),(1190,3088727),(1191,1062978719844114637),(1192,626468388938715869480406302854),(1194,9335079442422691348680),(1195,6510288950),(1196,15033114678),(1197,53332622934096),(1198,3416445),(1199,932341339932147846),(1200,113811198787734),(1201,113811266068650),(1203,16980418748),(1204,3579091739248066789424),(1205,120409073827982),(1206,14631419999),(1207,102814740168794),(1208,1058448728581857446),(1210,102816082477195),(1212,129207784136843),(1213,109412029908202684592807978),(1214,98416425255046),(1216,3383631),(1217,8412701700842472407194),(1219,138548934582331),(1220,68725785362461),(1221,1035930179346415677),(1222,1089973374874959933),(1224,8412701699742960402574),(1225,102816149790859),(1226,932347939015483531),(1228,132505715417264),(1229,3481969),(1231,1135030266030686301),(1232,15369617503),(1233,4612194984014522048529),(1235,3383659),(1236,1139539913106481325),(1237,1040445877024571527),(1238,2621629),(1239,21475221521),(1240,2213875027614258929690),(1241,842264949875204151),(1242,3449203),(1243,76171255841751288269963293),(1244,175925820260381),(1245,3383667),(1246,8634062630277010899082),(1247,84672194396294),(1248,770200208474726534),(1249,113255671062606),(1250,68727262117948),(1251,68727262117917),(1253,563013732344332348),(1257,8670987639222433071242),(1260,8929287095548503801968),(1261,15637995688),(1262,1135037413930401964),(1263,15503081558),(1264,7651246166),(1265,522470889397911640),(1266,120960977617083),(1268,3375164),(1270,32438948700186),(1271,517946946456313882),(1272,1085492868750647503),(1273,139104060383445),(1275,14351864145614343323654),(1276,113259362115600),(1277,113261375381550),(1278,131955220676703),(1279,986399381686542483),(1280,1396179110363324454),(1282,599234011486632664189098901639),(1283,1035875196986581031),(1284,1035941727305842822),(1285,1237131),(1286,842269349196808334),(1287,10335928459),(1288,936862532081139847),(1289,29059686448),(1291,1666400589322010674),(1293,13208332681418425950255),(1294,1080983771161690207),(1295,1711436585595797564),(1297,15235178663),(1298,1396200556410101798),(1300,1058466322848465038),(1301,206715770167384),(1302,1139543212648317098),(1303,8892375604000980631728),(1304,1135026966690234463),(1306,76473265962754263198695580),(1307,1058448728581857422),(1309,76473450479738995181469900),(1310,139102985633880),(1312,1139544862318485724),(1313,517946396431851546),(1314,26391433527310),(1315,1035858154019414040),(1316,131956025983071),(1317,990912328639144083),(1318,3481963),(1319,14161207430),(1320,139104060407989),(1321,130303873360014),(1322,1139531663749259406),(1323,96218677321870),(1324,120960977551547),(1327,120410684416142),(1328,3416427),(1329,76473192009122789901680778),(1330,1139539913039519898),(1332,1139544861244612796),(1334,1139543762471190745),(1335,68727195025496),(1336,53332622934104),(1337,133055739748498),(1339,6936466715207572832285),(1340,122105197364106410166902818),(1342,21475860509),(1343,120409141239986),(1344,1139543212648366256),(1345,8670992143371883397274),(1346,132506990485703),(1348,132506990485680),(1349,132502963167313),(1350,1693529397926690904),(1351,76171219020335037466517712),(1352,134702725243050),(1354,2908499),(1355,76473524235186243397812378),(1356,13577312604388730871887),(1359,76473450488742895968469198),(1360,2621617),(1362,3407966),(1364,797232803033186448),(1365,508960090515767375),(1366,916177787583101432530488442964),(1367,128108541304966),(1368,113809789468811),(1369,127007553347719),(1370,3514711),(1371,1058466873409495179),(1376,986391685037965469),(1378,132506990739537),(1379,8929066403223441719442),(1380,1089973925570625682),(1383,76473450479742294387597524),(1384,9335151511563211866284),(1385,130306826453197),(1386,827014676003563426205791600654),(1387,1139544862318100653),(1388,806229005225246854),(1393,1040445877025063113),(1394,71032730812578761746538634),(1395,1612345298024587305),(1396,11437508310083813433366),(1397,1053969871657287846),(1398,9298244509318241714379),(1399,9335137998015148269772),(1400,1094477525197996179),(1401,13355924648406880313355),(1402,120406858768467),(1408,990912328639144093),(1410,1058466322915647630),(1413,599233709292125306170753269963),(1414,120407731691654),(1415,128104850071694),(1416,8634058125027780444298),(1417,103366643851411),(1418,6936818041062713122950),(1419,76473265944722270892425372),(1420,13208386729564038815782),(1421,8670996655768945770638),(1422,9298086833846011830353),(1423,130305752514731),(1424,1860114746121437222),(1427,16175112368),(1428,579425459663898580501503492230),(1429,579425459663898567307363958918),(1430,8486434613047034208390),(1431,792729752087707787),(1432,1135033558256984169),(1433,8265069165717538734161),(1434,936862533691826311),(1435,564555066033151200969620537478),(1436,103372086810108639601950742),(1438,1058449279075877039),(1440,13651113095330339184727),(1443,9298248983227028275317),(1444,124806650757288),(1445,8929151952371149840465),(1447,13208386732862775025734),(1448,8080516174183870578843),(1449,1396179110363324438),(1450,1139513522210095258),(1451,98967590600728),(1452,175930249445405),(1453,1053941280395296874),(1455,927840490828922958),(1458,67707889381477186628796509),(1459,70729023428980979902242951),(1461,1035926881885814886),(1462,96218677297287),(1464,1360181098931675174),(1465,777516413555760094553181634604),(1466,792729753027199111),(1467,70730646931628243079741582),(1468,8744598960837414461610),(1471,10847144907794660253719),(1472,1693492014597603414),(1474,1139514622124294230),(1475,4612194984015730294826),(1476,1058466873409659027),(1479,7637740256724490698838),(1481,1058466322915647623),(1482,788210208736362582),(1483,1085497267669303441),(1484,1085466478122491990)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2538708 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26ec06d879d142d 0xa74398863913da 0x85c03282710246 0x1d4c39d87510e72) (w 0x4ac4b6803d016e 0xe2c01d89fc807b 0x107c4d083ab0b5a 0x1944b680fd0256)) (q (w 0x2ab201dc03d0002 0xe2433687030912 0x28743fb82af1376 0x1694219832d0c72) (w 0xfd41fe8503093e 0x26dc00789c714fa 0x4032812302aa 0xa9c5188031017a))) (q (q (w 0x3e01d893f05d6 0x6140d282a513f5 0x1ffc50b820f04ce 0x250431c83ef1376) (w 0x4744fc827f14fa 0x2f40328123024a 0x1c4c0ad81590ae2 0x3f4095841f073a)) (q (w 0x3e01e803b001e 0x128c27a83ab0ced 0xc418b86ab0926 0xe0c1bb80bd0006) (w 0x4032800f06fa 0xf6043811e8077 0x28a205bc0310005 0x1c54117808705aa)))) (q (q (q (w 0x128c350869f116e 0xec05b83170d56 0xdf41c18377017a 0xee0008065001e) (w 0x278438e810b103d 0x403283850706 0x2de018800f0a9a 0x2e60d28587146d)) (q (w 0x1c743b081fd11b5 0x208440989111492 0x3c1c283830246 0x2dc018800100ca) (w 0x1aac2518982816f 0xec05b80fd062e 0x3c1bb838306fa 0x3e05e800100ca))) (q (q (w 0x4520857d0b59 0x3c05e8445128e 0xee4b680fb00ca 0x2f44878a410731) (w 0x3c032896d088a 0x1c02585fc816f 0x3f455b841f016e 0x48c092811d0102)) (q (w 0x1944b68445017a 0xec3898159001e 0x132c30585368077 0x247c46189e10a06) (w 0x153440c8a4911b2 0xdf41c1800f06b6 0xc400080650076 0x2f432d800e8097))))) (q (q (q (q (w 0x154c20280ba8103 0x2040a184890026 0x1e1c06d80f901ea 0x12c41088170fea) (w 0x18e44dd81230ec2 0x9a42b7863b0bda 0x26a42c186190b6e 0x140c2d884d50006)) (q (w 0x223c31f899b0a76 0x1d0448488d9017a 0x1c740fe835b1026 0x247c1c18a49070a) (w 0xdf400780311032 0x20603280010076 0x43c02f8061122d 0x155420484050426))) (q (q (w 0x205c3fa87870aa6 0x1d841db804b1042 0x17b431c89bb0246 0x16dc134856f0c76) (w 0x140c2d884d509a6 0x223c31f899b0a76 0x204c3e4890911b2 0xe1438e81fd06b6)) (q (w 0x206448f83831492 0xec1be800f0062 0x131a02fc0650002 0xd341a5811f1366) (w 0x20402f848909f6 0x266c29d85030b1a 0x7f4484863f0992 0x1f24025835b111e)))) (q (q (q (w 0xe1438e83831492 0x19405e803b0002 0x2812018c0310006 0x51c016820d03ca) (w 0x46c1488a290296 0x23642f983ab14d2 0x1bac45b894701fa 0x163c38a84210836)) (q (w 0xe140188317088a 0x2f4007803b0706 0x2274000c0650002 0xc600088d6801f) (w 0xb0a01dc0010da1 0x12e00080e304ea 0x256a02fc3350dc9 0x1a0432540618002))) (q (q (w 0x20613789e880cb 0x29c205bc51d1511 0x75440840bd8002 0x42e1b5813e81f7) (w 0x98410f819b0d91 0x8145ba410f84c6 0x4ae0d18136823b 0x1e020a1c48913a5)) (q (w 0x55614e81e904d2 0x1f5a0acc1e916e1 0x24720adc85702be 0x4385416d8002) (w 0x5560aa82a082e3 0x1a320c4c00108e5 0x41af419d801e 0xc1c345840a837b)))))) (q (q (q (q (q (w 0x44f141d38002 0x7ce00083de83ab 0x11e2109c00108f9 0x420742158002) (w 0x8be000840c8443 0x11ea11ac0010815 0x423b42398002 0xa5600083e484eb)) (q (w 0xf82153c00107cd 0x420842ab8002 0xace0008344855b 0xd0a15ac001068d) (w 0x41a442dd8002 0xbbe000898885d7 0x29ba17ec00112d1 0x437943038002))) (q (q (w 0xc76000888c8633 0x16ea192c0011145 0x4552432d8002 0xd0600088cc867f) (w 0x1c021a1c0011181 0x412a43458002 0xd1e000853284ab 0x229a021c0010085)) (q (w 0x41cf43498002 0xd7e000889886a3 0x166a1b6c001112d 0x456a43718002) (w 0xb0e00082c286ef 0x21f21bec001170d 0x4019438b8002 0xe3e00084148067)))) (q (q (q (w 0x18ca12cc00104b1 0x40c843938002 0x45e00081168323 0x2421ccc0011555) (w 0x451e40918002 0x95c19988b28003 0x10a1cfc3830a92 0x2ad414a43a383c6)) (q (w 0xede25185ac8767 0xbaa025c4330095 0x38c161408f811e 0x78c012816e8587) (w 0xfcc1fc8650877f 0xf4e47f82128787 0x8e21eac3fb0ea1 0x220a1ebc35d0852))) (q (q (w 0xf4c4d743df8a52 0xfac0ce827487a7 0xf8607c841884eb 0x2cba1f1c95d067d) (w 0x190c19643e58016 0xfce0c286b087cf 0xe2a1fac1a514ad 0x242c11043f983d2)) (q (w 0x3fc05789bc87fb 0x101e4a687f8880b 0xd5a204c6c50ae2 0x1484289440b8906) (w 0xe840de440d89fa 0x183c26d81aa837b 0xe2615882b70712 0xab205fc0bf159d))))) (q (q (q (q (w 0xcc418f440f8742 0x843db82fe8823 0x2459b441382de 0x19540d7400d801a) (w 0xf460df83d10646 0x6c400280831659 0xefc0f041ad835a 0x105612f87ec877f)) (q (w 0x133220cc1e70085 0x19cc325441b85e2 0x10fe22b866e883b 0x121c2d485d3123d) (w 0x7d60fa85cc88ab 0x111448f84830f51 0x8be1d0822e88c7 0x1d92237c8ff0471))) (q (q (w 0xa72238c7e30d9a 0x282c558447387ce 0x11de28e809688eb 0x11e627d832f0e05) (w 0x1eaa040c00f0101 0x2a7c2d8447b8402 0x12160d2815488fb 0x5c2249c18309c1)) (q (w 0x155c19f44c183fa 0x1356480834289a7 0x186226ec1fd0715 0x78443584bb1116) (w 0xd0a25dc1a51732 0x10ac10a44e1913e 0x12d614384b489d3 0xb5a27ac4db0a95)))) (q (q (q (w 0x29341a14027804e 0x1236282848c85af 0x7260e581c91679 0xcb20e5c8ad0685) (w 0x45c38e44fb8c4e 0x142605a82268a0f 0x86a285c38f0f5d 0x904115850f8146)) (q (w 0x190c313829d047a 0x5c419681fb03ee 0x86e115821a8a23 0x9243c388170a21) (w 0x11fa288c0030f92 0x7ec0d9816d0456 0x18e414e82a1036e 0x1e1c40b8105001e))) (q (q (w 0x882082c5990492 0x204c18681b3885a 0x49407e85c9102a 0x1e1c00187410196) (w 0x98406d87c90fea 0x8f4120820f0432 0x5b419f89050d02 0x7f440e81410e3a)) (q (w 0x9a40db827703f6 0x18e414e82a1090a 0x4143b08787102e 0xc3e4850b0a22) (w 0x7f42f240cb801e 0x3c31c817114fa 0x223a065c0cb1046 0x1e40f241058c72))))))) (q (q (q (q (q (q (w 0x7a406581570a16 0x3c082871d02e2 0x152c1a784c68197 0x2e6426d816703ca) (w 0x68c12f41058c32 0x5ac11e88f7041e 0x9745c7414182ae 0x2a442d9430d83ce)) (q (w 0x694516434f850a 0xd24545839288ff 0x142e40a88bd090b 0x8742c180c10475) (w 0x27c42948105050a 0x12fc47b854b0a8e 0x3064ca881902d6 0x41447b82851625))) (q (q (w 0x7840f2819b0112 0x207c4ca82450182 0x5c40f480030196 0x114c26c8a2e8183) (w 0x160c1844105923e 0x41400085b507d2 0x3c31c829d04d2 0x5de0bb85168477)) (q (w 0x153c3228a790479 0x140c03084ed06ba 0x15bc2da85b3084a 0x5dc1c9859307e2) (w 0x8a411d881508d6 0x20643fa8787102e 0x1a3425581e9103e 0x293419686270dc2)))) (q (q (q (w 0xa740db82690686 0x9a11dc00f0c72 0x13d40f284c705da 0x1862013c4db02ce) (w 0x6140cd80270476 0x1ffc007863902aa 0x207441087c90182 0xc065881f08fe)) (q (w 0x102060c17103d2 0x9a40c284ed0a06 0x18e4526829d02aa 0x206c245800f0686) (w 0x20640b881e90182 0x207c23f881d1042 0x272a060c0030196 0x132429f878104d2))) (q (q (w 0x140c065881f0006 0x2cc20b8a4a8477 0x8c447b831f077a 0x1e0401286f9069a) (w 0x14042a08a3712e2 0x2ce0d284fd00d2 0x504079830d15c9 0x1a44058876112f2)) (q (w 0x25742d1826904fe 0xa8431c863b127a 0x13f428187c903d2 0x152a0a0c003034a) (w 0x21ac30c823b0166 0xc6c0d284fd0282 0x2ce065881f0006 0x5062a38b79066d))))) (q (q (q (q (w 0x55211dc1e902e1 0x5042648593110e 0x32c40f80030476 0x22d20aac8230166) (w 0xbb62648245801e 0x66c11d830d866e 0xc49780b302aa 0x30441180cb103e)) (q (w 0x6940cd830c8167 0x306065881f0006 0x932059c0b30b19 0x1d841de89c516a2) (w 0x1e0413484b50462 0x52c411892f0476 0x32c40f86a10976 0xc0598491034a))) (q (q (w 0x55428e834e82ab 0x124435084bb034a 0x32c40f80030166 0x36c21882208167) (w 0xee413383a70c8a 0x15542a9820f0432 0x135c35486ad0cae 0x205c2ca859305ce)) (q (w 0x20520aac3010fea 0x290421282390906 0x221447e81550ade 0x18f4320867f1376) (w 0x1d841ad829f0c72 0x9a414588f103d2 0x21b40b984db036a 0x1f241a789230c32)))) (q (q (q (w 0x1a8425584891042 0x124428e800309fe 0x2da0aac0cb103e 0x86604b801b0416) (w 0x15140f484c91111 0x206410c82318a92 0x16cc2db83cf0ade 0x866065881f0a3a)) (q (w 0x12440a5851d1249 0x29042f98812849b 0x205411c8425085a 0x1ffc47e838313e2) (w 0xa7c15287610c82 0xd6c12682690516 0x136c10488f10e3a 0x7a435084911032))) (q (q (w 0x18641428218849b 0x9340da42198006 0x207c05987af0432 0x6840c286a10196) (w 0x556248800302aa 0x2054126c8bd06bd 0x141a14fc155125e 0x207c1ad829f072a)) (q (w 0xa7e05987af0196 0xbb4152c23b0a95 0x32c40f892f053e 0xe5445e415582aa) (w 0x20541a480cb103e 0xd6c065881f072a 0xa7e05987af0a0e 0x912176c4c91701)))))) (q (q (q (q (q (w 0xa9440f4245925e 0x16ca152c29f0196 0x8c42b7892f170a 0x16d4082850a861b) (w 0x14a430c82850b06 0xc3429f82451032 0x136c264829f0006 0x416065881f054a)) (q (w 0xaf418685270489 0xc26d84d9020a 0xa7c065881f1032 0x15ca082c2a50992) (w 0x72e410881d0396 0xbb406181591459 0x3c19686e10c2a 0x41440d815f0396))) (q (q (w 0x1f2414f82a50992 0x2cc3d780cb103e 0x88c5ca40b382aa 0x22f41af81058ade) (w 0xec404c4155902a 0x88c0a5821f021e 0x72e18384e082b3 0x29a440a836902a9)) (q (w 0x1c743ff81cb1026 0x23dc5ba80750112 0x2e643c081850346 0x147440e81590c32) (w 0x16d42d982230a06 0xd6c12640759032 0x137c184854b102a 0x149c2d482bd1332)))) (q (q (q (w 0x2e642be856f1032 0x18645cc80410afe 0x2cc40c80750afe 0x106065881f0006) (w 0x10403ac26908e5 0x8e418280148083 0x2054035846b03de 0x177447e87ff0e3a)) (q (w 0x6c2d68981110a 0x18fc320835b13e2 0x1d8411886390c7a 0x9a414585ab053a) (w 0x15bc40c87f5102e 0x205423789ae802b 0xd6c00d85ad0e3a 0x20642db8231084a))) (q (q (w 0x7a400d854a82ab 0xf9c4d782a10e3a 0x149c0acc2bd09be 0x15bc2be801502aa) (w 0x2cc065881f1032 0x5cc02087af0006 0xcec40c8158802b 0x5663d785b30b6a)) (q (w 0x7a411e84f5140d 0x1840b8862706b6 0x205404c820f065a 0x10940ac8453078a) (w 0x1ebc2d9851d0b6a 0x32c40f80b300ea 0x10430c80150f92 0x8643de8b54802b))))) (q (q (q (q (w 0x540a5821f050a 0x5602080030166 0x15bc2be81550f5d 0xa242948ad708f6) (w 0x2cc065881f002a 0x162c44940158006 0x4843b04041834a 0x3c38e863914fa)) (q (w 0x55600a8823022e 0x10c23d80410f01 0x207c00a80b302aa 0x10603a80030196) (w 0x68c58781050181 0xc00a80b30f02 0x1eba020c04100ea 0x10611d804102aa))) (q (q (w 0x502060c42b00c1 0x3d4028410582f6 0xef44c988e28283 0x7840f180250282) (w 0x540208105034a 0x8ec065881f0166 0x5600181550f5e 0x10614382830d81)) (q (w 0x1f541d083070559 0x1f64059c7cb0f8e 0xb8c1f480008197 0x1b845464105888a) (w 0xfa400781558c72 0x169a0acc383092e 0x111c3ad827f07c6 0x4143ed8159084a)))) (q (q (q (w 0xbbc3ad41058a06 0x7a43ed8159088e 0x5661c181050a92 0x27cc17d858b0355) (w 0x56422282e314da 0xe0c3e881050a8a 0x29b42c586d4820b 0x14fc25e839e82b3)) (q (w 0x152c13483f882e7 0x13341e581730b6a 0xbd40ac8527057a 0x4141c187d1092e) (w 0x5ce3bb825e82b3 0x5cc0bdc3710f85 0x163416c81e907a2 0xb3c16882f10b5e))) (q (q (w 0x247c3ad84cd150a 0x564229845b08ae 0x56608283830fa2 0x1ada0b9c2b10835) (w 0x5ce0b984cd097a 0xcc40c189db1231 0xe0c547817300be 0x17c200849680bf)) (q (w 0xac43e8810502b2 0x5cc318405f856e 0xe0c082815900be 0xcc4459405f8fa2) (w 0x1443d3410584ae 0x94c0f481850326 0xcb42eb826f06e2 0x56606d87d50f86)))))))) (q (q (q (q (q (q (q (w 0x1c002833d0d29 0x64e51587d282e7 0x1f320d5c4d50cd5 0x25642128219817a) (w 0x1f6c37d87d68447 0xa544958aed0cea 0xafc1a582cf097a 0x162c3ec84250fa2)) (q (w 0x862122c7d5002a 0x18d412283570906 0x105c212811f018a 0xbba122c3310642) (w 0x17c3ad87db0c22 0x23e41118123088a 0xc8419e824500f6 0x57620b815d0662))) (q (q (w 0x1aec1de802912f9 0x111403b87ca8447 0x89431c87db1296 0x48c3ad826f0d9a) (w 0x1f6431a80150432 0x146a10cc4250b16 0x68e0d183cd0b16 0x264595856313c9)) (q (w 0x163404cc08b0b16 0x2c544be877b015e 0x258404581a30446 0x5744c842458f5a) (w 0x247c3ed424d8fa2 0x2c4423384090f9a 0x4543ad824d0f96 0x7a415141158fa2)))) (q (q (q (w 0x19f40f282538c86 0x1f2c4698077098a 0x91431a811513ca 0x1ce405780990fb2) (w 0x88c3bd897d04d2 0x3140d18b15002a 0x26604587ad12c2 0x4562a18b0f0419)) (q (w 0x81409480e5021d 0x236202fc7d100be 0x23a43e687db1186 0x18d402f87d706da) (w 0x45457587d30b1a 0x1f4411187d5048e 0x1c5c0f4873912c2 0x1a4a02fc08b0136))) (q (q (w 0x19043eb88fd0706 0xd6c31a82a104b2 0x131c3e940e583d2 0x28a427c811501ca) (w 0x6fc04d805f0b7e 0xe4459a825d06b2 0x22c4b086210056 0x2c3c17b405f800a)) (q (w 0x1ad2072c4c70a86 0x13dc28e88710736 0xd943ed85b70a46 0x4443e6873907f6) (w 0x40c09181130242 0x17c00380050f96 0x1f0c0f281e904ba 0x26c2087c08b0d76))))) (q (q (q (q (w 0x3b43ad811384de 0x6140f487c3021e 0x36c12e81e50d76 0x8e2087c08b00be) (w 0x36c3e6842d07fa 0xd643e5835b0602 0x17c075875b1452 0x22c087802d0eae)) (q (w 0x2e42b3825e822b 0x53c4d481c110da 0x4542418383041a 0x5940d28a370136) (w 0x22c087802d0eae 0x1ce41fd83488173 0x40c09181158f9a 0x1d5c514835b0172))) (q (q (w 0x1c002810f005a 0x18205cc08b00be 0x91c528410f887a 0x59452a85fb16ce) (w 0x1f5a0dfc0050b7e 0x4941c187171346 0x6fc3ed810f0f9a 0x105c1ad80ed0eb6)) (q (w 0xb41ac87570eea 0x17c00287c30b7e 0x6fe05c87d50116 0xd6c1c1813f0fad) (w 0x4fc08787cc827f 0x1c5c04b877f0fb6 0x1f441ad809b048e 0x1f2c075875b1622)))) (q (q (q (w 0x96c3ea808b03ca 0x3f4469802d04ba 0x17c0df80b9000a 0x141434c87d6821f) (w 0x1f6c3428a4d09de 0xc042db877f0442 0xf441aa81050666 0x7940c2825b021e)) (q (w 0x1d6c16a802d04ba 0x3ac3e588d31622 0x2e43ea81bf01fa 0x22c002805f01b6) (w 0x1bbc26281e680bf 0x16c06940b98116 0x22c1ab83550172 0x15c3dc8ab0820b))) (q (q (w 0x22c05c80d30016 0x5ba02bc05f0132 0x52458685fd049a 0x6c43bd85bf0646) (w 0x15c1ac832f00b6 0x17c04c81050116 0xc8c0ae85fc81a7 0x16423a410f8ef6)) (q (w 0xcbc06986ef021e 0x22c082805706b2 0x83202bc05f0132 0x15045298a570136) (w 0x79c37784c309fa 0x22c05c89630eae 0x1f2a02cc05f00ae 0xdd43ad80f70066)))))) (q (q (q (q (q (w 0x15c02c81a70ef6 0x7f4089403380be 0x4941c187170fae 0xdd43ad80330f9a) (w 0x61404c87c301b6 0xce1ad805f00b2 0x9bc4dc80e30bcd 0x22fc3eb87cb03fa)) (q (w 0x120c1c187170eb6 0x4543e181250246 0xd6c0198961015e 0x69c3bd81850132) (w 0xce02f805700b2 0x2aba04dc0e30365 0x1f5c3ed88f1097a 0x48438b837309d2))) (q (q (w 0x1a04346809b0eb6 0xa541a486751296 0x1f0c0628957002a 0x28d204dc7cb057e) (w 0x12c16187db04d2 0x1f343e5875b085a 0x39c04d89608097 0x2643e187cd0096)) (q (w 0x17c0d3877b030a 0xc4c1808b0506ae 0x22c019835509ee 0x1ac2025c05700b2) (w 0x48c3ad80e304de 0xcc58287cb0096 0x1f0c02b8059030a 0xce045805f0132)))) (q (q (q (w 0x543d8803b0195 0x295c0b7858b0986 0x38c1f9803303ce 0x1f2c00587c304de) (w 0x32c08382348097 0x19d42f5868101ae 0x18d41d086c50cfa 0x5439c858b0fb2)) (q (w 0x1f2c3ea87c7060e 0xa542b7840680af 0x5439c86350eb2 0x5402b87d3058a) (w 0x3144be80af0446 0x1f1c02587ad023e 0xb72025c00b0066 0xc426a81e90d46))) (q (q (w 0x1f4c28d82c509ee 0x88c38b87c30432 0xc0409280c50fb6 0x47c2228015137a) (w 0x3dc2fe8a5f0846 0xcc3e3800b0096 0x26fc1fc83e48097 0x1f0c025877b04de)) (q (w 0x1eb40d1897480b3 0x12e025877b00b2 0x1f1c2c5817300ad 0x984509867c80af) (w 0x26f431a8569052a 0x5400380050d2a 0x364047860680b3 0x19f433c85eb1202))))) (q (q (q (q (w 0x5439c8635052a 0xb1402c87cb060e 0x88c3ea80570fa6 0x5406280050f8e) (w 0x7a40bd839103d2 0x47c09283910e2e 0x46402bc04b0066 0x9bc26e40598eb6)) (q (w 0xe458b405f8f86 0x295402f87d70a3a 0x1ac202fc75b088a 0x17c3ed8031012a) (w 0x1f0c081826f02b2 0x36c0258007000a 0x49438b875b00ae 0xd40fc817880bf))) (q (q (w 0x17c419b80bb0992 0x192c08586890fae 0x1f3c3ed843304fe 0xd63ea87790f8a) (w 0x269c3258a7709dd 0x164a047c3070cfe 0x10c42da856f099e 0x1de43e28425085e)) (q (w 0xa343ec40958452 0x13c4277848b0a06 0x17ec01a82d70133 0x6140cd825b060e) (w 0x36c51b81e30faa 0x120420940358fa6 0x16d4123853f123e 0x8345488285069e)))) (q (q (q (w 0xbfa04dc7d10bf6 0x124c241891f0902 0x1f4404d820114aa 0x226c344409b83b2) (w 0x1f6c219827f0c96 0x26e0f487d50136 0x9a425b88770545 0x288c00a825f058a)) (q (w 0x76404d8ae50912 0xb43e9803503d2 0x55c0b581650042 0x36c00980050f8e) (w 0x4e3e587390e2e 0x9ec35c80950839 0x18e418382a30132 0x2baa010c08f0dc2))) (q (q (w 0x1c142cb82bf0992 0x162c3ec8635002a 0x197c3bf8064806b 0x14ec15f86070a06) (w 0x6043eb802f06d6 0x1f4c0108539040a 0x1b845ac87db006a 0xc1c04786390d86)) (q (w 0x61412d81e90faa 0x4c0f381e50d76 0x1c5c02f80fd0f96 0x15c06d8059024a) (w 0xcc3e387d10096 0x8608d80138eb6 0xbe16283b30681 0x1f6c4ee810b0c51))))))) (q (q (q (q (q (q (w 0x109424184450886 0x2c2c24340358faa 0x66c0ed803514b2 0x26f41d680b504ce) (w 0x21403f877b0f8e 0x1c5c01080810f86 0xcc3ad801300f2 0x42401b8092806b)) (q (w 0x178434082ad01c2 0x199c32f842f0862 0xde18382b303a6 0xd6c24384250dbd) (w 0xd43e583a1006e 0x1de43e287cf0faa 0x1ce404f80670f8e 0x1d6c03c8717002a))) (q (q (w 0x4c03f80850ef6 0x1b5a01ac54d0066 0x288c2ac897104a6 0x100c1d08ae50912) (w 0x288c0f04037841e 0x111414b8921081a 0x2d401b87cb083e 0x1a441de8269043a)) (q (w 0x1f0c00a8035034a 0x1dec010875b0102 0xcc009807f010a 0x12e1d789bc806b) (w 0x13bc2cb81930f31 0x197c3308a61110a 0x12c3e5830705d6 0x6940ed82c50faa)))) (q (q (q (w 0x2bc43e98635030a 0x5403387c70b16 0xb041b0892c80af 0xddc06586df058e) (w 0x100c1d0830701a2 0x1f1c3bc87c50f9e 0x19cc55a89030fb2 0x1a8a02cc7d50682)) (q (w 0x99c19982b303b6 0x296405a87070602 0x1643e589bd0792 0x1c5c03380330f8e) (w 0x1fc3bd809f00f2 0x240c1f48015010a 0x27943e540598682 0xef413480b5006e))) (q (q (w 0xd424080590d22 0x1f0c00a80570fb2 0x2143bd80210102 0xcc3ad801300fe) (w 0x860fe80308027 0x1162009c1230025 0x674109821506d2 0x1f3401987c712ae)) (q (w 0x4c4ac40318026 0x4c3e683690692 0x1d6a01ac0330f8e 0x101434a40378102) (w 0x3f44b583cd0446 0x15c01b87c280af 0xd438b80790242 0x153401980310f96))))) (q (q (q (q (w 0x5540ab8b208063 0x1f5c10381e50a96 0x19a41b483670e2e 0x25643e681cf06b6) (w 0x162c3e982c50026 0x1f2401987c70fb2 0x1f344ac83490062 0x10cc3b640138026)) (q (w 0x6a4563403190be 0x158c20f403387c2 0xd62af855d04c2 0x186a01bc1950481) (w 0x95202bc1490a52 0x7c40e84059842e 0x19616984c680bf 0x1d42047c20510d5))) (q (q (w 0x1bdc4de4093819a 0x23c204ac00b01fe 0x170204cc0c30306 0x804364409b8516) (w 0x202401f87fe813f 0x2ee400880f1016 0x252405e8af50555 0x70c0d740cb82da)) (q (w 0x2ccc41e409d813a 0x9fc38740d184e6 0x35e0d284fc81a7 0xa5206cc36b0569) (w 0xe0c46e40e1819a 0x40e144829a81ff 0x84a082c3eb0429 0x2ac08f410787d6)))) (q (q (q (w 0x42e1458ac08213 0x19ba087c0f91191 0x2c0254113889a 0x4560e480d68097) (w 0x25a08cc8dd0da9 0x53405f409792ce 0x4fe15c8388817f 0x9a0acc49d02ed)) (q (w 0x2c0194027840a 0x57625484548067 0x15b2080c1010d1d 0xa145a4416f806a) (w 0xffc1aa41738512 0x1be41fa417790e2 0x5ee37f86c882f3 0x15120bcc17915c9))) (q (q (w 0x147c23c85490a7a 0xc143a9406980d2 0x1a451d41819082 0x656215881080d3) (w 0x261c3ae827f0fe1 0x6560ca88008347 0x27a0d9c4cf02b1 0xb140f9409f840a)) (q (w 0x10845398422837f 0x72606682408387 0x74635d80f50b11 0x151a0e9c0cd0e95) (w 0x22c51b8963163e 0x13e40ec80e483e3 0x79c26184fc81cb 0x23b40f8854101ca)))))) (q (q (q (q (q (w 0x76604587570d66 0x6fc15581d30fa5 0x84c1b18434837f 0xe841a241d3842a) (w 0x64e31a819283e3 0x81e1a1890105d5 0x2d3a10cc3070565 0x1542084221858a)) (q (w 0x8a61f781548447 0x2fe28e88c3017d 0x20aa11ac2050369 0x88641688130442) (w 0xaaa122c4b30961 0x9364a5893d15d2 0x2dda129c3eb0691 0x26410542558116))) (q (q (w 0x238c1de42578186 0x14744a78a3a84bb 0xe141c1861084cf 0x276376809c84e7) (w 0x9ee42c827f0ed5 0x205a0bdc94702f5 0x126c413884d1682 0x37439742838942)) (q (w 0x41c41c40dd8e3e 0x17640b842879036 0xa3655a82aa8513 0x632011c0231421) (w 0x1a42041c0050106 0x14ba0c6c3bd11c2 0x7f43944115822a 0x7600e8162853f)))) (q (q (q (w 0x21940b1c27f08e5 0x4560d28114854b 0x694156c16b16d9 0xad407c813a856b) (w 0x69413180b10d42 0x21403f8648856b 0xb0e1ea83488583 0x6ca163c38f0f7d)) (q (w 0x8b40db83c105ca 0x11cc0b883250726 0x67410a82130652 0xb1c1fd87fd0f3e) (w 0x1144086419d8ea2 0x109c1b18650821b 0xf5c1e180bd0692 0xf4a0d9c34111fa))) (q (q (w 0x49439642c787f6 0x1efc1968643135e 0x16120cec19d107e 0xbe212bc25707be) (w 0x7f41b98061001e 0x48441f872d04d2 0x78a030c98d0246 0x1a4408d819d0476)) (q (w 0x9a40ce8061034a 0x2d2c4ec406190c2 0x240c281821906b6 0x203c42e83410396) (w 0xb3e045819c8433 0x2194168c27108e5 0x130c18d42d38fde 0x38c58d883085af))))) (q (q (q (q (w 0x382071c84f01b6 0xa943b840e187de 0x3bc0788648854b 0xa4408d83f481df) (w 0x4440ce814b0292 0x40e142810281e3 0x45406b85df15c9 0x1924016816b0d42)) (q (w 0x3f407c81e703c6 0x694081811b01ea 0x2902078c0f1033a 0x2dc23b4103859a) (w 0x2a2404b85488223 0x16d41f2804c859b 0x5dc0f1845d0362 0x14740ce884f059e))) (q (q (w 0x3bc210404d8a52 0x203c0e5883108a2 0x2d9c42e8503009a 0x67428e8529038a) (w 0x147442e84ef0602 0x9244c682cd0a06 0x219435882690476 0x1361a18a4d11de)) (q (w 0x1dd2077c4250179 0x2c420bbc35900b6 0x16e16d8a0900b6 0x21820e2c6cb08e5) (w 0x165c04884c90a96 0xd6c0b6888507aa 0x78e0b881e90586 0x2a02061c1110185)))) (q (q (q (w 0x1842394111897e 0xad2161c2d300c3 0xb0c030811500ea 0x24c11f4061833a) (w 0x83c1508639127a 0x69459e825f03d2 0xb5c0f042b5833a 0x175414d809f0587)) (q (w 0x1f6415a80f1077a 0x67442781a5011e 0xb0a078c06113be 0x48c14942b58402) (w 0x67407881e10222 0x4460f1883f00c2 0x6740ab81dd1449 0xa9423180388527))) (q (q (w 0x78c41f884f0246 0xa4c0f382cf0587 0xa7431c893d0222 0xad414d82690fb2) (w 0x23e0ce8061011e 0x2c344bc81d90f61 0x79c0b584c3098a 0x1840ce808f0236)) (q (w 0xa4407182c2811f 0x78c41f81230ee2 0x614026819d033e 0x3c4030808f0fde) (w 0x48c1618290809b 0x13416781e3107e 0x1840ce808f033e 0x18c2a4404d81e2))))))))) (q (q (q (q (q (q (q (q (w 0x80429081cd172e 0xa92031c8eb033e 0x134030884f0186 0x117c241815c811f) (w 0xa9401c843f15de 0x23c102829b109e 0x20fc030804d00c6 0x20fc091819d03c6)) (q (w 0x24c120404d83c6 0x277c0ab832d0c4e 0x2d453f898c80c3 0x20c407b89bd0246) (w 0x61423982690432 0x19c16080790116 0x1840f281e100a6 0x1340ce81e3107e))) (q (q (w 0x1362c6823b0fb2 0x1082029c3ef0001 0xc0c3a94061888a 0x23e2c5804c80c7) (w 0x1c32049c5710919 0x27cc20040e38982 0x4da078c51d115e 0x1f5a074c0e901ce)) (q (w 0x1d0a088c74f019a 0xa5415383a107de 0x1d140668b3882bb 0x67e222841e833b) (w 0x24920e6c38306a9 0x156c02641e38a9a 0x406080869483cf 0x13210cc0c50631)))) (q (q (q (w 0x15fc026421f843e 0xa4e471804c8523 0x13214dc54d0921 0x159402642a58ad6) (w 0x89e2a68226854f 0x13215ac3ab0099 0x15a402642c1875e 0xb362a686a08587)) (q (w 0x22c2167c8c30099 0x1b4c02642d38a9a 0xb662a6870685af 0x29b216dc54d0db1) (w 0x112402642e38a9a 0xbb654b804c85d7 0x132177c54d0799 0x1ecc0264017802e))) (q (q (w 0xbe62a6858485eb 0x13a17dc54d168d 0x1534089404f8a9a 0xbfe2a6843e8227) (w 0x132182c54d08c5 0x12c0264035806a 0xce2a680328097 0x2b2205dc54d0175)) (q (w 0x5bc026430d8a9a 0x70e2a681c282df 0x95a05fc0bf0099 0x153414142578a9a) (w 0x13612e804c8507 0x67212ec54d0a11 0x1534080419d8a9a 0xc4e46887ec8203))))) (q (q (q (q (w 0x4ae17a812b04c5 0x1bba17ac07504c1 0x69e002807f034e 0x98218dc4fb0481) (w 0x6c60a781b10dfe 0x2c62197c3eb1049 0x15cc3e143338996 0x1c5a19dc7eb0fd2)) (q (w 0x25240b64345824a 0x84a03bc0770697 0x1cc3bd43638d1a 0x4c3d3436580e2) (w 0x14a411d8a8886db 0x15a1b8c1511256 0x16dc0e38057811e 0xbe21b8c52906e2))) (q (q (w 0xbe21b8c37100ea 0xe84269428f851e 0xa3c11d805686eb 0x1d7c04087dc80af) (w 0x1db40be87ea851f 0x66c1df417d905a 0x15bc11841498292 0x16dc2d983cf0b5a)) (q (w 0x14a4239826902a2 0xcd411d85488463 0x16cc1e7823108c2 0x15c23982690b6e) (w 0x8f202bc52906e2 0x962118c23f16fe 0x16bc525433587d6 0xdde1d086de86e3)))) (q (q (q (w 0x33403b83031065 0xbbe07c82ee8713 0xe6e18c838f0221 0x3be3e680ef00a5) (w 0x3d405881df0211 0xbbc09a8075073f 0x5cc51643a782d6 0xdc406b43ab841a)) (q (w 0x36438f40d782f2 0xe841ed8801105e 0x26044dd823f0ab2 0x16e41518639127a) (w 0xadc16940d980ce 0x4a20bcc31f0446 0x3642798179033e 0xeac10280d70912))) (q (q (w 0xef4134820f016a 0x7a417780f50162 0x1e404581a50136 0x4ec1018ae48137) (w 0xab4045809b0272 0xbbc4b881a50d76 0x139204dc3a70026 0x8cc192826101ea)) (q (w 0x9a4568804f0ade 0xc1c3c2404f88e6 0x3d44b7840f0ca6 0xddc3c640d781b6) (w 0x87421286530f0a 0x36614282610362 0x34201dc03b01ad 0x10942a482e3090e)))))) (q (q (q (q (q (w 0xba436f850306b6 0x13a068c3a10396 0x541c6804f804e 0x22c042829b05de) (w 0x540278b5a81af 0x22c042829b05de 0x3440278b5e82f3 0x61406c80d702f2)) (q (w 0x19c14d823b03c2 0x214045803b00f2 0xa72027c01505de 0x2d417a40d18c86) (w 0xec02789bd0202 0x5417780850116 0x35e11d81e4809f 0x541d3809b009e))) (q (q (w 0x150c0c182f6809f 0x26e55982d5098e 0x19f2027c04f0085 0x234c15f815d01a2) (w 0xfbc12687f881a3 0x25744428a1f0ea6 0xa7431c863b0c7a 0x31406885fd084a)) (q (w 0x3d4084811f04d2 0x34617780130116 0x257c0cb816b0135 0x26e177829b01a2) (w 0x2e426181d90229 0x22c0d286bb055a 0x25d204dc0150136 0x223c3a740b99416)))) (q (q (q (w 0xc744da864301ba 0x9744de816d065a 0xec03c814b004e 0xa6c00a807f010a) (w 0xdac1744027841e 0x26f4593884b1052 0xa045af832b16b6 0x15c41ba40d184ba)) (q (w 0xec47d81010f1a 0x87401380d081b3 0xec130820f01b2 0x7840d280150026) (w 0x214033804f0136 0x23ea009c07900fe 0x2c44b7810f11b6 0x7a40ed808504c6))) (q (q (w 0x4e03a804f0026 0x50459380410319 0x24c3d24027822a 0xcdc2ea850d16b6) (w 0x9e13480270076 0x13ac1318ae50075 0x21426184bf004e 0x7740ef816700fe)) (q (w 0x13c04d8013002a 0x5ac1cf81348027 0x4c03a80d70172 0x6ac42340138086) (w 0xae425188070e06 0x1d22013c829094e 0xbec192803b87de 0x1060a98151029a))))) (q (q (q (q (w 0x120c46e82591095 0x5440478b6b0076 0x20640208153029a 0x1fe0f88748809f) (w 0x962020c0411031 0x23c5b580150076 0x54c0a8814d0082 0x296447287e68077)) (q (w 0x9c16282dd0602 0x129c252854506b6 0x190c4038b2703d2 0x9e1a18901065a) (w 0x1ac15f80e50085 0x13f415982dd00ce 0x128c16d82d90602 0xd6c25382bb0572))) (q (q (w 0x20a2020c08f100e 0x23c17d804100fe 0xd0c4808027108a 0x54c0a8814d0f4a) (w 0xe543928b27009e 0x3fc25384a50a8a 0x20643e8803b1096 0x12a44d685b2804f)) (q (w 0xee1968643094e 0xcd430c4027804e 0x54c0a8814d16d6 0x20dc1ad88dd1096) (w 0x22a41924041804e 0x9c020808f05f6 0x54c0a8814d0076 0xd241fd87488077)))) (q (q (q (w 0x9e01d8027106e 0x24201dc4471601 0xd2c155404187d6 0x1fe4a68596809f) (w 0xc3c11c40938556 0x8ec0c3409b8e42 0xa2405780d50052 0x293a014c383070a)) (q (w 0x13a014c0290046 0xa41ce80c5117a 0x37c3e64029802a 0xaf2031c0630712) (w 0x9c49540af804e 0x2e601385ac8163 0x112a004c0270011 0x9c17640d1804e))) (q (q (w 0x366013895481af 0xc2206fc0271141 0x9c23240e5804e 0x40601389f081ff) (w 0x6a087c0270d3d 0x9c006401b804e 0x4d60138476801b 0xdea0a0c0270609)) (q (w 0x9c04f414b804e 0x5360138b1a813f 0x40a034c02700d1 0x9c0614103804e) (w 0x9e013891a8187 0x1cf2049c3ef0125 0x2ad43fa8191019a 0x9a406141518682))))))) (q (q (q (q (q (q (w 0x54e150829d03d2 0x57622282c3083d 0x5620a8c1510f89 0x59e2cb85950aea) (w 0xd8a039c073023d 0x89a0b5c2b31302 0x175400641798dfe 0x360d283f5141a)) (q (w 0x60e1c7839b0fad 0x64643188670fd9 0x27da0cbc38f1019 0x1b60a8806f00da) (w 0x75c0c2824b0829 0x28c115853500da 0x90411e8171041e 0x21243cd87d702b6))) (q (q (w 0x5b44828197071e 0x11cc13483430c26 0x1be070873a80db 0x28b2051c2670071) (w 0x10ec3c9419f8352 0x1a20d4c12d0266 0xc4c23940698146 0x44443f80ca8147)) (q (w 0x111441e881f01ee 0x6c616080f7083e 0x6c40e5c2d110c5 0x2a0c0b741b18fda) (w 0x108c0d880070526 0x75e00580f70582 0x75c0b7808f0929 0xb040d880070526)))) (q (q (q (w 0x135a0d8c00b01ee 0x83c18e41d78d5e 0x76640f87d70e9e 0x2f20edc9610085) (w 0x76413041dd9102 0x216a0efc07501ee 0x44440f41f18916 0x5b448287ed16a6)) (q (w 0x6c63eb81b103be 0x1ac20efc61102e1 0x1f5a102c7ed0626 0x56c0e4421d876a) (w 0x1bbc0c282048447 0x258404580db01ce 0x1d3c00382230086 0xcb4313881f0492))) (q (q (w 0x87404742058fae 0x207c3b78111040a 0x87609081de840b 0x81407389610086) (w 0x10c0f488d481cf 0x48439589af0542 0x1b34120876f02ae 0x189c0078639018a)) (q (w 0x39e07387d7065a 0x6642b081f50365 0x48c395883d02e2 0x1e6c00786390242) (w 0x6c4417874f1092 0x39e0a880e7101a 0x20607380810edd 0x39e41e88cb03b9))))) (q (q (q (q (w 0xbd20ccc15f0391 0x76404087ed01ea 0x6c60a885c88103 0xaba0d9c1510a31) (w 0x54432841d982a2 0x7d60a889f683bb 0x112102c151099d 0x544053404582a2)) (q (w 0x6ee0a881ba814f 0x74a111c1510785 0x56c18d415182a2 0xce20adc7d70086) (w 0x74400641d396ce 0x6760ce881483a3 0x17d2115c43d1389 0x16f409d85bd1712))) (q (q (w 0x1ac0b5413b8e2a 0x5ae2df804280d7 0x8ce1b485810691 0xc641a085510519) (w 0xe2125c0cd064a 0xc2c579424d888a 0x7d4063874e84bb 0x21243f6826b0b8a)) (q (w 0x11c12840c78f36 0x7d42e24047849e 0x2e4c18b813a83eb 0x81e16282068277) (w 0x752127c4ad0aa9 0x5642c941d58b22 0x6212800082b3 0x1fc2128c20909e9)))) (q (q (q (w 0x55c12142678606 0xa160d189ee8503 0x1d8c41983511049 0x66e0cd80428513) (w 0x2f2146c3f50085 0xd6c3ca40018002 0xc942cf84728537 0x3402142a3817a)) (q (w 0xaae066802e801b 0xd220a4c2010291 0x1454118420186de 0x56613e8158855f) (w 0x10dc08382e502cd 0xace3c58825065e 0x8e2048c0910fc5 0x54211cc35d0872))) (q (q (w 0xf1c06f42238446 0x30c05b80af0206 0x2c401c40df8226 0xfdc13c81588163) (w 0x3c13384730dc2 0x40e3f885710efa 0x9b413581fb055d 0x43c07f8ae28227)) (q (w 0x1f8c081817081ff 0x127424f8a988207 0x44e089829c821f 0x11ac0ee83f102a1) (w 0x164404841518472 0x4b402f879a8123 0x5661f3815280bf 0x185c23583f10365)))))) (q (q (q (q (q (w 0x43e08783670732 0x85c0b8838f0225 0x215c42187930fa6 0x5b4482800f0c72) (w 0xfc41fb81ba8227 0x1bc421580c10d4e 0x22942cb40c1801e 0x3c37088631662)) (q (w 0x63c0dc84ec8367 0x2fe09f80be831f 0x35a09fc10106ad 0x1b1a05bca65016e) (w 0x1b7402e40d786e6 0xbc408c405d8b9a 0x4ea08cc51d11e2 0x414083842506b6))) (q (q (w 0x6ee16780e48373 0xafc33d807d0285 0xa8203ec35306aa 0xb4442f414383f6) (w 0x196456985b083bb 0x15542ac856f073a 0x1e5c1be87a284cf 0x1cea099c12f0266)) (q (w 0xfdc10042b78496 0xe0415a80d88403 0x1a3443a807d0296 0x1f62de83170372) (w 0x28aa03fc07f01c1 0x36640688091386 0x111428e80f10375 0x3062b880c081e3)))) (q (q (q (w 0x10a421382010489 0x2004406848b0996 0x5b43178809100a 0x6e607087448297) (w 0xc0a0cac1950209 0x80642081bb917a 0x91623481bf0e7d 0x3840e484af0725)) (q (w 0x280412785928573 0x92a127c2170ae2 0x85c133424b87de 0xaf61ce81be8577) (w 0xada160c0cd0e75 0x10a001c0030fbe 0x22402141a5834a 0x5960b280428113))) (q (q (w 0x232042c0850085 0x784021408d839e 0x7960f2804283c3 0x82a0d7c1cf035d) (w 0x1e4021420b839e 0x22e045804280f3 0x10a15bc8ed0085 0x295c02141c18382)) (q (w 0xb660e786f685a7 0x298a16dc8d30085 0x14402142dd839e 0xb8e35d804280a3) (w 0x10a172c3910085 0x74c02142e98eae 0xbb60e7895083a7 0x10a177c9070085))))) (q (q (q (q (w 0x73c2e842f192ea 0xbde0e78aa885eb 0x10a17dc6910085 0x1dd40214303877a) (w 0xc264b18042860b 0x25214cc1cf0531 0x4740214095839e 0xc2e51b8042823b)) (q (w 0x10a04fc09f0085 0x73c12b41d183a2 0x95612a804284af 0x10a026c04d0085) (w 0x73c04e40838106 0x45608a8042813b 0x10a0c6c18d0085 0x5dc0214187830e))) (q (q (w 0x5260a4804282ef 0x10a095c12b0085 0xab402141a7834e 0xc3e4af8042855b) (w 0x56a189c3390085 0x8d4021415b839e 0x17dc44082128087 0x7a40f2802d0242)) (q (w 0x73e31c868d0542 0x1fa43f1859104b1 0x1f400a42138fda 0x165c44a821480fb) (w 0x1f8c09085db0b22 0xf6406b871900fa 0x1fb43f484cb0fc6 0x35e020801480fb)))) (q (q (q (w 0x20405181cf061d 0x69c045800f01ae 0x7dc135805c846b 0x5c423986e103f6) (w 0x20f443d805d801e 0x166411a878f106a 0x28a03ec07d07b2 0x7ee1c781df0242)) (q (w 0x22f403f407d80fa 0x205416288150e8a 0x35c41c880310f6 0x73c051407d80fa) (w 0x1934042883d001e 0x7ec0d3807d0102 0xfac14d810680fb 0x1f60ac807c80ff))) (q (q (w 0xe2a06bc2111005 0xd6c13a41cf84d2 0x132452088f1084a 0xfac19283930ade) (w 0x1ec08c835684eb 0xb444204119870e 0x1f410982350537 0x84c1c781ca846b)) (q (w 0x216211ac07d046a 0x218c4208811021e 0x3c138868d0d86 0x139c11a821308e6) (w 0x13dc2a3423580fa 0xb40b282b709c6 0x3140ed80e907ba 0xc240f281570482)))))))) (q (q (q (q (q (q (w 0x11cc0f486270346 0x8d403e8171065a 0x123c50d40e98116 0x173450082bf0d3a) (w 0x189c317826b06ae 0xe1c03d81eb03da 0x5c4196816d08e6 0x216408b815f0e5e)) (q (w 0x5963f887a310a2 0x1c6423981210345 0x3a40b282d1022e 0x3a611a807d09ce) (w 0x7140fc81210e31 0x11cc34681a302a2 0x1fc43ee8171001e 0x7fa0a8c77d0fca))) (q (q (w 0x54119843709a2 0x11cc0db86e104d6 0x204442c8171001e 0x8d429887a310a2) (w 0xb4403e80e902a2 0x59603e80e902a2 0x9c40e2c1210e5d 0x7e608b84730346)) (q (w 0x3a403e815102ca 0x3a414d87e281d3 0x2a541d4407d80fa 0x165424780cf0776) (w 0x1b84108829503e6 0x189449e88ad156a 0x49438c40cf8c46 0x54c3f681fd01d3)))) (q (q (q (w 0x1f400781710c72 0x596092870e82a3 0x1b34091876f03fa 0x18e40a8807d02e2) (w 0x3c31c8153001e 0x7ce09181a282a3 0x54403e81ff88e6 0x1cfc4e182b880fb)) (q (w 0xd0455a832d0c4e 0x55c160824082a3 0x189c0b881e903ca 0x126c2aa4211865a) (w 0x1e438c42338942 0x540b8821103fa 0x4b415740798fda 0x2804136826b02ea))) (q (q (w 0xcb4313847302e2 0x85c0b689b50466 0x1cc406d8a4282eb 0x84606280cd03b6) (w 0x1e6255817500f1 0x23fc03f423580fa 0x54a14dc01500ff 0x4f45b9407f80fe)) (q (w 0x6c430086090462 0x147414d8152827b 0x1f8409d87dc8363 0x1094215835b06d2) (w 0x1c642c881d506be 0x1d7209dc7e30242 0x15c409d81a30456 0x8d43f181b10fe2))))) (q (q (q (q (w 0x6c625581748277 0x4b400c80a10279 0x22ac5008b53008e 0xa744f78639127a) (w 0x4ec0d8807c8033 0x11b2050c123008f 0x109401387e10fbe 0x5401c824d0282)) (q (w 0x10c0a985c30c72 0x11c11a807d00ae 0x1fc43ef8224804f 0x9e05080270346) (w 0x8445ab81410071 0x18e449e8b53019a 0x15c021801502a6 0x68c00c40398246))) (q (q (w 0x1f425584e70072 0x11c0138123042e 0xe3c3f64019846a 0xe60fd8018804f) (w 0x40a021c3170385 0x14c403e84ab02b2 0x26bc0e281a2808f 0x640a9829d10ce)) (q (w 0xe4023800f0c72 0x7fc0ac80388033 0xe1c34b40198032 0xe0c09282568073) (w 0x1f400c808e808f 0x1f607b81da8033 0x105c479848b04cd 0x27bc15b898b04de)))) (q (q (q (w 0xc3c06d80ed005a 0x90c062807d03b6 0x100c2de816b02ae 0x5b44da832d0c4e) (w 0x22c19e82170032 0x76c015805a80fb 0x6140bb805901b6 0x64045807d04aa)) (q (w 0x202c087885480b3 0x1b0c346883b10b6 0x26d415d405b801e 0x624238407d82da) (w 0x122c03e842508a2 0x3c31c805b0226 0x6410980590b32 0x286245817480fb))) (q (q (w 0x2940fb826b03e9 0x5c4239812d02c2 0xcb43138a0116a6 0x5b44da82170466) (w 0x29600786390286 0x15640a580f784ba 0x298410b816d136a 0x104089848b067e)) (q (w 0x11ac0c785248207 0x5c44068ae70aea 0x1a340c483270206 0xcfc530862f001e) (w 0x122c2aa85590776 0x85c0b689b50226 0x20f407b88028207 0x44c24585590206)))))) (q (q (q (q (q (w 0x29840b689b500b6 0x16403e8217067e 0x16e10980190b32 0x1f606d80ed0509) (w 0x76c0b580c50501 0x3b600c808b0b7a 0x1b840d9824f0225 0x26d41968627001e)) (q (w 0x16e109805b02da 0x40e09284c10e31 0x215a087c7ed00b6 0x1b343b6412d83e2) (w 0x111413381230142 0x5b44da800f0c72 0x43c10b805b0032 0x189c03e80ec8143))) (q (q (w 0x2840878217065a 0x2164010872680fb 0x298407b88108043 0x26d42458559067e) (w 0x84168821702da 0x1f402d812503ba 0x72c08780190142 0x1fb2010c10f0142)) (q (w 0x164087407d8206 0xa7a02cc05b03fe 0x18e4150817d024e 0xb2a050c019001e) (w 0x2940b082e104ba 0x1814199867b04b2 0xcfc530862f0b8a 0x3c31c81430466)))) (q (q (q (w 0x5b44da848b0ab2 0x296136826b042e 0x4bc3c5897b0f05 0xfc11080ba81db) (w 0x44c0768473014a 0x29840b689b50c5e 0x28410b8019067e 0x16c010810f00b2)) (q (w 0x2d4c0b080c68043 0x2b9c14e823d04ba 0x5c4406812d031e 0x18e4010885710b6) (w 0x18bc1968627001e 0x6419f8a6102da 0x8602c810f042e 0x1fa419d84cb0fd9))) (q (q (w 0x8400c816d0c5e 0x44c0af8a00807f 0x841968627007e 0x9e013802180f2) (w 0x9bc1c7821d0edd 0x86013802108e6 0x1f43f680910fc5 0xfe265805c804f)) (q (w 0x7f439387230e22 0x484238405982e2 0x3c31c804100b2 0x166400a8021004e) (w 0xca41e082048083 0x41c21b832500b3 0x9ac00a8881020a 0x20f40b8829d036e))))) (q (q (q (q (w 0x9c020879b10ae 0x3c370868d0c72 0x172020c021011e 0x8443388511662) (w 0x3c31c81910266 0x10402dc0270032 0xfa020c021011e 0x28c4c587670eaa)) (q (w 0x18e423986cd0246 0x1664013808f001e 0x72010c0410042 0x17140e480e10bfe) (w 0x21440a18753002a 0x9ac13681910f46 0x18e43138ab504e2 0x3c196834108e6))) (q (q (w 0x9c010805b0956 0x18e41c78190803b 0x7600e8021001e 0x5c40f485910909) (w 0xc4a010c7e3003a 0x8f40b8815703d2 0xcb431380570032 0xe00e8003042e)) (q (w 0xba409f824705ad 0xb4c20c82550f6e 0x6404581ad0746 0x9e00e808f00ae) (w 0x152c1ad81070e89 0x74c0ab87bb0392 0x1a3431381e90626 0x64007832d02e2)))) (q (q (q (w 0xc00a808f00ae 0xb140374019803a 0x2ad400a87e90fba 0xc04780270682) (w 0xb140708730803b 0xa74366828f1316 0x3c31c80150246 0x23c0138341156a)) (q (w 0xe00e80190006 0x1c8200cc8df0001 0xc08b80190242 0x9e1f58000803b) (w 0x18e400e801908e1 0xfe074801d801e 0xfc366812302c9 0x740078639022e))) (q (q (w 0x7ac46240038006 0x7cc14e401d8316 0x10600181fe807f 0x3c31c803f0041) (w 0x7b4287405b8006 0x5c411e824104f2 0x189c0078639053a 0x16405e405d865a)) (q (w 0x16040c083930692 0x216414e826d04d6 0x1b8431c87a31082 0x219c02d8003001e) (w 0x10402d800f0c72 0x83 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979337304),(1,16980066359),(4,98967590600839),(6,1058448727105191982),(7,413),(8,657604719695413264),(9,1040434329803448366),(10,86),(11,9003029042994028437618),(12,2072673),(13,132505379938449),(14,11142315362309238022189),(16,123157785034807),(17,114363102060679),(19,16979337303),(20,14161666199),(23,463919145969901590),(24,9298212941231439978587),(25,1058448727105167475),(26,1103502317779632242),(27,11437990184798850048038),(28,132505044304017),(29,1013430326775996573),(30,113809789468807),(31,175938773721274),(32,15436562487),(33,8670956116771672834163),(34,465561775529117575924051373723523234783266),(35,76473450479738444686712879),(36,1085497268072161425),(37,8634062628074497925234),(38,71031291678273249297186862),(39,48384350765078),(40,792727003308638254),(41,139102985576473),(43,16980517037),(45,12482723895),(46,2535583481010701430098184068448290),(47,1360219032015683619),(48,1139534415481356442),(49,9298167939320630673495),(50,8560329705973458714759),(52,9335137998015014060238),(53,29319698112943136233086993),(54,131956832059439),(57,84672462856327),(58,189),(59,517963990832963606),(63,9335137998565372862551),(64,16107331696),(65,1035941726299185198),(66,9597673518),(68,113809051148334),(69,13892706350),(70,7600707155339020124207),(71,1892466),(73,468422195505471510),(74,8634062628076712517679),(75,1139540462124204220),(76,1139543212648169641),(77,106394770294026689950908432),(78,579418808837617502599097942063),(79,1085466478256726062),(83,7890714018136336801458600781561871),(85,103366643605651),(87,14228750536),(88,9335137998014544150709),(89,856725237389638826925274611738),(91,76473450479735144071774322),(92,132506252378321),(94,6510313560),(95,9335137998014946549874),(96,37783175118555553999888475),(97,1139543212648005808),(101,8080367511959618904086),(103,423330208098777844438874704313498806444079),(104,121510733349021),(105,702640715096104976),(107,7261657297508378042974403312410671),(108,13873032533797814067278),(110,916151799441246122774821748752),(111,76473450479735144071774323),(113,9664602136),(114,1085491220020134100),(115,1080987070502240368),(119,9335061355997914644505),(120,9335137998014946959474),(125,1135020366264647741),(127,8523409193480704614602),(128,132505379938511),(130,193520556802135),(132,846779544618819726),(133,1139531114798792861),(134,1139531115805499549),(136,131948912238615),(138,9298240006267967332398),(139,385041),(140,9335137998015282405521),(142,1085460428459401262),(149,6936818029516498550830),(154,9335137998013873062076),(155,94018043199622),(156,98416089710726),(160,76473450479738445626982515),(162,95117554827398),(163,99515601338502),(164,1085493966584258606),(166,1058466322848104590),(168,927798153926262839),(169,175938840961259),(170,226515570262104),(172,16980517099),(173,1080990361922691094),(174,9335065931621728469106),(177,1024029),(179,7626470771035750198224399838314530),(182,420),(183,68312389427989571186147442),(184,48),(185,1139535512979595432),(188,1139531664017473651),(189,1139531664017686696),(193,131947234213935),(195,932341891030114350),(198,76170997447703980284264494),(201,206723621986358),(202,106394770266998491962859598),(203,131955220398127),(204,11437445244293988343833),(205,102815948431406),(206,103371422700243763445039159),(207,9335137998015013806219),(210,129205167022126),(211,129208052441134),(212,1612415116274950179),(213,3948067152569081397327),(215,1053936882281431087),(216,1040394739801055278),(218,9335137998015349260457),(220,12618581805516261474359),(221,15033409651),(222,517964540790104090),(223,12618608822715979284559),(224,103915459821614),(225,986399379404505203),(230,1085491219147604110),(231,1548336),(232,8670866033783203774510),(235,15053047625036465766440),(236,1805998431794724936),(237,113809789468718),(239,16107307055),(240,96768433111086),(241,1139540460714754163),(242,96768164479022),(243,16443531378),(252,138550947831855),(253,16107651119),(256,138553498427488),(257,120409074057386),(258,31738103172507353634668578),(259,463918595677175822),(261,797231703320035375),(266,193520556802136),(268,10133889074),(269,2312442301262406305528384630046738),(271,102816485367922),(273,1010265462141132823406800633881),(275,98968060182643),(276,1855615551587147801),(279,12765664863547799822362),(283,15033180252),(284,1585335794821357645),(285,177),(290,846820507706323405125087543351),(293,63227757518873),(296,1085494517749325969),(297,6510272592),(299,76473450479729094610018351),(313,1013424829015400495),(314,1139543212647260247),(317,1135033560404377661),(321,203424281813093),(323,1585393527704830032),(324,76170591758937146599866416),(326,1058448728111824942),(328,139104664068210),(329,842271545871089778),(330,1540279456911376406),(332,8633923006042299793455),(337,8389402712),(338,124808731189362),(339,15235440754),(340,1139543211641364653),(341,3800425643785434095641),(342,127005002620974),(345,511843170424705513183175621861817597698092),(346,120410819158130),(350,12618608890336011542607),(353,14161436786),(355,436893147474370577),(356,130305953980587),(358,15436898419),(359,1139540463198052466),(364,1053958323831988271),(365,8634058125027579084846),(366,76473192009122788559372335),(369,1058448727910498350),(370,96767157788718),(372,114363102445614),(373,9335070435223637811314),(374,626468388938625793089275478063),(375,1058470171943985198),(376,102814404665390),(377,1035951066040360999),(378,8633918497493259206703),(379,797231153564221487),(380,1139543209493766259),(381,1058449279075696686),(382,436899747295887408),(383,1139543211977056371),(385,1058448728715903022),(386,70730204160225928132247598),(389,1058448728581586990),(390,842266599142604915),(391,932325396476641326),(392,1058469622188712090),(396,3691397142),(398,47832447205401),(402,950360),(406,432),(407,1008926169338945623),(411,9298244509318241452204),(416,428),(418,15099936784),(419,53332488454169),(420,6510280784),(423,1139540460647653546),(434,80274080784438),(438,442414),(453,491568),(455,925743),(457,852056),(466,5973401654),(468,12470512453668838203410),(475,1085492319867273425),(492,1884275),(494,132505044328583),(499,321),(517,1013431426086387854),(519,12765664862997775466522),(520,995415378242396298),(551,9731227676),(559,1139544862318485692),(565,193520556695625),(569,60),(570,13892796555),(574,76473561187221736735260878),(586,15705358563),(588,9335115471769533120691),(626,657601420891725911),(629,120409141239978),(637,311),(666,14315123789751940145186),(718,9298244509318174605513),(732,120410617757883),(734,14698537099),(746,102816485294234),(778,3547439),(781,1085497268004847784),(784,113810661916807),(787,3547447),(791,3449191),(794,729142),(801,3547457),(803,1035908187906162790),(805,12765628834750780792858),(824,1139531114798727325),(825,3514715),(835,1058466323049701515),(869,15089999657227509891106),(870,21475319837),(922,80273610948632),(962,927821796849270862),(970,132506990542936),(986,62129319903279),(1082,3383655),(1088,131956428636249),(1097,76171219020333934464827560),(1106,138553498501209),(1118,1835097),(1123,15033114711),(1146,1139543212648317130),(1147,80273610948694),(1150,3514721),(1156,62129386946608),(1158,1139531116342124698),(1181,123160134918288),(1182,3383607),(1184,7785349180),(1188,3449175),(1189,3383639),(1195,6510288950),(1205,120409073827982),(1207,102814740168794),(1214,98416425255046),(1216,3383631),(1231,1135030266030686301),(1236,1139539913106481325),(1237,1040445877024571527),(1238,2621629),(1239,21475221521),(1242,3449203),(1248,770200208474726534),(1266,120960977617083),(1279,986399381686542483),(1285,1237131),(1287,10335928459),(1297,15235178663),(1302,1139543212648317098),(1312,1139544862318485724),(1314,26391433527310),(1315,1035858154019414040),(1320,139104060407989),(1342,21475860509),(1343,120409141239986),(1346,132506990485703),(1360,2621617),(1368,113809789468811),(1369,127007553347719),(1370,3514711),(1378,132506990739537),(1388,806229005225246854),(1422,9298086833846011830353),(1428,579425459663898580501503492230),(1444,124806650757288),(1458,67707889381477186628796509),(1476,1058466873409659027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2538708 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x10402d81b1011d 0x10400181f88083 0x3c31c803f0042 0x1b2c0eb40038006) (w 0xfe15a841e8043 0xc12020c00306d9 0x1b343ad40599652 0x1060fd804080b7)) (q (w 0x255c1a4835b02a9 0x48c02d406f801e 0x1f0c020806f0f9a 0xe001800f0c72) (w 0x88a020c1ef0689 0x924001405b8472 0x2434164849880df 0xa2c086810b08a2))) (q (q (w 0xa03cc00301e6 0x684001407d843e 0x2860d280028123 0xa051c2930005) (w 0x3e400140a581fa 0x31e07580028177 0xa070c0f50005 0x98c00140e984be)) (q (w 0x3b6132800281d7 0xa079c2610005 0x66c00140f58516 0x3e612d800281ef) (w 0xa07ec96f0005 0x26a4001410385b2 0x42e4b58002820f 0xa086c2eb0005)))) (q (q (q (w 0x13ac001410f85ba 0x48617180028227 0xa093c6710005 0x27fc001412d8d0e) (w 0x4ee17680028267 0xa09ec2f10005 0xbec001413f85ea 0x52e18180028287)) (q (w 0xa0aac9e50005 0xa640014161869e 0xd601a800282cb 0xa0b5c28d0005) (w 0x2ac0014095812a 0xce01980028157 0xa0bac5b90005 0xc2c001417382e6))) (q (q (w 0x426084800282ef 0xa0bec30d0005 0x5bc001418194fe 0x6260e8800282df) (w 0xa026c04d0005 0x45400140838106 0x62e0c68002822b 0xa0c6c2a90005)) (q (w 0x80c001418f8baa 0x5260a480028323 0xa095c12b0005 0x4c001403b8076) (w 0x3600680028027 0x86a001c19f0005 0x1bc02e419b80de 0x61c016830480bb))))) (q (q (q (q (w 0x214006402d8112 0xb92037c1a7009a 0xa40b780a30476 0x1bc24a85bd03b6) (w 0x2261ec80a50053 0xb0c04281370321 0x31420f810b027a 0x22f405e80cb084a)) (q (w 0x5404480a50096 0x28e1ec80a500de 0x540b689490371 0x20e440182c50f9a) (w 0x5404480a302df 0x38411d80508113 0x1461ec80a100de 0x164016c23b0059))) (q (q (w 0x144044808b0106 0x83c03a80f280df 0x28e042811f0432 0xf6405189ad0255) (w 0xdb4051c00f0c72 0x5400c816e81e7 0x267c11b401980de 0x641b680a3018e)) (q (w 0x54037816f0112 0xb6c01580588033 0x22c04181db001a 0x3f45b2822e80b3) (w 0x38405d80c701b6 0x110401f406f91ee 0x4b415382ee807f 0x454152803a8113)))) (q (q (q (w 0x7840e3809f0316 0x574044804d004a 0x340a58143031e 0x792006c0190142) (w 0x9619b889302fe 0xee08880cd01c5 0x42c09e80850e69 0x602026c0c5019a)) (q (w 0x13411f820f135a 0x12c19686430c4e 0x34014801506da 0x3a2006c0a507b2) (w 0x41c0e081151446 0xba42058383041a 0x624090816b02ee 0xb4092808b0142))) (q (q (w 0x20c02c80e1061e 0x1f5a006c00d0032 0xaac32340298326 0x792016c73509ca) (w 0xec12081571542 0xcb43138643002a 0x49400786e10052 0xa406c802d010a)) (q (w 0x5400c800f0dc2 0x3cc07080bb001a 0xa601687848033 0x9414880170b69) (w 0x2403e817103d2 0x9a40148085023a 0x2ec24a801508e6 0x641b6814901c2)))))) (q (q (q (q (q (w 0xf64006805101e6 0x5e07d8472801b 0x6f420783070061 0x20cc53e87628033) (w 0xd0433980170032 0x3aa00bc32d0c86 0xcbc1444019935a 0x14740b08b48804b)) (q (w 0x267c1174029945a 0x4c0474025804a 0xb600680f70027 0xb400786390031) (w 0x3dc15681448033 0x4c07080bb001a 0x82006c00d0032 0xa742c9859505ce))) (q (q (w 0x4e2b886390dc2 0xd5c00cc0671489 0x7a40578101150a 0x105c1988411079e) (w 0x3e42db85b30186 0x147400188f5030a 0xe166800d145a 0x49a010c12f00bd)) (q (w 0x9dc14e402d80f2 0x7b4365829c8063 0x4dc0be403b80b6 0x1360388a0e8097) (w 0x2b62028c00d0276 0x6202cc00d011a 0x9a40758109030a 0x89c0a781ae8033)))) (q (q (q (w 0x1c02dc13f02fa 0x3402c813e80bf 0x6600c838a80b3 0x19e09b813901d9) (w 0x5c40f5888102cd 0x12ac1c7883d08d6 0xd0447e806d032e 0x1854010800f0dc2)) (q (w 0x202010c00d065a 0x11d40338071871e 0x84006847304d2 0x20bc107818080f3) (w 0x11cc1c7818304d2 0x31400a88c700ee 0x340108079007a 0x31c1c780e68043))) (q (q (w 0x860068021014a 0x12a03bc0330095 0x602025c17d1382 0xa740aa8269016a) (w 0xcb405e8643084a 0x18a03cc04b117a 0x22f400a807904ea 0x9440bd40798042)) (q (w 0x1641ad8425031a 0xd2405e8063027e 0x540058079012a 0x340258021117a) (w 0x9141ce815480b3 0x1641ec4079884a 0x1f34125874480b3 0x2202cc01500b2))))) (q (q (q (q (w 0x12610480490162 0x150c1cb816900c9 0xf6402482570416 0x244010800d01be) (w 0x70c27b84f9062a 0x32a024c00702fa 0x5403980c5117a 0x1cbc58e806a80cb)) (q (w 0x1940dd88a51022 0x12400381c30602 0x94a032c059001a 0x1a428e84b9158a) (w 0x22f4031406b8042 0x1ac1664063802a 0x19400a806300d2 0x14006805b0042))) (q (q (w 0x802031c059000e 0x12602c80630092 0xd0455a88bd0339 0x16c03187cd0092) (w 0x3402c8005000e 0x4cc03d893a8093 0x1660a683171712 0x4d2031c0750155)) (q (w 0x95c14e837f04d2 0x190c031811f00f6 0x12403b800d065a 0x30438f40658042) (w 0x7bc03d87210e5e 0xa0c0318019023e 0x164032816d136a 0x84298800d00ee)))) (q (q (q (w 0x4d202cc4e70092 0x26bc04d406581ea 0xcb447e864300ca 0xe41ad81290682) (w 0xf40a6802b0046 0x3402c83dd010e 0x43a01cc0210092 0xe4505800d12fa)) (q (w 0xbe40d780ea80b3 0x164558829d04d2 0x190c0108049001a 0x4fa02cc039065a) (w 0x3406a800b015a 0x34409440658072 0x5541a683d90b3a 0x3402d810302ea))) (q (q (w 0x2ac402c80390042 0x124032811f00f6 0x19c0f781ce80d7 0x372008c00d0022) (w 0x4fc00c820f03de 0x1ec558816d136a 0x1ec0358011023e 0x1640328ab1023e)) (q (w 0xe4024800d002a 0x44002805e8023 0x82008c00d0072 0x7ac159403982b2) (w 0xe44cf8025037a 0x84298800d0956 0x23f433980c701b6 0x5400786e10682))))))) (q (q (q (q (q (q (w 0x1d8a012c011014a 0x267c0de883302c6 0x5401280030073 0x29406380db0042) (w 0x9c0ce40258022 0x541a08ab5117a 0xd0433980150166 0x31c06d8015002e)) (q (w 0x5e0128011014a 0x29407080bb00dd 0x26ac4d68096804b 0x21c1ee80030a3a) (w 0xde419183588007 0xc1ec89ab05aa 0x29419686430176 0x19cc0128039010e))) (q (q (w 0x36c01080150682 0x5c00880a5018e 0x1f3417980368007 0x5e09280028023) (w 0x5c0468063023d 0x8600680770066 0xc006804700e1 0x2e2407f83d8804b)) (q (w 0xce03b8003062e 0x7b439787110025 0x12ac00c838f022e 0x26d414183d9001e) (w 0x34012803302da 0x8403b8003024a 0x11cc069872e8027 0xc743864019822e)))) (q (q (q (w 0x5409281170e2e 0x34005810f041e 0x2e02580130006 0x49400681230031) (w 0x6d2005c00b0006 0xf6452880090476 0x2440ef851d0282 0x2c092800702fa)) (q (w 0x48c00c800d0006 0x260018125001a 0x20bc3a783a10125 0xf6426384c91212) (w 0xd6c1c1827309f2 0x314015802306b2 0x21c310803d0086 0xc006817d0012))) (q (q (w 0x16c00a800b000e 0x2c0038005001a 0x51c14b80e8800b 0x2ec09c8145026e) (w 0x1e00280e1018e 0x29440f180f909fd 0xbfc28e8141063e 0x29405d800d03be)) (q (w 0x260018017000a 0x24005c0c70031 0x26002800d002e 0x15c0b2842502f1) (w 0x1c6c38f82690c96 0x77c08b84730e52 0x38406d83410ce6 0x5c0068009014a))))) (q (q (q (q (w 0x3400b800b000a 0x4940ef4009800a 0x24001800d008e 0x3400b81de8017) (w 0x46c19181cc8027 0x29405d800305fe 0x2c0098009000a 0x1c55983d8800b)) (q (w 0xc0098383000a 0xec42c40038012 0xec3ed40059086 0x1e3e787cd0e72) (w 0x1f6c0918a7d0eb5 0x11cc13e805c8013 0x4e001808e8017 0x210200bc00d00da))) (q (q (w 0x20d43e682f30016 0x2e001800d0f1e 0x18e434681310009 0x3c0b88319005e) (w 0x172002c3ed019a 0xcb40af8615003a 0x1ccc3a9874d0e96 0x3400180050e8e)) (q (w 0x9f40af805c800b 0x1d1c39987530e96 0x24f4008401d88e6 0x9a4212863905fa) (w 0x7a422f8a410542 0xc00680b7006a 0x5c00988bd002a 0xb140674011814a)))) (q (q (q (w 0x1d1440188390332 0xa1a010c003001a 0x21d447e821501ae 0x26431c864106b6) (w 0x9a40b98425053a 0x12240f3845f1482 0x22f4001800d00d2 0x8403c82148047)) (q (w 0x1a3427388bd002a 0x4c1a08ab5001e 0x1c0b840218806 0x4401087790f8e) (w 0x34007868d0c72 0x6a41028858800f 0xca41e0859f045a 0xe4c08281eb032a))) (q (q (w 0x5c40058253064a 0x18bc007868d08e6 0x8c008c00d02da 0x5c00988bd002a) (w 0x3bc0084021800e 0x4c00380210e72 0x6ba003c8bd002a 0x9a40898129009a)) (q (w 0x34016805708e6 0x8600b8007014a 0x2c00281511011 0x1c00a80130042) (w 0x252c15e847c800b 0xd1c31c856f084a 0x272005c29d1282 0x14400d810b003e)))))) (q (q (q (q (q (w 0x44c0948365009a 0xb4086800b04d2 0x23c15184950fb6 0x143e387390f9a) (w 0x5c00180a5012a 0x1c00688bd002a 0x8f401382f2800b 0x189c1348165041e)) (q (w 0x23c02b832d08e6 0x42005c00d0006 0x2e001800b011e 0x1f3404780270021) (w 0x22f400380050016 0x160018017002a 0x1e1c7811102b5 0x49417b400b801a))) (q (q (w 0x2fc02b80290c36 0x46001800d0a3a 0x904091815f04f5 0x33419684730c4e) (w 0x2c008801d001a 0xc006808f002a 0xd840ec400b800a 0xea438b80450cda)) (q (w 0x6fc09285770192 0x26044a58941052a 0x2e43ed822904fe 0x1ed416f87d701e2) (w 0x5431a80af058a 0x100c0528311007e 0x1ce43e78779001a 0x23c3e981230eb6)))) (q (q (q (w 0x18d43da401b8006 0xedc3ca401f801a 0x8628e8069059e 0xe9401083e70011) (w 0x6c00f87d70f92 0x2c3e3808f0fa6 0x42a004c0050006 0xac41908a0b00aa)) (q (w 0x111403080e50802 0x2e00180a5007e 0x2c00cc1250031 0x2400280170246) (w 0x334523400b801a 0x5941078319047a 0xcb4313800d00ae 0x109405385348037))) (q (q (w 0x14c01882070356 0x1d6c3e587d3060e 0x1f3c3e387d50e72 0x9a4091801b0ef2) (w 0x5c423986390ce6 0x2400a800f0682 0xc047800b001a 0x62004c005002e)) (q (w 0x1400680090246 0x1e0038014800b 0xa1a004c4fb0331 0xd6c49e88fd0332) (w 0x54c3ca86390c82 0x1d12005c0150a3a 0x5445e800b00fe 0x4c00680110a3a))))) (q (q (q (w 0x2e009800d000e 0xd6c1c182c70f99 0x46428e87170f2a 0x1f4c31a87b50fae) (w 0x4c006800b0e72 0x1c0064005800a 0x9a400d40078026 0x14003801508e6)) (q (w 0x1043e640058026 0x1431a81710002 0x2a40cd4001801a 0xc744218793009e) (w 0x3400480cd07de 0x7b400a801d0006 0xc239817103d6 0xe009800d0002))) (q (w 0x11cc38b827f089d 0x400187db022e 0x1a 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h28 h31 h32 h55 h59 h60 h61 h64 h76 h79 h80 h91 h95 h97 h107 h111 h123 h124 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2538708 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4104,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1212,(R (R (R Z2273 u76 76) u107 107) u124 124),Z3505⟩,⟨(R u79 Z341 79),Z1525,(R u80 Z2474 80),Z3735⟩,⟨Z664,Z1852,(R (R Z2752 u119 119) u125 125),Z3881⟩,⟨(R u82 Z1008 82),Z2044,Z3001,Z3991⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4121 u107 107),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1271,(R (R Z2326 u111 111) u125 125),Z3575⟩,⟨(R u1 Z417 1),(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),(R u34 (R u18 Z2561 18) 34),Z3786⟩,⟨(R u80 (R u79 Z805 79) 80),(R Z1901 u97 97),Z2783,Z3909⟩,⟨Z1058,Z2076,(R (R Z3198 u61 61) u64 64),Z4012⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4140,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2356,Z3618⟩,⟨Z495,Z1751,(R u123 Z2634 123),Z3823⟩,⟨(R u18 (R Z900 u2 2) 18),Z1963,Z2901,(R (R Z3929 u76 76) u107 107)⟩,⟨(R u82 Z1107 82),(R u34 Z2134 34),Z3319,Z4033⟩⟩,⟨⟨⟨Z262,Z4162,Z262,Z262⟩,(R (R Z1496 u95 95) u125 125),Z2377,Z3683⟩,⟨Z627,(R u34 Z1801 34),(R Z2695 u124 124),Z3858⟩,⟨Z937,Z2015,Z2946,(R Z3950 u107 107)⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2193 u59 59),Z3399,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4108,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1227,Z2289,Z3524⟩,⟨Z345,Z1535,Z2488,Z3741⟩,⟨Z680,Z1867,Z2757,Z3885⟩,⟨Z1026,Z2051,(R Z3017 u124 124),(R Z3996 u107 107)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4126,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1288,Z2331,Z3589⟩,⟨(R u1 Z426 1),(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2587 82) 98),Z3793⟩,⟨(R (R u80 (R Z829 u76 76) 80) u96 96),(R u34 Z1916 34),Z2794,Z3913⟩,⟨Z1069,Z2089,Z3220,Z4018⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4145,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1447,Z2361,Z3633⟩,⟨Z516,Z1765,Z2647,Z3829⟩,⟨(R u82 Z906 82),(R Z1984 u55 55),(R (R Z2909 u119 119) u128 128),(R Z3933 u76 76)⟩,⟨(R u82 Z1115 82),(R u98 Z2154 98),Z3325,(R (R Z4039 u91 91) u107 107)⟩⟩,⟨⟨Z303,Z1500,(R u63 Z2388 63),Z3690⟩,⟨(R u79 Z646 79),(R u34 Z1814 34),Z2707,Z3862⟩,⟨Z953,Z2020,(R u123 Z2954 123),Z3954⟩,⟨Z1182,Z2223,Z3434,Z4059⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4113,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1236,(R Z2302 u61 61),Z3539⟩,⟨(R Z374 u16 16),(R Z1547 u96 96),Z2513,Z3760⟩,⟨(R u80 Z700 80),Z1880,Z2768,Z3898⟩,⟨Z1037,Z2055,(R (R u60 (R Z3092 u59 59) 60) u64 64),Z4000⟩⟩,⟨⟨⟨Z146,Z4130,Z146,Z146⟩,(R u82 Z1319 82),Z2338,Z3595⟩,⟨(R u65 Z449 65),(R u98 Z1735 98),(R (R Z2615 u55 55) u59 59),Z3801⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1936 98),Z2859,(R Z3918 u76 76)⟩,⟨Z1074,(R (R Z2112 u97 97) u107 107),(R (R Z3224 u125 125) u128 128),Z4024⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4151,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1470 u31 31) u61 61),Z2365,Z3641⟩,⟨Z532,Z1779,(R u60 Z2656 60),Z3833⟩,⟨(R u82 Z912 82),Z1997,Z2922,(R Z3937 u76 76)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u98 Z2163 98),Z3333,(R Z4043 u91 91)⟩⟩,⟨⟨(R u79 Z328 79),(R u32 Z1504 32),(R u63 Z2399 63),Z3706⟩,⟨Z653,(R u98 Z1828 98),(R (R Z2726 u55 55) u61 61),Z3873⟩,⟨(R Z969 u91 91),Z2030,(R u60 Z2966 60),Z3958⟩,⟨(R u32 Z1191 32),(R u60 Z2235 60),Z3458,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4117 u107 107),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1251,Z2320,Z3559⟩,⟨(R u80 Z387 80),(R u32 (R (R (R Z1627 u16 16) u28 28) u31 31) 32),(R Z2539 u97 97),Z3765⟩,⟨(R u80 (R u79 Z751 79) 80),Z1893,Z2778,Z3902⟩,⟨Z1046,Z2060,Z3177,Z4008⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4135,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1334 82),Z2343,Z3614⟩,⟨Z459,(R u98 Z1740 98),(R u123 Z2622 123),Z3808⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1944 98),(R (R Z2881 u55 55) u64 64),(R (R Z3923 u76 76) u91 91)⟩,⟨(R u18 Z1089 18),(R u34 Z2119 34),(R Z3228 u125 125),Z4028⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4157,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1479,Z2370,Z3651⟩,⟨(R (R Z590 u16 16) u28 28),(R Z1795 u97 97),Z2679,Z3847⟩,⟨Z922,(R (R Z2010 u111 111) u119 119),(R (R Z2938 u59 59) u61 61),Z3943⟩,⟨Z1156,Z2183,Z3341,(R Z4047 u91 91)⟩⟩,⟨⟨(R u79 Z334 79),(R u32 Z1513 32),(R (R Z2458 u16 16) u64 64),Z3721⟩,⟨(R u79 Z658 79),(R u98 Z1838 98),Z2745,Z3877⟩,⟨(R Z995 u28 28),Z2040,(R u60 Z2978 60),(R Z3983 u91 91)⟩,⟨(R u32 Z1199 32),Z2241,Z3493,Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4105,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1214,Z2276,Z3510⟩,⟨Z342,Z1532,(R u80 Z2476 80),Z3737⟩,⟨Z669,Z1854,Z2753,Z3882⟩,⟨(R u82 Z1009 82),Z2045,Z3010,Z3993⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4123 u107 107),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1280,(R (R Z2328 u111 111) u125 125),Z3577⟩,⟨(R u1 Z420 1),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R u98 (R u82 Z2577 82) 98),Z3787⟩,⟨(R u80 (R u79 Z807 79) 80),(R Z1903 u97 97),Z2787,Z3910⟩,⟨Z1063,Z2077,(R (R Z3199 u61 61) u64 64),Z4015⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4141,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1367 u31 31) u59 59),Z2357,Z3619⟩,⟨(R (R Z507 u66 66) u76 76),Z1754,(R u123 Z2635 123),Z3826⟩,⟨(R u82 Z901 82),(R Z1979 u55 55),Z2904,(R Z3930 u76 76)⟩,⟨(R u82 Z1108 82),(R u98 Z2145 98),Z3320,(R Z4034 u91 91)⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4164,(R Z295 u66 66),(R Z295 u66 66)⟩,(R (R Z1497 u95 95) u125 125),Z2380,Z3684⟩,⟨Z628,(R u34 Z1802 34),(R Z2697 u124 124),Z3859⟩,⟨Z940,Z2016,Z2948,Z3951⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2194 u59 59),Z3422,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4109,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1229 u96 96),(R Z2297 u61 61),Z3528⟩,⟨(R u79 Z346 79),Z1536,Z2499,Z3756⟩,⟨(R Z692 u16 16),Z1868,Z2761,Z3886⟩,⟨Z1027,Z2052,(R u127 (R u123 Z3055 123) 127),Z3997⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4127,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1293 18),Z2332,Z3591⟩,⟨(R u65 Z443 65),(R u34 (R u1 Z1669 1) 34),Z2594,Z3794⟩,⟨Z830,(R u34 Z1917 34),Z2802,Z3914⟩,⟨Z1070,Z2096,Z3221,Z4020⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4146,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1452,Z2362,Z3635⟩,⟨Z520,Z1768,(R u60 Z2652 60),Z3830⟩,⟨(R u82 Z907 82),Z1985,(R (R Z2910 u119 119) u128 128),(R Z3934 u76 76)⟩,⟨(R u82 Z1120 82),(R u98 Z2157 98),Z3327,(R Z4040 u91 91)⟩⟩,⟨⟨Z310,(R u32 Z1501 32),(R u63 Z2390 63),Z3697⟩,⟨(R u79 Z647 79),(R u34 Z1815 34),(R (R Z2721 u55 55) u61 61),Z3863⟩,⟨Z962,Z2021,Z2958,Z3955⟩,⟨(R u32 Z1184 32),(R u60 Z2229 60),Z3439,Z4060⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4114 u107 107),Z88,Z88⟩,Z1239,Z2307,Z3540⟩,⟨(R Z375 u16 16),(R Z1549 u96 96),Z2525,Z3762⟩,⟨(R u80 Z701 80),Z1881,Z2769,Z3899⟩,⟨Z1038,Z2056,(R (R u60 (R (R Z3093 u28 28) u59 59) 60) u64 64),Z4005⟩⟩,⟨⟨⟨Z147,Z4132,Z147,Z147⟩,(R u82 Z1323 82),Z2339,Z3596⟩,⟨(R u65 Z450 65),(R u98 Z1736 98),(R (R Z2616 u55 55) u59 59),Z3803⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1937 98),Z2871,(R Z3920 u76 76)⟩,⟨(R u18 Z1082 18),(R (R Z2114 u97 97) u107 107),(R (R Z3225 u125 125) u128 128),Z4025⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4152,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1471 u31 31) u61 61),Z2367,Z3642⟩,⟨(R Z534 u15 15),Z1782,(R u60 Z2664 60),Z3835⟩,⟨(R u82 Z914 82),(R (R Z2005 u111 111) u119 119),(R (R Z2933 u59 59) u61 61),(R Z3939 u76 76)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2166,Z3335,(R Z4044 u91 91)⟩⟩,⟨⟨(R u79 Z331 79),Z1507,Z2435,Z3716⟩,⟨Z654,(R u98 Z1829 98),Z2732,Z3874⟩,⟨Z970,Z2031,(R u60 Z2968 60),Z3960⟩,⟨Z1192,Z2236,Z3488,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4118 u107 107),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1260,(R (R Z2323 u111 111) u125 125),Z3564⟩,⟨(R u80 Z399 80),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R u34 (R u18 Z2551 18) 34),Z3773⟩,⟨(R u80 (R u79 Z752 79) 80),Z1894,Z2779,Z3906⟩,⟨Z1051,Z2063,Z3194,Z4009⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z4136,(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,Z1337,Z2344,Z3615⟩,⟨Z460,(R u98 Z1742 98),Z2624,Z3813⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1948 98),(R (R Z2883 u55 55) u64 64),(R Z3924 u76 76)⟩,⟨(R u18 Z1094 18),(R u34 Z2125 34),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4029⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4158,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1481,Z2371,Z3665⟩,⟨Z618,(R (R Z1796 u97 97) u107 107),Z2680,Z3848⟩,⟨Z926,Z2011,(R u123 Z2940 123),(R Z3944 u91 91)⟩,⟨Z1158,Z2185,Z3359,(R Z4049 u91 91)⟩⟩,⟨⟨(R u79 Z335 79),(R u32 Z1514 32),(R (R Z2459 u16 16) u64 64),Z3722⟩,⟨(R u79 Z659 79),(R u98 Z1839 98),(R (R Z2747 u119 119) u125 125),Z3878⟩,⟨(R u82 Z997 82),Z2041,Z2990,(R Z3984 u91 91)⟩,⟨(R u32 Z1200 32),(R u60 Z2242 60),Z3495,Z4095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4106,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1215,Z2277,Z3515⟩,⟨(R u79 Z343 79),Z1533,(R u80 Z2479 80),Z3738⟩,⟨Z671,Z1862,Z2755,Z3883⟩,⟨Z1023,Z2046,(R Z3013 u124 124),Z3994⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4124,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1282 u91 91),Z2329,Z3578⟩,⟨(R u1 Z421 1),(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2583 82) 98),Z3789⟩,⟨(R u80 (R u79 Z812 79) 80),Z1905,Z2788,Z3911⟩,⟨Z1064,Z2083,(R (R Z3200 u61 61) u64 64),Z4016⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4142,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R (R (R Z1443 u76 76) u91 91) u96 96) u124 124),Z2358,Z3620⟩,⟨Z512,Z1763,(R u123 Z2640 123),Z3827⟩,⟨(R u82 Z902 82),(R Z1982 u55 55),(R (R Z2906 u119 119) u128 128),(R Z3931 u76 76)⟩,⟨(R u82 Z1109 82),(R u98 Z2148 98),Z3321,(R Z4036 u91 91)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4166,(R Z298 u66 66),(R Z298 u66 66)⟩,(R Z1498 u125 125),Z2381,Z3686⟩,⟨Z638,(R u34 Z1811 34),(R Z2699 u124 124),Z3860⟩,⟨Z949,Z2017,(R u123 Z2952 123),Z3952⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2195 u59 59),Z3424,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4110,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1234 u96 96),(R Z2299 u61 61),Z3536⟩,⟨Z349,Z1545,Z2511,Z3758⟩,⟨(R Z694 u16 16),Z1872,Z2762,(R Z3895 u76 76)⟩,⟨Z1031,Z2053,(R (R u123 (R (R Z3068 u91 91) u107 107) 123) u124 124),Z3998⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4128,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1306 18),Z2333,Z3593⟩,⟨(R u65 Z446 65),(R u34 Z1719 34),Z2598,Z3799⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1922 34),Z2804,Z3915⟩,⟨Z1071,Z2097,Z3222,Z4022⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4147,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1464,Z2363,Z3637⟩,⟨Z522,Z1769,Z2653,Z3831⟩,⟨(R u82 Z909 82),Z1988,Z2912,(R Z3935 u76 76)⟩,⟨Z1126,(R u98 Z2158 98),Z3328,(R Z4041 u91 91)⟩⟩,⟨⟨Z316,(R u32 Z1502 32),(R u63 Z2394 63),Z3703⟩,⟨(R u79 Z648 79),(R u98 Z1826 98),(R (R Z2722 u55 55) u61 61),Z3866⟩,⟨(R Z964 u91 91),Z2027,(R Z2963 u125 125),Z3956⟩,⟨(R u32 Z1187 32),Z2230,Z3452,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z4115 u107 107),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1247,Z2309,Z3543⟩,⟨(R Z377 u16 16),(R Z1550 u96 96),(R Z2537 u97 97),Z3763⟩,⟨(R u80 Z713 80),Z1886,Z2773,Z3900⟩,⟨Z1039,Z2057,(R (R u60 (R (R Z3094 u28 28) u59 59) 60) u64 64),Z4006⟩⟩,⟨⟨⟨Z158,Z4133,Z158,Z158⟩,(R u82 Z1331 82),Z2341,Z3602⟩,⟨(R u65 Z452 65),(R u98 Z1737 98),(R (R Z2619 u55 55) u59 59),Z3805⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1942 98),Z2878,(R Z3921 u76 76)⟩,⟨(R u18 Z1083 18),(R (R Z2116 u97 97) u107 107),(R (R Z3226 u125 125) u128 128),Z4026⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4153,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1473 u31 31) u61 61),Z2368,Z3644⟩,⟨(R (R (R Z562 u76 76) u91 91) u107 107),Z1791,(R u60 Z2665 60),Z3837⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2008 u111 111) u119 119),(R (R Z2934 u59 59) u61 61),Z3941⟩,⟨(R (R Z1154 u31 31) u55 55),Z2171,Z3337,(R Z4045 u91 91)⟩⟩,⟨⟨Z332,Z1510,(R Z2456 u64 64),Z3718⟩,⟨(R u79 Z656 79),(R u98 Z1836 98),Z2733,Z3875⟩,⟨(R u18 Z971 18),Z2034,(R u60 Z2969 60),Z3981⟩,⟨(R u32 Z1196 32),(R u60 Z2239 60),Z3489,(R Z4081 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z4119 u107 107),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1267,(R Z2324 u111 111),Z3572⟩,⟨Z402,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),(R u34 (R u18 Z2557 18) 34),Z3774⟩,⟨(R u80 (R u79 Z755 79) 80),Z1898,Z2781,(R Z3907 u107 107)⟩,⟨Z1052,Z2064,Z3195,Z4010⟩⟩,⟨⟨⟨Z194,Z4137,Z194,Z194⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2345,Z3616⟩,⟨Z471,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u123 Z2628 123),Z3816⟩,⟨(R u18 Z890 18),Z1958,(R (R Z2884 u55 55) u64 64),(R Z3926 u76 76)⟩,⟨Z1100,(R u34 Z2128 34),Z3317,Z4030⟩⟩,⟨⟨⟨Z249,Z4159,Z249,Z249⟩,Z1490,Z2374,Z3680⟩,⟨Z624,(R (R Z1798 u97 97) u107 107),Z2683,Z3849⟩,⟨Z934,Z2013,(R u123 Z2941 123),Z3945⟩,⟨Z1161,Z2188,Z3395,Z4053⟩⟩,⟨⟨Z336,(R u32 Z1515 32),(R (R Z2460 u16 16) u64 64),Z3724⟩,⟨(R u79 Z660 79),(R u98 Z1841 98),(R (R Z2748 u119 119) u125 125),Z3879⟩,⟨(R u82 Z999 82),Z2042,Z2997,Z3985⟩,⟨(R u32 Z1202 32),(R u60 Z2243 60),Z3496,Z4097⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4107,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1218,Z2281,Z3521⟩,⟨(R u79 Z344 79),Z1534,(R (R Z2482 u111 111) u128 128),Z3739⟩,⟨Z678,Z1866,Z2756,Z3884⟩,⟨Z1025,Z2047,(R Z3015 u124 124),(R Z3995 u107 107)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4125,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1285 u91 91),Z2330,Z3579⟩,⟨(R u1 Z424 1),(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2586 82) 98),Z3791⟩,⟨(R u80 Z818 80),(R u34 Z1910 34),Z2793,Z3912⟩,⟨Z1065,Z2086,(R (R Z3201 u61 61) u64 64),(R Z4017 u91 91)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4144,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R (R (R Z1445 u76 76) u91 91) u96 96) u124 124),Z2359,Z3632⟩,⟨Z515,Z1764,(R Z2643 u119 119),Z3828⟩,⟨(R u82 Z903 82),(R Z1983 u55 55),(R (R Z2907 u119 119) u128 128),(R Z3932 u76 76)⟩,⟨(R u82 Z1113 82),(R u98 Z2151 98),Z3324,(R Z4038 u91 91)⟩⟩,⟨⟨Z300,(R (R Z1499 u95 95) u125 125),(R u63 Z2385 63),Z3688⟩,⟨(R u79 Z645 79),(R u34 Z1813 34),Z2700,Z3861⟩,⟨Z950,Z2019,(R u123 Z2953 123),Z3953⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2196 u59 59),Z3427,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4111,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1235,(R Z2300 u61 61),Z3538⟩,⟨Z360,Z1546,Z2512,Z3759⟩,⟨(R Z695 u16 16),Z1874,Z2767,Z3896⟩,⟨Z1032,Z2054,(R u60 Z3085 60),Z3999⟩⟩,⟨⟨⟨Z139,Z4129,Z139,Z139⟩,(R Z1311 u28 28),Z2336,Z3594⟩,⟨(R u65 Z447 65),(R u34 (R Z1729 u2 2) 34),Z2604,Z3800⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1932 98),Z2805,Z3917⟩,⟨Z1072,Z2109,Z3223,(R Z4023 u107 107)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4148,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1469 u31 31) u61 61),Z2364,Z3639⟩,⟨Z528,Z1778,(R u60 Z2655 60),Z3832⟩,⟨(R u82 Z910 82),Z1991,Z2921,(R Z3936 u76 76)⟩,⟨Z1129,(R u98 Z2160 98),Z3331,(R Z4042 u91 91)⟩⟩,⟨⟨Z319,(R u32 Z1503 32),(R u63 Z2396 63),Z3704⟩,⟨Z651,(R u98 Z1827 98),(R (R Z2724 u55 55) u61 61),Z3868⟩,⟨(R Z967 u91 91),Z2028,Z2965,Z3957⟩,⟨(R u32 Z1190 32),(R u60 Z2233 60),Z3456,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4116 u107 107),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1248,Z2311,Z3546⟩,⟨(R Z378 u16 16),(R Z1552 u96 96),(R Z2538 u97 97),Z3764⟩,⟨Z722,Z1892,Z2776,(R Z3901 u91 91)⟩,⟨Z1043,Z2059,(R (R u60 (R (R Z3096 u28 28) u59 59) 60) u64 64),Z4007⟩⟩,⟨⟨⟨Z159,Z4134,Z159,Z159⟩,(R u82 Z1332 82),Z2342,Z3613⟩,⟨Z455,(R u98 Z1739 98),(R (R Z2620 u55 55) u59 59),Z3806⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1943 98),(R (R Z2880 u55 55) u64 64),(R Z3922 u76 76)⟩,⟨(R u18 Z1087 18),Z2117,(R (R Z3227 u125 125) u128 128),Z4027⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4154,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1478,Z2369,Z3647⟩,⟨(R (R Z588 u16 16) u28 28),(R (R Z1794 u97 97) u107 107),Z2670,Z3841⟩,⟨Z917,(R (R Z2009 u111 111) u119 119),(R (R Z2935 u59 59) u61 61),Z3942⟩,⟨(R (R Z1155 u31 31) u55 55),Z2177,Z3339,(R Z4046 u91 91)⟩⟩,⟨⟨Z333,(R u32 Z1512 32),(R Z2457 u16 16),Z3719⟩,⟨(R u79 Z657 79),(R u98 Z1837 98),Z2736,Z3876⟩,⟨(R u18 Z983 18),Z2039,(R u60 Z2977 60),Z3982⟩,⟨(R u32 Z1197 32),(R u60 Z2240 60),Z3491,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R Z4120 u107 107),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1268,(R (R Z2325 u111 111) u125 125),Z3574⟩,⟨Z406,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R u34 (R u18 Z2560 18) 34),Z3784⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R Z1900 u97 97),Z2782,Z3908⟩,⟨Z1053,Z2065,Z3196,Z4011⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4138,(R u1 Z200 1),(R u1 Z200 1)⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2349,Z3617⟩,⟨Z472,Z1746,(R u123 Z2629 123),Z3817⟩,⟨(R u18 Z894 18),Z1962,Z2898,(R Z3928 u76 76)⟩,⟨(R u82 Z1103 82),(R u34 Z2131 34),Z3318,Z4031⟩⟩,⟨⟨⟨Z261,Z4161,Z261,Z261⟩,(R (R Z1495 u95 95) u125 125),Z2375,Z3682⟩,⟨Z626,Z1799,Z2692,Z3854⟩,⟨Z935,Z2014,(R u123 Z2942 123),Z3949⟩,⟨Z1167,(R Z2191 u59 59),Z3397,(R Z4054 u107 107)⟩⟩,⟨⟨(R u79 Z340 79),(R u32 Z1516 32),(R (R Z2461 u16 16) u64 64),Z3733⟩,⟨Z663,Z1850,(R (R Z2750 u119 119) u125 125),Z3880⟩,⟨(R u82 Z1000 82),Z2043,Z2998,Z3986⟩,⟨Z1205,(R (R (R Z2272 u76 76) u107 107) u124 124),Z3498,(R Z4103 u107 107)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
