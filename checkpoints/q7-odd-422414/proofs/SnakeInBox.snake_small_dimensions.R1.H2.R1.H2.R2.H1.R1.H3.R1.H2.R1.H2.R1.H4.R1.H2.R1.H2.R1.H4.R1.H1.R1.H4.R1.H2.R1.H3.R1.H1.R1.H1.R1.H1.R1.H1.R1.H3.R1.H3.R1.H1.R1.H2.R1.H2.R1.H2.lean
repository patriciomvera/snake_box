import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2457762 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 14362165334) (lf 90119) (lf 90119)) (lf 16443187381) (lf 118761685926086) (lf 3359031)) (node (lf 14161207443) (lf 12550758555) (lf 893029) (lf 3457383)) (node (lf 12550627475) (lf 118211393167559) (lf 16175177961) (lf 126453501706256)) (node (lf 12416524455) (lf 5436465229) (lf 14020102025498824900700) (lf 16912769148))) (node (node (node (lf 4765048839) (lf 16108003440) (lf 4765048839) (lf 4765048839)) (lf 100617327796375) (lf 12765570287955625001034) (lf 3506497)) (node (lf 47832447000599) (lf 95509714816837451367415836) (lf 1908841) (lf 3375473)) (node (lf 1286289) (lf 14027399367) (lf 1099011914909499570) (lf 15369175064)) (node (lf 4094009387) (lf 132505178579089) (lf 8658034801) (lf 12482797626))) (node (node (node (lf 80396297311661228071944203) (lf 136355548954736) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 35737953542169) (lf 6241820701) (lf 3457359)) (node (lf 14429642887) (lf 11806492703664705601592) (lf 136904835915977) (lf 3375481)) (node (lf 1859747) (lf 120410282221707) (lf 139104933028021) (lf 15369207836)) (node (lf 1581201) (lf 102158438020455122562727954) (lf 3514795) (lf 12885729344))) (node (node (lf 1187857) (lf 9150449853405433594008) (lf 8657805393) (lf 3490139)) (node (lf 50029725442067) (lf 1745097) (lf 62129722712141) (lf 3408255)) (node (lf 56628540137479) (lf 15906513101) (lf 136905574121656) (lf 14362632278)) (node (lf 133603213631667) (lf 12544308438262509879316) (lf 3178789) (lf 16643981379)))) (node (node (node (node (lf 9518817198302440800262) (lf 138552827412566) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 34638441930803) (lf 136903762043093) (lf 3506487)) (node (lf 15944596496403) (lf 35738222026797) (lf 1941733) (lf 3342697)) (node (lf 14698373275) (lf 127008023109831) (lf 1990771) (lf 136349106503696)) (node (lf 15637881001) (lf 7583965263) (lf 16980549869) (lf 113261912113206))) (node (node (node (lf 891803995751907463) (lf 16912449637) (lf 891803995751907463) (lf 891803995751907463)) (lf 101167352037526) (lf 14698569931) (lf 3227973)) (node (lf 10256777044238822162438) (lf 103916399599773) (lf 66527500755017) (lf 3482023)) (node (lf 1581201) (lf 15638077641) (lf 66528306159669) (lf 133051108442136)) (node (lf 1417387) (lf 1080978823360086160) (lf 8657969217) (lf 12483076154))) (node (node (node (lf 13624369291) (lf 138555109113976) (lf 13624369291) (lf 13624369291)) (lf 66524816023577) (lf 105181121517887267174711324) (lf 3342675)) (node (lf 1253401) (lf 1441222253865304120) (lf 8855486620552901755048) (lf 3539321)) (node (lf 1417379) (lf 119860593516682) (lf 9298276040562678857908) (lf 133051376877596)) (node (lf 1466419) (lf 120410953375891) (lf 3211535) (lf 131954281152576))) (node (node (lf 14026940557) (lf 33539064487979) (lf 1585337443887579216) (lf 3375457)) (node (lf 50031738707979) (lf 1876181) (lf 68727060930637) (lf 3539327)) (node (lf 15503532199) (lf 1695823) (lf 1121530463204868280) (lf 1876131)) (node (lf 8929061901273685835922) (lf 14832836821) (lf 3309861) (lf 13825253454)))) (node (node (node (node (lf 1204363) (lf 14630600794) (lf 1204363) (lf 1204363)) (lf 11437260579666835947558) (lf 136903762043033) (lf 3522875)) (node (lf 954848893111279762) (lf 33539064438813) (lf 1612345848116297766) (lf 3457387)) (node (lf 10478164980977407000588) (lf 963883583378350214) (lf 1666395641519816754) (lf 10939990040)) (node (lf 10994520700901422022666) (lf 62127843418129) (lf 1056863) (lf 15369420854))) (node (node (node (lf 900812294115631238) (lf 133056342933606) (lf 900812294115631238) (lf 900812294115631238)) (lf 31339772813337) (lf 990912328639266970) (lf 3162439)) (node (lf 12282175639) (lf 9298023808194401697964) (lf 66528037642281) (lf 3424627)) (node (lf 1335331) (lf 58829174317131) (lf 112434528969722038816768052) (lf 10940022812)) (node (lf 1400999) (lf 63227757764691) (lf 3195139) (lf 131953878499386))) (node (node (lf 24740957921293) (lf 106115288719529) (lf 139103053652125) (lf 3424599)) (node (lf 1261038683667202056) (lf 581699) (lf 59930565173291) (lf 3391869)) (node (lf 1876137) (lf 6241787981) (lf 13872528070710125199416) (lf 12215148598)) (node (lf 63225878470707) (lf 1089988771796639890) (lf 3522833) (lf 13825065027))) (node (node (lf 5570224147) (lf 11584834534455804051482) (lf 63229100089443) (lf 3490145)) (node (lf 10537361547) (lf 56630151028807) (lf 139104396091565) (lf 102264245534736)) (node (lf 15503646887) (lf 12322848423038629232654) (lf 1990875) (lf 1335402)) (node (lf 7852204085) (lf 47834326425623) (lf 3162411) (lf 131955220676686)))) (node (node (node (node (lf 1543626759) (lf 138553095848026) (lf 1543626759) (lf 1543626759)) (lf 11437260579116744491030) (lf 1117012018828214424) (lf 3375425)) (node (lf 30238247673875) (lf 68723839311917) (lf 127558852821190) (lf 3244397)) (node (lf 8117414155484147122316) (lf 5436416071) (lf 134706483585203) (lf 10201096216)) (node (lf 11611234443) (lf 132505178595533) (lf 8658067577) (lf 133053121708086))) (node (node (node (lf 5033287691) (lf 16241279082) (lf 5033287691) (lf 5033287691)) (lf 66524816023607) (lf 8389369947) (lf 3342667)) (node (lf 12282159251) (lf 4228341815) (lf 108807751488355205353373736) (lf 3277173)) (node (lf 811043) (lf 99739700883462732043010058) (lf 136905641320661) (lf 10469531676)) (node (lf 1974445) (lf 50033618214931) (lf 3326211) (lf 12885450816))) (node (node (lf 918828892453732493) (lf 136901614297241) (lf 778319) (lf 3359067)) (node (lf 14564139161) (lf 630857) (lf 1630362445917274154) (lf 3506557)) (node (lf 1026919682631073954) (lf 14832738507) (lf 136905641238713) (lf 12886237248)) (node (lf 100617462112403) (lf 6241820755) (lf 3162395) (lf 15435874371))) (node (node (lf 10403094675) (lf 12685107379) (lf 133056209641634) (lf 3342691)) (node (lf 120407060603027) (lf 56630151012359) (lf 13577380161132188991568) (lf 117657408552976)) (node (lf 3825541159) (lf 13960339658) (lf 2072701) (lf 16241680498)) (node (lf 12685058227) (lf 12617996332616565440534) (lf 3162419) (lf 119861129461846))))) (node (node (node (node (node (lf 155655) (lf 131955757547606) (lf 155655) (lf 155655)) (lf 16443220149) (lf 118761685926038) (lf 3408183)) (node (lf 12013756563) (lf 846779546229620890) (lf 958565) (lf 3506535)) (node (lf 14698111123) (lf 127007486189767) (lf 16175177937) (lf 9664544784)) (node (lf 15637749927) (lf 62127843434573) (lf 14020102025498824900668) (lf 102266795671606))) (node (node (node (lf 11208417415) (lf 16242221170) (lf 11208417415) (lf 11208417415)) (lf 828762948696850582) (lf 12765570287955625000986) (lf 3522881)) (node (lf 47832446984211) (lf 106115557187765) (lf 66528037642343) (lf 3408241)) (node (lf 1581213) (lf 14564270279) (lf 2007157) (lf 126454038577176)) (node (lf 7315234859) (lf 132505178546321) (lf 1056889) (lf 113262180548666))) (node (node (node (lf 11476770955) (lf 138554572243056) (lf 11476770955) (lf 11476770955)) (lf 66524816023605) (lf 8389369933) (lf 3490127)) (node (lf 14429905047) (lf 11806492703664705601592) (lf 136904835915945) (lf 3424633)) (node (lf 335907) (lf 120410416439435) (lf 136905641074869) (lf 126454307012636)) (node (lf 1974465) (lf 120410953392339) (lf 3547567) (lf 15369502784))) (node (node (lf 9346855575561) (lf 9150449853405433495704) (lf 1585337443887579216) (lf 3539291)) (node (lf 50029725442059) (lf 1876169) (lf 62129722712109) (lf 3441023)) (node (lf 10846928731713944436742) (lf 15906611405) (lf 136905573990584) (lf 14630469667)) (node (lf 133602945163411) (lf 14564368595) (lf 3195173) (lf 16912449603)))) (node (node (node (node (lf 1138823) (lf 14630559834) (lf 1138823) (lf 1138823)) (lf 31339772796967) (lf 119311441764505) (lf 3522871)) (node (lf 29139004497941) (lf 35738222026781) (lf 2007269) (lf 3359083)) (node (lf 8043618171440365453450) (lf 118211393151111) (lf 64329148555347) (lf 138548129792016)) (node (lf 1400875) (lf 5436465169) (lf 16980549853) (lf 117659958689846))) (node (node (node (lf 13745036271623) (lf 16913309820) (lf 13745036271623) (lf 13745036271623)) (lf 100617260679318) (lf 120410684874907) (lf 3260741)) (node (lf 10268893331) (lf 139101174472885) (lf 66527500754985) (lf 3506545)) (node (lf 12953297049) (lf 15638143177) (lf 68727329415253) (lf 136349643374616)) (node (lf 1548461) (lf 1080978823225868432) (lf 1056833) (lf 15369453626))) (node (node (lf 13624500363) (lf 106115288719541) (lf 121510733455517) (lf 3391829)) (node (lf 1261021641035644936) (lf 12953559225) (lf 9150634525732254580904) (lf 3187075)) (node (lf 1482915) (lf 1679437) (lf 2039929) (lf 136349911810076)) (node (lf 32439284441139) (lf 133605092909203) (lf 3244303) (lf 133053792796736))) (node (node (lf 1712273) (lf 33539064422427) (lf 193522637193296) (lf 3408225)) (node (lf 10404224881745549475850) (lf 125358554317000) (lf 68727060930605) (lf 85771570872336)) (node (lf 100616656707719) (lf 12322848423588720623686) (lf 2072819) (lf 15435874339)) (node (lf 1482805) (lf 16443449557) (lf 3326245) (lf 15369617486)))) (node (node (node (node (lf 1335435) (lf 131956025983066) (lf 1335435) (lf 1335435)) (lf 11437260579666835947542) (lf 136903762026649) (lf 3277117)) (node (lf 954862087250813074) (lf 68723570860077) (lf 1612345848116068390) (lf 3506539)) (node (lf 10478164998020038606868) (lf 1035941177416278150) (lf 1666395641519685682) (lf 100065759117336)) (node (lf 10994736881380184383522) (lf 7583965257) (lf 1056831) (lf 126456051843126))) (node (node (node (lf 1138699) (lf 136354877866086) (lf 1138699) (lf 1138699)) (lf 66524279136309) (lf 1810525) (lf 3342663)) (node (lf 14429659287) (lf 9298023808193998979228) (lf 62129453998121) (lf 3506547)) (node (lf 319523) (lf 58829979639883) (lf 112434676543674628493180980) (lf 100066027552796)) (node (lf 1392806) (lf 63228026200147) (lf 3227907) (lf 133053390143546))) (node (node (lf 42333143965709) (lf 136902151184567) (lf 1135028616763703500) (lf 3473751)) (node (lf 12416393367) (lf 614467) (lf 59930564976683) (lf 3416479)) (node (lf 1482925) (lf 7315628109) (lf 1693423836756607032) (lf 12482723875)) (node (lf 63225878437907) (lf 1089990970819895442) (lf 3162391) (lf 14362001475))) (node (node (lf 3422773267) (lf 11584834534455803985946) (lf 106993846205060452603936802) (lf 3514795)) (node (lf 12550643867) (lf 56630687899719) (lf 1135037413527748780) (lf 105562780467216)) (node (lf 15503515783) (lf 114912858300615) (lf 1990843) (lf 16107044899)) (node (lf 7852236853) (lf 1540282755446358086) (lf 3244331) (lf 133054732320846)))) (node (node (node (node (lf 4764852231) (lf 15436914790) (lf 4764852231) (lf 4764852231)) (lf 101717107957927) (lf 1794139) (lf 3408193)) (node (lf 47830433718291) (lf 68723839311901) (lf 127558852821158) (lf 3309933)) (node (lf 1269911) (lf 7047028807) (lf 16309313747) (lf 113259898847256)) (node (lf 12550758539) (lf 114912858316945) (lf 8658067569) (lf 136351656640566))) (node (node (node (lf 2885902347) (lf 16643981418) (lf 2885902347) (lf 2885902347)) (lf 31339772715033) (lf 6241869853) (lf 3359055)) (node (lf 14429642899) (lf 1432179870104240182) (lf 136905372803303) (lf 3309941)) (node (lf 1368227) (lf 99740291233316286277107722) (lf 136905641320629) (lf 113260167282716)) (node (lf 1581225) (lf 63227757748243) (lf 3350935) (lf 113262583201856))) (node (node (lf 43431850270731) (lf 136902151184565) (lf 6376087639) (lf 3391835)) (node (lf 7969822186296669536392) (lf 696393) (lf 1630361895557480490) (lf 3539325)) (node (lf 1368103) (lf 15906480331) (lf 136905641107641) (lf 13825064995)) (node (lf 133602945179827) (lf 7852433491) (lf 3244315) (lf 868419))) (node (node (lf 12013707411) (lf 102816351084699) (lf 1876069) (lf 3359079)) (node (lf 102814874558603) (lf 56630687883271) (lf 1657395039200706664) (lf 119856431841296)) (node (lf 7046766631) (lf 13960339654) (lf 68727329366109) (lf 16643981347)) (node (lf 12148170901) (lf 119311441748119) (lf 3277107) (lf 14362124374))))) (node (node (node (node (node (lf 286727) (lf 133055269191766) (lf 286727) (lf 286727)) (lf 9002857885867424759956) (lf 118761685827734) (lf 3424567)) (node (lf 14161240211) (lf 1548349) (lf 1876195) (lf 3211625)) (node (lf 12550627467) (lf 113812943986823) (lf 16175145169) (lf 131951059927056)) (node (lf 1515689) (lf 5436465225) (lf 14020102025498824769596) (lf 105565330604086))) (node (node (node (lf 13355901063) (lf 16643981413) (lf 13355901063) (lf 13355901063)) (lf 101167352135846) (lf 12765570287955624935450) (lf 3547567)) (node (lf 47832446984199) (lf 106115557187757) (lf 62129454243913) (lf 3441009)) (node (lf 1253521) (lf 15638012103) (lf 68727597867123) (lf 10201415704)) (node (lf 7315365933) (lf 941365585509941392) (lf 8658034753) (lf 117660227125306))) (node (node (node (lf 13624254603) (lf 136355683172466) (lf 13624254603) (lf 13624254603)) (lf 35737953443865) (lf 6241755165) (lf 3162451)) (node (lf 118209782145159) (lf 1441222253865320508) (lf 136905372803273) (lf 3449251)) (node (lf 10773348927599370633250) (lf 119860593524939) (lf 9298276040563618513108) (lf 10469851164)) (node (lf 1974417) (lf 133605092925651) (lf 3383707) (lf 126456722931776))) (node (node (lf 1225023080250851336) (lf 9150449853405299277976) (lf 193520355475536) (lf 3244381)) (node (lf 50031738724379) (lf 1745101) (lf 68726792478797) (lf 3473791)) (node (lf 10847144904496058220550) (lf 14832738445) (lf 1121530463204868280) (lf 14631067738)) (node (lf 8929043885775664726162) (lf 14832804051) (lf 3227941) (lf 117661569302606)))) (node (node (node (node (lf 1204359) (lf 15369715802) (lf 1204359) (lf 1204359)) (lf 34638441930791) (lf 136903762043081) (lf 3391803)) (node (lf 46731190542357) (lf 68723839311931) (lf 1892455) (lf 3391851)) (node (lf 1286173) (lf 127007486173319) (lf 64329148424243) (lf 85772107743256)) (node (lf 58827831877675) (lf 62127843434513) (lf 16980484317) (lf 119858981978166))) (node (node (node (lf 22541666230281) (lf 15435907174) (lf 22541666230281) (lf 22541666230281)) (lf 1515577) (lf 14698569883) (lf 3293509)) (node (lf 100615582834835) (lf 139101174472861) (lf 57731273269289) (lf 3359091)) (node (lf 12953297041) (lf 1663051) (lf 68727329415221) (lf 138548666662936)) (node (lf 1417357) (lf 1728595) (lf 3162371) (lf 126456320278586))) (node (node (lf 909820593553113227) (lf 101717107974297) (lf 121510733389981) (lf 3359063)) (node (lf 1261038683667218452) (lf 1581245) (lf 9150666052578913616040) (lf 3219847)) (node (lf 1417385) (lf 6241755211) (lf 66528306077753) (lf 138548935098396)) (node (lf 63225878454323) (lf 1089990970954121427) (lf 3375377) (lf 136352327729216))) (node (node (lf 1204243) (lf 32439015923739) (lf 193522637176912) (lf 3440993)) (node (lf 10404368996933625331722) (lf 1630279) (lf 110016824881924623227781164) (lf 10939924496)) (node (lf 127005875314855) (lf 12322848423588720623630) (lf 2072795) (lf 15436374118)) (node (lf 7852171315) (lf 14564368533) (lf 3162407) (lf 126457662455886)))) (node (node (node (node (lf 1335443) (lf 133055537627226) (lf 1335443) (lf 1335443)) (lf 11437233557518980268054) (lf 136903761928345) (lf 3277119)) (node (lf 954862087519248530) (lf 68723570860061) (lf 1612345298024710182) (lf 3539307)) (node (lf 10478164998020038606860) (lf 1035945575462789254) (lf 1666395090623021106) (lf 102264782405656)) (node (lf 10994736873683535806474) (lf 5436416017) (lf 778303) (lf 12214681654))) (node (node (node (lf 1812062219) (lf 138553901154406) (lf 1812062219) (lf 1812062219)) (lf 35737953558569) (lf 6241869909) (lf 3424585)) (node (lf 100615582834823) (lf 4362592315) (lf 108807456308923179341512744) (lf 3178869)) (node (lf 352291) (lf 50033081278475) (lf 112434676557187076642734132) (lf 102265050841116)) (node (lf 1581229) (lf 63227623530515) (lf 3260675) (lf 136351925076026))) (node (node (lf 95118293049483) (lf 101717107875993) (lf 778331) (lf 3490135)) (node (lf 14563877015) (lf 680003) (lf 1630362445917470794) (lf 3441021)) (node (lf 1876141) (lf 7315496973) (lf 1693423836756508728) (lf 12483584058)) (node (lf 92484965266054652776169490) (lf 1089990970954113170) (lf 3277079) (lf 14630469699))) (node (node (lf 5570256915) (lf 11584825526706189451290) (lf 106994141370980030466244642) (lf 3539297)) (node (lf 14698127515) (lf 56630687948871) (lf 1974385) (lf 9664225296)) (node (lf 127005875298439) (lf 114363102478534) (lf 1794235) (lf 16107462768)) (node (lf 7852171285) (lf 1540282755446358038) (lf 3309867) (lf 136353267253326)))) (node (node (node (node (lf 2617434119) (lf 1876074) (lf 2617434119) (lf 2617434119)) (lf 101717107957911) (lf 51133398278171) (lf 3440961)) (node (lf 30238247673863) (lf 68723570810909) (lf 127558852591782) (lf 3342701)) (node (lf 1261718) (lf 7047094345) (lf 16309313715) (lf 117657945423896)) (node (lf 837764100167843978) (lf 132505178595529) (lf 1056893) (lf 138550679928886))) (node (node (node (lf 5033385995) (lf 16912449642) (lf 5033385995) (lf 5033385995)) (lf 66524279136297) (lf 68725718605853) (lf 3408207)) (node (lf 118209782145171) (lf 1581121) (lf 132506789404873) (lf 3342709)) (node (lf 1400995) (lf 120410416455883) (lf 134706483601589) (lf 117658213859356)) (node (lf 1384593) (lf 63228026183699) (lf 3449251) (lf 117660629778496))) (node (node (lf 43431850270727) (lf 136901614280857) (lf 6376087631) (lf 3440987)) (node (lf 1269787) (lf 11953940565911115726914) (lf 1941613) (lf 3359103)) (node (lf 30239321546759) (lf 13758980237) (lf 136904835801273) (lf 13825761358)) (node (lf 102816485367955) (lf 7852499029) (lf 3326235) (lf 16107044931))) (node (node (lf 10403111059) (lf 12550824107) (lf 827491) (lf 3408231)) (node (lf 120407060603019) (lf 98531217785703672605851654) (lf 1657395039200706640) (lf 9664503824)) (node (lf 7046897705) (lf 13893189830) (lf 68727329366077) (lf 16644333688)) (node (lf 16443154611) (lf 119311441649815) (lf 3309875) (lf 15369683030))))) (node (node (node (node (node (lf 548871) (lf 136353804124246) (lf 548871) (lf 548871)) (lf 1499191) (lf 118211594469526) (lf 3473719)) (node (lf 14161436819) (lf 35738222026805) (lf 1908965) (lf 3309929)) (node (lf 14698111115) (lf 127008023060679) (lf 132506990739664) (lf 133050571571216)) (node (lf 1908905) (lf 62127843434569) (lf 14020102025498287898684) (lf 12214362166))) (node (node (node (lf 13356032135) (lf 16644874360) (lf 13356032135) (lf 13356032135)) (lf 101167352135830) (lf 12765570287405265141786) (lf 3178821)) (node (lf 10256632912558071889926) (lf 103916399665309) (lf 62129454243881) (lf 3457393)) (node (lf 1581209) (lf 14564335817) (lf 66528306159701) (lf 131951596797976)) (node (lf 7315234829) (lf 1080978823360118928) (lf 1056881) (lf 119859250413626))) (node (node (node (lf 11476885643) (lf 138554706460786) (lf 11476885643) (lf 11476885643)) (lf 66524816023593) (lf 8389369885) (lf 3277139)) (node (lf 7896026202252887867526) (lf 1441222253865320504) (lf 136905372803241) (lf 3506553)) (node (lf 1384611) (lf 119860459298954) (lf 9298262528114529304756) (lf 131951865233436)) (node (lf 1080969475229286544) (lf 133605361377491) (lf 3358987) (lf 12885770304))) (node (node (lf 1225023080250834952) (lf 1531963) (lf 193522637193308) (lf 3318163)) (node (lf 50031738707987) (lf 1876173) (lf 68726792478765) (lf 3506559)) (node (lf 12282306727) (lf 15906480269) (lf 136904768684216) (lf 1876003)) (node (lf 8929061900174174208146) (lf 16443416787) (lf 3260709) (lf 119860592590926)))) (node (node (node (node (lf 1335431) (lf 126458467762266) (lf 1335431) (lf 1335431)) (lf 31339772698647) (lf 119311441666201) (lf 3506491)) (node (lf 117110136316053) (lf 33539064504349) (lf 1612345848116297798) (lf 3441003)) (node (lf 10478020865789331144716) (lf 127008023044231) (lf 1666395641519816786) (lf 10200834072)) (node (lf 58827831861259) (lf 7583965261) (lf 1139544861982818492) (lf 12214640694))) (node (node (node (lf 40133852274697) (lf 131956831289446) (lf 40133852274697) (lf 40133852274697)) (lf 35737953558581) (lf 14698504347) (lf 3342661)) (node (lf 10268893319) (lf 139100905906333) (lf 66528037642313) (lf 3391859)) (node (lf 105563586494608) (lf 50033081294923) (lf 68727597867093) (lf 10469269532)) (node (lf 1941677) (lf 50033618231379) (lf 3187075) (lf 12483117114))) (node (node (lf 15944059559947) (lf 136901614297269) (lf 139103053717661) (lf 3408215)) (node (lf 1261038683667218440) (lf 1581241) (lf 59930565173323) (lf 3375485)) (node (lf 1482921) (lf 7315497035) (lf 1693423836756607080) (lf 12214255651)) (node (lf 32439284424723) (lf 981902380739747986) (lf 3490065) (lf 138551351017536))) (node (node (lf 1812127763) (lf 11584834534455804051498) (lf 1859683) (lf 3473761)) (node (lf 10537361555) (lf 47834058006599) (lf 139104396091597) (lf 100065222246416)) (node (lf 12282290311) (lf 12322848423588720590862) (lf 2072763) (lf 868387)) (node (lf 4094107701) (lf 1761367) (lf 3211559) (lf 13825294414)))) (node (node (node (node (lf 89070240874630) (lf 136354072559706) (lf 89070240874630) (lf 89070240874630)) (lf 11437260579666835849238) (lf 977398781112287384) (lf 3350935)) (node (lf 1237015) (lf 68723839311925) (lf 128108608413863) (lf 3178861)) (node (lf 12684861581) (lf 1646665) (lf 16443662515) (lf 105563317338136)) (node (lf 12550774955) (lf 7583965201) (lf 210015311609918) (lf 131953610063926))) (node (node (node (lf 2885804043) (lf 16107044970) (lf 2885804043) (lf 2885804043)) (lf 35737953558553) (lf 6241869901) (lf 3244363)) (node (lf 118209782161559) (lf 4362592311) (lf 108807751456828358694338600) (lf 3228021)) (node (lf 417827) (lf 58829174300683) (lf 139104933028083) (lf 105563585773596)) (node (lf 1417361) (lf 63228026216531) (lf 3293443) (lf 138550948364346))) (node (node (lf 918828891648401546) (lf 136901614297257) (lf 778327) (lf 3539287)) (node (lf 12416393353) (lf 811075) (lf 1630362445917470762) (lf 3473789)) (node (lf 1876149) (lf 14027432139) (lf 136905641238745) (lf 12885426211)) (node (lf 102816619602099) (lf 1744981) (lf 3522841) (lf 1876035))) (node (node (lf 10134659219) (lf 11584834533905444192282) (lf 126459139874978) (lf 3162467)) (node (lf 102814874558611) (lf 47834057990151) (lf 62129722695761) (lf 113259361976336)) (node (lf 8486322021408760414342) (lf 114363102478534) (lf 138554707230906) (lf 16241279011)) (node (lf 12416622771) (lf 1540282755446259734) (lf 3326251) (lf 138552290541646)))) (node (node (node (node (lf 4764917767) (lf 16107044965) (lf 4764917767) (lf 4764917767)) (lf 101717107859607) (lf 50033349713947) (lf 3473729)) (node (lf 47830433718279) (lf 68723570745373) (lf 127008761233574) (lf 3285391)) (node (lf 1286297) (lf 12101532530700077023240) (lf 16309182643) (lf 119856968712216)) (node (lf 1417261) (lf 132505178595473) (lf 8658067521) (lf 105565599039546))) (node (node (node (lf 5033517067) (lf 133057014022256) (lf 5033517067) (lf 5033517067)) (lf 66524279136281) (lf 8389369941) (lf 3440975)) (node (lf 12282159239) (lf 35738356260921) (lf 132506789404841) (lf 3252619)) (node (lf 1466531) (lf 113813212455051) (lf 139104933028053) (lf 119857237147676)) (node (lf 1974441) (lf 102157552558725185994768402) (lf 3482023) (lf 119859653066816))) (node (node (lf 1215980696489771014) (lf 7084382990303170461848) (lf 6376054863) (lf 3473755)) (node (lf 32437539397651) (lf 1679561) (lf 68727060930667) (lf 3383707)) (node (lf 56628540153895) (lf 14832771277) (lf 136905574121688) (lf 14362001443)) (node (lf 102816619585683) (lf 7852433429) (lf 3522845) (lf 16241279043))) (node (node (lf 12013723795) (lf 12550824091) (lf 860261) (lf 3424615)) (node (lf 120409073885339) (lf 98531217821732469624815622) (lf 1657395039200673872) (lf 15369109520)) (node (lf 1384615) (lf 1712209) (lf 68727329235005) (lf 16912449571)) (node (lf 12685090997) (lf 118211661586583) (lf 3326259) (lf 126458199326806))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x123a425c45906d5 0x1242426c2d105ae 0xbaa427c1330272 0xc841bc4851864e) (w 0x1b7c33d485386fa 0x215e36f861890ab 0x188a1cdc39b06f1 0x1b1436146238b86)) (q (w 0x1a9230ec61d10b3 0x13fc42dc6c30d8a 0x217e193841890bb 0x19b2207c40f05d5) (w 0x218e36188618d8a 0x219e2a9886588d6 0x165a434c4a30a9d 0x1b72435c5c50dba))) (q (q (w 0x165c334886d8dbe 0x1b02438c46b10df 0xe5c380487390aa 0x199c2f44875905e) (w 0x21de16e81450c5a 0x125443cc5bf0d01 0x21b643686c090f7 0x21fe434887d8b2e)) (q (w 0x1332440c22d044d 0xd5c42848838306 0x1a82443c37b110b 0x222e36e88898dbe) (w 0x173a2e0c5c10d8d 0x217443445cf8ce6 0x204c21d87468d8f 0x2236373859690bb)))) (q (q (q (w 0x223e2cb85c30dd1 0x11aa448c28b0e8d 0xadc3c14893872e 0x115c3fc4895856a) (w 0x221c1be489788aa 0x2266334846a910f 0x226e3fc8309101d 0x4722fcc6cb0bf1)) (q (w 0x8e4108489d8186 0xb0614682c0913f 0x10122a4c2010a91 0x19ea450c321064e) (w 0xf8c442467b9112 0x22260b8849a910b 0x1f243c287c50976 0x10442b348a38f9a))) (q (q (w 0x1b44369866a914b 0x22a63b08016914f 0x19c2455c2b50589 0x1aa432048ad8ce6) (w 0x190e33986428c83 0x186a457c5bd0c09 0x5a458c6d10da6 0x1962459c0f901fa)) (q (w 0x22de33488b58dbe 0x1e7a306c6d30c19 0x16ac3df48b98b56 0x1d5445987a69177) (w 0x1d963b280169167 0x22cc07f80f701f6 0x3fe45a86ce81ef 0x5a459c781002d))))) (q (q (q (q (w 0x1d5400b48bd8eb2 0x22fe18483748eab 0x182a371c6e30b2d 0xd0c3dd488f911e) (w 0x102e205840e9183 0x5a207c4570f79 0x5a3b4c2eb0ed2 0x2062461c103020e)) (q (w 0x1b7c30048c588aa 0x17062e08552918f 0x1862464c61d0aa5 0x233610b88cb918e) (w 0x1932467c6c50ca1 0x1d4400b48d18dbe 0x17062e086548ea3 0x201a469c8cf0c7d))) (q (q (w 0x23563de878b0472 0x19a246bc1710455 0x1b4c36848d991a2 0x2376208856291b7) (w 0x108c45e81070f7d 0x56246fc3ad010a 0x20ac3c088e1836a 0x1d840ac48e38376)) (q (w 0x189c16e47618ffa 0x20ac3c0815891cb 0x17aa473c56f0f03 0xfda2ddc1450b76) (w 0x14dc2b145eb8c9a 0x23860dd88e08c9b 0x1e92474c3ff06f9 0x4fc11548eb88ae)))) (q (q (q (w 0x4043b248ed8276 0x472477c109020a 0x229c23648f1820a 0x23d6081801691e7) (w 0x18ea47bc45708d1 0x23e6334863b8dbe 0x1b4c32d48fb86de 0x157a47ec64f0cb7)) (q (w 0x168c3e648ff8a6e 0x21e432949018b56 0x24161fb84931207 0x6ca483c1710939) (w 0xc54025890982e2 0x203a485c37b06f2 0x1d32486c831076e 0x1b72487c28d0516))) (q (q (w 0x1b762cb82c510ae 0xa2c3a148578536 0xa2c3d949118f5a 0x66c0d949138e92) (w 0x1efc1db87ca922b 0x24662518492922f 0x5a476c8ed002d 0x7ec04a475d8eba)) (q (w 0x7f428b81e6812b 0x1b9e33986e68a2f 0x246e2d385a31081 0x2476243848b0ac1) (w 0x2b448fc1df044d 0xc9c1ab83aa9243 0x1a9a491c37b06fa 0xb941d549258b7e)))))) (q (q (q (q (q (w 0x14942a9492785c2 0x1a2e36f868a9253 0xdea42dc85b0aa9 0x53c130492b861a) (w 0x1b14358426184c6 0xdf41ab834684c7 0x1b7c356492d86f6 0x161445882c28d5b)) (q (w 0x24c635686a0925f 0x1b52499c6c10aa9 0x1b0e36185850b7a 0x1b5606080bb002d) (w 0xb0a49ac48909e5 0x1b2c2d649378c32 0x51400485e11273 0x24f629385529277))) (q (q (w 0x1b02357c6d30d5d 0x49c38d493f8d5a 0x49c38e49418f76 0x16bc2d680089287) (w 0x16be19083148b5b 0x161c351c8db0d45 0x251e012837a928b 0xde24a4c5250a25)) (q (w 0xd0c2d7c37d0b5e 0x18042e289369297 0x6a40ce4601842e 0x6ca4a7c1b3129b) (w 0x253c4a8c13b027a 0x8dc11c872a929f 0x255622c87f292a7 0x1fd24abc4590f11)))) (q (q (q (w 0x11643fb495988b2 0x115422c87e692b7 0x257e1ce82ea92bb 0x16122e1c5c30c21) (w 0xa542c246118a4a 0x8fc2a94961888e 0x259604b811c92c7 0x259e38f81270f7d)) (q (w 0x181a4b4c4470b01 0x115c3f246078b7e 0x25b611c82c692d7 0x11b623688630aa9) (w 0x187a4b7c4a30aa9 0x13fa2dfc6a70b7e 0x47c39f46a790b6 0x259e11f896690b7))) (q (q (w 0x74428a49718472 0x25ae22c896a92e7 0x25d616188cb0425 0x6ca4bbc6a90d21) (w 0x1a024bcc94f008e 0x254400b46078c0e 0x25460e882708d03 0x1d72346c6d30d19)) (q (w 0x8fc4a1497b88b2 0xf4246ac20711aa 0xe741bd494387ce 0x1ac4362868e92fb) (w 0x141a358c50f09aa 0x181410844bd897a 0x137428345bd8b7a 0x25fe22a880e8c0b))))) (q (q (q (q (w 0x8e411f84591281 0x1b2c322494192b2 0xe5c251846c8c8b 0x260629287f688db) (w 0x1d5247ac8f5102d 0x16444b749838206 0x26160ad821692df 0x1f324c3c4df0b0d)) (q (w 0x8c08e4989847e 0x100c19183129317 0x137c27e498d880e 0x19fe362867e931f) (w 0xdf2461c8c30239 0x11543df49918612 0x265614a87369327 0x265e0118027080d))) (q (q (w 0x100c4ccc3e905d5 0x4724cdc35f1142 0x23043df499d8206 0x71a460c45508b2) (w 0x2214202499f82a6 0x141c0c384ca910b 0x12421783468997 0x12421783489343)) (q (w 0xd2419e89928693 0xc2c20343499342 0xd261a4811c9343 0x9924d1c1c90455) (w 0x4244a749a5829a 0xdf43dd49a7820e 0x151a1a4c34908b2 0x26a62af85670402)))) (q (q (q (w 0x1efc3dd830b1185 0xd24207845508b2 0x23a421843498eb2 0x230e3ac86d5020e) (w 0x112c474c06b025d 0xdf4190835f05d6 0x2cc46088c306f2 0x1f0c22c87bb0daa)) (q (w 0x1f1a1a4c3490eb2 0x1b52460c7c508e2 0x148c2af46d58eb2 0x13fc33d84928eb3) (w 0x61c2b3467b8b22 0x6cc0cc81c7030a 0x103c1a489929187 0x103e38880168693))) (q (q (w 0x17162e286cf0b0d 0xb7400489390c4d 0x224017802b0c4f 0x1c4606680cf011a) (w 0x15820a3c147002d 0x39439e49398942 0x121423b49938ff2 0x26ae22c87ee88ef)) (q (w 0x26b62ce85ab0f9d 0x1aaa4d7c3230621 0x78411549b18ce6 0x157c0c485629367) (w 0x84c46582c6936b 0x26de12588e09197 0x26dc4dcc1d9044d 0x21b42a948e191c2))))))) (q (q (q (q (q (q (w 0x26de292886d8b2e 0x1b824ddc86f08cd 0x165c21089bd8cb6 0x11542ce8439137f) (w 0xca4190849c9383 0x169446482c29387 0x13ce1b184f29193 0x271626d826d0a29)) (q (w 0x171621085c50cb1 0x11aa32cc4df09a9 0x189a4e3c3f711b2 0xb1a4e4c3b9075e) (w 0x6bc27949cb8492 0x1aa432f44f38a0e 0xccc26d84210d22 0x128c43285548d23))) (q (q (w 0x219618484068d53 0x6ca4e6c4390849 0x1241bc49cf82fe 0x274e45b846693a3) (w 0x19cc35949d58846 0x19c2359c6610a1e 0xe4c27c49b19362 0x223c10949d7894a)) (q (w 0x11ac47c836a911f 0x1b96372859693b3 0x1946328886108cd 0x12fe0b684bf0935) (w 0x1b9e2cb86e70ca9 0x26ea430c6e10b2d 0x1b7c2f549db888e 0x277621c89ba8bd7)))) (q (q (q (w 0x165c36886d30dc1 0xb724efc5810dc3 0x19ac233462f8c5e 0x161a368c6d10da6) (w 0x19cc32a48b19162 0x27862e186e88cab 0x182a4f1c59704ee 0x94201460b8c4a)) (q (w 0x26c423149e58802 0x19cc36c858693cf 0xc4c20046718ce2 0x9411449e593ca) (w 0x95c2b349e9804e 0x27b645b846893d7 0x123a445c88b0b2d 0x61411449ef8946))) (q (q (w 0x19b446783f493e3 0x126c0c0856693e7 0x5b424d49f58986 0xb724fcc4c313ef) (w 0x9c18846298c52 0x127a4fdc4990936 0x220c24f49fd861a 0x12ec2af48838932)) (q (w 0x28060c184c893ff 0x23642314a038ace 0x18b416e4a0587ee 0x281e06480a68c5b) (w 0x11aa504c8630a9d 0x19cc33048fb91f6 0x9c44f085968cc3 0x278643784688ce7))))) (q (q (q (q (w 0x26f62cb89bd0845 0x1002505c2f506d5 0x12ec2834a0d8612 0x28460ad8490941f) (w 0x158a509c2491191 0x1ec04a4a1584a6 0x11de0a08476812b 0x15120f3c13f03cd)) (q (w 0x122c2a345458916 0x11e60a084788a8f 0x6720f2c13f03c9 0x4ec0bb419d827a) (w 0x7a609f81e882ef 0x13222a4c48b0a91 0x121c26644c9890e 0x145e09f8516899b))) (q (q (w 0x6524a6c13d1299 0x4d40c94195826a 0x21a62d088688327 0x14ca25ac47f0969) (w 0xb4417f45338906 0xcee169833a85ff 0x12da19cc2d30671 0x11fc25c44b788fe)) (q (w 0x14d624185348973 0x752298c4830a61 0x4cc0b141d5826e 0x13b624084ec82c7) (w 0xefa1e0c2d50781 0x4d40c843bf85aa 0x59609981648323 0x11ca17ec2d105f9)))) (q (q (q (w 0x4e423a44738272 0x258e2d1896288eb 0x224a4e6c4551399 0xad416048938b4e) (w 0x227e15b889e8583 0x23d246ac8d5100d 0x5447048f58efa 0x225e44b846a91c3)) (q (w 0x27624e3c457138d 0x11544ee49d988b2 0x272616a89c893bb 0x2752502c4571409) (w 0xd2446f49d588aa 0x215e2cf885691bf 0x2262354c5a30d51 0x169c23648998b4a))) (q (q (w 0x16de2db800888db 0x222dcc5b90011 0x16cc00445b18b62 0x262da80088b67) (w 0x512020c5c70081 0x178c0a245b58bc2 0x17862f281448b8f 0x5122f1c5e70289)) (q (w 0x185415d41458bd2 0xb7631582dc8577 0xf8218fc635063d 0x1ba42cb43e18c96) (w 0xf8636983e08b2f 0x10218fc6c5063d 0x18942e840418dbe 0x175e31285d68ba3)))))) (q (q (q (q (q (w 0x19da2efc6250bbd 0x1b2c31845e58d96 0x174e36585d28bcf 0x17b22ecc6cb0bb1) (w 0x1b2c2f845e98d96 0x16c636685b08bdb 0x1ada2e3c6cd0b8d 0x1afc2d945f18d7e)) (q (w 0x178635f85e08b67 0x2230ac6bf0c51 0x1a7c2f140098d3e 0xb7634f82dc8bc7) (w 0x18b22dbc6670b6d 0x185c2ee46258cce 0x17de30b85f68bbb 0x16e22ffc6170bfd))) (q (q (w 0x4ec00b45b98c2e 0x52e0a580168277 0x5a0a0c141002d 0x4f400b41318262) (w 0x4fe09f8016827b 0x5a0a4c149002d 0x1de400b46178eda 0x18ae3ba80168c53)) (q (w 0x5a316c731002d 0x1dc400b46318efa 0x5e37680168c6b 0x562007c00f02b1) (w 0x540ac40138026 0x56616b8472802b 0x562239c2d708e9 0x11f4239415988fa)))) (q (q (q (w 0x11d6242847888e7 0x225a160c59f0581 0x2c48544798b46 0x199e2ce89dc8c97) (w 0x282a33bc0dd11bd 0x137c4a2469f8666 0x1afe32d863c8d6f 0x132c362c1af1269)) (q (w 0x4c007813e8d97 0x1b4e14582c28d9b 0x26fa36fc65b10c1 0x13bc26546e98666) (w 0x12a425588768ddb 0x1cc643586188953 0x17f23b6c88b09f9 0x1b1428345fd8b6e))) (q (q (w 0xa6614c85ba8ee3 0x3942c380ff0849 0xb1207fc295087a 0x2041e747759162) (w 0x1df639882c68ef3 0x42a445c6191155 0x2e41134897801a 0x12ec27948b183c6)) (q (w 0x22060e4888089e7 0x12ec28384dd0ee9 0x237e34684d48eeb 0x4f23b6c4df0ed9) (w 0x1afc210490b8176 0x137c19985c48d7f 0x10843308682926b 0x251619982f5091e))))) (q (q (q (q (w 0x108428784cf0b01 0x188c16449bf91b6 0xc541bd49dd8db6 0xfd250bc00b1417) (w 0x1b0c2a94a198142 0x1a1e31286868d87 0xfcc26a89770ca5 0xedc19982f508e2)) (q (w 0x13ac27488769437 0x287e26f84f8943b 0x1b72510c4bb13f5 0x98c32e4a23851a) (w 0x1ace3598420944b 0x1b2636485d70e21 0x1002513c4a10a0d 0x12d2514c2ed075a))) (q (q (w 0x2cc20144b582fa 0x113c22882ea9457 0x28b626f8580889f 0x1014200808107a5) (w 0x1812518c307145f 0x139c0a246058942 0x28d618384989467 0x28de19283210a0d)) (q (w 0x153c2aa81f10a65 0xd441a6836a8a67 0x28ee0b184949473 0xdac01c80190b71) (w 0x1c41e04a3d86de 0x192251fc3f307ee 0xfdc03883c1147a 0x12d42a943c187e6)))) (q (q (q (w 0x199422444b58a9e 0xe2443844498c2a 0xdac01c833a8c2b 0xe24235433b86de) (w 0xd4c1a684d48c93 0xd4e2dd8688869b 0x28b2332c6d10b09 0x25406d46d18a4a)) (q (w 0x127c192849a812b 0x27ce4f98466945b 0x89a513ca27091d 0xbd41f94a418106) (w 0xb841908a2e9487 0x28c61708a30948b 0x112e226844b05d5 0x161411685230ac1))) (q (q (w 0x19ac31188db0586 0x1dd41bf84690cea 0x17842f98194889b 0x113625d844c832b) (w 0x11a2343c687096d 0x1dd622382950ce2 0x8ac11481f703cd 0x5d605f8175148f)) (q (w 0x1036206840905d5 0x28d2524c4c10931 0xc8c4fd4a358982 0x104c1754a4b8932) (w 0xd7c4284413882a 0x13144d443e987d2 0xa34455441585c2 0x1504127856090a3)))))))) (q (q (q (q (q (q (q (w 0x293e1ec862e949b 0x294617083291351 0x17b62da85ed0321 0x294e37182630a1d) (w 0x8aa52ac4a10931 0x93c2b14a5783be 0x296e1c4846894b3 0x297623388b70849)) (q (w 0x1b9c521c3b71485 0x296629d8a588dcf 0xb0a50fc389143d 0x61c2644a5f852e) (w 0x298e184849894c3 0x29961768471091d 0xdea2a1c5430ac5 0xf9c1754a678616))) (q (q (w 0x29ae06e811c94d3 0x143c28a81ed0a69 0x274e4e9842094db 0x15a2537c39708d1) (w 0x26c427e4a718a46 0xfcc00f82fc94e7 0x218c23342fd87ea 0x12ac0af849090c7)) (q (w 0x158425084fa94eb 0x189435d853094ef 0x26661ac89988a63 0x29e61e580bd0805) (w 0x22fc53dc35b0a0d 0x257a53ec3990976 0xc241bd495f8732 0x2a06180837a94ff)))) (q (q (q (w 0x1dc21adc35b0d89 0xd6c26546c594f6 0xdec192877086b7 0xfda265c39d05be) (w 0x21f42aa4a8385da 0x17ee2fd81d490fb 0x11aa542c6250d75 0x12ec5314a879362)) (q (w 0x123c25087709513 0xdec1bc82ed067a 0x2a361f183d29517 0x2a3e042807d10c9) (w 0x2a4624c832b1105 0x2922504ca0908d5 0xdfc43843038606 0x2a4e4d884fe9493))) (q (q (w 0x2a5e1cb8a959126 0xfca54cc3b707e9 0x14944644a9b876e 0x108447e83f89193) (w 0x7542ff862e953b 0x2a7e2a085628bff 0x1afe19986bf0d3d 0x1262303c607091d)) (q (w 0x15c44d44aa18976 0x2a8e2db86ba9353 0x19c6223867108cd 0x224a552c3eb0a8d) (w 0x1582539c39714e6 0x2e40f34aa78406 0x1992554c2250452 0x128c3634665888e))))) (q (q (q (q (w 0xed410481d48d8f 0x17e40ac850f0a22 0x28742dd85b50cf2 0x15e1ae8056876b) (w 0xa5425884af0769 0x153c434829f053a 0x161436885810aa6 0x19a435685930a4a)) (q (w 0x19b442c866b11b6 0xed6072842286bb 0x160601180810275 0x1d422fcc1210ddd) (w 0x9243cd46d181de 0x2ab614a85869557 0xc2c20283e3110d 0x12c450e4aaf9342))) (q (q (w 0x3c436844b1895e 0x2ac609087328da3 0x297a2dfc5bf131d 0x9041614a5f8486) (w 0xa2c4454ab3850e 0x4c3a8488b90d6 0x143a55ac791002a 0x10ec4ea4ab78a4a)) (q (w 0x2ad60078ab49573 0x1d4255dc46f14a9 0x47255ec0c10176 0x2b060818abf8156) (w 0x2b0e4e781770365 0x126a562c0270365 0x21642a74ac782d2 0x1de61f187789593)))) (q (q (q (w 0x23f621388fd07e5 0x2b2e08281010ea1 0x2ad2299ca850a65 0x21cc2494a858f22) (w 0x2ad625188738aaa 0x60c0bb4acd8492 0x289e43c8a26959f 0x111c1cb88f3130d)) (q (w 0x7f40f248f3852a 0x10042c0840495a3 0x2b5605d899c95a7 0x4244a7842b132d) (w 0xd044bd80c1023a 0xd064ae896b15aa 0x16542c8823712e9 0x232e11b88ca92d7))) (q (q (w 0x1012466c8cd058d 0xcfc1d54975951a 0x2b6603f813e95af 0x2b6e0058023129d) (w 0x2b0c0bb814d0339 0x99c4a74add929e 0x9c217837c95bf 0x2b72571cadf15c3)) (q (w 0x4ba572cac3008e 0x2ba612c8ae7859e 0x23e047824d01b5 0x1802442c88506f5) (w 0x16542c8828b046e 0x2bae1848ac28c03 0x265a1e4c3c91319 0x1e8c0058adf085a)))))) (q (q (q (q (q (w 0x1f94060811d0212 0x10b622c895d08ae 0x232e2ca85911195 0xa544c784470d6d) (w 0xe5c2b6895b0d6f 0x70c39d86f70fe2 0x232c1a481230252 0x26ac04b80b30e36)) (q (w 0x6cc3ae8047023a 0x11643f2859115aa 0x744216895d08ae 0x15d43d1495b92aa) (w 0x15c44ae845912b6 0x40c4bd495b92ba 0x21424bdc95d020e 0x23cc39d45bf8b7e))) (q (q (w 0xe5c2df83490246 0x24a2479c4590b22 0x24a62c889591282 0xd7c2798acf0a0d) (w 0x10341a0843106c6 0x86446386c11252 0x16542b8895503a2 0x56c103895d0fd6)) (q (w 0xfec2bc809712b6 0x47422b84590fca 0x27921a0c42d12f6 0xf0c3b88401092e) (w 0x13ce4ae82eb074a 0xb944d484bb159d 0x1b04494841509e6 0x25540e88219118e)))) (q (q (q (w 0x1fac2ca83410ae2 0x256c0ad820712ba 0x10b44bd811d012e 0x11643d184570fca) (w 0x23cc3f843418af2 0x11643d186f70682 0x180439d43419356 0x13ce09481210f76)) (q (w 0x25741a0856d0fed 0x2cc38d87a309e6 0x47404b84570fca 0x10b44bd895b02b6) (w 0xd064ae857508b2 0x25ec216c16f129d 0x15d41a08957020e 0x5c411444f392ba))) (q (q (w 0x30c279811c8c03 0x115c3f2834112ae 0xd7c218434188b2 0x141449383ab07a2) (w 0x15c423a806b0936 0xde4190831502e2 0x2fc454834306fa 0x47422b80c30172)) (q (w 0x141440144f38682 0x11d440485bf0936 0x49c2b8856d0692 0x31c18a880111d6) (w 0x13cc08e84570b22 0xdf4190837f0022 0x6cc0cd834306f2 0x74446545bf8682))))) (q (q (q (q (w 0x208c39087910f56 0x70c1a4812f0896 0xffc218835f0756 0x66c2df80b30ae2) (w 0x47404b81b300d6 0xdf41bc832109e6 0x2b0a2dfc3410686 0xd0c1be83090362)) (q (w 0x243c292892e91e7 0x2024223880711aa 0xd242b388eb100a 0x15d42b8856d0e7a) (w 0x49c06a80d3092e 0x1e2c0638315023e 0xde419085bf11e6 0x1644008834306fa))) (q (q (w 0xd0408e84570b2a 0x15d43d245bf89e6 0x2352479c28d11ab 0x2356479896b03a2) (w 0xd2446a856d1011 0x1c74279878b012e 0x4742df88a90156 0x200a46ac457100a)) (q (w 0x236c4c388f38386 0xa540ad82190c06 0x23ac4a7880103a2 0x15b440484470aea) (w 0x201446a81230e7a 0x1e2c04b85950b22 0x115c08e85bf09e6 0x2b5434044f38ae2)))) (q (q (q (w 0x2b6a279c5bf09e6 0x13ce08e84f30aea 0x40c3408ae311d5 0xd042798109020e) (w 0x2684215837c8b7f 0x1a0456d85bf0616 0x13cc08481070206 0x304557442b8682)) (q (w 0x2b3412788f489e7 0x7140db8813002a 0x3641a4812f0e3e 0x2b0c0ad822711c2) (w 0xbb44a681b3139e 0x2144bf84070806 0x1d9454780ef0106 0x47447785910092))) (q (q (w 0x203422b87f909e6 0x16fe1a084550856 0x1ac47080d9025d 0x8aa301cac3044e) (w 0x21420186030362 0x1d9408e80ef0106 0x16fc1bc837d0612 0x203422b87f909e6)) (q (w 0x2b941a084550856 0x16fc1be830911de 0xd0408e880d09e6 0x115c22a842b0ff2) (w 0x235606c8ae68c07 0x249c26485610831 0x1ac46a812f0386 0x204c251867a91c3))))))) (q (q (q (q (q (q (w 0x102c2088399102e 0x2354113851711c2 0xc0444d82ed11de 0x273c078801106fe) (w 0x13cc1be83091586 0x10ac40684570ff2 0x1ac0d9815b08aa 0xde408e8603008e)) (q (w 0x4ba28bc3410b7e 0x249c06d867b8386 0x147c0f383d303f6 0x3c400888ef0436) (w 0xc41848ac30366 0xdf4180837900d6 0x273c40684f30b7e 0xd0408e8603008e))) (q (q (w 0x10ac3fc85170806 0x204a28bc45708aa 0x21540dc84930946 0xb1c12686190026) (w 0x2ba41a4812f102e 0x145c113822d059e 0x273c561815b00d6 0x180c07880470366)) (q (w 0xde4176889b0612 0x164408e85bf06fa 0x115c3fc84f30b2a 0xd0422a842b101a) (w 0x147e0258ac28a2f 0x16fe1bd83790612 0x804301c5050abd 0x614130825f038e)))) (q (q (q (w 0x160a44dc06b059e 0x23142db828d1466 0x15ac291815f02c2 0x231c46d8521042e) (w 0x73c30c861b102a 0xb1c0e481cb03a2 0x16542c882371196 0x25c3ea87631016)) (q (w 0xcc3c680b30e3e 0x20440cd87a712fe 0x12c1be83ff08ee 0x2ec3b280c31586) (w 0x145c1a0880d09e6 0x115c22a842b0ff2 0x8fc364896e8397 0x13241a58567102e))) (q (q (w 0x70c39f83ab1026 0x72c1a481230376 0xdf418083fd1136 0x25fc56181990096) (w 0x25c3ea87631016 0xcc3c680b30e3e 0x1d942df806b0df6 0x13cc28b80c30176)) (q (w 0xd0422b87f9101a 0x298a0e5c4550856 0x291419484010a36 0x1ac0e183ab1246) (w 0xdf419f80c30b7e 0x2ec3b281cb0612 0x115c3fc84f30a2e 0xd0422a842b101a))))) (q (q (q (q (w 0xc0611b88cc839f 0x6cc0ad81cf0692 0x72c184837d0096 0x1c7c04b85950b22) (w 0x1d94061878d0166 0x1fe427985170176 0x1154215880d08ae 0x2ec3b241cb8682)) (q (w 0xc2424f41cf8182 0xd2617684948683 0x209a215c975080d 0x12842484517923a) (w 0x1b261af83aa8b23 0x84244dc6af0a25 0x298c40d421183a2 0x2192462c485090e))) (q (q (w 0x22161848991110a 0x101224ec3090939 0x1582463c32b064a 0xe5c41f45918b22) (w 0x106620c84029197 0x1452450c8a11501 0x2e445448cd8d5e 0x4406348e1817e)) (q (w 0x1adc40448eb8016 0x47235bc56d1002 0x2fc56c48f591c2 0x25f2494c229044a) (w 0x12ec24d4305860a 0x25061ce8314925f 0x268a4aac47109ad 0xd641a3495782b6)))) (q (q (q (w 0x2566192831486b3 0x6ca4adc3230629 0x25ae013895d8502 0x25be02780511275) (w 0x141a4bdc4710a21 0xe3427f497d898a 0x268633387be92ff 0x119a324c5a70c91)) (q (w 0x166c27c49a3888e 0x26ae1c4836c9353 0x164c21d89ed0849 0x16dc2fa4a338b2a) (w 0x7043e541918322 0x3c31445f58e0e 0x3a540c8230026 0x1b32547c1bb036a))) (q (q (w 0x1d5256dc1bb036a 0x2b7e3d58013001e 0x2b8e3a882b90ea9 0x2b9e3d382b90f19) (w 0x2b7a574c3b713a9 0x15cc0f24aed802a 0x66c09e4aef8506 0x2bce00a88bc95e3)) (q (w 0x1f0c0cb819b001e 0x3c0098af295eb 0x2d41154af38f86 0x15d43df40b582de) (w 0x1e7c57a81b295ef 0x47257cc7850572 0x2bf60558afb8202 0x28ca57fc3330f7d)))))) (q (q (q (q (q (w 0x1e7a580c3330716 0x49c3c282b912ba 0x66c0a580af023a 0x1e7c0c28af90366) (w 0x2bf409387850572 0x49c3c282b90f3e 0x2c0e041822a95f3 0x28aa582c1a90365)) (q (w 0x2c145794b0781b2 0x2be40938255049a 0x10f407289d495f3 0x1e7c3df811f0e6e) (w 0x14842b98571075a 0x1f2c29185930436 0x1e7a10dc1270a4a 0x1e1415c8b098ae6))) (q (q (w 0x49c29287cb0436 0x1eea10dcaf908ee 0x1bcc3df892d1602 0x49406e81090e6e) (w 0x2bc005811d023e 0x5dc15c80270f3e 0x6040938b0b8f0a 0x3945804b0d95f2)) (q (w 0x2c464318552961f 0x164c08f8737087a 0x86c093822d0b2a 0x41c0b788bc8437) (w 0x1efc0588ac1023a 0x2be40938b0d0436 0x1f3412c8b0a8437 0x49c57c81810436)))) (q (q (q (w 0x40408288bc8437 0x5cc15c879f15f3 0x472585c1710f0a 0x86c5858b0d81a6) (w 0x72413a4b0b824e 0x1dd43c284d30456 0x2be43cf82b9052a 0xde41be837f061a)) (q (w 0x170c45a89cd065a 0x16542c986750cd2 0x9d63dd811d01ba 0x24ac4e88af9129d) (w 0x22f418680289627 0x9d43df8103020e 0x474589837f08d2 0x111c2ca85930f76))) (q (q (w 0x2c044d387be8053 0x1bcc014811d01ba 0x35c08f8737024a 0x2c2c10d812701a6) (w 0x35e51683108053 0x1ef210dc11f0e6d 0x1f1a13ac7c505ea 0x127a014c1270052)) (q (w 0x10ec4f349a785da 0x2c4e2c98ae89617 0xbb458ac87b0cbd 0x1ef451584050cee) (w 0x37439b843b1626 0x11c408e811f01b2 0x5bc3e281270f8e 0x49c058815b02e2))))) (q (q (q (q (w 0x2c5e008894e8cef 0x1f2c3df86771609 0x954579856b0ada 0x49c01487cf049a) (w 0xae42b7879e8cef 0xa43e786770f0a 0xa043c14029824e 0xa415b8b0d056a)) (q (w 0x2b4c589878a8cef 0x15cc0d98799004e 0x10ec06c810501ba 0x1e3407987331596) (w 0x2c3415a87830212 0x19de33b8029056e 0x2c161c583970fe1 0x2c6621c843b0e99))) (q (q (w 0x19dc58dc16f0365 0x1cd458087a6963b 0x2c7e3d787a30de2 0x2c8606e8105020e) (w 0x3740808103163d 0x1d5458088ee963f 0x5c31a875d0c5a 0x5e06e8b21163e)) (q (w 0xe5c21d89e709fd 0x1bc439a87a70946 0x40c3da87b10f5a 0x16542c9810101de) (w 0x2c2c3d349e7856a 0x3c408384ff0e6a 0x1bc43aa84a3072e 0x164c3da87b10f5a)))) (q (q (q (w 0x2c064f382b50b2a 0x2c04585c1050d01 0x6e40db817113ce 0x2c340148b1d0366) (w 0x23b24f3c67704b2 0x2b7c0828b019636 0x9541268b07010a 0x1eac00a4b1d8162)) (q (w 0x10ec5894b1f8202 0x1d0440688231643 0x2c40b7800f1366 0x2c743b088ed1647) (w 0x2b7c082810901e6 0xa415a89e7163e 0x9541268b0d01ba 0x2c8a4f3c6770162))) (q (q (w 0x4f456f810901e6 0x37415a8b1f0ec2 0x93412a81a9008e 0x279c0148b0d0cee) (w 0x9c06c8ad28053 0x40413d813d0456 0x42a12ac0b1008e 0x79c08f8b07078e)) (q (w 0x2d6126800d016a 0x2d44768085160d 0x279c023802904aa 0xa658686770162) (w 0x235205ac92706f1 0x2b343d88255838a 0x1eb458f824f0f6a 0xa42c982b50e2a))))))))) (q (q (q (q (q (q (q (q (w 0xbb40c0815b01de 0x100c041822b02e2 0x19de0618085080e 0x1f2212ac2550805) (w 0x93c3e68255156a 0x164c33b87c515e6 0x6040ad80ef045a 0x5c4042840705da)) (q (w 0x30c16780830456 0x19de0db812e84ab 0x3bc01482cf04aa 0x3fa12ac0c311da) (w 0x164c55c40ff8666 0x37439b87bf11ab 0xeb412a810701e2 0x279e0618171131a))) (q (q (w 0x3c406e88d50e69 0x30c0b8898d075a 0x41c4f382b50f4e 0x23a44e849e784aa) (w 0x3c401489e711d3 0x26324f3c2cf04aa 0x2ad6061817106f2 0x95402389e70365)) (q (w 0x27764ee861084ab 0x16542c9838b11f5 0x95612a889c91f7 0x8ac0fb818504c9) (w 0xe5c35449e782e2 0x5bc0fb822a95a7 0x2bca583c02904ca 0x10b2586cadf056a)))) (q (q (q (w 0x95612a8b1d8016 0x22543cf82b90f09 0x95612a82cf163f 0x2b7e56f82b91509) (w 0x1eaa591c43b0e69 0x2c9600a8a850572 0xdaa04ec09d0e21 0x7fc1414b278666)) (q (w 0x614167825f03ee 0x265c01389749653 0x47408485730366 0x265e05d811c92eb) (w 0x30408e4b2b8202 0x2cb44cb813c965b 0x23b2596c2550336 0xadc5654b2f8186))) (q (q (w 0x2cc608088ed117a 0x2cb2599c16f0455 0x2ca2140c2550502 0x2cc2594c105113a) (w 0x7fc141811b12ea 0x2ca40c2825f03ee 0x25d601482550502 0x2ca44ba80c31601)) (q (w 0xb3c01482550502 0x4ba12ac2551656 0x9f411542818232 0xb941e9841892eb) (w 0x111c40c441985be 0x1c22580cb190e7e 0x1fca594c7f50716 0x12a441a49819302))))) (q (q (q (q (w 0x11fc29285290efe 0x1c2c29287069657 0x16542c98b10965b 0x10aa598c5251623) (w 0x1fc577442b8ae6 0x194454c4b358506 0x2cde23887928ca3 0x27ce2ca859313e5)) (q (w 0x13fa59cc5610f35 0x18ec355836f0636 0xbc03285cd0b9e 0x17361c685950b26) (w 0xcbe19a832f1391 0x2a122e7c1dd0505 0x1cda59dcaf3056e 0x27ea59ec733056e))) (q (q (w 0x2cfe24282e3090e 0x2d063c682b70f7d 0x2d0e3e782b70f39 0x2d1637782b70de5) (w 0x224c29784b11525 0x12c61cb866514e6 0x15842b1832b1401 0xfac1708a028a5f)) (q (w 0xea2501c52f0a8e 0x13ea1d3c3a705be 0x234c1b543a98946 0x7fc2b048d387e6) (w 0x10925a3c5410b1e 0xe8c1754b498666 0x28bc00683128747 0x130c24d4b4b87a6)))) (q (q (q (w 0xbc0168876969b 0x16742d18848969f 0x113c157858e96a3 0x2d4e1298224855f) (w 0x2d562d582370ef9 0x21ee238887b0dc9 0x13325abc3b71539 0x94c2b34b598652)) (q (w 0x2d7609d892896b7 0x14645afc08703cd 0x1414264451983fa 0x41c09d4b618652) (w 0x27b41da4b638206 0x164c3a5843b072e 0xccc41e49ed8b2a 0x2d9e0fe822496cb))) (q (q (w 0xc96200832513c9 0x8925b4c1fd15b5 0x1a025b5caa904f2 0x4044764b6d8176) (w 0x2dbe061889d020a 0x2dc64ac8b6106f5 0x1ac1d5840b0cf5 0xb7c1a3885296e7)) (q (w 0x109445b88f696eb 0xdf41bd832d06fe 0x2e448f48b788b6 0x2bec478813a91ef) (w 0x2dde17a89c6923f 0x2de608281010275 0xccc2388b15084d 0x105c2af4b158b2a)))))) (q (q (q (q (q (w 0xb8c24582e9090e 0x125448183f885d3 0x2dee2ca8471076e 0x2df63c582b70f79) (w 0x11fc16882ef0d0d 0x2ac05787508d0f 0x1de61fd877896ff 0x280202bc04500ad)) (q (w 0x30c4704a01890e 0x2dfe0588b7e91c3 0x263a428c59f10a1 0x54366498f8b36) (w 0x25f61ce897c8d9b 0x261a308c5990c21 0x116c54c49878b36 0x2e060628b329533))) (q (q (w 0x1a7a56fcb2515bd 0xc9c522469f88ba 0x290e22e8a42948b 0x297a20ac2e30829) (w 0xad45594a5f8b32 0x23d644e88f49567 0xb0a52dc5a714b5 0x340ba4b258b56)) (q (w 0x14c6241853082eb 0x1b9a50fc5a7143d 0x2c2df46e788ba 0x64609a81908b7f) (w 0x14ba361c5930d85 0x554157452f923a 0x1a1e17a8686855f 0x26da43fc5a110fd)))) (q (q (q (w 0x117434849b78b32 0x28762408a1c8d23 0x29ca47ec45b11f9 0x116c54e4a738b4e) (w 0x2e0e15a8a22953b 0x12a2180c2b70601 0x169456644a988fe 0x234e22f88d2959b)) (q (w 0x2d52504c5a31411 0x149c5954b55856e 0x2e162d589ba9657 0x19224a2c45f1289) (w 0x16944e5464988b2 0x275e2d389d69397 0x2a6a50cc4571431 0x11644d54a9b88b6))) (q (q (w 0x10ae2ba842a9357 0x1ba222cc45914b5 0x16743ba46e988ba 0x1afe22f86be8eeb) (w 0x2d5a52dc59f1705 0x117c50d445b88b6 0x1ade2d386b688bf 0x113250dc9cf16e1)) (q (w 0xf42fe444d8b56 0x1bc04f81ed03aa 0x145428784230842 0x165423883b71532) (w 0x17f63d58aec83ab 0x1702576c16f148d 0x11aa2e0ca9b0a4a 0x19a45abc5950b26))))) (q (q (q (q (w 0x17417b836e96e3 0x2c3c3ca4b838b2a 0x4a437781230e66 0x2e1e15c8267163e) (w 0x2e262c98965138d 0x1dd41d884e511c9 0x15b42b8879d0f32 0x13963c787870f2a)) (q (w 0x4742d6809707ea 0x1d3c3c3859500b6 0x2e0c091873311a2 0xbbc0368b710c76) (w 0x2e1c57381031712 0xae458f81290dde 0xcdc2d64b8b84ce 0x1d3c3c3879509ca))) (q (q (w 0x1e74295879889cb 0xf861f0856d0ae2 0x49c3898441011a 0x2d5c33581230e66) (w 0x14ae15c8267163e 0x16b447283310f29 0xae43c7874f0f0e 0x2dc431d859506da)) (q (w 0x2e3419b8794971b 0x2e2c1b684e50a56 0x2b9c0818b8905de 0x1ccc2ca806d170e) (w 0x4a43778b830246 0x18ec15c8267163e 0x5cc4a7433796e2 0x1e4c0838ae309cb)))) (q (q (q (w 0xfcc04b82f5023a 0x2dc4468859507ea 0x14ae13382b9066e 0x124a5c5c26709c9) (w 0x16d4068817902fa 0x44c0288063051e 0x2394220808d0222 0x16c2d687950662)) (q (w 0x1e4c17a88fb06d6 0x3740838ae31716 0x1e3c3a787870b2a 0x1ccc093871310aa) (w 0x19d42ef85d70246 0x4a43778b8316ae 0xcdc5b8863b163e 0x1e4a147c2b904ce))) (q (q (w 0xbd406388eb1716 0x49c1478b89023a 0xae419b8b1f07de 0x15c43cc428f84ce) (w 0xae4295828f0776 0x27541978424851f 0xa3c3c6843b01ca 0x1e3c3a785950b26)) (q (w 0x2e0c0918733116a 0x99c58f81290dde 0xa3e5b8863b0572 0x1e4c25684711475) (w 0x2e240838ae31716 0x2e1c57383c10676 0x28f42d886390bde 0x271c18f805b0136))))))) (q (q (q (q (q (q (w 0xb6c01782ef11f6 0x2e0c19b828f05b2 0x1d3c3c385950b26 0x2dc442a88d10c76) (w 0x4a437781270e26 0x2c7c5ab866d0572 0x70c3cb402f84ce 0x15044b0879c851f)) (q (w 0x6d40dd8adf05b3 0x12bc3cd85610a46 0x164c25081c30f2e 0x19ac46d81230e66) (w 0x2d5c017878b04aa 0xb6e15c8267163e 0x1e5a18fc6110f35 0x164c16d81c312fe))) (q (q (w 0x19bc49281290dde 0xae41338b1f16ae 0x2a404680cc85b7 0x25bc2ea88e502fa) (w 0x1d3c3c380090b5a 0x13e02780530f1e 0x2b9c312844107c1 0x1c40be88d5028a)) (q (w 0x37c04480cb01a2 0x14c028805d009e 0x1d3c3c3806700ca 0x1bbc09387130f1e) (w 0x19ac09187330252 0xbc33a85d70ba2 0x70c3cb84ff05b6 0x2d5c33789250b26)))) (q (q (q (w 0x6ec0da8adf03d6 0x13e1338b1f0572 0x1114028c1a510ed 0x224088810f0882) (w 0x138c3ca405381be 0x18c02985ac80cf 0x179c17f88fb00b6 0xac01680670b6a)) (q (w 0x1d3c3c3848d009e 0x1bbc09387130f1e 0x177c09187330252 0x13f416d802f0cea) (w 0x19bc49281c30f2e 0x2b7c0f5859316ae 0x2c7c15c81bb036a 0x148c16c402b84ce))) (q (q (w 0x1e4c251879b0ac2 0x2b7c27f84a10056 0x70c0da81bb0f2e 0x249409187330b26) (w 0x2d5c33588db0cde 0xbc3c58255163e 0x672015c2670572 0x12c459c402f8096)) (q (w 0x2b7c27f81eb0942 0x70c0da81bb0f2e 0x111c14a85850a46 0x1e1c2ca85930f3a) (w 0x4a4377878f0e9e 0x19bc49281230e66 0x2c7c5ab866b11b6 0x13e15c826704aa))))) (q (q (q (q (w 0x70c3cd84a30f2d 0x123c1fe84a10ace 0x1e4c5728471023a 0xcb41be899105da) (w 0x1e5421d80e5084a 0x15ac2b687990f1a 0x165412a84f3009e 0x2dc442a88b50f22)) (q (w 0x99c58f81230e66 0xae15c802b0f12 0x10ec027c0e515d1 0x15b42b5878d0f32) (w 0x2c7c09187330b26 0xae4015878b04ce 0x13e2c9804e8057 0xa3a029c4710921))) (q (q (w 0x1e743ba879509be 0x48c39985950056 0xae15c8267163e 0x1e5a031c00b112d) (w 0x7040e186ef072e 0x9c24b8ace80cf 0x99c0338b1e8113 0x19c2015c02b0572)) (q (w 0x1c2a033c5950b26 0x1cea054c7f70716 0x10c2065c6eb0716 0xbd424940df875a) (w 0x44605c89b8821f 0x290c24a867908e5 0x18ec4688855147a 0x164c2318a050cd2)))) (q (q (q (w 0x10e4589428f8b2a 0xb6e041811c85b3 0x25041be432f844e 0x2c3c407433186f2) (w 0xcde41687010e86 0x89c47680871319 0x147423a433b84aa 0x1fdc17a88348783)) (q (w 0x11ce189840487c3 0x12b62ca85930cc9 0x472257c1710a5d 0x19a444944b181de) (w 0x2e40f1822a8a57 0x2bcc0cc81488c73 0x2e22332c1db03c6 0x25c4e3467185ea))) (q (q (w 0x19e615a87bd0b26 0x24b444bcb750629 0x258602585ae9283 0x8a2027c43b009d) (w 0x61458349b9895e 0x22f40b780bf1252 0xac15a81070206 0x24162ca89049477)) (q (w 0x133624d8a2d0999 0x28f625082ed120d 0x200a571c0b90279 0xac08d80c30ce2) (w 0x164c5bb46718716 0x2ce627185b49627 0x525abc3891625 0x128c4244b718222)))))) (q (q (q (q (q (w 0x164c4394b77906a 0x2e1e21d86fa90e7 0x2ad440182f5051d 0x10ec51983ad065a) (w 0x56c58780e511aa 0x20bc3ee877302de 0x472147c02b02e2 0x2c3e5b186718ce2)) (q (w 0xcb41dc8ab51005 0x2354519828f075a 0x1fc4587881301ca 0x5c4417816f074e) (w 0xc52147c7050056 0x11c1be8853113a 0x15c440b43a78096 0xf4c5b1889c961f))) (q (q (w 0x30c4c6840507c6 0x16da5c4c17102de 0xd4c25b4b8b80b6 0x12de2b58aa886a7) (w 0x4ea5c6c4bb0ac1 0x29725c7c92902de 0x2e460728a5d8876 0x1cdc5c783430f7e)) (q (w 0x16542c981110242 0x6dc57987bb0056 0x2e4e19682b5037a 0x2e5608e821f0365) (w 0x2e5e1bc89d10096 0x2c1e01580bf160d 0x56c3e284a310e5 0x22f405c822b13ce)))) (q (q (q (w 0xa4116802b160e 0x7dc5cb82b50f9a 0x6dc579802b049e 0xdec17682b5037a) (w 0x2e405f868090e7 0xde44398b9293cf 0x21ce15a86f30f76 0xd0c3758b910df5)) (q (w 0x164c5b88b8f0246 0x6ec0da802b0b2a 0xcb40e086f70dfe 0x70437b8379059e) (w 0xdfc1cb838910e6 0x21ce5b88b8e8dff 0x23f25b8c42d1179 0x7f41134b91876e))) (q (q (w 0x76c1124b938ac2 0x14ec2578224972f 0x2b243524b9983b6 0x20c425188448d4b) (w 0x2e6e00a86809593 0x6d40dd8a8f0026 0x1bfc2c986c6973b 0x164c35284fe8d8f)) (q (w 0x5430b46a58dfe 0x6ec0da8a8f0026 0x5bc05f8222973f 0x1bfc2c986a69743) (w 0x1f141258b9e8d4f 0x92c00a4ba39036 0x4c00a8630974b 0x94c5d3c827001e))))) (q (q (q (q (w 0x2ea60c281b50496 0xad4015826716e1 0x2e565ca802a96e3 0x165435588ad1125) (w 0x93c57981b70de6 0x2eae15a81850056 0xedc3dd82f51629 0x1243df85af0f8e)) (q (w 0x2c5ca80dd020e 0x1ef44848ba316e2 0x6a40d9815b04aa 0x93c579856b0f96) (w 0x2c5615a81850056 0x2c543e7898f0f8d 0x2c565d582b50dfe 0x127a5b8c98f0f9d))) (q (q (w 0x99c58b40d781ae 0x15ac5b84b17962a 0x2e4431d87cb0d42 0x1bfc15a83330d3e) (w 0x2dc615a87c705ea 0x1efc5b889410f75 0x2e8c08e80dd0206 0x4405c8b1702e2)) (q (w 0x1f343de8b15001a 0xac15a82551752 0x290605c8a40962b 0x2c5e5c789e7065d) (w 0x249c01884110129 0x2744078806b025e 0x30c113889d1142 0x2c5c00583a7139e)))) (q (q (q (w 0x13d44918566812b 0x159a5b8c37300d6 0x2dc41bd8a170646 0xe9c04a85af1436) (w 0xac3dd8b170016 0x26e204ac2b509ea 0x263c04b87cf0a6e 0x233c35087cb07ee)) (q (w 0x234c31f863b076e 0xad42ca82f50d3e 0xccc37f84f50056 0x263428c84ae942f) (w 0x30c113822902de 0x2dc627a802b04ce 0x2dc43de8a170f8d 0x1efc246809506d2))) (q (q (w 0x2a0c4834095856a 0x19943478187119e 0x35c237847509b6 0x5c42ca83690666) (w 0xad43e387bd0056 0xbb433c4a178316 0x285c3dd837d0cf3 0x2fc06189090096)) (q (w 0x18041128929012e 0x1efc04a87c502e2 0x25637f802b056a 0x11d40cc89f9038d) (w 0xde42b8890900d6 0x41c1a1889d0b5e 0x285e3dd8b170016 0xf0406b8b130f89)))))))) (q (q (q (q (q (q (q (w 0x2c44e80970f7a 0x25340238229044a 0xda437f82670362 0xac27a8095142e) (w 0x133c24a4a83856a 0x190443c84fd06d6 0x25c1fb8653124a 0x41c0d9811d02b6)) (q (w 0xbd437f85950b26 0x133e05c811c86d7 0x2dc6494813b16c6 0x2dc65b8800d171d) (w 0x2a0c484836b0f89 0x22743de84f5142e 0xac04a8b71020e 0xad43e682b50f8e))) (q (q (w 0xd9402c4095962a 0x2c4a1b2c04d0862 0x41c08e80970dfe 0x285e26f8a7286d7) (w 0x16543808835105a 0x1fbc50b86f69507 0x1cf25b8c5950fee 0xd0c1b246b78d6e)) (q (w 0x12bc1b5894316e2 0x70448481b31506 0x145c0098b990022 0x13d458a81bb036a) (w 0x25409186b70ada 0x1bfc0158107113a 0x105c05a80d686cb 0x28542b0832b0992)))) (q (q (q (w 0x6c4025822516d2 0x2c0e0847506ca 0x474058889d0022 0x6d428b80131732) (w 0x2540838b150376 0x1fd205ac02b09ea 0x241c4198b131296 0x19bc49284ff0942)) (q (w 0x201c4e3846b05da 0x227408e8097016a 0x16542c9800b020e 0x21ca05ac6ff0056) (w 0x24744394365904e 0xac05a836586ca 0x2540dd81b5162a 0x2c541b2802a816b))) (q (q (w 0xd9604a81bb036a 0x2d6c2b083eb082d 0x13fa1b5c0c30162 0x164c1b584a1150e) (w 0x25458a86ff0b2a 0x27243f3436b8056 0xbd417d84e90eb6 0xfd41fb890d07c2)) (q (w 0x28cc3fc46b78b2a 0xcb435b873d1326 0x8940d8804d1246 0x293419181fd120e) (w 0x11fc2508b5b0ac2 0x234449284ff09fa 0x164c23586690cde 0xcc05a86ff0b2a))))) (q (q (q (q (w 0x13d45cc80c3012e 0xb7c02c83170056 0x4c09181c106d6 0x2c540dd8365123a) (w 0xdae08d8095036a 0x13fc3fa817d0d0d 0x175c49288b70e22 0x19d433782ed069e)) (q (w 0x29cc072843b1466 0x1d2c1d78893138e 0x1cac403812313da 0x1f844128709102e) (w 0x2c4061836b0ef6 0xac2ca8593012e 0x2d404a81c10dfe 0x217a1b5c3650066))) (q (q (w 0xcb455a8403124e 0xedc0728a33100e 0x49c4f6874b075a 0x2c37f84f50246) (w 0x205c0e087090452 0x4c0ed8845016a 0x6ec1b281b5104e 0xac1b58227012a)) (q (w 0x7f400940b5962a 0x89c05a891d095e 0x6ec1b2836b0452 0xac58a8095036a) (w 0x266c55a409589ea 0x15dc3ff83ad0b1e 0x1d0c407804f11aa 0x13f42518ac909ba)))) (q (q (q (w 0x11ac337892509fe 0x47406e81070092 0x89c0fe81db03f2 0x92c09186010452) (w 0x99c2ca859302ae 0x2542a586ff0056 0x15ac471404f8016 0x1aac45684630872)) (q (w 0x128c2b884ff101a 0x1804113881b03ce 0xac13385950b26 0x4c00880950dfe) (w 0xb3c0dd81b5009e 0x126c24286cc809f 0x128c5d181710456 0xad411686a70942))) (q (q (w 0x6ec0da80950056 0x2d41978b8e816b 0x4445c740b58056 0x13c05a832f8496) (w 0xccc213404f8056 0x101c3e383ad016b 0xdf43dd82f50f7a 0x29043df8b8f0092)) (q (w 0xbb408e80dd1476 0x1a8445a88551232 0x1f140ad84a309fe 0x16542c986010452) (w 0x13c37f802b056a 0x1f121b2c0950a96 0x7dc251822b02e2 0xa40c282650d4e)))))) (q (q (q (q (q (w 0xad40278365045a 0x13e04a854b0056 0x1f1448382ed138d 0x8b435384a10946) (w 0x25404b86ff0b26 0xac02780c30f7a 0x11d42664365856a 0x147424d436b8cca)) (q (w 0xdac0a7818703ce 0xd9411284f504ce 0x2fc04a854b0366 0xad4015804f0172) (w 0xbd42f586a086cb 0xe9c25187bb09fe 0x164c0d983650f8a 0x25404b86ff0b2a))) (q (q (w 0x1ef405c80bf117a 0xad4015804f0186 0x11bc29087ca86cb 0xfd424883ad0a16) (w 0x13fc35088d110aa 0x1f1436384a30a46 0xd940ad81710442 0xad42ca85930f7a)) (q (w 0x30c04b80950dfe 0x1c1a1b2c02b009e 0x11bc28585211126 0x56c1b281c10922) (w 0x22b442a802b0442 0x23441fa83ad0d56 0x165402780970d42 0xdae04a86a50a46)))) (q (q (q (w 0xdac231c8930e01 0xac0b883650382 0xdae2ca86ab115a 0x22b41b584a308c5) (w 0x70404a85950d56 0xdae015817106ca 0x118e2b6856b1219 0x17ae251898f1059)) (q (w 0x152c2f5846316ed 0x234429544638946 0x128c380846307ea 0x16542c9836b09fe) (w 0x70404b80950dfe 0x13c015817106ca 0x1ffc2518a9486d7 0x164c0b8836b0df2))) (q (q (w 0x30c04a86ff0b2a 0xd940e0802b009e 0x2014292880886d7 0x22b42ca846a88c7) (w 0x164c37f84ff0d56 0x2a0c2b683368a57 0x1fb41b281c10246 0x185c1b581b3074e)) (q (w 0xac02780b9017e 0xcde04a852b0946 0x4c1258b9708e9 0xcdc26684850282) (w 0xd940da81bb06d6 0x152c02780b9017e 0x13e01584f5012a 0xde404ac927082d))))) (q (q (q (q (w 0x28b426680d7142a 0x2c40fe81db08ea 0x11c3008225113a 0x4c0d9824b0096) (w 0x2a3a19bc1710016 0x20843158b8f0496 0x2e9449443658386 0x6ec410833706ca)) (q (w 0x5c40e081c3036a 0x2c1c05c814a866f 0x24a40fb824f0456 0x6fc0dc8af30056) (w 0xd9615a804f0f92 0x126c06b850506f1 0xdf41bf867886d7 0x11c44e804b06f2))) (q (q (w 0x13c19b83650366 0x241a1d3c02b02e2 0x5c428289c30622 0x135c26e84bc8a57) (w 0xc441fb865312ee 0x13c3e4859505da 0xad4015889d0f7a 0x17ae19984da897b)) (q (w 0x15c436087bf0d16 0x12f448384a10aaa 0x11bc0c587c70b26 0x1f34116804b06d6) (w 0x14ac3dd8097049e 0x2bcc0fb822b074e 0x11c44e81bf0372 0x5c41b2800b0366)))) (q (q (q (w 0x13c15a83370f92 0x11d40ed82250056 0x12c023889d06d6 0x2bcc1b2800b0366) (w 0xcdc3e481b9037e 0x13c01582b502e2 0x141c1b38770866f 0xdae1c58b1286cf)) (q (w 0x1f1c1b3837f0d3d 0x19042b585710f7e 0x1341fb84a10ca6 0x56c0d88097120a) (w 0x76c45e8225044e 0x6e457985951162 0xcc43dd82f5037e 0xcdc3e2804f0f92))) (q (q (w 0xad4015889d0f7a 0x139c2b687ce86cf 0x2e0c0b185ef0b8e 0xccc28387bf06fe) (w 0x62c26b84db09ba 0x56c0bd84a10366 0x21e44bb8495091e 0x16541fb86530c82)) (q (w 0x1bcc3e087570572 0x6e457981eb038a 0xbd402787c9037e 0x11c4015889d0f7a) (w 0x58e15a83370f8a 0xd9c3e587c712ca 0x13c3e483310f76 0xad4015889d066e))))))) (q (q (q (q (q (q (w 0xae61bf86ca82f7 0x1efc17082e50d3e 0x14842b58571079e 0x58c32987cb0c82) (w 0x47404b80b907ee 0x1f0c2ca87c708ee 0x1f1419887bb05ea 0x7dc44e87bd066e)) (q (w 0xac0bd824f0402 0x1f240df81b915e6 0x29ea0bdc2b5009e 0x12842b8834506ae) (w 0xbd40b189050f96 0x1ef402787c906d2 0x56c3e38097113a 0x4744f3804b0366))) (q (q (w 0xad419b87c502f6 0xdfc4e341638056 0x192a1d3c59306cf 0x1f2c2b583a70996) (w 0x13c3e4802b16f6 0xe9e15a87bf0f7a 0x1f2c25ec53d0a41 0x23441fa8a99075a)) (q (w 0xdfc4af846b0cd2 0x1efc1d382ed06f6 0x8840b187bb0686 0x1f1c23b81b302b6) (w 0x47404b89e70096 0x164c44e87bd02f6 0x1f143e1802b0b2a 0x6fc0dc8af3066e)))) (q (q (q (w 0x58e15a804f0f92 0x3bc3df8a330e6d 0x1241bf86810206 0xad41be837b065a) (w 0x36a0bdc16301ba 0x7ec078812f16e6 0x9540618227162e 0xc841cc83310062)) (q (w 0x1f0c19b802b06e6 0x6fc0dc8af3038a 0x58c15a804f0f92 0x164c52e40db82f6) (w 0x954113417b8b2a 0x764081894103f7 0x36c4e8868113ce 0x2bcc19b802b0f76))) (q (q (w 0x13c3e481bf0372 0x148206dc163056a 0x764458820108ee 0x2e4419987c68643) (w 0x2141904331856a 0x1efc17a83310f96 0x1a0419d81030f7a 0x2bcc19b87c50056)) (q (w 0x13c3e481bf0372 0xda40b180dd056a 0xeb447e432181b6 0x1f1c23b83330a42) (w 0x7ec10087bd05ea 0x1f1401581db044e 0x6fc0dc8af3066e 0xe9e15a804f0f92))))) (q (q (q (q (w 0xf4c5c482e10625 0xcc2189c02b07aa 0x26343de433185ea 0xe9c3e583130662) (w 0x11c08381b30f7e 0xcdc3e283210022 0xda40b180dd056a 0x36e0b1811b01b6)) (q (w 0xd920b1c4390f9d 0xac06d800b02de 0x92c0838b1681b7 0xad60e18821173a) (w 0x70c410832f1739 0xc4e06d802b009e 0xeac09384af0831 0x30c0fd81fd03b6))) (q (q (w 0x274442981b30b5e 0x2c00880470092 0x70419b82b50626 0x70c4108b9d0496) (w 0xad606d802b009e 0xd0c40980e502f5 0x48c2d78747065a 0x227408e80bf13ce)) (q (w 0xcdc027802b056a 0x1c12015c0db0386 0xcdc41781c10ce2 0x36c0e1802b0fe2) (w 0xe2c14742b5809e 0xac3f881c10e0a 0x3c43a380470366 0x36c0e182b50626)))) (q (q (q (w 0x218c2aa402b809e 0x18a416c88b2809f 0xa3e05b822681b7 0x20aa15ac4471621) (w 0xb6641388230a4a 0x18c445985251501 0xb640078013002a 0x4c00a814085b3)) (q (w 0x1332189c485001e 0x75c366432182e2 0xcc600a813a865f 0x149441f43378026) (w 0x10f440b43659086 0x24c427d43a78e96 0x164c23884a30a22 0x6860d085ec8833))) (q (q (w 0x184a01fc135007e 0x14943cd452b8bc6 0x16542c98a6e8a7b 0x261c351898e8bdf) (w 0x1996492898e8c27 0x19c615381d70505 0x89a33cc35d08cd 0x8e011816b065e)) (q (w 0x16562ca859308cd 0x151e0f081d70a8d 0x89a07dc0fb0ce1 0x1a1e0ef828300fa) (w 0x2512351c1870999 0x2f411346a5876e 0x1ade0b882248d4f 0x89c114816d065d)))))) (q (q (q (q (w 0x166437086108d8f 0x119c45386108d97 0x158455285668dc3 0x1cae06186008dff) (w 0xc4a413c1d10425 0x18d242fc24f04ae 0x207400a8013001e 0x54007813c90c7)) (q (w 0x4c007875c90e7 0x8923f5c7eb002a 0x11c435248a783b2 0x22c629b85608d4b) (w 0x28454c88d908c9 0x18b421d8764916f 0x24a62d18870920b 0x21c2108c02b0421))) (q (q (w 0x3c30b49318056 0x250e40d8013002a 0x1b924a5c0151501 0x19ca4cdc02b0b36) (w 0xfac2a446738056 0x5e40f881449387 0x150448049ed8906 0x14b40a24a15935a)) (q (w 0x122c243855e9477 0x297611c877c9483 0x2692537c8f7171d 0xe343b649a582a6) (w 0x10fc3124a7b8b36 0x2a0e1248b249503 0x14214bc2970531 0x14627f84fb071e)))) (q (q (w 0xa660db81bd0ec1 0x2a1e221843f0c5d 0x2a0254ac2970b05 0x142455444438886) (w 0x27f60b989fc9503 0x2a9644481710d45 0x14602885270a9d 0x16ea351c6a30935)) (q (w 0x135a119c23d0466 0x10e42344ab592ee 0x16e431982fe960f 0x16061a1858085ff) (w 0x319c34306f1 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14794586003383372562438),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,62265435792441515950202938),(17,68915671629080378624761991),(20,12416393279),(21,516155),(23,111612913877163),(31,30225912776728252397215784),(32,124824321182498850242396171),(39,4722911475605470675000),(40,281390219170917801837840683756764079176960251846262818),(41,13208386729564038815782),(43,111611974123661),(49,981886983818403975),(51,563009331277561885),(68,128106460790951),(71,65289853396423623583121544),(74,72543556027690973073178768),(78,3122240453370060352856836095339397995703648263),(84,1135020365459718225),(90,104576031423285595711594522),(101,927827294809628700),(107,8523413693231168536710),(109,5111766427230119391718450898919450),(111,990912328102002771),(123,707150362641645626),(125,6899906541816393212043),(127,2596457946922180315549132560752669),(135,13208337187767973437478),(136,101167352160403),(152,80273610948643),(157,91819019944070),(158,94018043199622),(159,98416089710726),(160,124804368777350),(162,14905419600110310195234),(163,92918531571846),(164,95117554827398),(165,99515601338502),(172,194620672491619),(177,1135012665455501376),(178,1324114368224616454),(186,1089998115900416135),(187,1035927981128999046),(189,409868252249038874),(200,19949416044135956002979846),(201,1342130966965354539),(202,262473513392650549699564290058),(206,102266125508746),(208,247606446115881701447854997514),(229,95),(231,981902926401323098),(234,2268352339660451890939053325606752623699876118982595723289),(242,1089971177462849682),(243,1089973376486105234),(244,1089973376620322962),(253,968374537145204799),(264,11437499272096421175334),(269,105563384447004),(281,123617129618052973334986786),(298,14429921343),(304,1116998273120780440),(305,3449203),(314,8486466149785069477952),(320,544751652661578232786224021644),(327,968375087236792473),(331,123617277192009961460531234),(332,117659824955478),(343,9335151509361906786461),(346,4612231017758202462237),(348,623996742093014362358306898001),(349,1801475039548620854),(352,1441220604597854264),(364,76171477310752275358351477),(365,12013715603),(366,14794739153262386675778),(372,136904567341208),(382,846849518089057877544720253000),(383,2069018727022511956627962493747206),(384,4722659247084544401430),(385,1121523315976560841),(386,132505044328583),(393,124806650757288),(399,940909389972882971943957397558),(400,9150666051479267631272),(402,8597218685024632193230),(407,8412557571359201657000),(408,68915413320611904489603206),(411,8412526040113757872262),(412,12175256455500821782538),(413,569517405434962012344515870783),(416,1040455773166624934),(420,1612398074918617126),(422,1630361895557636173),(425,2434149150677748454006948261855266),(428,121510666264714),(429,623996742093014362358575358152),(430,480499473734255572127530993735287724851229),(434,9298249016208954138736),(435,941322696703655958),(437,3800421135786686201873),(461,113813212446865),(465,8892357580805304320145),(467,9150566931049000927325),(468,13577380165530571079783),(474,104575551798932480008347677),(479,12470404365078758055954),(480,1859763),(484,69521315270132641979064454),(496,9298194954321929101383),(500,125359158403281),(517,1026940026482163865),(518,1121521666105204940),(519,684627416971264024),(521,1121521666105114777),(522,9298280542513911234761),(524,2454458798891753094050231674724402),(533,968382784086392978),(534,102266863435911),(545,14942425704639981224002),(548,2515266406971510306941989988876316),(549,1026942225773822109),(550,5050916748228279681007576045568060),(551,1139536064882999453),(556,193521630543951),(557,34760011924705551143452694),(559,34760602292582301121044559),(561,9298249001915302977622),(566,4464621029226627661841),(569,69521204589668203077222534),(570,1982691),(571,1884387),(572,1585386929964130384),(590,1044962121573064870),(596,2454431560583041301546289728946210),(598,563013729324072989),(599,9187577558970179969191),(600,10537320595),(602,931039717589282765553613455432),(603,9334890271995076182182),(604,13282196226605859799080),(606,8966135550450710519986),(607,1085494518957400233),(612,1080992019110232232),(613,138554640031945),(614,9150666051479267508390),(615,12282183827),(626,127006076387463),(630,13429788193594314162220),(633,125358755668103),(651,15369437304),(652,134704335896755),(655,1035939526940385414),(661,11695686131284848214050),(663,9187577558973266985127),(664,297140974714950986839901093940),(665,511805950012342414503419297276739015213122),(666,13724936103172250435636),(670,9150404784419448447030),(673,1121515068766748853),(674,1135043461982863572),(675,9298262511619103187123),(676,1135043461982617785),(704,8080624277619236724887),(712,108208048433037489554079782),(714,23623073855),(715,237503102304318),(726,14351864145614343323654),(727,1035945575932575878),(728,14499438098204019736582),(729,14647012050793696149510),(730,14315123789751604543522),(731,14942159955973048975366),(732,15089733908562725388294),(733,15089887040847405711394),(734,15532437764030356406310),(735,968388282986971275),(736,316950433453550337364362575928),(737,3547451),(738,2596457946921700691196017059119164),(739,14499591230488700059682),(742,34155069318474329386786830),(743,6936818044362321772691),(744,3547409),(745,3186967),(747,3547417),(748,3186971),(750,3350811),(751,3547421),(752,14647165183078376472610),(753,14794739135668052885538),(754,3187043),(755,3187015),(756,3186983),(757,13355924648408021327914),(758,247605539200120032794440384522),(759,1585329197415915537),(760,3252597),(762,133048557895696),(763,3350827),(764,100066094661648),(765,14757656497436332810258),(766,837768498281513018),(767,16617053857906804222975521130776256530),(768,127005942538390),(769,1121530463808848081),(770,132505110683753),(771,1400676665629884486),(773,3547447),(774,3416379),(776,14020088512500852293692),(777,4612194984015327526972),(778,576522881019273278),(779,1035908187906162790),(782,3088705),(785,3547457),(786,14942313105852063088706),(787,2028448957264014187361744988487686),(788,1089951383434608754),(789,1080944184179867760),(790,702641815480746012),(791,15052993570294320398402),(792,1116972981198831736),(793,120410483581067),(794,80273610948714),(796,133602945056915),(797,3383631),(800,3481935),(801,3514703),(802,3187027),(804,23623245903),(805,7896143326083057901707),(806,1139547611231617208),(808,38689869402194035402792982),(810,3514711),(812,13356005721448725102666),(813,3416411),(816,3514715),(818,1914098568693375056),(819,8389353534),(824,6899906541816393212058),(825,4722789854223926706202),(827,105564727378072),(828,1427417853996326543445965668910607908921950237),(829,132501621375120),(831,3449191),(832,9799024774),(835,6936818046012461760659),(837,3383659),(838,3416427),(840,32342381650910976496230442),(847,100949254004974105169363023),(849,1117024664487215270),(850,284758551638698843234070356047),(851,968375087236792467),(852,4464621029226762076216),(854,3383667),(855,3416435),(856,35063092006408789468790858),(857,287236849347507371761057022026),(859,127005942538418),(863,264950301641537240492568870991),(865,37783396497491137959264312),(866,1135039612819472587),(867,69823878640316744065187990),(868,1080985420631179408),(869,37783396492988639789695036),(870,1026919683100868776),(872,819741454247182390),(873,96718788228421268221132829),(874,968379483135492160),(878,576512433712513084),(879,190773858123838),(880,38690238458685344117915708),(881,230906032537662),(882,233105055793214),(883,38689869442725882024812606),(884,38689574245281106435366974),(886,626472622171585122908373622984),(895,9298280542513306992820),(904,381132867843024945416319464148066944294922),(917,127008022921399),(920,176480206962750),(936,819735405792378934),(938,837749804301860922),(940,136904768684149),(942,927821796849270862),(944,963869287847886934),(946,981864992377716826),(948,7822338331537795268742),(950,38690238422652149052342334),(952,1135039612819472588),(954,4612172458869559615517),(956,119861331779735),(958,576512433712513080),(960,1135006073687965820),(1013,927840490828922958),(1043,93695994050526330485137430),(1061,1504246261309063238),(1062,196819561537603),(1063,196819561537571),(1064,175930249584699),(1065,13893189833),(1066,3383655),(1067,563001634830401565),(1068,3449209),(1069,119857035821084),(1070,1080983767806247005),(1071,1121521114201645228),(1072,228707009282110),(1073,98967590600810),(1074,1040449725517127830),(1075,4722911482202540343352),(1076,1693419988130340967),(1077,227057741840446),(1078,4722911482202540195896),(1079,194072393007166),(1080,70375053066302),(1081,8412526040113959207050),(1082,1080990364070625361),(1083,2028448957264014187371642338213922),(1084,3481959),(1085,316947410622438425180156444710),(1086,4722911475605470429240),(1087,4464634545523806421054),(1088,100615380738099),(1089,74962256293719262832951494),(1090,1040456872678252694),(1091,1026940026280861894),(1092,127558852821175),(1093,4722789856972907175965),(1094,235304079048766),(1095,38689094494807957900247062),(1096,8855139778499468304443),(1097,193521630560273),(1098,102266795728959),(1099,69521278372141447976665222),(1100,1855549573239013441),(1101,1878064824006098994),(1102,14429905050),(1103,11437526296992653131814),(1104,118211393167510),(1105,68311392898444387619962934),(1106,1121523864993988761),(1107,828762948898177171),(1108,963850593868234838),(1109,1441222253865304123),(1110,3514721),(1111,3449143),(1112,1139547611231748280),(1113,1134987379708313724),(1114,3383643),(1115,284754622187009191975177347097),(1116,105565599572026),(1117,119859653386330),(1118,864771402066083904),(1119,1040449725382910154),(1120,1035933475129811008),(1121,75264487681049130479779979),(1122,125908511481958),(1123,128107534688406),(1124,37783396492972694857809976),(1125,1090003058870067217),(1126,1878064273109434418),(1127,3449175),(1128,3383639),(1129,3210102807980673679430),(1130,409872650295549978),(1131,127005875388566),(1132,2892119),(1133,3416445),(1134,1121530462063755417),(1135,1878060425422848074),(1136,100615448510550),(1137,138551418585212),(1138,14315123807345938333762),(1139,842272097908883580),(1140,7637816823416519590027),(1141,963870386017198219),(1142,824241204979908742),(1143,102814740168794),(1144,12550586507),(1145,117660697100374),(1146,100615649837142),(1147,102816686727315),(1148,2892111),(1149,355822857697239054),(1150,3357699279667662995482),(1151,1139547611231748312),(1152,16644571265),(1153,2941271),(1154,8043483057952845250653),(1155,127558852591799),(1156,15503646890),(1157,968367938263400582),(1158,8929260079443331440723),(1159,1134992872366907451),(1160,8486340029205837258813),(1161,8929061886975671803965),(1162,12550717579),(1163,8929206021953145167936),(1164,13208413754460270542886),(1165,16644964481),(1166,16711983288),(1167,102815545606278),(1168,842274297670213779),(1169,1080983221473689744),(1170,3481969),(1171,131955691233424),(1172,66526762369086),(1173,127007553347719),(1174,119860660584586),(1175,1121528813870399654),(1176,70375053066299),(1177,1855553423341846584),(1178,21270183513565901537836806884918157372),(1179,15200693613227263098936),(1180,136905573728361),(1181,2028404384168011861222355525255174),(1182,13872528070710057934904),(1183,3088755),(1184,8486484176286797348998),(1185,1035926881885814886),(1186,2170475350252355925755882562535503),(1187,114363102060679),(1188,13651153631026661179442),(1189,8929251051358054056050),(1190,12483649674),(1191,12483608714),(1192,94904919870141509616984090),(1193,1116976274834137143),(1194,13355960682703672369194),(1195,100615380688935),(1196,1049465171377447046),(1197,1035947225669755014),(1198,12550717595),(1199,1085492868750647503),(1200,8486466158037581258886),(1201,1693419988129865753),(1202,1261591),(1203,8043325401174595018807),(1204,14020102025498824900637),(1205,109413957591175),(1206,11806492734451232522295),(1207,16616688715103144019930474951534026758),(1208,981851245260513335),(1209,13651108582383788974135),(1210,842273747109200022),(1211,3481963),(1212,12483608731),(1213,13651113095330943262770),(1214,1121528814205788361),(1215,13577380161131920351249),(1216,9298248997517256466510),(1217,8080511659036887793722),(1218,11437733460926311882774),(1219,14020088508102268911676),(1220,9150449786876590481433),(1221,11208441991),(1222,8486470663288824971398),(1223,1657393389933256784),(1224,127008023109834),(1225,8043744272225300602907),(1226,7084252354570109820987),(1227,14429667475),(1228,1026942225639629000),(1229,1909594969065898043),(1230,14698070163),(1231,1080969475833266320),(1232,981890280272166974),(1233,1585337445967970333),(1234,1116998273120706712),(1235,127008760971335),(1236,13577366650333306880080),(1237,1504264403250921486),(1238,16913006721),(1239,977398780709625990),(1240,3023201),(1241,1094477526070509718),(1242,136905573990569),(1243,4612231017210527072312),(1244,9187577558970179969174),(1245,70375053164606),(1246,38689094629935189986885658),(1247,4650209049288385189583074884517069763633700946),(1248,562999986703908926),(1249,1135043461982658745),(1250,7505387856700126030729720984199195),(1251,576508586428514326),(1252,2028466291749516060052333485178886),(1253,1441218405574623257),(1254,1558314196654440474),(1255,1392809),(1256,114363102093451),(1257,4722789871818260496458),(1258,576511335945879578),(1259,1657386792527913033),(1260,576504738070741062),(1261,576529478088900637),(1262,316950433453550337912641912888),(1263,38690238436163497690366014),(1264,576512435524599870),(1265,38689094494809606832078874),(1266,8486475169637500305608),(1267,12282159242),(1268,109413756493959),(1269,1121523865061089449),(1270,14905496164052754554914),(1271,13208413754460270772294),(1272,100616656699542),(1273,414378999977336854),(1274,1121523315976634537),(1275,1044962122311065769),(1276,1121523315976364201),(1277,8560329705974331457736),(1278,127008761307271),(1279,1121530463808970968),(1280,1080992019110232231),(1281,5111783787408652626005323712725159),(1282,4722780861869488390166),(1283,10257078785413855985670),(1284,544999333566333008),(1285,8486466158589753491590),(1286,1040450275608510671),(1287,1121528814205984976),(1288,1612380482799722594),(1289,4464634519132775612441),(1290,134703060787329),(1291,563012083009699857),(1292,1540278906819895321),(1293,8597218683924583366790),(1294,2535581007851665260734022372622370),(1295,13577366650333239771215),(1296,75264524642109967228846280),(1297,4722929484504475615291),(1298,3039579),(1299,128457260727661745998151750),(1300,118761684885575),(1301,118761685926041),(1302,127008761258150),(1303,8929206035155875692742),(1304,8929264583050610270409),(1305,3357667750071486357530),(1306,1121523315976626377),(1307,132506990485703),(1308,12322848430735546228806),(1309,1000293334991506301463919132706),(1310,127005874790471),(1311,846853145309238580850876645446),(1312,16711983320),(1313,12618090917005437362255),(1314,1089990971021205705),(1315,8929061901822569136274),(1316,114907555807294),(1317,8560329705974532849870),(1318,1139547610493149365),(1319,123314123368387317909225538),(1320,76171514204266814009647305),(1321,38689906390261073732845630),(1322,127008761233513),(1323,842273746773524627),(1324,1121529912375042229),(1325,68725785501755),(1326,4722911470105966133303),(1327,11806479223652350410805),(1328,131957033582792),(1329,1044962122311327951),(1330,13208765036330985783399),(1331,118211460325511),(1332,1103507267192979656),(1333,1228827),(1334,921139219441970303187357958226),(1335,102816686727306),(1336,1121523865061097589),(1337,62129655496721),(1338,13208413748962376736809),(1339,111230362982074064168689772),(1340,1094493471136735379),(1341,37783101309054662545489937),(1342,9187564043225576104141),(1343,127008023118031),(1344,6863017558368784269427),(1345,11806461178467314008089),(1346,819754099772031030),(1347,15053106169082238533698),(1348,9187564043226314367183),(1349,886441239347285044675279118434),(1350,1089990971155439762),(1351,125357279051911),(1352,74962256293719262833090758),(1353,1589841044790116432),(1354,67964488917103644906019612288522453026),(1355,576522881690484753),(1356,1540294300586926102),(1357,1540294300586926150),(1358,27808651550416138681237526),(1359,1139547609419415733),(1360,1121528813870399686),(1361,13761568335255637671942),(1362,1117024664487215287),(1363,1121523863249158325),(1364,8929061902373466046630),(1365,9150404751430072582169),(1366,114852675792881974466011165),(1367,1026938926433222791),(1368,100065289355292),(1369,11806492703664504217625),(1370,1914089222441812010),(1371,13651153631026661310546),(1372,576510785585651738),(1373,127006881423459),(1374,968373985577353270),(1375,10336018579),(1376,14698094739),(1377,126456052400262),(1378,13356056711),(1379,127558852821161),(1380,9150675058121249792105),(1381,842273196279382070),(1382,36574175471412439782047769),(1383,1049465169229701254),(1384,1103514961828012178),(1385,4464621029226761879569),(1386,14698602643),(1387,72543260848257297793810571),(1388,98416425255046),(1389,1026926829993615506),(1390,1035930181091541126),(1391,6863008549519725232191),(1392,986402129056063623),(1393,824252750187544710),(1394,1035930181091680390),(1395,981886985562701887),(1396,4722884447410435317786),(1397,7933032306231595057286),(1398,8929061901821495361671),(1399,56826413423925238221193362),(1400,102815814008966),(1401,864790096045736000),(1402,7084391996402309595200),(1403,105565666361408),(1404,864793943195304000),(1405,12550586515),(1406,12550611091),(1407,8043645166094993940544),(1408,138553096110173),(1409,824250001677009043),(1410,131955220422673),(1411,12987084357369613475920),(1412,133603548201018),(1413,102814740267142),(1414,58035302341040122541260863),(1415,136355750281306),(1416,544999332760772664),(1417,3800421136337516093462),(1419,12349530250),(1420,138548934844507),(1421,12282314887),(1422,12483747975),(1423,105565600006207),(1424,4243161012352271491098),(1425,837755298839748666),(1426,1441187619047702584),(1427,100949253964441708053258310),(1428,1117005966950203473),(1429,5111736709112615321188628100038700),(1430,9298248963432396005392),(1431,968374534997622918),(1432,4612231017210392862776),(1433,100617260548231),(1434,56826413423925238221193367),(1435,8486321992267675230262),(1436,960675626661731354803788120098),(1437,7084369478404239851583),(1438,864791194482761756),(1439,127008962691278),(1440,981890284097585215),(1441,1135012671428460607),(1442,864791193677455376),(1443,9335174027362191507637),(1444,104576031423286146071388186),(1445,4908912642396202648349303235002568),(1446,1121523315976249510),(1447,16617053857904990317674203731435069449),(1448,16913465473),(1449,1121502422369714342),(1450,51681409032217),(1451,4169428079254035750934),(1452,1117024664621293736),(1453,1121523865061171383),(1454,828762946549137542),(1455,1089987120784113843),(1456,128108541386920),(1457,120407731691654),(1458,1134975281925840971),(1459,1103483076057931942),(1461,8929075413172348158118),(1462,118207634555014),(1463,118210050842758),(1466,119860660609162),(1467,9298276032309361516649),(1468,102815545647238),(1470,963875885588070463),(1471,84122774093878),(1472,118209782366343),(1474,51683221053502),(1475,981863889845329936),(1477,1002755310541218761608228102150),(1478,1121530463808970936),(1479,101167351873674),(1481,9187523484988258820246),(1484,9187573055370552598709),(1485,8412526040113757634694),(1486,15302402228),(1487,1035953271574265958),(1488,101167352135815),(1491,1116991675178483832),(1492,106115288719480)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457762,get4 s2457762 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457762 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d3258ac1011151 0x2ad44cd4b4d82d2 0x6e43b04b6989be 0x29aa5b9c1bf16e3) (w 0x9c4964b7b812e 0x6cc561800b1707 0x2e460e5886a9713 0xac3334b958056)) (q (w 0x2e8e5c88618972f 0x134c2124ba58586 0x72c52d44d38b0e 0x2eb63d287bd1757) (w 0x72c1cb844713c1 0x2ec6492899a975f 0x2ece29d825b0ac5 0x2c1a5dac1230e79))) (q (q (w 0x2eba583c59b072e 0x1be40158bb50b36 0x2eb40e188030382 0xac4354bad8f4a) (w 0xed621d83b4975f 0x20225dac3db0a69 0x72c2cb4bb78ad6 0x2ede5d68bb68b2f)) (q (w 0xac5d1cba3058d 0x1c7411b8bb98b56 0x1e943de878b023e 0x2ef62b588049777) (w 0x25424c9c56d1325 0x264c33949518056 0x72c5db880503a2 0xa2c5d688090f16)))) (q (q (q (w 0x1ef43d28bbb0e7a 0x2eb62d587bc9327 0x12c4a749939326 0x214c3648378976f) (w 0x24c61cb89308d93 0x200c2d381290df2 0x1e944c981cb0386 0x125418d84b89327)) (q (w 0x14fc4af44b98922 0x14445da85149777 0xe861d083a2976b 0x72c01587311155) (w 0x1e945d588088747 0x7f450147318f7a 0x272c38e48ab8a5e 0x16ac4358619100e))) (q (q (w 0x11c428a4bbf8396 0x2efc1268b709783 0x1e944c981850056 0x14442a682c696e3) (w 0x56c3ff84710922 0x89c11486010392 0x1864357867f0162 0x21ac43086e3177e)) (q (w 0xac400856b100a 0x264c2d581cb0f4a 0x1cc43de8b71100e 0xa142c74b719006) (w 0x26ec36e8bbf8866 0x2dcc52685410a02 0x264c40185ab0056 0x1ef40e58b710f4a))))) (q (q (q (q (w 0x16ac4994b718e62 0x2f0e2b584749267 0x1ffc251886b1265 0x1e9440385ab0056) (w 0xe4c0288bbc9267 0x1fec3e986dd1132 0x21ac36086a10ebe 0x91c12185ab0056)) (q (w 0x72c3ff89330946 0x2a92028c7a5100e 0x1444c984f51786 0x1465b887310f7a) (w 0x22c444cc32b14c1 0xac3be464d8c9a 0x1df611687a50b56 0x1504264832b0ac5))) (q (q (w 0xe3c5274933949a 0x7342dd88711376 0x129c0cf851114a6 0x12443b08523094a) (w 0x2aa40ad81670a5e 0x13d43af87fb0fa6 0x218435788051326 0xac3ff86e30cfe)) (q (w 0x53c4994a4f8f4a 0x15ac4028471149e 0x13d40e589930ffe 0x128454b86f8949f) (w 0x13d45cc88b10532 0x2b64035864a8533 0x54c0128311038e 0x2aa44fc8a2d093e)))) (q (q (q (w 0x1804112829908ea 0x20043be8a4f02e2 0x264c5b884f500a2 0x1cc43de85ab0396) (w 0xa660c489f680a3 0x13b2188c34f09d9 0x7fc112434f8d3a 0x59c554473183f2)) (q (w 0x26864d087ce8efb 0x27de16882d507f1 0x1cea150c52b0541 0xe144e3452b8536) (w 0x32c23549f985de 0x111c054846a949f 0x1e5a5b8c467149e 0x1c125ccc7930976))) (q (q (w 0x1bde58286f70712 0x2c16223835d0bdd 0x10e45dec38b0fcd 0x19425e2c46708d6) (w 0x2aac3894bc78872 0x262438b4aab92a6 0x4c439498992a6 0x2f261768a9a90e7)) (q (w 0x293a411c8231295 0x11624a5c4670876 0x204a527c3891526 0x1bea549c8430872) (w 0x210a5e5c70b0872 0x1a5a5e6c7470536 0x11043174bcf8b5a 0xa6c3654441888a)))))) (q (q (q (q (q (w 0x2f460b68aa8888b 0x2f4e241847f0a9d 0x1e725eac4bb0acd 0x76c1474bd78cce) (w 0x151c2b14bd9849a 0x2f6e0e886728a8f 0x3aa2d8c5b10b91 0x1d42e4c5b30bb6)) (q (w 0x1cec15387ea8bb7 0x2a1411c8ba697bb 0x3c00a862c97bf 0x543154be18026) (w 0x14525f1c013001e 0x222a5f2c1d1076e 0x1f5443b488b8b56 0x204243bc80b0ec6))) (q (q (w 0x16da5f3c83d0872 0x15825f4c0e701d2 0xec43134beb8a76 0x2fbe21d873697db) (w 0x210a5f8c1a910e5 0x1d925f9c5a70b3a 0x2fd600a8013001e 0x20ba5f1c82117c5)) (q (w 0x20345fa4bf785ea 0x2fe61278a9e97eb 0x2fee39d84470fed 0x11ac23384390151) (w 0x210c223874697fb 0x204c1ae881497ff 0x205c39f88190ec6 0x118c2c2435d8faa)))) (q (q (q (w 0x1b32600c809100e 0xf742994c038a2e 0x204c5e3883e8a67 0x9c4c64bc79086) (w 0x2062602c229080e 0x119c5fe8bcb178a 0x301e5488404978b 0x1c1a07ec0fd0861)) (q (w 0x20fa604c7f30716 0x301a605c843136e 0x22fa603c309118a 0x2d645068a310b02) (w 0x23145318a911106 0x1606266848d0612 0x2f42441c48d180d 0x302c42048bf829e))) (q (q (w 0xb64434881a9463 0x75c5f18ba7065e 0x1c1459688689523 0x10125e8c70910ea) (w 0x3c1984c078612 0x10ec39d43318026 0x128c43e4c0b8fce 0x1ec456986f0981b)) (q (w 0x1e9a569c7b50f5a 0xe4c2994c0f9646 0x26ec43f86c1071e 0x14ce251886b1252) (w 0x26be01283fd135d 0x304648e8a031551 0x20fc41b836512f5 0x30561cb898e9827))))) (q (q (q (q (w 0x126a4efc4df13bd 0x2f820b6c16d030e 0xe5c5ff4be18e82 0x1b044dd887117a2) (w 0x305e2a58bff90d6 0x306605484470195 0x1d1a60dc9bb10e2 0x21fa60ec6eb072e)) (q (w 0x149415a4c1f8a4a 0x1edc3d987b50e6a 0x19443b242b58056 0x2e404b862911c2) (w 0x132e2b584ca9843 0x27b20fdc0c303f5 0xac13849ed8266 0x9ce015827284e3))) (q (q (w 0x9ba13bc02b04ed 0xac15d426f8056 0x206e40d8b9e8577 0x25fa593c45d164d) (w 0x11541da45a98b52 0x25fe1278b92876b 0xea24b4c59d12d1 0x115458343a98b42)) (q (w 0x29461718a50960f 0xd4a19dc0c30675 0x4d42f6435388fe 0x68609a81a08bdb) (w 0x219a4f1c02b13c5 0x169c54b48678b46 0x22de22b88b6952f 0x194252ec2b714b9)))) (q (q (q (w 0xac00b445588aa 0x194648e8a02802f 0x2dc2455c91d1155 0x202c1ae445788ae) (w 0x75601581d486bb 0x2d22413c02b104d 0xc9c528445d88ba 0x293e2d38a4e9407)) (q (w 0x29722e0c5990b81 0x166c3b645a58b4a 0x29465e388028edb 0xb645f084df12d1) (w 0x25a64318be30f02 0x21a252ec0bf15c5 0x2b8e3f887ed1302 0x2d264208c13105d))) (q (q (w 0x1c0a5b8c39717a1 0x13fc27d839709be 0x1f7c54d87d29727 0xea44094b9f85a2) (w 0x1bec21d86ea978f 0x22a4574862897a3 0x41406e88ef120a 0x30741cb8b8695d3)) (q (w 0x2e1e4dd887110ba 0x1bc255cc0e51571 0x2a5a539c7b114e6 0x1ab40ea4c138946) (w 0x165433488d1116a 0x1d4c38a87a7181e 0x1e943d087ad0f66 0x30120eac02b0f5e))))))) (q (q (q (q (q (q (w 0x26fa2cac22716be 0x1e8a4dfc65b0d5e 0x3943a64b5f85ea 0x308e49283a8980b) (w 0x30963d3843d0e69 0x309e43e89b716ed 0x30a615282a3174d 0xfdc54c82f5101d)) (q (w 0x30b626f83a89857 0x35a617c9f70fa5 0x3c00980150276 0x1d0c072880e9863) (w 0x88c13d811c9867 0x30d60d8819b14ba 0x247c08282210505 0x6cc343816f0276))) (q (q (w 0x81c0ea82cf186a 0x4a45ff81270246 0x77c09f41d58246 0x1edc26f87b0827f) (w 0x20c2539ca730f5e 0xd9423688350a4a 0x2b221b2cb11165a 0x21642aa8b770a4a)) (q (w 0x224c1cb866d10ce 0xd961b28bcb1526 0x305c015857514e5 0x7560ea81c10246) (w 0x210441d8a170e11 0xc840e081d51092 0x1bc20eac1bb08ea 0xac3d887ad1826)))) (q (q (q (w 0x17ee00485fa88db 0x285e43e8c271591 0xb643c084ad182d 0xa1415182a517c2) (w 0x1bc45828734854b 0x1ec43d487a10ea6 0x305c01587b70f66 0x137c03342a5854a)) (q (w 0x210441d874b17fe 0x48c09482a51092 0x1cc45b542a5850a 0xb2c0dd82a502e2) (w 0x28c20eac1c303aa 0x2c044dd42a5942e 0x70423685710597 0x285e09181d50ae6))) (q (q (w 0x21043da89310e11 0x7542b981c1142e 0x5c428e82249263 0x6ec4988321142f) (w 0x1d0a0eac1d5059e 0x21c44ed8875025a 0x14cc41a4875906a 0x199c2b888129263)) (q (w 0x7560e181d49463 0x892027c04f0f69 0x1a840e488551422 0x8a40b78b6e9423) (w 0x25a2539c0c304aa 0x89c11481d702ce 0x30c09182cf036a 0x754539886b0d9e))))) (q (q (q (q (w 0x218c6168be292d3 0x206e0da81bb1036 0x206a4b4c57312d1 0x17f44718be31762) (w 0xea22fec1b50376 0x128c26f84191422 0x1ebc3d6852508e2 0xac3db87b30f62)) (q (w 0x21d42518b928833 0x14a40dc86b0d42 0x211c41e883516ee 0x30c523815b1036) (w 0x7540e481d91692 0x218435785fd0382 0x206e4b486e30cfe 0x106440d80c3044d))) (q (q (w 0xce220cc96903aa 0x17842bb86370836 0xe440c6818f094e 0x1a844bb84fb09aa) (w 0x1db453d81eb16d2 0x2ebc015899b09be 0x20ec5d3870908e2 0x212442088330f6a)) (q (w 0x1064422877b104a 0x25a40dd81c1036a 0xe464b485fc8673 0xce45d483390496) (w 0xce644987088497 0xe4420cc1db03f5 0x2f2a0eac1d50496 0x20a42994391872e)))) (q (q (q (w 0x128c371867f109a 0x224c38145fd8a12 0x30b44ed8745025a 0x21ac33486a10bfa) (w 0x28c20eac24b03aa 0x17f642187b10056 0x7543d6802b10e9 0x28c442141d592d2)) (q (w 0x25a40ea85fc8c6f 0x15c41d341d58496 0x2c3a1d3c74b155a 0x4b43848849160e) (w 0x21ac33486cf074e 0x20ec26f87b50056 0x92c0ea88491082 0xe5c504412d92d2))) (q (q (w 0x1eb437885250946 0x53c3be41d58f66 0x220c0c185808497 0x2a920c1ca630682) (w 0x22fa1d3c12d08ea 0x6ec266458184a2 0xb3c0b882250a3a 0x92a096c12d074e)) (q (w 0x70c09643a784a2 0x205a2fec56f025b 0x1ed23bec80f178e 0x2e1a40dc02b08da) (w 0x48c094881b0ada 0x12522fec5fd025a 0xeb4176851512ae 0x253a40dc403080a)))))) (q (q (q (q (q (w 0x70c2fe487582b6 0x11d41d383208bfb 0x4b42fe856b0ade 0x111c33c412d8386) (w 0x21645b888708bfb 0x7543d846798dc6 0x1eca441c7b50f6e 0x1edc3d887ad183e)) (q (w 0x255e0f186a691c7 0x25a645e8249081d 0x1f3c3e585fd0e6d 0x1ee43e087570f92) (w 0x1f3c60f87ca9413 0xa0a508c7c50f92 0x6cc0e382210552 0x28c6082819b139e))) (q (q (w 0x25a4082811d025e 0xd962ba812d06ca 0xafc39686110e51 0x2a6456449698492) (w 0x25a42a9855508c6 0xd7446888db10b2 0x119c334866b0cda 0x25c0908a091602)) (q (w 0x3cc574435d823a 0xd7404b8a5088c7 0xd942ba8463023a 0x2e457d435d825a) (w 0x1a021aec35d06cb 0x4b408e812f1462 0x4842ba82ca8cd7 0x118a165c35d0cd6)))) (q (q (q (w 0xb2e1b282cb0212 0x1c8c394852510d1 0xd7636087270e5a 0xd962fe81210e69) (w 0x1e843a987b31106 0xac3db87b10f52 0x9241ae42cb8596 0xd7650882a510d6)) (q (w 0x15cc165c12d0596 0x19ae2b887a68bfb 0x924251804f0872 0x1edc3d887ad0e2a) (w 0x13e096802b0f3e 0x2a0a434c7e31261 0x4841c84883851a 0x24a44dd85711602))) (q (q (w 0xe4616585fd009e 0x210c3d888830e4d 0x18641c888838f92 0x4b42fe804f10d6) (w 0x4b41ae8a730596 0xd940ea42cb8ae6 0x1ea43d087530f66 0xd7401587b70f62)) (q (w 0x92460641d5825a 0xd7640787bf0e3e 0x15c41ae843910d1 0x1864360888317a6) (w 0x4b4284886b1376 0x13e16581d5009e 0x2c447b88f111d9 0x22ca0eac04f0052))))) (q (q (q (q (w 0xb2e3148617183e 0x2a4436e82850505 0x2b8c4e889cf036e 0x19e430a86c106fe) (w 0x4b4508886b1252 0x8b415243658336 0x13c1b282cb1242 0x15d440942cb83aa)) (q (w 0x75416588430cce 0x1dbc3ed8a1c83ab 0xd9605b88ec8597 0x11b20eac57303a9) (w 0x296c41a4391824a 0x51414486dc88db 0x213c43f83dd0c4a 0x2f4c23684a3109a))) (q (q (w 0x91c121838f0726 0x24a44dd86c10cfe 0x238c43586e3054a 0x13c0ea83911422) (w 0x288c42142a5825a 0x238c152812d1422 0xa9602781d50722 0x21e1158087148d)) (q (w 0x1f1c4cd84df1845 0x11b63e287cf0f3e 0x17f652d86670cd5 0x17f43f188291261) (w 0xa941c8850908da 0x18dc096804f03aa 0xa940ea804f0722 0x11520eac56f009f)))) (q (q (q (w 0x6dc01742a58876 0xbb4566815b0366 0xe243d1837b06f2 0x92456986a906fe) (w 0xe4401587ad0e2a 0x4b401581d50f3e 0xbc2b787b0805f 0x18b2017c04f0056)) (q (w 0x1f1a0eac10101e6 0xdfc3dd837714ca 0x1ee449485330c2a 0x1b8c33f84a30f82) (w 0x40c47088ec86ef 0x40c077885c8723 0x14cc1bd87ec88db 0x30bc1fb8a9905da))) (q (q (w 0x1b0432a837f17a6 0x21ac44689290c2a 0x14cc2b6835c8a67 0x2c42b780510af2) (w 0x4b408e889d012e 0x26ea1aec02f009e 0x1d0a299c6151816 0x56c48c85fd9116)) (q (w 0xdec02582ed0366 0x19fc2998c0f06f2 0x24a41bf89bb0dc6 0x1b740d283a88a67) (w 0x90c1ee862f0b76 0x213c606887f048e 0x19fc35084a3109a 0x21ac3608bd30dc6)))))))) (q (q (q (q (q (q (q (w 0x14cc1bb87c4834b 0x4140788107025a 0xe4c0d243778092 0x69649489bb071e) (w 0xbc027857906ed 0x21d448c404f86ba 0xdfc3dd837b05da 0x1b8c33f89290c2a)) (q (w 0xd961b2840e86ef 0x9921bbc1a506ed 0x2d740a3814b0192 0x69430b414786ca) (w 0x2fbc3df41a5917a 0x13c08081a486cb 0xea61ae812d005e 0x26ec21d80ef0e85))) (q (q (w 0xddc1ae81a5101e 0x4b4017804f0752 0x14cc07c85fc8a67 0x1eb43e2835d034a) (w 0x4b4017804f06ee 0x2d43dd404f8752 0x1fc205ac7c70f7e 0xbb417a837f06f6)) (q (w 0x25c40183f71252 0x223408e889d0caa 0x3e6027802f105e 0x3c43d8888b0e8d) (w 0x26ea0d2c7c9020a 0x3e40d2862b08da 0xbe027802f025a 0x2acc43e82890951)))) (q (q (q (w 0x21ac30c82491506 0xa942b98844809f 0x29cc4788807012e 0x15bc42b884881f3) (w 0xbc09687cd01f2 0x23c40908a3081f3 0xbc09680f90e96 0x3e42ba881681f3)) (q (w 0x133c31840f9805e 0xd7601780f9034b 0xdde015843b1375 0x21ac33481210671) (w 0x205c1bb874b0056 0xbc1ae88410f6a 0xd0c52483788673 0xbc1ae87b50056))) (q (q (w 0x18543fa43398672 0x1ed401588410672 0xbc0d2802f06ba 0xddc078874a834b) (w 0x3e408387b5102e 0x18c207cc02f034a 0x69401780f90202 0xddc077874a8673)) (q (w 0x270a1aec8170f6a 0x18c21d4c5210ad6 0xce40d280f906ba 0x3e43188103005e) (w 0x18c2017c1a5005e 0x4ba07cc101020a 0x4b447881c50162 0x115421c88e6834b))))) (q (q (q (q (w 0x25c07d87611046 0x47402589cf0372 0xbc2b981a50b5e 0x12241d285068673) (w 0x4c17182e7090e 0x66c07d89cf0372 0xbc0d281210672 0xd7617a87f28673)) (q (w 0x273c07d81b917e9 0xbc0d283390336 0xb841f18472834b 0x22740d2433987a6) (w 0x4dc09c8514834b 0x1661cc805888e7 0x1112299c04b06f1 0x111640c873f1602))) (q (q (w 0x17fa2fec9051375 0x294c28a83190a52 0x11c41db83f300da 0x202442388351166) (w 0x2f4c21a843717ce 0x26ec4948667173e 0x98c42c888d0caa 0xedc5e0406d8dc6)) (q (w 0x18de610811c8bff 0x18dc21c84cf1165 0x1f1a31bc1a50ade 0x19ae3e287cb10f6) (w 0x1d9231bc5730c6d 0x69631b81a5099e 0x1ebc26e81a112a9 0x12ac1bf85070592)))) (q (q (q (w 0x155423c85290942 0x25dc33486c10aa6 0x194c46882490c46 0x2c41fa87150cae) (w 0x14408e83b7012e 0x1ea43d687b3113a 0xcc096802b0f3e 0xfdc1ae883088f3)) (q (w 0xc644e4435d9532 0xfdc1fa877705f6 0x12ae54c88311532 0x12aa19cc3391319) (w 0x216421b8bd312ca 0x1b8c4dd89290caa 0x22740288033111a 0x4b401781a508f2))) (q (q (w 0x12ae37682ea88f3 0x6cc0dc81bf10e5 0x148c29081db0442 0x27cc1248b11075a) (w 0x2c402880970e2a 0x1eac3cf889d023a 0x4b43db84390cce 0x1cb231bc56b08ee)) (q (w 0x2c040278679823e 0x1f8c4dd8435086e 0x2e5c41a87cf0efe 0x15ac09686370056) (w 0x11e623c81a5005e 0x1d5215fc2bf1621 0x103a31bc02b099e 0x22f42fe89cb023e)))))) (q (q (q (q (q (w 0x1ca22fec86b0c32 0x133c2fe46ed823e 0x4b40d284790c6e 0x16ec123855488f3) (w 0x12aa294c5291656 0x22ca255c2e50732 0x7e42c745fd8cce 0x27b231bc1e703fa)) (q (w 0x21f424883950c4a 0x6340e284a90df6 0x144426e83b109ae 0x1f540e486370a2a) (w 0x98c33f87631016 0xac430868d0dc6 0xe5640a84710f4e 0xbb417a837b0fcd))) (q (q (w 0x2c4111815b10f6 0x1c7c0f5824d072a 0x6e44e58bf51022 0xd441bf8a5b1032) (w 0x26ec43886190866 0x203c09687bf10d6 0x6fc40a87a70056 0xe56017812d00a2)) (q (w 0x540ec824d044d 0x272c38f80ad037e 0x1efc43586190372 0x4b43d3802b101a) (w 0x69423c802f072a 0x2284255840a8ec3 0x206e05b83391036 0x11c440d89cb0e3d)))) (q (q (q (w 0x98c52d88191022 0x21ac37186190cfe 0x203409687bf005e 0x206e40a802b101e) (w 0xd3449e804f0e3d 0x89c4dd822d049a 0x6fc2388bf503b2 0x1b0434681b91022)) (q (w 0x4b43df886b10c2 0xac40787630faa 0x1d8440d80bd0f4e 0x11e43d3802f102a) (w 0x296c40c404f834a 0xd363d387bf0ad6 0x4b40d28479009e 0x10c20d2c575009f))) (q (q (w 0x153c1d684a10d8a 0x1b04219837f14a6 0x21ac4dd887108e2 0x1e7c01587c50f8e) (w 0x11e63e587cf0a4a 0xafe29282bf0dc1 0x2564247837b16bd 0x7ec36280510942)) (q (w 0x14441d681c90862 0xdfc42a86ad0a1e 0x9242a988670d82 0x111c39a811f0e2a) (w 0x149415f84710866 0x1eb43d987b70f5e 0x2a5215fc4790056 0xb5c2838a8709ba))))) (q (q (q (q (w 0x91c09b84a1063a 0x26dc4a4854f14a6 0x1b8c13186cf0a4a 0x21ac3608bd306fe) (w 0x4dc52d87b2826f 0x26ec2198431075a 0x6342dd413790e2 0x1ddc41c8a8709b2)) (q (w 0x149418b87b30fbe 0x153c1ad82470af6 0x1b14250848710fa 0x297c5e98137065a) (w 0x1864360868d06fe 0x21ac43089bb10e2 0xde41e1895e826f 0x4dc23c43178b5e))) (q (q (w 0xbc02781a5057e 0x20ac18b4137825a 0xc5c0e280a8862f 0xd3a18bc4330862) (w 0x12840d1854f0a52 0xcb436284d509b6 0x1a341bf8351062e 0x26ec43884710d82)) (q (w 0x211c41e886b10c2 0x20a441a877f0fc6 0x11e427a82bf026e 0x4b4017804f034a) (w 0xdaa09bc04f0ada 0x1eea0d2c6f1012e 0x15c409b427584ea 0x257c1ba404f809e)))) (q (q (q (w 0xafe082804e826f 0x4043b280db1151 0x3dc22240db81ba 0x36c03687bf102a) (w 0x4040a3406d84ce 0x4b410382bf00da 0x1cda036c577009e 0x274206dc7cf088e)) (q (w 0x3de4388c1b06fe 0x18b215fc02b1305 0x40c07a88b313b6 0xafe0848107057e) (w 0x1b218bc1070721 0x118a036c04f057e 0x13c0968105028e 0x22a215fc04f0202))) (q (q (w 0x42415f434f828e 0x21541a442bf809e 0x5c0ad866906fa 0x7140d9847108ce) (w 0x1eb43d987af181e 0xd2602380490056 0xe540e283791295 0xafc0858049005e)) (q (w 0x274419c435b809e 0x19a41bf835b0186 0x42c1a4886b10e2 0x42e15f802f009e) (w 0xfcc1a4c2ed06f5 0xedc3ae865506fe 0xac373888d10e2 0x1d543148617069e))))))) (q (q (q (q (q (q (w 0x4b408580f10eca 0x1cd2085c2bf009e 0xac3d987a71642 0xd6e44b837a869f) (w 0x252c1b5cbbd0df5 0x19a41bf835b038a 0x1441a7886b10e2 0xd6e0e2812e869f)) (q (w 0x20c353840301b2 0xd3c077808500fa 0x4406e802f01de 0x4b415f804f0216) (w 0xafe02485ae8217 0x42a18bc3ef062d 0x15cc036c06d0ada 0x71415f80168217))) (q (q (w 0xd3e015875501e2 0x71415f886f17f9 0xae21a7c34f0bfa 0x152443382e105ca) (w 0x89c291848b045a 0x20c03e80850a42 0x4b41a6856b069e 0x11dc036804f005e)) (q (w 0x1064586407d8216 0xae407880f68573 0x51c0df81c50372 0x1b42b5807d009e) (w 0x3de096810b005e 0x29e4085c3a90d4d 0x1f407b8083010a 0x13e23b806d009e)))) (q (q (q (w 0x13e027857100d9 0x15bc3da802b1119 0x2a6421c86551092 0x2e5c424406d88aa) (w 0x21142b9856b0f6a 0x474403809700da 0x1b60278817113a 0xbec17983bb17d9)) (q (w 0x19541a883f707ea 0xac44688711376 0x1dec42285750f6a 0xcc41988250fc2) (w 0x227408e8097100e 0x1b402786310ae2 0xe7c319406d899e 0xb0c440827080fb))) (q (q (w 0x127a07bc6210c1e 0x41c08e414788ea 0xb0e0ed84bc8573 0x157a17dc0930231) (w 0x1224283434d8b16 0x2f41e4434f890e 0xd8c2c6877086eb 0xe4614c88be86c7)) (q (w 0xe56068808d0c5d 0x272165c4df0595 0x2c1a3409d8002 0xea62b78992873f) (w 0x3321e4c29b130d 0x22c5a744198116 0x1e5a045c0cd019e 0x11163c486ef0b52))))) (q (q (q (q (w 0x27d2231c4bb1495 0x414315447988ea 0x66c56144bd8202 0x14a614d861289b3) (w 0x210a2a4c9890f09 0x20622a9c5a10b32 0x15ee41e87f708ba 0x3fa2c6cc051031)) (q (w 0x1eec3e784df0b36 0x1f2439b87bf0f8e 0x166c42040ff8396 0x48437845998b32) (w 0x17f60e586de8b53 0x30456c460f88ba 0x1b0626389ea8c27 0x1bca36fc1cb1269))) (q (q (w 0xbb455d4761960e 0x249459384d5143e 0x1b3c36b863b0d16 0xccc4c384df0712) (w 0xa3e12c828e8daf 0x27822a9c5531091 0xe2440947658396 0x223c3c2477b8fce)) (q (w 0x24da3efc1cb0a92 0x16ac3e4481b8516 0x72c4dd48678b4e 0x21ae44887c890d3) (w 0x1fda437caab058d 0x16642a9452b8a56 0xe361c685288aa7 0x117401a805d0bb5)))) (q (q (q (w 0x18ec45a836d0842 0xccc1c584690cd2 0x5cc24f45298396 0x72c4de430f861e) (w 0x176e0c2864c8b33 0x1fd2326c779044d 0x2f409e47799302 0xfca3fac22b1702)) (q (w 0x72c23543f38396 0x119e0e5846688d7 0x109243ac1cb1125 0x72c21144258396) (w 0x10860e584208847 0x1192234c1cb08d1 0x72c1fb44658396 0xfe60e583f887ef))) (q (q (w 0x109a1fac1cb07e9 0x72c1b644278396 0xdbe0e5836e86db 0x215a1b8c1cb06e1) (w 0x72c2e248578396 0x21fe0e589b68b8b 0x223a354c1cb0d51 0x72c43648838396)) (q (w 0x1b8e0e586e290db 0x2232430c1cb10c1 0x72c372488d8396 0x1ace0e586b28dcb) (w 0x28fa447c1cb13c5 0x72c51c48918396 0x1dd60e587749127 0xbf2226c1cb0899)))))) (q (q (q (q (q (w 0x72c43842fd8396 0x21ee0e5887a90e3 0x2e1244bc1cb14a5 0x72c5aa48a98396) (w 0x1b2e0e586ca917f 0x19ca471c1cb152d 0x72c2d246738396 0x239e0e58a7a8b4b)) (q (w 0x2da2482c1cb1251 0x72c26949198396 0x1db60e5876c89a7 0x27da36ec1cb0db9) (w 0x72c44549298396 0x24c60e58bda9117 0x277a49ac1cb1819 0x72c61549378396))) (q (q (w 0x252e0e589a29293 0x21f24aac1cb1789 0x72c4ed487d8396 0x26060e58c2e92d3) (w 0x4b24c1c1cb137d 0x72c370412d8396 0x13e0e5804e8dc3 0x2d2335c1cb0cd5)) (q (w 0x72c1ae40b58396 0xbe0e5802e86bb 0xdda30ac1cb0c29 0x72c4e943778396) (w 0x1b60e5806c9337 0x72e2d381c3107d 0xfda2a1c25b0a85 0x76c60149a38caa)))) (q (q (q (w 0x19363268520936f 0x282c1bc800b06b1 0x150e2a18b9c86b3 0x158a12fc20104bd) (w 0x1a9a4ddc24f16ce 0x131453446a783b2 0x11a24dec5670ac6 0x71a4dfc381086e)) (q (w 0x231c264406980d2 0x270e0c2824a918f 0x27261278b671719 0x283a4e9c53f13fd) (w 0x5f41a941af835e 0x276e5ad812c86a7 0xdba4efc8db10c1 0x27861c4846b11f2))) (q (q (w 0x2c449088f1171d 0x15bc3e749218052 0x11a24f5c43913c7 0xac58449ed8716) (w 0x1454512842693eb 0xde402c804c93ef 0x5bc0ef813a80b3 0x1f3a0efc229044e)) (q (w 0x23441fb4a098a4a 0x28462b987ca9417 0xccc327865b0841 0x25c54c8439076e) (w 0x1f2c3dd89e30f8e 0x1e7c4fa85750f7e 0xbb41b349e38056 0x278c1b3c37d06f2))))) (q (q (q (q (w 0x10824f1c0970b26 0x2a64327865b13d6 0xcb4015879f012e 0x27d43e583b713c6) (w 0x278e015879f15ee 0x164c4a588d907ed 0xac57b879e9297 0x28760b8849e93eb)) (q (w 0x472511c173123d 0x28c65118a2592ba 0x1cda51cc30d1259 0x47406e80f311aa) (w 0xedc4f1802b0f3e 0x2e0c4ae48d593ea 0x1e7c46a8a1093c7 0x5ec39b48d58056))) (q (q (w 0xac3cf80dd01e6 0x284603583aa93eb 0x28fe46a86d50f79 0x29263e685491661) (w 0x1ac527837b0f75 0x1f240e384a10112 0x10e45248b8d0ac2 0x1f3c3df817702a6)) (q (w 0x273c3e58ad103ca 0x15cc2b785750366 0x2ec05986130336 0x1ef412a80c30182) (w 0x796015879f11aa 0xac3cf827f0239 0xcb451941e583ca 0x1cdc3df837d06fe)))) (q (q (q (w 0x3cc084830b14ce 0xac3cf80dd15f2 0x4ba309c8d50f7a 0x6ac0358b3b054e) (w 0x66c4e785bf0506 0x184c08e80b3147e 0x7ec015879f0f76 0x184e46a87bd03ca)) (q (w 0x1ee43ab89eb0a51 0x4343e386130b26 0xac3cf81210de6 0x1f3c36b817693d7) (w 0x15bc14289cf0366 0x66c0e282830f92 0x3040598a3f025e 0x27ac39b843b023a))) (q (q (w 0x1e7c3e385750f7e 0x1ef40f281fb0056 0x27d20f2c61311aa 0x4243df86130666) (w 0x1f1c015879f03ca 0x16661db859883cb 0x2512309c3b7084d 0x2f3c27648d588e2)) (q (w 0x4c0078b9a93d7 0x1cc17c819093eb 0x21344e2803b0346 0x17ac26a8515091e) (w 0x1a34357867f084e 0x11c431e863f0cb6 0x16ac57940738666 0x285431ec1b90347))))))))) (q (q (q (q (q (q (q (q (w 0x18fe2b38563098e 0x13c42af8a150345 0x26b44be84c5138b 0x5dc2df894e92fb) (w 0x68c2b7824f142b 0x25f41758a7d14ce 0x29044af89ad030a 0x219c0dc89010c7e)) (q (w 0x7fc0d581a28c7f 0x14fc2b189b512fb 0x26d64d6863f1202 0x157c1f285010b1d) (w 0x26b443389010a7e 0x11c43038826947f 0x1f143e387cb0f0a 0x15bc45c46078b56))) (q (q (w 0x12844d686071483 0x25c2b1822d0abe 0x100c20082ed0186 0x274c2b589b5147e) (w 0x18fc43389010a7e 0x1a9c0d14607935a 0x18dc4d6858f0356 0x131c113812f08a2)) (q (w 0x257c28385570aba 0x30c2088409081a 0x114643389ad0ad6 0x55c0a881550345) (w 0x2b941fe811c8c6f 0x29f422884f306f6 0x26b4206895f09de 0x181c31b88670812)))) (q (q (q (w 0x11442b789ac88a3 0x2c4b044519202 0x3742114607833a 0x25862d587c48c7f) (w 0x180a4dac5ab0f8d 0x26b41cc82eb0a7e 0xe764808637073a 0x14042ac83590b1d)) (q (w 0x141a1acc4c50976 0x11444be8359138a 0x24041ce8185135a 0x15040df81a28ab3) (w 0x26b427885010ad2 0x158c2a0863c938b 0x15644e28507098e 0x219c48089ad073a))) (q (q (w 0x15662d587ca873b 0xe764d6856d0739 0xc8c17182e1110d 0x6144be42e3873a) (w 0x27162b689ac8647 0x28fe25d8bc30931 0x228a524c56b1359 0x15bc45c82110b56)) (q (w 0x12342a584f5135a 0x56c32b860b045a 0x11d42ac849b1536 0x2e3451f82ed1492) (w 0x22ec2288bad0976 0x257c1f589ad138a 0x163a451c39d0c6e 0xfac4d684f10356))))) (q (q (q (q (w 0x14142b04a3f873a 0x7fc0c281a294a3 0x294c281858e94a7 0xfac1f48a3f14a2) (w 0xe7431b837912be 0x140e4338901135a 0x256c47e802514d5 0x15641db837b05da)) (q (w 0x1ef419689ad0ad6 0x140c4e287bf08a2 0x29340094451873a 0x273c5b081b91586) (w 0xe641a3800b0096 0x27144d6886708a2 0x16ac48087c30a06 0x2e34191828088a3))) (q (q (w 0x104c02483eb07da 0x13bc02b834705d6 0x228c50781af1332 0x26b448088670c6e) (w 0x140c4e282e3073a 0x15e43381c508a2 0x10344ad839f06f1 0x198422e428186f6)) (q (w 0x15c2d587ba85c7 0x137451386528647 0x11c417a845f1486 0x9b4230845c873b) (w 0x17c40d181eb176a 0x63427686990372 0x1a343578b270bd6 0x1a0c33e86430cc2)))) (q (q (q (w 0x152c4d68579091e 0xc8c43384f51202 0xef4213426d88e2 0x1a6c2d68be9073f) (w 0x63c0c684ed0d2e 0x198434685eb026a 0x114619986830cfa 0x117e1de81d313ed)) (q (w 0x11860c7818d13d5 0x13b61398bbf08b9 0x1a5434985c30cc2 0x15e422f84610bd6) (w 0xf7428745038666 0xecc347869104c6 0x16b423088e50bd6 0x213c28180e901ce))) (q (q (w 0xb4417882f908a2 0x26b42bc848104da 0x11c4191886709ea 0x29b41ee86b088a3) (w 0x13543478263083a 0x11862d587c0883b 0x3a6074818f09d9 0x108222fc0e708bd)) (q (w 0x18bc1d98427083a 0x3a422f85b90d7a 0x1244247802105e2 0x19fc330884d109e) (w 0x1a5434786930b86 0x155c263845109aa 0xd2c27785070942 0x11c41ce8bad081a)))))) (q (q (q (q (q (w 0x18dc43389ad0af2 0xccc23089010a96 0x15ac2ac40218646 0x26b445d802101d3) (w 0x25844d689b50ada 0x292a010c9ad1482 0x283c277840d1786 0x15c4d680210976)) (q (w 0x8631b88671202 0xbb417a8aa112c1 0x15ac2ac83b711a6 0x24042048bad06fe) (w 0xe842b688bb0666 0x26b431b8021136a 0x11d21cec32310ce 0x18f21cec39d1492))) (q (q (w 0x26b425d8b4d168e 0x68a1d0c8671202 0x14140dc81bf168e 0x10764338901135a) (w 0xc9c1ce83a506c2 0x15c31b802107d2 0x1c5c05087848043 0xe76555854886c3)) (q (w 0x25c248890306b9 0x7e4398822702b6 0x27fc192855e83f3 0x28dc1d089e486bb) (w 0x26b41ae85890b16 0x2404010840100ae 0x26b42b7805108ea 0xedc28483ad10ce)))) (q (q (q (w 0xd742c589ac8743 0x26b21d2c02100ae 0xe861d080e981d2 0x26b41d0856d1175) (w 0xfa620e85068743 0x26b448080210699 0xf321a6c86707d2 0x25f42c743e99696)) (q (w 0xfa4172853f137a 0x271431b802100ae 0xd3425d84c7098a 0x26b4480856b10ce) (w 0xf942b583e888a3 0xd3426284bb08a2 0x219c0108057135a 0x2fa21a6c9c51202))) (q (q (w 0x213c426842705f2 0x19fc33086bb091e 0x1ac434786930a6a 0x29242ac847109aa) (w 0xf5c0f5856f1172 0x12ec17581a312c2 0x15e425084c5098e 0x152c31b8867135a)) (q (w 0x68e4da83331202 0xccc23887590d61 0x240401088ff0ab2 0xc1c1e642f9935a) (w 0x25844e9849905d6 0x68c47f847505f2 0x137427884ef136a 0x219c01089ad069a))))) (q (q (q (q (w 0x22ec31b89010742 0x61431e41a3938a 0x27fc2a084bb0ace 0x219c01089ad1202) (w 0x9b446f867c860f 0xbd44a28351091e 0xc940398bad0d3e 0x15bc28388b90942)) (q (w 0xe840108057135a 0x26d423888bb0666 0x68c074830712c2 0x1ce20e8867138a) (w 0x240401081850acd 0x219c4808073098e 0x2354250855e80e7 0xe943598bad0a46))) (q (q (w 0xccc23880730866 0x22ec1d08021136a 0x68c074830712c2 0x1ce43389c51202) (w 0x123c17a835d1759 0x1284291868f0cfe 0x11c417c86b109aa 0x1cc26e89b50666)) (q (w 0x68c074830712c2 0x15c48089c51176 0x861d088670042 0x1c0202bc56f0f59) (w 0x23fc23c40739442 0x8419140e9898e 0x3a40dc87ea8043 0x1da20d1c9ff0a82)))) (q (q (q (w 0x4c00784ef0606 0x6bc5078313002a 0x122c2a081a312be 0x3a64ff89d301d2) (w 0x68e28385890abd 0x1b8c33f8349091d 0x12840108b5d1676 0x18d42b5882308e2)) (q (w 0x131c0098015001e 0x15bc586426d869e 0x250c136822d1746 0xd3c010801515e6) (w 0x560dc81a3098e 0x131c1ac8a671429 0x158c0ff856d049e 0x15bc0d180150a82))) (q (q (w 0x1ecc22d87a6802b 0x9b61db83f88347 0x2eea00ac0e90029 0x5600a86030916) (w 0xedc3f280c30805 0x2e5440d42f9875a 0x1cec2b787a30056 0x158c262822d055e)) (q (w 0x2fe43f584f10abe 0x98c37142af8d82 0xbe444b43078a22 0x1fbc3f3802b08e2) (w 0x1fcc2b7856d0f46 0x8415785230a6e 0x3a400a87ed0f76 0xeb41ae87e4855f))))))) (q (q (q (q (q (q (w 0x144428a8be50a46 0x74423886e304c6 0x1e8c3f787e70fe6 0x1fb42b7856d0ad6) (w 0xabc3c487bb056e 0x3a601080e9002a 0xabe27f8b910d41 0xfe2179c2f3091d)) (q (w 0x277c2c142f98caa 0xc9644d88608647 0x2a9a1a6c43908cd 0x96c5f5434f83fe) (w 0x157c12f856686b3 0xd764bb86e484bf 0xc8e26f859b0645 0x2e421d0c39708d1))) (q (q (w 0x1fe21d2cb7d0042 0x264c404834d0aea 0x15bc1d286690042 0x10ec21243a59326) (w 0xf5e0b981b2879b 0x111c4c789b10741 0x1cf4400856f1012 0x4a437c83970246)) (q (w 0xe961d289930b4e 0x6c414181051629 0x15845b9834f03ee 0x12ec24d8499004e) (w 0x8045b943e5900e 0x257c362837887d3 0xfa45ea8a4b07d6 0xea43fe899307ca)))) (q (q (q (w 0xe9440188070976 0x70c2d287bc87cb 0xfa61d288030f16 0xe9447943e587ca) (w 0x82e10584b8883b 0x8d414b85110d12 0x2e8c36e887904c6 0x200423886e50dc6)) (q (w 0x10963ff875f0ff6 0x1ef2228c6431119 0x1e2c0108b7d084a 0xea440483a5100a) (w 0x200c0e183e907ca 0xfc26b43a5874a 0x25dc11a857d09aa 0x11c43728ba30dba))) (q (q (w 0x845be87bd1002 0x1ffc1d2852d083a 0x1fec1d4880907ca 0x20144c982670f16) (w 0xfe4c9857308ea 0x1b821d2c4390ec9 0x1e643ce879b088e 0x1e121d4cb510e66)) (q (w 0x245c05a43e5888a 0xedc1998426816b 0xfa63c687890f2a 0x272a20ec9df0b0d) (w 0xe0c31744258c32 0x236454c4383870e 0x111c3b2438788d6 0x3941e644458b3a))))) (q (q (q (q (w 0x117e4d1888c879b 0x23e4234446185ea 0xac43844798d3e 0x1076146841c8903) (w 0xa7614e829f0b69 0x1804114816f005d 0x4740b784bc853f 0x13144ba81b3098b)) (q (w 0x77e47881de898b 0x2454276c9e70989 0xa0a277c4c5043e 0x2c6c0d98221097a) (w 0x5c402744f1898a 0x154c2788279044a 0x2104277856f1636 0x13140cd8a5c84f3))) (q (q (w 0x80c257427984f2 0x884141856f0ca2 0x15cc13c84ef098a 0x66c484800b097a) (w 0x13b40cd81b309da 0xd761ae84da84f3 0x12f63da82390f3d 0x298a262c45b0f7d)) (q (w 0x13b606185bf0a0a 0x295a277c1d1111d 0x2d844e844f18172 0x286c0cd86068a07) (w 0x2c5c0058503113a 0x140e0a9814f049e 0x28922a4c5050a65 0xdec4ac819d0176)))) (q (q (q (w 0x1524567813d0a0a 0x224512819c8aa7 0x154c282837b128e 0x2841c340898a92) (w 0x15263d387150f66 0x1f6a193c3270755 0x154e16982d709aa 0x53c2abc32b0991)) (q (w 0x1aa22accc110ac2 0x26ac3fb457d8712 0xb8419585468b73 0x75c0f086ff0992) (w 0x6fc0dc86cc8a8f 0xc1a301c1d70be3 0xe243b6430788e2 0x18f613e81b28c6f))) (q (q (w 0x4fa136c2f504d9 0x25ec408468f817e 0x87448e86028d2f 0x1a3c11089148c07) (w 0x1a6e21d87648d33 0x151a1e9c3e707a5 0x78437f8909030e 0x66c301821d03ae)) (q (w 0xf4c2b1421d8d1e 0x131c37f43d3951a 0x1b1c45544c784ae 0x1b3412b84c70452) (w 0x131e34c81d703c2 0xba648e825905d1 0x11a22a3c4551025 0x2d5c3d246039362)))))) (q (q (q (q (q (w 0x21c401587b10f46 0x5fc2ed8aa88d1f 0xd4e18e83528bb7 0x76c29d864d14b1) (w 0x2c4a7464d849e 0x13e2354c17101ae 0x252a27cc3190636 0x159c15a46b18142)) (q (w 0x123c1fe820d0942 0x2b94238811d092a 0xc2418588550f5a 0x11a401f866904aa) (w 0x49c38a84470d62 0xdf417682070b26 0x1edc3d7837906fe 0x79409187350ada))) (q (q (w 0xac2b887b3056e 0x2841fb420d8aea 0xc240318ae4856b 0x19a446882b5007e) (w 0x48c1068c0f08d2 0x1c541bc837f0b26 0xbb415b81e5024e 0x1ace015837d040e)) (q (w 0x1d4c3da823f0e21 0x1aee38a87a90f42 0x1aec2b3808914c1 0x1cd409486f110a6) (w 0x2b0c12a86750bae 0xad401f83090616 0x303c234866911a2 0xdfc2c98123041a)))) (q (q (q (w 0x794093871506f2 0xdf410382ed056e 0x70c1d540898056 0xcc0cc80890696) (w 0x25c05d83fd0d02 0x1acc1858ac3023a 0x234415a803f0612 0x303c38a84690cd2)) (q (w 0xac0948123024e 0xadc0f282070b26 0xdfc1be82ed10a6 0x23aa044c20d06f2) (w 0x836012819b15d6 0x1a0405d89c7007d 0x164c04b8025041a 0x794103812705da))) (q (q (w 0x25ac34042b5856e 0xad408e88f10202 0x2241bc837f06fa 0xad62ba892c8113) (w 0x15cc0e18a450755 0x31c1a1833f0b7e 0x9415a43ab8d02 0x49c09483ab0016)) (q (w 0x1c7c3588818856b 0x1ac43a443ab8e7e 0xeac22d8729108e 0x15d44968b0105da) (w 0x49c09185730ade 0x4404b82b703ca 0xad410380bb007e 0xadc0f28207065a))))) (q (q (q (q (w 0x4044f18680856b 0xad408e88f10212 0x18e0918062856b 0xc241d683270801) (w 0x5dc210833f0b7e 0x262c45a8681018e 0x11a406e8669023a 0x164c3d38c0f1466)) (q (w 0x1ec41cb8735065a 0x262a193c02b0de2 0xc9c1a18755085e 0x6ec1038123024e) (w 0xadc0f281c10386 0x12c4a643278056 0x1e9a193c3270366 0xac06e81031466))) (q (q (w 0x258c2b387b48757 0x19b4250892310b2 0x271c23588e305da 0x1dc102803f0a46) (w 0x47404b807f0176 0xb3c16687150756 0x48c39a8397024e 0xcb41038593064e)) (q (w 0x70c3d887ab173a 0xadc0f281c10de2 0x22604482b50056 0x1fdc5fd8603131d) (w 0x164c3f787f10ade 0x1bdc091802b0f46 0xad615b81e50252 0xad415b81c303c9)))) (q (q (q (w 0x2dec4ea40898112 0xad62c983b708aa 0x1ac52284ed15ad 0x8342df8ac306fa) (w 0x47405d87510336 0xad401f84f31596 0x11d43cc87910192 0x15bc3ce84390ae6)) (q (w 0x1e0c3c485750f1a 0x2b2a106c0890056 0x15d408e88f113c6 0xa0c0d581c6856b) (w 0x2b0c4e78ad117aa 0x2bc06a819b0ac6 0x1ccc14d83a916fe 0x49408f8afd0f0a))) (q (q (w 0x83438981270052 0x46c2b7879d0ae6 0xac3c18789056a 0x9ec11540898112) (w 0xad60b7895c841b 0x3ec2b786ff00d9 0x15cc50d821f025e 0x4140cd89151212)) (q (w 0x2c406180bf0b26 0x221a07dc08913ce 0xc9e2b0895b07d6 0x286c10f806d0ace) (w 0x12402581b31212 0x279c06180bf0b26 0x1242c983668093 0x30c07d87ab00a2)))))))) (q (q (q (q (q (q (q (w 0x126044802b012e 0x2c5c07dc00b057d 0xea608e80290c02 0xeae077842d0d01) (w 0x4741d4812f01e2 0x10441cc829e8753 0x108c1d684030816 0xdfc2348669116a)) (q (w 0x27443d38c0f025e 0x2abc58b831701e2 0xac3d583a904aa 0xa7e08e80dd0b26) (w 0x6cc014827b1741 0x3cc340812f02de 0x47414f88f10202 0x140a024c0890092))) (q (q (w 0x276a14fc97f0c02 0x2c48e8503064e 0xc9e0968253162e 0x26ec4e488530129) (w 0x24240b8804b0a66 0xa7c06180b1064e 0x94c48e8b17173a 0x2242c98049025a)) (q (w 0x11c48482be8093 0x24240358532853f 0x256c2b3806c857f 0x286c035821f06f6) (w 0xafc2d7804b0366 0x2fc06189e7053e 0x1ac4e842bf8b26 0x1cd40bd87a68753)))) (q (q (q (w 0xac0b7891f16c6 0x2c0c34043eb81ba 0x6cc10686068847 0xc2c08e832d07d6) (w 0x47419683eb0846 0x235c0418680841b 0xde41bd820d1256 0xea409081b700d6)) (q (w 0x22402482bf023a 0x40415a86808093 0x124044802b0f46 0x1243d188f1023a) (w 0x24543d1420d8056 0x2fc05c875d0056 0xad60248089041a 0x12844c1834f0ef1))) (q (q (w 0x10f454c81f90c9e 0x1f9c3f58bdd076e 0x1fbc2ba81ab08e2 0x87c2b782830fee) (w 0x1fb415a81670442 0x66c2b989090fe6 0x2fc05c875d020a 0x29cc3f2820d012e)) (q (w 0xac04480490f46 0xff44ad40498b26 0x6d40b3832e8113 0x300a0fcc229044e) (w 0x26e40b381fd036a 0x94c2a58229044e 0x25a439d420d825a 0x1fac2a087f70246))))) (q (q (q (q (w 0x94c0248167095e 0x132215ac1b5025a 0x158419582bf828e 0x26dc4dd81fd135e) (w 0x24742a581bb15b6 0x4b45a9807f04a6 0xad610681b5056a 0x5c460880c3064d)) (q (w 0x14ca185c12d04a6 0x94184813d012a 0x25606a81b31246 0x7f42b085590656) (w 0x2d4c554807f1376 0x70409682530616 0x25604a84c88617 0x1fc4dd8a4d0656))) (q (q (w 0x4b41298b531552 0x12bc2a08b9c864f 0x94c48e830b064e 0xc2e0dd81c1025a) (w 0x2d4c257853b1739 0x6ec0da830b136e 0x24742a5820d056a 0xdea106c12d04a6)) (q (w 0x24215ac37d06ae 0x2a7c10283ed00ee 0x12da155c5410556 0x946128814f02ce) (w 0xc2e1288bf30419 0x252193c91b0419 0x26e4257832b114e 0x94c2a08a4d153e)))) (q (q (q (w 0xcac4d782be812b 0x2a7c4dc84af0ad6 0x1fac15fc541149a 0x2aa21abc253036a) (w 0x15ac1298171012a 0x3c19b8aa8812b 0xd5c2b580951266 0x24741858129036a)) (q (w 0x2802007c32704a6 0x2ecc1ac8b530656 0x3c5f9409583b6 0x2d44096400f841a) (w 0x3e0e1800e841b 0x46c141430b8ade 0x5bc19b82a30362 0x7e4263822502ce))) (q (q (w 0x834129891d036a 0x8a2007c00f0616 0x94c5a981f98d32 0xf2c05e8406841b) (w 0xc1c3e540bd8612 0xa8e01087c70f8a 0x4720fcc1f90449 0x95c0fc4307817e)) (q (w 0x103400a416b82d6 0x72c010401586d2 0x75608281d48397 0xdd2074c1c301d1) (w 0x169c1d0430b801a 0xcae2ce834c864f 0x13a19bc8fb0091 0xac369404f8b46)))))) (q (q (q (q (q (w 0xd5e2e68048869b 0x222a1bacb130091 0x79433543a18056 0x108e5ab804887d7) (w 0x652216c59b0dbd 0xac20e4195826a 0x10be2cd8936883b 0xa8a257c59d12d1)) (q (w 0x16ac5d142a383ca 0x131e01087de896f 0x21a2155c25b0555 0x1404e44c98042) (w 0x27601580f6800b 0x3de15e80210589 0x13a044c0250111 0x168449a404f8a96))) (q (q (w 0xfae01083ea858b 0x1072281c5a713c1 0x2c14f441d8b3e 0x15661278932853f) (w 0x131a2cdc5a70c29 0x1c00244c783ca 0x1e21c86d6800b 0x4721bbc5ab06ed)) (q (w 0x70c48d459f815e 0x176a096c12d0b43 0x168e0a7812d04a6 0x94c26188b10b01) (w 0xcc41124581825a 0x94c2a585171806 0x76c0a345ab825a 0x16042d145cd935e)))) (q (q (q (w 0x94415f8be28b03 0x94c0078369036a 0x2fcc2d38279025a 0x51e4d7814684a3) (w 0x53c54f85cd0ab1 0x8a45a9800f06d2 0x1eba15fc12d04a6 0x6d42d545a38cca)) (q (w 0x4b42c085590b9b 0x5c415f85aa8bb7 0x15bc2ed8581036a 0x5c4106894e857f) (w 0x155c2b04581825a 0x30441d381fd1376 0x2d4c2c082bf04a6 0x2a3a0fec12d041a))) (q (q (w 0x254129854b0a2e 0x2d74096858103fa 0x94c5a9822900fe 0x137c3ba41fd825a) (w 0x4b404a85cc841b 0x2562c081fd02ce 0x25432881110275 0x4b42c08253057e)) (q (w 0x14ba04ac1fd02de 0x89c114898d0a32 0x94c00783690186 0x44604a800b025a) (w 0x1e943d784790f59 0x1bdc3b2802b0f4e 0x94408881231602 0x7f60078369057e))))) (q (q (q (q (w 0x25c240868f0f59 0xda412886f7023a 0x44404a8107001e 0xb34141411183fa) (w 0xafc478819b043a 0x44404a8105025a 0x51c4dd41118382 0x6ec0da8adb136e)) (q (w 0x3c1b48b530452 0x4b4129854b0a2e 0x5c408880950022 0x21a2007c1c30222) (w 0x1ed204ac8711832 0x21b2088c7150492 0x5fc4f8412d847e 0x5fe5b28818828f))) (q (q (w 0x7f63fb88430b72 0xb0210ec4bd0f05 0x10e43fb42278472 0x94e11f857c84a3) (w 0x243c39a829b0f6d 0x94612887e6857f 0xfca0b1c1630f7d 0x40c45e43a785ea)) (q (w 0x844384481820e 0x253a25ec37f03ca 0x15f64c585578aea 0x15f40848ae1129d) (w 0x182417689a28afb 0x74425e821906f6 0x25c0f285710f96 0x56c2ba879f023a)))) (q (q (q (w 0x2b543c287bd0aae 0x15f424088bd099e 0x120425e86328903 0x12f606a811c8903) (w 0xfa2abcbf70fe1 0x1c8a028c051001e 0xe9c1fa87930142 0x1f241c487ba8afb)) (q (w 0x16ae1c487b08b03 0xe9e32488d9074d 0x119c2358385150d 0x294051893a8b73) (w 0x1fc0f440a3847a 0x8f61b1850680ff 0x78c4ab855b0a41 0x2f423b810b14f2))) (q (q (w 0x2f653c81e30796 0x20ea085c5231719 0x78e3e3879512da 0xd8e0108ba30f7d) (w 0x26a22adc33306d9 0xa2c3dd45cd89be 0x17f405a45db8e76 0xd2c16e40b58042)) (q (w 0x1c7c11b87be85bb 0x32c21d836a8bfb 0x19ba065c86910e2 0x1c1437b84590cca) (w 0x10521b5c44706d2 0x16c402f44158a12 0x18ec1b68b270036 0x11a407180e10cd2))))))) (q (q (q (w 0x1c1a1b6c3331466 0x70c1b545b18ae6 0x1284352870086d7 0x1ca301c507141e) (w 0x180c1bf8a030d7e 0x137436786110e12 0xedc21085c5116a 0xda42b9870708ea)) (q (w 0x1ce37c83330af2 0x1c1421683b70b61 0x1bc453986f900e6 0x8421e802b168a) (w 0x183a039c6f30536 0x1cc010843d01ca 0x5742de45b186d6 0x17ac2f68191046a))) (q (w 0x1c1c286850b0a5a 0x38c07084e70ae6 0x236c22e85870b0a 0x1b8c374865b0d1a) (w 0x10f437e86f510c2 0x1bcc14d80730042 0x1bbc2d886f106d6 0xe7))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,5679322300001981650488344075968519),(3,69820078277728850099691580),(4,14794586003383372562438),(7,1581239),(9,1026919682631073931),(10,626472924403031012219519860928),(11,7600761205132020990015),(16,1572993),(17,68915671629080378624761991),(20,12416393279),(21,516155),(23,9150666050926625734784),(31,14362787926),(32,124824321182498850242396171),(36,639039),(39,126456119214201),(40,14362820694),(41,13208386729564038815782),(43,139103656788026),(44,4888573282713417055802934101672075),(49,981890834122367111),(51,563009331277561885),(52,8855378513267365576845),(54,9150620989089882620032),(57,450653700241552500334168088592),(62,1085487920612253835),(63,1089973376620322967),(67,8929174493463661822102),(68,126458401448087),(69,3122240454699491197496891871067355355661123601),(71,65289853396423623583121544),(74,9298086840444424028222),(78,1059731987519132603201716969498),(81,164713282704414588596787910232872816140298),(84,1135020365459718225),(90,599228873072216347671039295514),(94,1094492920844050579),(101,8043708243432174518334),(107,8523413693231168536710),(109,1135012669683376192),(111,990912328102002771),(116,1139547611097399374),(123,175926223028284),(124,1116995522328051832),(125,1035945575932190859),(126,8117553796212875042955),(127,623994323392716799523829579835),(133,1121528813870055541),(135,13208337187767973437478),(136,9150422813657874776121),(150,4722911482200392654873),(152,80273610948643),(155,8892357580805170086086),(157,91819019944070),(158,94018043199622),(159,842273747645841542),(160,124804368777350),(162,14905419600110310195234),(163,12282306710),(164,95117554827398),(165,99515601338502),(172,194620672491619),(177,1135026965750456384),(178,1324114368224616454),(181,1121499123834757255),(182,127008761110697),(186,1089998115900416135),(187,1035927981128999046),(189,409868252249038874),(191,1135026961186938955),(193,74962330121229603585056975),(201,1342130966965354539),(202,32040223802813787805122570),(206,102266125508746),(208,30225396254380090508771338),(209,4908882922159277873238764220268566),(210,460559336876978126337847320634),(215,1121528813870252205),(229,16241401970),(231,981902926401323098),(234,102814740168732),(239,102816686727318),(241,96723216019022086518161470),(242,12885426239),(243,1089973376486105234),(244,1089973376620322962),(252,102816686727334),(253,118209782366271),(254,100954604177818456863768590),(261,59822521210098784730594229708680224808),(262,4612194984014522048541),(264,11437499272096421175334),(269,105563384447004),(270,9150449853955188408377),(275,11806479223652350386231),(281,123617129618052973334986786),(286,132506722214096),(293,1089973376754573481),(296,1135026966689980494),(297,4464621029225755238425),(298,14429921343),(303,75264192533143952200892568),(304,1116998273120780440),(305,3449203),(310,103367400792108542871592982),(311,1414163272303001642),(312,1414163272303001626),(313,1414163272302936090),(314,8486466157489234174016),(315,1414162721943142426),(316,131953946189936),(320,616563661211444419718603727052),(327,1121514516997619865),(331,123617277192009961460531234),(332,1040455771153162409),(334,117270416639030957860732957),(335,963884131992952971),(336,2515266397298923014271456770277404),(337,8929260065150619615282),(338,4722884446860410593302),(341,626472922631931891616528400535),(343,576522881690370110),(346,13893214406),(348,14698070155),(349,219906621038646),(351,1135009371148263485),(352,1441220604597854264),(353,8966135550450710536373),(354,544997684231520312),(357,37783101318056363772248104),(364,76171477310752275358351477),(365,12013715603),(366,14795212040019890470978),(369,15827788350986566361114),(372,136904567341239),(377,13208337187768711700553),(380,1932092074401251350),(381,4462655056206179551408873255616652),(382,103375185313601849316196424),(383,2069018727022511956627962493747206),(384,4722659247084544401430),(385,1121523315976560841),(386,132505044328583),(387,12282183815),(389,8486488680436113793171),(391,127008761372807),(392,13429788193594314154028),(393,124806650757288),(395,986406528176316550),(399,940909389972882971943957397558),(400,9150666051479267631272),(401,4612208498113751007292),(402,4722888963653842223154),(403,193521630543889),(405,23623344219),(407,8412557571359201657000),(408,1026919682631073959),(411,38487134969870),(412,599232500292500697545736077446),(413,69521167655635010467184703),(416,1040455773166624934),(420,13960339527),(422,11806492703664504242205),(423,136904768463029),(425,297137347494756763937762803746),(427,4169292958067450847246),(428,1121529913448865973),(429,132504037327000),(430,4722848421910810181674),(432,7084369463005371957271),(433,981890277923340344),(434,981890282352779328),(435,932356182130745366),(437,58335984021707868625674256),(438,174242352154171129347582780766117240741904),(439,1504246261309030414),(440,1504245711217672206),(442,463918595744194582),(443,50032141623325),(449,123314603015258981840576578),(451,4722884446860411011094),(454,309519165923766788373600247825),(456,8929264587446643253417),(458,67796307107330712090090013216655745032),(461,113813212446865),(462,1116998272919207993),(463,12765664862996902658067),(464,4362559517),(465,70373106745403),(466,576529477887721534),(467,508963388580839503),(468,113809856536715),(469,837770146542215306),(474,1558295504352665629),(479,12470404365078758055954),(480,1859763),(484,114852565058373786924490781),(486,1558295503815794717),(489,9187568539678109270162),(491,15503540359),(496,9298194954321929101383),(498,911196412064140109638250856502),(500,856720401243530424248489656346),(501,8929260065147532607526),(505,188022327492678),(506,188022327492630),(507,188022327394326),(508,1540278906820018198),(517,1026940026482163865),(518,1121521666105204940),(519,684627416971264024),(521,1121521666105114777),(522,9298280541962477576307),(524,10330428911995486150678),(526,563009333223759931),(528,1558296054712647754),(529,508963388580683798),(530,1855549571292708889),(531,1558295504352788506),(533,968382784086392978),(534,309519165923766794971811274812),(535,4612208498113751253054),(544,15052993575241854238749),(545,14942425704639981224002),(546,68724845953053),(548,2515266406971510306941989988876316),(549,1026942225773822109),(550,616566985867709920896671531068),(551,1139536064882999453),(552,22482518078),(554,4722884447410435317782),(555,106394770212927811798171735),(556,193521630543951),(557,34760011924705551143452694),(558,12765628834750780792858),(559,576508585757360150),(560,4722830401465322291222),(561,75264524642109967430238414),(562,23623073872),(563,23623368796),(564,193522637176912),(565,23623368784),(566,1080949132585992285),(569,203417369329699),(570,1982691),(571,1884387),(572,316944992623175702088103100495),(576,120410416349248),(590,1044962121573064870),(596,2454431560583041301546289728946210),(597,626472622171585122908306514120),(598,563013729324072989),(599,8389115933),(600,10537320595),(602,931039717589282765553613455432),(603,4362584120),(604,891425031574052344718489354278),(606,14563885209),(607,1085494518957400233),(610,4422040697331161645130067583959062),(611,74960485185570012660121622),(612,12885655614),(613,133606837706953),(614,9150666051479267508390),(615,12282183827),(617,63145347830456800377835441619514777626),(620,1035930730847363206),(626,127006076387463),(630,72846304045475188767383691),(631,4722884429266077171738),(632,102816619479187),(633,125358755668103),(636,13577380161132188737607),(641,62127709143054),(651,15369437304),(652,134704335896755),(655,1035939526940385414),(660,21269818378194717900985311825171283985),(661,9298086840439994327101),(663,9187577558973266985127),(664,297140974714950986839901093940),(665,114363102224523),(666,13724936103172250435636),(670,9150404784419448447030),(673,1121521666038079681),(674,1135043461982863572),(675,594277110037035987647219818518),(676,4908882922161491667182341585322039),(681,24294293571),(683,8855473096552094556231),(684,76473745650164369345388712),(685,12322906976431257542670),(701,104581381537576550012780570),(702,103371643899063401735405647),(704,1080977173152145472),(710,9298140883638609731611),(712,108208048433037489554079782),(714,4908912641489139218137072927146134),(715,28992077886),(716,38689869393186286123597850),(717,7583948862),(719,10336018567),(720,16644579457),(721,15680570200910870478906),(722,8120705079),(724,102265117949968),(725,1080966170586767418),(726,14351864145614343323654),(727,1035945575932575878),(729,14647012050793696149510),(730,14315123789751604543522),(731,14942159955973048975366),(732,123323420685049545836060738),(733,15089887040847405711394),(735,968388282986971275),(736,37783396492986990186774584),(737,3547451),(739,14499591230488700059682),(740,163425615864559321056148537350),(742,13577366650333239771216),(743,6936818044362321772691),(744,3547409),(745,3186967),(747,3547417),(748,3186971),(749,7600923335263932358715),(750,3350811),(751,3547421),(752,14647165183078376472610),(753,14794739135668052885538),(754,3187043),(755,3187015),(756,3186983),(757,13355924648408021327914),(758,30225285546889652440727562),(759,1585329197415915537),(760,132506453442739),(762,133048557895696),(763,3350827),(764,100066094661648),(765,1338782651207984607975840436797446),(766,8043645190834743615543),(767,111829881547431942942285874),(768,127005942538390),(770,132505110683753),(773,3547447),(774,3416379),(776,14020088512500852293692),(777,12765664862997775466522),(779,1035908187906162790),(782,3088705),(785,3547457),(786,14942313105852063088706),(787,2028448957264014187361744988487686),(788,1089951383434608754),(789,1080944184179867760),(790,702641815480746012),(791,15052993570294320398402),(792,1116972981198831736),(794,80273610948714),(795,563012083009577022),(796,133602945056915),(797,3383631),(798,12550824102),(799,1558330689396105298),(800,3481935),(801,3514703),(802,3187027),(804,23623245903),(805,7896143326083057901707),(806,9187573047676252905653),(810,3514711),(812,13356005721448725102666),(813,3416411),(816,3514715),(819,8389353534),(824,6899906541816393212058),(825,576493741612089370),(827,105564727378072),(828,138549002207256),(829,132501621375120),(831,3449191),(832,9799024774),(835,6936818046012461760659),(837,3383659),(838,3416427),(840,32342381650910976496230442),(843,111833681617250121631350834),(844,102816619585687),(845,576510785451704349),(847,100949254004974105169363023),(849,1117024664487215270),(851,968375087236817043),(852,8523413693231168700599),(854,3383667),(855,3416435),(859,127005942538418),(865,37783396497491137959264312),(866,1135039612819472587),(868,1080985420496978064),(869,4612231017210392854588),(872,819741454247182390),(874,968379483135492160),(878,70373106761788),(881,28186771518),(882,28455206974),(883,38689869442725882024812606),(884,38689574245281106435366974),(886,133051443986456),(891,131955220938833),(895,9298280542513306992820),(904,381132867843024945416319464148066944294922),(917,127008022921399),(920,103916131229862),(936,819735405792378934),(938,837749804301860922),(942,927821796849270862),(944,106392556324398745244098624),(946,70374918848574),(950,563012083009585214),(952,1135039612819472588),(957,1080983771161509969),(958,111230326070596813047300186),(960,1135006073687965820),(1013,927840490828922958),(1018,7932924208294927843466),(1041,1089970077414260850),(1043,11437499272096421175318),(1061,1504246261309063238),(1064,175930249584699),(1065,13893189833),(1067,68723839320093),(1068,3449209),(1069,119857035821084),(1070,1080983767806247005),(1071,1121521114201645228),(1072,27918336062),(1073,98967590600810),(1074,1040449725517127830),(1076,8590688318),(1077,8855301932278463569979),(1078,576527280542040120),(1079,96723215973969597569703998),(1080,8590590014),(1081,1026919682631098536),(1082,23623245841),(1083,539769061058762446553242501160),(1084,3481959),(1085,38689869460746876463071270),(1086,576527279736733752),(1087,563016481592819768),(1088,100615380738099),(1089,4722645736836559159318),(1090,1040456872678252694),(1092,127558852821175),(1094,28723642430),(1096,103375628089504463476916294),(1097,1504253408134668358),(1098,102266795728959),(1099,4722888963654916128830),(1100,131957033582809),(1102,14429905050),(1103,11437526296992653131814),(1104,118211393167510),(1106,1121523864993988761),(1108,6174548030),(1110,3514721),(1111,3449143),(1113,1134987379708313724),(1114,3383643),(1115,34760011924705551545983001),(1118,864771402066083904),(1119,4362526745),(1120,1035933475129811008),(1121,75264487681049130479779979),(1122,125908511481958),(1123,8855486620552029077654),(1124,37783396492972694857809976),(1125,1090003058870067217),(1126,1878064273109434418),(1127,3449175),(1128,3383639),(1129,3210102807980673679430),(1131,127005875388566),(1132,2892119),(1133,3416445),(1134,1121530462063755417),(1136,100615448510550),(1138,14315123807345938333762),(1139,4612194984014454964241),(1140,7637816823416519590027),(1141,963870386017198219),(1142,824241204979908742),(1143,102814740168794),(1144,12550586507),(1146,100615649837142),(1147,102816686727315),(1153,2941271),(1154,8120827966),(1155,127558852591799),(1156,15503646890),(1157,968367938263400582),(1158,8929260079443331440723),(1160,8486340029205837258813),(1161,8929061886975671803965),(1162,12550717579),(1164,4612194984015730008106),(1166,16711983288),(1167,102815545606278),(1168,102816619372607),(1169,1080983221473689744),(1170,3481969),(1171,131955691233424),(1172,188022327369750),(1174,119860660584586),(1175,1121528813870399654),(1176,4722884429816101527578),(1180,136905573728361),(1182,13872528070710057934904),(1183,3088755),(1184,8486484176286797348998),(1185,1035926881885814886),(1187,114363102060679),(1188,103371644061172647355605014),(1191,12483608714),(1192,11585073225236054728730),(1193,1116976274834137143),(1194,12987642854858214736000),(1197,1035947225669755014),(1198,12550717595),(1199,1085492868750647503),(1202,1261591),(1203,8043325401174595018807),(1207,16616688715103144019930474951534026758),(1208,981851245260513335),(1209,13651108582383788974135),(1211,3481963),(1212,12483608731),(1216,188030850195478),(1218,11437733460926311882774),(1219,14020088508102268911676),(1220,1116998270905163831),(1222,8486470663288824971398),(1223,1657393389933256784),(1224,127008023109834),(1226,7084252354570109820987),(1227,14429667475),(1229,576511335945879626),(1230,14698070163),(1231,1080969475833266320),(1232,1135026965750218814),(1233,235851083202582),(1234,1116998273120706712),(1235,127008760971335),(1239,119310837670039),(1241,1094477526070509718),(1245,1121515066753458342),(1246,75264524628593670587252920),(1247,1585337443686146125),(1248,562999986703908926),(1249,133053390708905),(1251,576508586428514326),(1254,1558314196654440474),(1255,1392809),(1258,576511335945879578),(1259,1657386792527913033),(1260,576504738070741062),(1262,316950433453550337912641912888),(1267,12282159242),(1268,109413756493959),(1270,1585337443753254929),(1271,13208413754460270772294),(1273,414378999977336854),(1274,125356406571176),(1276,576508586361430038),(1277,8560329705974331457736),(1278,127008761307271),(1279,1121530463808970968),(1280,1080992019110232231),(1282,4722780861869488390166),(1283,10257078785413855985670),(1284,9298023770806375309376),(1285,227054990180374),(1286,1040450275608510671),(1287,1121528814205984976),(1288,131955422757064),(1289,4464634519132775612441),(1291,1094501718279258295),(1292,1540278906819895321),(1293,8597218683924583366790),(1294,127008761233591),(1295,13577366650333239771215),(1296,75264524642109967228846280),(1297,127006143733910),(1298,12550717590),(1300,118761684885575),(1301,118761685926041),(1302,127008761258150),(1303,8929206035155875692742),(1304,15503679638),(1305,3357667750071486357530),(1306,1121523315976626377),(1308,1040451374582677639),(1309,1000293334991506301463919132706),(1310,127005874790471),(1313,12618090917005437362255),(1315,8929061901822569136274),(1318,1139547610493149365),(1319,62129387044943),(1322,127008761233513),(1323,842273746773524627),(1326,100616790794378),(1329,1044962122311327951),(1333,1228827),(1335,102816686727306),(1336,1121523865061097589),(1337,118210050842687),(1338,13208413748962376736809),(1339,111230362982074064168689772),(1343,127008023118031),(1344,6863017558368784269427),(1345,11806461178467314008089),(1346,819754099772031030),(1348,9187564043226314367183),(1349,886441239347285044675279118434),(1356,1540294300586926102),(1357,1540294300586926150),(1358,27808651550416138681237526),(1359,1139547609419415733),(1360,1121528813870399686),(1361,13761568335255637671942),(1364,8929061902373466046630),(1365,1116992773347090489),(1366,114852675792881974466011165),(1368,100065289355292),(1369,11806492703664504217625),(1370,1914089222441812010),(1371,13651153631026661310546),(1372,576510785585897501),(1374,968373985577353270),(1375,10336018579),(1376,14698094739),(1377,126456052400262),(1378,13356056711),(1379,127558852821161),(1381,842273196279382070),(1386,14698602643),(1390,1035930181091541126),(1391,6863008549519725232191),(1395,981886985562701887),(1398,8929061901821495361671),(1399,56826413423925238221193362),(1400,102815814008966),(1401,864790096045736000),(1402,7084391996402309595200),(1403,105565666361408),(1406,12550611091),(1407,8043645166094993940544),(1408,138553096110173),(1413,102814740267142),(1419,12349530250),(1420,138548934844507),(1422,12483747975),(1423,105565600006207),(1425,837755298839748666),(1426,1441187619047702584),(1427,12322906976431257542726),(1428,1117005966950203473),(1431,968374534997622918),(1433,100617260548231),(1434,56826413423925238221193367),(1435,8486321992267675230262),(1436,960675626661731354803788120098),(1438,864791194482761756),(1439,127008962691278),(1440,981890284097585215),(1441,1135012671428460607),(1442,864791193677455376),(1446,136904701657257),(1452,1117024664621293736),(1457,120407731691654),(1462,118207634555014),(1465,132505513918550),(1466,119860660609162),(1468,102815545647238),(1469,221207),(1472,118209782366343),(1473,981898529428553863),(1476,1035947774955667626),(1477,1002755310541218761608228102150),(1478,1121530463808970936),(1479,101167351873674),(1480,27717009470),(1482,27717009467),(1484,9187527987483609186358),(1489,70373106761784),(1490,576496490592567352),(1491,1116991675178483832),(1493,8389140539),(1498,921139219441970303187357696050),(1499,111612913868966),(1500,4362559544),(1508,1540340481685938263),(1510,9298239962829606625341),(1512,981870490338172944),(1514,1121528813870317752),(1515,1135007167762907190),(1516,1094492919233421465),(1519,74960116241692341310070841),(1521,1080962878159519856),(1528,125356406562984),(1529,16913399937),(1530,981883686357368922),(1536,7707939646129764596837884078243900),(1539,1040450275608486038),(1540,1089984369185931345),(1543,981886983817895994),(1546,1657393389933256721),(1550,1080949682140225564),(1554,8043618171438351753274),(1556,9150454359204419666040),(1560,571997215260455925765106925736),(1561,8486484144393913065499)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457762 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5760be81790921 0x5f63e689891649 0x6463d784710f59 0xbfa285cb370f29) (w 0x6c01a83b7077a 0x156c425845d0842 0xd6199863b116a 0x241202bc02b00ad)) (q (w 0x58a17fc7cd03ca 0x21c20b1c5710ad6 0x42418343bd8716 0x206442b873e8a1b) (w 0x18f411545b18c26 0x5bc49680250b7b 0x88a286c50d0016 0x88e5f8832f049a))) (q (q (w 0x5bc005850d129d 0x17160068aec865f 0x180e37988750f91 0x4da26cc00b09b1) (w 0x10044de83e7067e 0x53c4cf4137923a 0x183e2b982be8c0f 0x62624d81890999)) (q (w 0x185605c80bf0c59 0x18b607880ef0c61 0x16fc0c384ed16b1 0xc4c497463394c6) (w 0xad417543138662 0x5d231ec309118a 0x287406b8025144a 0x15cc3cc417582e2)))) (q (q (q (w 0x19460f282b7163e 0x8b4088810b0f61 0x1b3c16483c90b0a 0x17ac34a868b0c46) (w 0x66c3d78735184a 0x50430789090316 0xac20d80bf0162 0x18e423780490b26)) (q (w 0x42e2bc817108ea 0x11d4085851d11ad 0x1aa2085c65103ca 0x1caa1e4c04906d2) (w 0x7dc5f8451d84aa 0x9414c88d70c1f 0x147406b89e91212 0x5c450e8889090e))) (q (q (w 0x1241b486510216 0xda428e81748217 0x42c28486518092 0x1996085850908ea) (w 0x19ae3328a31163d 0x940cd890b01ad 0x2772347c49f0366 0x97a34ac79b1556)) (q (w 0x2e6212fc499135e 0x2cc34a825f000e 0xa6c21e848d0b26 0x1a3c0b48795167a) (w 0x42c28484750cd6 0xda458f81e5056e 0xc7a003c6650092 0x1e5c45a8aa10d9e))))) (q (q (q (q (w 0x2a74216842105da 0x25c003803f076e 0x1e5423a83330cd6 0x199459e843d0536) (w 0xadc024810b0a12 0x14a43ca400783ca 0x1e1c0908b450872 0x1242c9802b0e9e)) (q (w 0x42e08681e5056e 0x11d43284169800e 0x1bc2216c573063f 0x1743d88651838a) (w 0xbdc42583710706 0x117407585c90bba 0xee434986430cc2 0x62c34885eb075e))) (q (q (w 0x11bc4a780331212 0x1243d783330792 0x1e843d4875302e2 0x10b428e80510056) (w 0xcd42e440eb821a 0x266c4ea809b013e 0x1a04fc3b708aa 0x1e21c816901d6)) (q (w 0x2e3c11581470c1d 0x2fc0b787ab0366 0x3bc01580f10eaa 0x47409081a481d7) (w 0xac44e80510092 0xac3d6889501d6 0xd12075c00703ca 0x273c026833105ce)))) (q (q (q (w 0xa0c15481170366 0x66c338811d0d32 0x45e079804906d2 0xedc19984391539) (w 0x2384314863505ea 0x12404b80b9017e 0x45c0798573023a 0x20c208bc41b01d6)) (q (w 0x1c8c21c809f0ae6 0x1ffc3ec876b023e 0x3ac0858a73022e 0x1242c9802b021a) (w 0xccc4cd409f800e 0x1d0c416890d087a 0x1242c9841b0ffe 0x15cc539809f000e))) (q (q (w 0x42e4b28a9c81d7 0x148c41d89390925 0x1614308815b043e 0x66c43c88db0366) (w 0xfe431a86530c9e 0x164c04b80b9017e 0x164208bc04905ea 0x7fc1018c0102b6)) (q (w 0x186c14188db0e62 0x21e45b982c903ae 0x29cc40284710b26 0x51c30f82c8828f) (w 0x3ac2b9829b0b26 0x79421e838d04f2 0x1242bc8a731002 0x5a60cd88f4828f)))))) (q (q (q (q (q (w 0x139c2f64147828e 0x19f434685eb09aa 0xa0c1a784a10922 0x7e401981d702b6) (w 0x23dc4038b8f16e6 0x8b41248241048a 0xac1c68279028e 0xccc23881e5087a)) (q (w 0x3ac3fd88010092 0x29cc0b48573100a 0x29cc37c89210e3a 0xedc199810a828f) (w 0xdb41c4880282d3 0x20040a38061038a 0x164c39e87d30ebe 0x15e45808a730092))) (q (q (w 0x14c20a3c41b013e 0x13c25681eb0702 0x1ddc411836d13f2 0x42c22d82d5075e) (w 0x1c02485930666 0x20e20d2c1e50536 0x25c05f81a5054a 0x18408e81b7037a)) (q (w 0x15e458085730b26 0x51c17a841b013e 0x4720d2c04901d6 0x15cc41c83b7022e) (w 0x27c2bc8b0101d6 0x11e208bc1470836 0xccc08583b71812 0x164c14d81a5022e)))) (q (q (q (w 0x2c042b981e506d2 0xbd420d809f0af2 0x45e02480eb028e 0x45c3a281690e91) (w 0x106c580814705ea 0x15cc04f85790092 0x1854599411781d6 0x2de20a3c10503aa)) (q (w 0x116a0b4c22b02de 0xccc47081a585ea 0x25c05f86350c52 0x9fc0a3843d02d2) (w 0x3ac08b8101020a 0x3ae04f80490ae6 0x125421582f5007d 0x21e4512815b004e))) (q (q (w 0x1e54285845d0cbe 0x1c3c980490f32 0x37404f8b3d087a 0x79415b8acb0202) (w 0x45e08e857301d6 0x1e640d28abd007d 0x13643ca83330ae6 0x2cf421e8117012e)) (q (w 0xadc02480eb0f26 0x3ae04f800703ca 0x44429085230d85 0x19340ed83ad0f6a) (w 0xbd44fa810b0346 0x46c02881bf0372 0x106c04b80c30162 0xac3d588950092))))) (q (q (q (q (w 0x4740e280168217 0x44602483690016 0xc7423884a90a61 0xf7c0fa8355034e) (w 0x125424985870b0a 0x1b3c08981150d3e 0x22d42ef864110f2 0x164c22e86630cbe)) (q (w 0x1812089c04905ea 0x29ac089411586fe 0x56c0b7833b00a2 0x1d4c3d68369129e) (w 0x444024802b0f42 0x1cd444a87ad0216 0xafc20d802b184a 0x79404f857901d6))) (q (q (w 0x1c23b80490666 0x1b644568458800f 0x12400387b1130e 0xafc20d802b184a) (w 0x79404f857901d6 0x4944f686f0800f 0xac00387ae813f 0x2844f9400781d6)) (q (w 0x304031811c81d7 0x1aac45685ee80c7 0xe240e0898f00e6 0x1cd43d7800f0092) (w 0x309401580070246 0x1c015841b0246 0x1cc0e187b080e7 0xe52039c0070056)))) (q (q (q (w 0x178411d802d0966 0x42e23f85f30bee 0x16c04c808d0c4d 0x12cc03280cf01a2) (w 0x19623f8005005a 0x22c1ab80991715 0x13a400280490596 0x102045c4eb028a)) (q (w 0x25bc19a80e300b6 0x23406680990b6e 0x1403281450116 0x64c2e8866908fe) (w 0x6d443181eb0216 0x1c0c09387250376 0x1e543b787db0e8a 0x293c33a85d709d2))) (q (q (w 0x263c01584fd09d6 0x2c04234866f124a 0x1bdc2c9841b0246 0x1241b4812909ea) (w 0x160038579001e 0x5641d984a50595 0x158429185110a26 0x20ec2f283591072)) (q (w 0x82411d823f0b6a 0x293c250847f059e 0x13f427586690d5a 0x49c392876f0f2a) (w 0x24944c7886303d6 0x48c58084690cde 0x13d437b85930836 0x3c02483690252))))))) (q (q (q (q (q (q (w 0x1c0dd81b50af2 0x38c5194005800a 0x20da020c049066a 0x70c00340658386) (w 0x259411884188117 0xa7403384e70b6a 0x3842d6808b103e 0x156c22e801b01ba)) (q (w 0x1240208065164e 0x106c2bc81231602 0x18ec33a85d7000a 0x1c1958669116a) (w 0x1241b5870280cf 0x1e5a046c0070252 0xe2c00280670116 0x1c0078049011a))) (q (q (w 0x2c9c514842080cf 0x17ac3b7408b8666 0x1f6a04cc1350272 0x19c066c2d1164e) (w 0x19a431d868b0132 0x164c046838b08d2 0x15e40918b010092 0x1d12033c41b000e)) (q (w 0x1cbc39c86eb0a52 0x259411d80ce8133 0x37407080090576 0x2c9c2ad845d0036) (w 0xaf403281430092 0x4a404c8041005a 0x18ec33a85d70056 0xe2c2348669116a)))) (q (q (q (w 0x106c0918b010092 0x19a431d80cd0b26 0x234033838b08d2 0x1242c9802b0132) (w 0x15e40918b010252 0xb6002841b000e 0x49c01681c30e4d 0x21c2002c005000e)) (q (w 0xe92003c0050b3a 0x15b4424402d8b3a 0x70c4208397041a 0x48c3a580e5102e) (w 0x1c22032c83b0f6a 0xe8a032c0650382 0x1f3401087b504d6 0x14423406580ca))) (q (q (w 0x19e2ba856f102a 0x1eca046c5751029 0x18ba033c02b00ce 0x21a44388435070a) (w 0x26644688ad137e 0x154049858b0231 0x14fc58b801101e2 0x15644118aa90a5e)) (q (w 0x1ca411b87990496 0x2e4430c82c709ea 0x71433d405580ce 0x33e1bf8348819b) (w 0x34642282490dd9 0x1f2c2fa81c31195 0x42e0fb88d681c7 0x24b2088c0b10c01))))) (q (q (q (q (w 0x2dd2089c37d0096 0x45e18a85af0096 0x50e03381cb10e1 0x21443d986670119) (w 0x19c5c88619108e 0x51e2b7808d8396 0x20c03d81ad0231 0x20fa03dc15303ce)) (q (w 0x128426e84fb0a02 0x208c2a08a4d0b1e 0x10cc0338b910d42 0x1540dc883e8107) (w 0x20c03d86b7023e 0x2e8c11682850496 0x51c48988690866 0x2340e580670dba))) (q (q (w 0x1e6445f86ec80ab 0x1b740a3891300aa 0x244c06881cb00ce 0x72c5d186dd028e) (w 0x5c452b405580ce 0x50c02a80e280cf 0x1ee06188d680ab 0x26ea041c5c10f7d)) (q (w 0x23650e8171135e 0x2341a0845f0f79 0x287417681e50042 0x25c007817108ea) (w 0xde444e80d6811b 0x23426680d18a0a 0x44023804b148e 0xe444a78bf10016)))) (q (q (q (w 0x11d444481710f86 0x1f3a046c27d001e 0x1f342b785750106 0x2bd43fa824f0f7a) (w 0x20e116800f0336 0x6740a480ad1349 0x12c06840ad801e 0x20c4448189015a)) (q (w 0x235c35b80250532 0x11d450e82ed011a 0x2fc2068c17100aa 0x1adc14c87c3049e) (w 0x38e0078475011a 0x38c056804701a1 0x1adc01282990106 0x1540b8808d11ae))) (q (q (w 0x242423a8a1d05da 0x23651e83f68107 0x2b635b81db0be1 0x71c0b68185142d) (w 0x3c48481a90106 0x26441b387bc81a3 0x38e02580970042 0x11bc2b88aff06b9)) (q (w 0x38c3dd889d01ae 0x794010800b008e 0x76c46b818b0f8e 0x6a406881bf15e6) (w 0x3c04181711212 0x2bcc0ed88d714ba 0x24240d480d1037e 0x1ea068c00f0106)))))) (q (q (q (q (q (w 0x6f4579808303b6 0x1ee068800f036e 0x223443e86550119 0x93c3e6807b0f7a) (w 0x235c35b8097045a 0x6dc0de8af303b6 0x20c00781e50042 0x39439b407b81a2)) (q (w 0x1cb4002871e811b 0x38e2b8805481a3 0xc8a0a1c2950d95 0x15cc02a41478a4a) (w 0x5b62288b2682b3 0x64e21a843711c9 0x22da0d1c25b0409 0x6963cb881310ba))) (q (q (w 0x69e39380a10f2d 0x6a643a8bd108cd 0x69e0d3885d0a8d 0x100a0e5c3f1007d) (w 0x15ac02a41d58a32 0x79e2d38be283af 0x820fac8b71031 0x96c54f41f78b42)) (q (w 0x80e091802083ff 0x472104c1b50041 0xaac1f6809100f2 0x150401082030346) (w 0xb6c0f4407983ee 0x7fc093807900fe 0x3c10481e70ad6 0x840fb81c30376)))) (q (q (q (w 0x1e601082cd0ade 0x1e401081c317e5 0x1e6084892c8043 0x1b72048c3d701f1) (w 0x1f3414283690092 0xdf20d1c0211852 0x5740d084db065a 0x20ec43d847105da)) (q (w 0x25dc34386310066 0x1b9411681ef10f2 0x5bc4198ba30dba 0x20940d9890902b6) (w 0x1f341b4804904ce 0x68c2b98055001e 0x182c2cb41a18042 0x1240d9815b0432))) (q (q (w 0x7240d0879b06d2 0x68e01081a30506 0x1e20f3cb830365 0x2b0c0d180270016) (w 0x6cc0d181a10122 0x273c08e809700f3 0x79c31840918202 0xdec2828b588343)) (q (w 0x25c47841a38932 0x2440d089cf00f2 0x1440b40798aea 0x51c3e440919092) (w 0x1eda0a3c7cf0f8e 0xac573807380e6 0x79e010888c8343 0x3f20f4c021055d))))) (q (q (q (q (w 0x1520fbc3430896 0x76c02a41ff878e 0x80e29d805483b7 0x1512104c52100a9) (w 0x142423a420d8a12 0x91628d80548483 0x11aa12dc021058d 0x84233426b8042)) (q (w 0x9fe29b805484fb 0x153a14cc0210aa9 0x842a8429d8042 0xaa61e28054854b) (w 0xf52157c50907a1 0xf2c02a42bb8a12 0xb2601084fc858f 0x160a165c02109f5))) (q (q (w 0x14242bb42cf8042 0x7860f0805485cf 0x13fa17bc53900a9 0x8449e43158042) (w 0xcae01089c68647 0x276219ac02110d1 0x84441433b8042 0xd264d98054868b)) (q (w 0x28ba1aac0211409 0x845c843578a12 0xd9e010886c86b3 0x165a1b5c0210969) (w 0x84371436d8042 0xe0e01088608703 0x1ba21c6c0210dc9 0x8437343958042)))) (q (q (q (w 0xe960108b948747 0x1521d7c0211565 0x142452343b98996 0xf1e0108870878b) (w 0x21ea180c0210601 0x8444b43c98042 0xf4601087648797 0x19ca16cc50905b1)) (q (w 0x8426943d58042 0xfb601086dc87bf 0x115a20ccbd900a9 0x84498444b8042) (w 0x60e284818288a3 0x2ae222ac5090b29 0x844aa44578042 0x11a6010887c88cf))) (q (q (w 0x92a235c0211559 0x14241f5424b8a12 0xbe010802e87d7 0x21a04ec0210139) (w 0x142419c40878a12 0x1b6010806c8673 0x1521c8c5090721 0x8443742c38586)) (q (w 0x11d6010852888df 0x270a23cc0210b31 0x8427744918a12 0x8428485488953) (w 0xd36010834c895b 0x11821c3c021070d 0x841ae44618042 0x12ce0108a7686bb)))))))) (q (q (q (q (q (q (q (w 0x1bfa22fc02108bd 0x14241e944b58a12 0xa8e28482a287a7 0x252265c02109f1) (w 0x8419240958042 0x13363268054864b 0x2d2065c0210195 0x142403f40b58a12)) (q (w 0x134e0108ba480ff 0x16e2096c0210259 0x2f402a44db8042 0x78e01081e2817b) (w 0xc7a04fc021013d 0x8434a431f8a12 0x58e0b1805489d3 0x171204cc0210131))) (q (q (w 0x14240ba44eb8a12 0xef601083bc82eb 0x1a6a277c63900a9 0x142404144f98042) (w 0x15605680548107 0x6a2056c02102d9 0x840d3416d8042 0x69e43587b08043)) (q (w 0xa3c05b841103a9 0xe020d4c25911ba 0x62c25441d5915e 0x2894013842a89f7) (w 0x2d0a215c0c1001a 0x79227ecb41000a 0x2c0419a42b7856e 0x1e34002879c89ff)))) (q (q (q (w 0x47426c8b6c8a03 0x1445945098856 0x14220e7c0bb039e 0x8fc0484513801e) (w 0x56c14181c9042a 0x73c0cd868f059a 0x19d4305811d12ca 0x10ac28080d108ce)) (q (w 0x15d4094800f024e 0x70c12085130306 0x2c041e8856f02b2 0x144c0c186f70aea) (w 0x48c09481590482 0xf42048c56f0386 0x263c40941cf9602 0x8c459c4215800a))) (q (q (w 0x239438884cb0476 0x10341d985ad0696 0x2c9c21080e112ca 0x15ec02e805b0116) (w 0x7f43f1881902fe 0x20a438588430e9a 0x140402482150efe 0x95448e812701a2)) (q (w 0x22d431d86750bae 0x119433789250cd2 0x15d4580800f039e 0x24409486f70246) (w 0x20f202ec1c30ade 0x174045c811000a 0x1bdc0918575039e 0x1760e1856f0252))))) (q (q (q (q (w 0x5620bfc3590d9d 0x248c2a1405d80ba 0x28d418488c50c7a 0x14241208129091a) (w 0x70c048805d02b2 0xb8c0f3405d801e 0x22ca048c005087a 0x10ac58541cf8ade)) (q (w 0x17602e81fd8202 0x7f44cb842b0d01 0xb8e11b84d2842b 0x180a265cb2f0ea1) (w 0x14261ac83ed0cd2 0xcc415384af0e6d 0x8640e482830356 0xfb43e187cf03aa))) (q (q (w 0x13f44e788f1012e 0x7f444e805d0ade 0x66c0d9815b0aea 0x261c3cb4513842a) (w 0x186c27488db089a 0x1e343ce80f70872 0x2cc28987850f2a 0x66c561815911e2)) (q (w 0x1742b784fd0856 0x8542ba81fd113a 0x13b423a8788889b 0x1ccc09086070dde) (w 0x1e343ce829b0872 0x1e1c3a787850f2a 0x15d4478805d04ce 0x9042158ac30ade)))) (q (q (q (w 0x11341428aef02b2 0x66c00881fd113a 0x75410c429b842a 0xa0c0e4829b0857) (w 0x13f40ad844d050a 0x25c2ba856f0366 0x8540cd88f1113a 0x3fa02ec05d03fa)) (q (w 0x1db4090837f14fe 0x1e7c3e787c9038e 0x54c0a787c700ba 0xa541ef827281ff) (w 0x1eea0fec0e5087a 0x11941bf838b0b7e 0x2c7c1ac86690872 0x714379821580ba))) (q (q (w 0x17458f87bf01fe 0x12ec12f40ff8f9e 0x25c0e88241098e 0x1204059879f01c6) (w 0x18dc3e4425f80ba 0x3fc24087bb04be 0x1743e78b1f029e 0x6dc00940ff8f8e)) (q (w 0x6fc12f41b7837a 0x12043dd88e70f92 0x6f63e3805d163e 0x1bcc0de82150f7d) (w 0x1f3c3e180ff036e 0x1efc048873681ff 0x37408380f10f76 0x1f0c07f811d110a)))))) (q (q (q (q (q (w 0x22f2048c7c70f9e 0xe2c1e840ff89ca 0x48421c86f3037b 0xd6436781fd0e6e) (w 0xe0c30681e70cc2 0x1efa10ac05d0f3e 0x1eec07f821515aa 0x1f1c04886d5110a)) (q (w 0x1743e787c3163e 0x3fe0de87ba8123 0x12da0dec0f10239 0xe845584215856e) (w 0xaf402e878307ca 0xe240f4425f913a 0x1a8412f82370e4e 0x227458f8359096e))) (q (q (w 0x474059805d057a 0x128410a82370e36 0x7a608e80b3057a 0x2cc38a81d10855) (w 0x1c3212fc2b7012e 0x1cfa139c7150742 0x176c1458195015a 0x2b615e82b70952)) (q (w 0x2b43d18c0f013d 0x1a840d3831508fe 0x79c1ac83ed115a 0x49437b81c7033e) (w 0xaf415b805d04e6 0x27c0e280ca813f 0x4740de80dd020e 0x8d4176815b04be)))) (q (q (q (w 0x126c5318237045e 0xcc10a8499158e 0xce02e82bd056e 0x6cc1a0804703d1) (w 0x12ec0ea821902b6 0x103c38a803303a2 0x25c1878237073a 0x225415e80b30176)) (q (w 0xaf410a805d0186 0xac2b787828067 0xe342388ab4813f 0x6560d8849a815b) (w 0x1ce01580730f4d 0x1e340e889710689 0x1e9c01581d7102e 0xa620eac56d0ade))) (q (q (w 0x1a5c2938877048e 0x2a0411281eb0392 0x75c00787bf0ade 0x8b41b141e98ada) (w 0xc5418c815b03d2 0x138c27089ef00a6 0x203c3be84710946 0x204412084910642)) (q (w 0xe3443c89251026 0xe0442c83830d5e 0x1e9c01581d7102e 0x754007856d0ade) (w 0xb1440741e9812e 0x205c40982410312 0x15bc3d3802b03ae 0x14a0c4c22d0ada))))) (q (q (q (q (w 0xc8440782158946 0x56c0c082110f1a 0x2044120822d0312 0x21e41b6860b1026) (w 0xac0eb8817071a 0x6062b6856f0f4e 0x744108889f12cd 0x85440781710f1a)) (q (w 0x182c409881102b6 0x205c1c6887906da 0x15bc3d3802b03ae 0x1a8c40741898ada) (w 0x20441208215044b 0x205c1c688791026 0x1e9c0eb81890056 0x89210ac56d0ade))) (q (q (w 0x75410a820f058a 0x6040c482290f1a 0x75c120881703d2 0x15bc3d3802b1026) (w 0x2a8c29a41818ada 0x14541ed81f300e2 0x1144268818f0a22 0x12841658b7b0952)) (q (w 0x84c0ad801d0936 0x1f5412085790422 0x152c40988110ec6 0xdb430581d10302) (w 0xe0c357838d124a 0x15bc3d3802b03ae 0x1c455141898ada 0xb2a0eac515176a)))) (q (q (q (w 0xefa0f4c2c906a6 0x29635a80a50c8a 0x2ed40ea83db00e2 0x7a426885110a2a) (w 0x11440c7818d03de 0xe3449281d10952 0x7be01583830d5e 0x2ed40ea83db0149)) (q (w 0x7a426885110a2a 0x2fd40da87be814b 0x2920eac1eb045e 0x24940e8818f031a) (w 0xac1c186af071a 0x5b2037c1ef00de 0x15842c784c1089e 0x6d40e08bf50a82))) (q (q (w 0x9045a6856d101a 0xa2c42d40a583ae 0x12ca0f4c7bf0bfa 0x7a405284dd0b12) (w 0x15e4037826f050a 0x152c40887630faa 0x22b41b685c303a2 0xac1c6892503ce)) (q (w 0x8b4246856f0f4e 0x75c1208b4d03aa 0x49437d406f8ada 0xa2c07684a883d3) (w 0x9bc14280a50f7e 0x2ed4001800109a2 0x17642f486bd02ca 0x137427185b50b76))))))) (q (q (q (q (q (q (w 0x128426181d50596 0x8640ad81790936 0x12340c4822d00de 0x202c3b182410af2) (w 0x6042a588131022 0xdb42e1860b03a2 0xe3449281e7115a 0xac0eb83830d5e)) (q (w 0x62b6856f0f4e 0x6042b088990ac5 0x440786970a46 0xac1c186af03a2) (w 0x75c2b6856f0f4e 0x123c1f880508007 0x1be04b84a1118e 0xbb41f8840700a1))) (q (q (w 0x191a052c097075a 0x1441df840d05ba 0x49443a86fa82cb 0x12940b280a10e3e) (w 0x1bc2af80a5091e 0x8b41098071030a 0x145429183db0006 0x440784710d2e)) (q (w 0x182c45688790d5e 0xdb40f3838d0706 0x1f5440681d703a2 0xac40988111016) (w 0x6042b6856f0f4e 0xe015825a8003 0x1a5c2918561045a 0x3c3df856f0f4e)))) (q (q (q (w 0x1122037c56d03ae 0xf1c1a883d90882 0x2fd40cf85bb1152 0x158429183cb0496) (w 0x1bc0e68003045a 0x128425384a5149a 0x202c3b187d50af2 0x3c3df81811026)) (q (w 0x204423880010f1a 0xe0c35783a50c32 0x15bc3d3802b03ae 0x53c2ac40038ada) (w 0x2a04116825a80df 0xc029815b00de 0xe941c6861910f2 0xac40881d7091a))) (q (q (w 0x1efc0c0856f0f4e 0x15b4000878d001e 0x15bc5dc87a68007 0x3c3df822d0ada) (w 0x2962b680010f1a 0x203c00081710f19 0x1420a7c56d0006 0x25c4dd83fd08be)) (q (w 0x127c1148a8105da 0xc40780a5029e 0xac0c080010f1a 0x9042b6856f0f4e) (w 0x10cc19a400183ae 0x303c19a40038b1e 0x53e1c4833a814b 0x1243d787b10666))))) (q (q (q (q (w 0x166c3d141658056 0xef437741798f62 0x27c2ba85008303 0x1e320c4c02b0f06) (w 0xcd43ce843b0ada 0x7363998189095e 0xe020a1c4470285 0x7be54c81d5919e)) (q (w 0x7ce3cd839d10fd 0x9aa109c54d096d 0x6ac15842158cd2 0x1e7414684d2844b) (w 0x7b42fd425f8f06 0xd6435082ca83db 0x9ce3ce879509be 0xa82032c06504dd))) (q (q (w 0xdfc1e34295845e 0x1a241058bb48537 0x8d42f185bb0d72 0x2343df420b845e) (w 0x18844568464811b 0x386070839e845f 0x7341e383970bf1 0x2a2a150c3690092)) (q (w 0x1dc425d8b990a16 0xa6c3c482a10f2e 0x1e342bc83810cfe 0x4840e642a18cce) (w 0xa841e3838b0dde 0x290c1d884488543 0x1e1c3c787930afa 0xe143cb824108c6)))) (q (q (q (w 0x73408683690712 0x103401f841306a2 0x15045c642b18f22 0x2b1c12d8a85045a) (w 0x6bc25d87850482 0xd6430c829b0386 0xdea0d7c2a10f3a 0xa6c0d780011792)) (q (w 0x1e743c8840d007e 0x233c15082b10f12 0x6be19a83c70702 0xa063c8841b0501) (w 0xaf61d883dd0795 0xaf4224831d05e5 0x6bc3c982810a16 0xfc15082b10f12))) (q (q (w 0x1e443c3878f081a 0xd4414d81cd021a 0x19fc46783c7066a 0xedc17e41af8702) (w 0xac2ba87828503 0x27e04f85008537 0x6340e980e704ed 0x18942e98145014e)) (q (w 0x7c18c87950326 0x102c01f81ef1536 0xe7412482470486 0x1e443c3874f0f1e) (w 0x233c21b8435078e 0x1e6c1c1860d0702 0x199c3ce856f0f06 0x1e3404f8335035e)))))) (q (q (q (q (q (w 0x84c1b3401f8f0a 0x1e6c3c2801f08d2 0x734091809f035e 0x11a418e8448803f) (w 0x1e3c0f9839d0646 0x21640e6810d0f0e 0xcd41e383510702 0x47c0e6409f8f36)) (q (w 0x39c091809e81cf 0x7c20d81cd035e 0x105a00fc01f0536 0xac3c1811f00ba) (w 0x7c17282df039a 0x39e25085cc813f 0x13cc3c481210301 0x6060e6809f0f22))) (q (q (w 0x1e2408e83fd06f5 0x1bbc1e383bd06fe 0x604368809f0242 0x47c20b409f839a) (w 0xb9416f81cd013e 0x61c4fa401f803e 0x6061318380813f 0x6be46b827b1211)) (q (w 0x2f544ff82010625 0x9f20e6c1bf0372 0xedc50c41d3915a 0x93c42f8c3083e7) (w 0x1d72100cb3f04ae 0x23bc30986350666 0x2c92109c0dd0202 0x28e407c42438472)))) (q (q (q (w 0x188c23742478212 0x2bc41fc8afd0cae 0x205c176830d076e 0x91c08e8097125a) (w 0x116c2fe8272848f 0x2f342ba8b01096e 0x2c04262424987da 0xde419682490902)) (q (w 0x1240e3812100d6 0x15d4123424986d2 0x25c12484bb0f9a 0xbb40808afd023a) (w 0x127c34084a1030e 0x12448a81b30936 0x91e12089fd06d2 0xe7410b89a30c11))) (q (q (w 0x2bc408e8afd012e 0x1243cd807901f2 0xbe40f340f986d2 0x47404b845e8493) (w 0xbb41b480490202 0x12f4069856684e7 0x1a04478810511d6 0xbb424b80f904e6)) (q (w 0x91c0ad824113fa 0x1414035860681f3 0x1264243809f06f6 0x2bc204fc24101f2) (w 0x242448a8a5d00ce 0x117a033c1710a1a 0x1242ba892d05da 0x4404b80f986d2))))) (q (q (q (q (w 0x19c01f8101023a 0x9ce12089fc848f 0xcfc1b984970ee1 0x9040e380590346) (w 0x273c4758125023e 0x2bc448a88f1020a 0x152c12382730d02 0x27e033803f013e)) (q (w 0x68e478812711d5 0x25c0d180f9007d 0x9cc3408101023a 0x19e04f80670346) (w 0x9040b9868f1449 0x46c2e780c6813f 0x35c19881b11446 0x49c0dd800f167e))) (q (q (w 0x19c166809f0482 0x2bf40a5409f8ade 0x15d427e40f9873a 0x1b2c21e8af68237) (w 0xfb43e787cd0e6e 0x52e08d8285054e 0x2e9c4fa8a130e41 0x14220d1caf305b2)) (q (w 0x48408f81a3037e 0x46c142814b0566 0x3dc0a387cc8297 0x46c0df836d0c46) (w 0x2bcc5ef84d28347 0x28a0d1c11b0346 0x117c1b7884b0072 0xdac14e82ef063a)))) (q (q (q (w 0x13d443f82330d12 0xe34320838110b2 0x14943dc87c10eae 0x149416784e7028e) (w 0x1e143e787cd0f8e 0xe0c46d83ed0f76 0x68c0f5811b091a 0x1e6a051c03f00ce)) (q (w 0x216445782a5042e 0xb844fd84a10702 0x9841028523041a 0x4ec57e81dd00ee) (w 0x46c51180f9012e 0x1de0b9815b0482 0x4941ac86690895 0x1dc47888eb023e))) (q (q (w 0x117a03bc11b007e 0x90408d803f134e 0x14ac199881681f3 0xfa40f185a50b62) (w 0x37408480f3016a 0x188c1c1865b023a 0x25c07c414786da 0x1dc08d803f028e)) (q (w 0x2e9c11c887e80ef 0x3e65428af30f02 0x1dc07c8187158d 0x19c0a582410146) (w 0x1de2b7809f0236 0x48408e810909fd 0x35c24f81c7004a 0x2d3408d8067125e))))))))) (q (q (q (q (q (q (q (q (w 0x17f410b40a38482 0x71a07cc1ef0f1a 0x97409280d517aa 0x118c20a40d591d6) (w 0x2bf407c41479442 0x56c1c088af0276 0x288c04b80d50aea 0x2d344fa80a302e6)) (q (w 0x2cfc08d803f0482 0x27c2b7807700ce 0x27e120817480ef 0x19e2b7806700ee) (w 0x1f3a03bc38b04d5 0xc92051c2bf132a 0xedc22884790afe 0x5fc4c340d583a2))) (q (q (w 0x46e26f80ac81f3 0x52e01585750f55 0x2034002856f1055 0x52e01587ab0296) (w 0x121c283837f0059 0x5443c0814b0912 0x15d4406815702aa 0x5fe08f8720805b)) (q (w 0x1e040c3cbab15e5 0x1eac0ab815502a2 0xfb4579402d805a 0x52c0aa815702a2) (w 0x6ee1bf83d08347 0xa142c78433047a 0x1224243848b0346 0x13aa016c02d0296)))) (q (q (q (w 0x77601781a3818a 0xb424384851112 0x7ae0a5833483c7 0x2c7401742058866) (w 0x121444482e9005f 0x5fa106c02d090e 0x233c10687911432 0xddc3a0814b0702)) (q (w 0x5540ab815115e6 0x75c1db83ef0f56 0x2f7a016c02d0002 0x2c94116891d03c6) (w 0x163c142802d0ffa 0x122c1d28619040a 0x55c0a88af30912 0x75c3d5814b02aa))) (q (q (w 0x1e040c387aa805b 0x55c0aa8151005a 0x20320a5c56f005b 0x52c3c084390aea) (w 0x5440ab8155005a 0x4ac3a0402d83d6 0x122c001412b8e42 0x5542b78adf0912)) (q (w 0xb40a88157001e 0x114407287408007 0x75c0018285055a 0x3c3c881c30002) (w 0xe016856f0f56 0x2b7c07186671019 0xc3c0802d001e 0x52e0ab815502a2))))) (q (q (q (q (w 0x4aa0bfc1c30059 0x8b428b823f0286 0x1eac3c880030f02 0x3c0aa8adf0296) (w 0x4ae0a88157005a 0x63428884431475 0x137c08d847113ae 0x1f5c3b3847b103a)) (q (w 0x1a840e880030f02 0x98c0a587ab074a 0x250c0af8adf0702 0x1214243815b0936) (w 0x1e440ab815102aa 0x16da0c3c02d001e 0x63c28a814500e2 0x46c238852d0526))) (q (q (w 0x1d9c23d842f01f2 0x3c3c881d10fae 0x20741c08263005a 0x126c4a1815f030e) (w 0x74242848702b6 0x1e4409588270422 0x2b7c0a5836d0c16 0xc3c087ab001e)) (q (w 0xb40ab815502a2 0x740bf8820803b 0xb60028666803b 0x1e0400e8575101a) (w 0x55c0aa81510006 0x5642ba82ba8007 0x1c62828568803b 0x28e05182bf0f3d)))) (q (q (q (w 0x251a07cc1130365 0x1a02095c00312be 0xabc071414b8102 0x20400e805082a3) (w 0x5441e7401d8186 0xb94508864a82ab 0x204340815505c2 0x8520abc0c3017e)) (q (w 0x23641fc417f91a2 0x2fc0a5418784d6 0x1b415d84cc831f 0xdf4483834308ee) (w 0xbb40c341e3853e 0x192c1bf850503c6 0x6e44fa815505c2 0x2fc1d68097037e))) (q (q (w 0x30c0c78157003a 0x5fa00ec0030102 0x251c1fa815786fe 0x9aa0bfc03f018e) (w 0x188412d4187915a 0xffc1bd837f030e 0x25c0bf83690092 0x5fe00e8081075a)) (q (w 0x251c1f183e700e1 0x7404080c70256 0x1d4411b840e80e3 0xfec1ff8563026e) (w 0x8b41ce80710182 0x1c600e808102fe 0x12407489c10f9d 0xd0c1bf87bf05fe)))))) (q (q (q (q (q (w 0xfec1ff86d506f6 0x1c41b4832d075a 0x28640ab89468257 0x1e14095803f018e) (w 0x2041d680710e2e 0x3040a54071803a 0x30400e8ac28257 0x298c1948a10826f)) (q (w 0x52c12082448297 0xcfc025813714fe 0xd1a038c0710256 0x7403888eb0852) (w 0xb9419e83ce8257 0x204038812b026f 0x334493837a80e3 0x20400e80c7004a))) (q (q (w 0xd1c091812902a2 0x7404088eb026e 0x6ec1bd40c780e2 0x2c041ff83690092) (w 0xffc1ab81d70246 0x1c4063842907f6 0x18cc25d814a80e3 0x2b0c00e8a7f14c6)) (q (w 0xaa41a382410096 0x74214807105ca 0xd1a038c0c70182 0x91424c40c18a3e) (w 0xbb41bd89270a0a 0xeb41b480490492 0x2bc04b81250182 0xf3c15d801d007e)))) (q (q (q (w 0x20403880b3026e 0x3041a186808183 0x1c60408071015e 0x25c1b480490491) (w 0xffc01f82ed075a 0x76038837d003a 0xbaa038c4770411 0xc20540818006)) (q (w 0x4e0018012815f 0x104a060c0030819 0xc01140c78006 0x33600188728047) (w 0x27d2095c0030955 0xc5f841378006 0x54600183308297 0xc4a00ac0030029))) (q (q (w 0xc11141578006 0x156001805482ff 0x22120c7c00303ed 0xc0db41bb8006) (w 0xe00181cc836f 0x54c127802303f1 0xb5416b8ab68047 0x283400e8c06839b)) (q (w 0x169450787e083c7 0x212c2a9837f09ba 0x79c1c186430d1a 0xadc3dc82d305a2) (w 0x78a0f5c7d10386 0x6e403341f78182 0xa620fcc15907de 0x1f8411c81cd127e))))) (q (q (q (q (w 0x1f4c5318a890942 0x1ee42b787e303f2 0x56412081eb0386 0x1ce422b87d4839b) (w 0x25e408f817316c6 0x25c050811d0e32 0x7e60e687a105aa 0x109c0b98b630fa9)) (q (w 0xb5416980dd12f2 0x8e41a6873882e7 0x34c5ea87e1023e 0x1e840e187b9097a) (w 0x8dc4c240d3823a 0x34c4758719129e 0x182c32d8173023a 0x24a432b864f0c46))) (q (q (w 0xadc3dc820703f2 0x34e1f781cd0386 0x127438c815b0601 0xdec28280970166) (w 0x34c3e983090376 0x34e0f581c30f72 0x5ce16a82d712e5 0x83c25088a51301)) (q (w 0xe0433f8495091e 0x8e411b87e10e32 0x34c3ec82d705a2 0x111c07541cd845a) (w 0x1f4c3f187190e72 0x1742b781270246 0x45426a40eb85aa 0x19044bb848f1096)))) (q (q (q (w 0xb441c0838d0cfe 0x70c15b82d705a6 0x34e3ed80d30fb2 0x188c46781cd04b5) (w 0x34c024838106da 0x34c0e187b881a7 0x45633f838081a7 0x5ce015818102e5)) (q (w 0xac3d080eb056d 0x19642b787e281d7 0xb4c3ed838d12ee 0x3ac06987dd05ae) (w 0x6040b987a08303 0x19640eb87e282e7 0x5cc3ed838d12ee 0x34c3ee82d705a6))) (q (q (w 0xb4c4e040d381d6 0x75c3f1800505aa 0xfca075c0e30faa 0x5ce16a82d103aa) (w 0x1bd20c0c8cd0705 0x53c1c587dd038a 0x1e8453987d311a6 0xb4c168802b0092)) (q (w 0x736069878705aa 0xb5c0c0417382e6 0x7340e480eb05aa 0xb4408a849481d7) (w 0x235c3ec411585ae 0x3ac115815b022a 0x7340b987d30186 0x332069c0d30f0e))))))) (q (q (q (q (q (q (w 0xd72011c02302d6 0x1ef2066c1e51182 0x9e43d840b5816a 0xf1c21d877a81d7) (w 0xac0754115866a 0x11642d1866e81d7 0x48c37b8735088e 0x1ec402483690252)) (q (w 0xac2b687b70386 0xc6c01a416b80ba 0x94c0b282990f5e 0x1d4c3c187b5047e) (w 0x1c541b481290dee 0x19b442c8669024e 0x2b9c0918b2308b2 0x5ac0e187b10092))) (q (q (w 0xd6069802b001e 0x2d3447282f100ad 0xaac0608adf0696 0xecc2d6807f0802) (w 0x384176811d075a 0xccc593801b0842 0x1ebc12080170ab6 0x19a431d88b5006a)) (q (w 0x1bdc591804108b2 0x6d439a8129024e 0x68457380630246 0xac3d887530f52) (w 0x70c007804906d2 0x5e02e80d302d6 0x4a437b856d0959 0xfc0e1804906d2)))) (q (q (q (w 0x3c015856f0f06 0x287a00dc127002e 0x24943d7824114aa 0xcac33787ad05da) (w 0x4a437b826b0846 0x70c3d8804906d2 0x1c54050801b0f6e 0xac3c18017007e)) (q (w 0xd62ba8127001e 0x90404580e70931 0xd5440786ab05da 0x6940e981f506ea) (w 0x34458080a1070e 0x48c37b80350a02 0xfc00d8129024e 0x3c0248369002e))) (q (q (w 0x6e0ac80178386 0x6c00b80e30341 0x5c0eb401b801e 0x16a460740178036) (w 0x19a4135827d0716 0x12420d8a4311a2 0x194200dc02b0f5a 0x2344334826b0716)) (q (w 0x4ba01ac02b0092 0x2407a85d5140e 0xcdc02d8019023a 0xeec04b81c50de2) (w 0xadc01a83f307ee 0xac3d682f50ea6 0x1e9c06980170092 0x32409740358056))))) (q (q (q (q (w 0x3d402f80a700c2 0x2408e85cb0baa 0x25c00c80390b66 0x140c211814f0776) (w 0x1e9c01a80eb074e 0x1e0c02482f50036 0x1eb43a98017056e 0xce2004c0d30056)) (q (w 0x11540ec84cb0572 0x30c0fd825509d6 0xac3c1804906d2 0x14200dc017056e) (w 0x1ca004c01b0012 0x2400dc1d701c6 0x2418f801a8013 0x5c15b802b0f06))) (q (q (w 0x2200dc42d0013 0x15bc004403580ba 0x1060ef80088073 0x15e24a890304d9) (w 0x15a02dca6f0011 0x20241f0883508e2 0x15e0248369000a 0xbd424a89a30d05)) (q (w 0x15c40787f908e2 0x15bc2ba81590116 0xd400d80090092 0x6e020815b012e) (w 0x2400d891500b5 0x23bc00281ce8037 0x240808105017e 0xdc04d81ec806b)))) (q (q (q (w 0xfe42ff850f0032 0x233c13183710bd6 0x197c32e864112ee 0x84c1db833308e2) (w 0x23bc098840f0c6a 0x41415b83690056 0xbd400b80090202 0x16f200cc0d30092)) (q (w 0xa400c800902de 0x5a200cc0350036 0x2401a801903c2 0x1d0c199817a8033) (w 0x2fc0d7882d101e 0x3cc08480dd0092 0x5d430b40298012 0x95402483690282))) (q (q (w 0x2408081050036 0x240ac80190052 0x1401c88088033 0x2408480190ff2) (w 0x16183801b04aa 0x66c00284f10279 0x247a00cc1b30012 0x6c00c821f000a)) (q (w 0xadc0c440058012 0x254002c005002e 0x5e00281e68013 0x134a00cc00506d9) (w 0x6e00287c9034e 0x1112014c1250ded 0x40c267402b800a 0x253c0ad842a806b)))))) (q (q (q (q (q (w 0x40c008811d012e 0x1407187b103a2 0xdc01a8796806f 0x1417140358aea) (w 0xe60028358806f 0xcd2020c46d157d 0x49c2644049800a 0x13ba020c0050082)) (q (w 0x217413e405782e2 0x84007812e80b7 0x8602080351006 0x17e21c822f0581) (w 0x6ec06e84fb1585 0x360068797023a 0x2c5c077822d0035 0x3c1338011099e))) (q (q (w 0x199c421400d801a 0x148c096884104fe 0x10439382db00e2 0xb1c43280bd0f2e) (w 0x1401a8813001a 0xd3444083d4801b 0x99c3a381a701ca 0x3c3e483590c32)) (q (w 0xd440984b1000a 0x1860fe88368037 0x210a031c2370699 0x4a401081d700c2) (w 0x19841b685c30d9e 0x1d1c03187c903ce 0x204c00683590c32 0x1c9c00d8797006a)))) (q (q (q (w 0x3625880050082 0x14393823704b5 0x6c09187c88037 0x2e43cb83590c32) (w 0x16c0028041001a 0x1401a83590cd2 0x48c45f87c8801b 0x1e5a00dc0410e4e)) (q (w 0x6e077801b099e 0x6c3a380050229 0x210a006c035001a 0xd440986670ade) (w 0x36002800d0f62 0x3da00dc00504b5 0x1410c4021800a 0x10600289c0806b))) (q (q (w 0xe02030c00510fd 0x141c14063800a 0x1fe002838c80e7 0x16da045c0050729) (w 0x34c312409581a6 0x29e06988e48137 0x232205cc0050745 0x141e340c1800a)) (q (w 0x34600283c88193 0x2a0a070c00507a1 0x1448240e5800a 0x3ae00283ec81cf) (w 0x166a07bc005095d 0x1425b4103800a 0x45600289a08213 0x1092093c00508f1))))) (q (q (q (q (w 0x14230412d800a 0x4f6002835c8263 0x32a0a0c0050649 0x1426940cb800a) (w 0x59606984da829f 0x26606980050131 0xef20b4c00502f9 0x1427c416b800a)) (q (w 0x34e069819282e7 0x90a0a1c0050285 0x1407f417b800a 0x46e002811a81ff) (w 0x2920bec00503dd 0x140bc40a5800a 0x2b600280ac82f3 0x97a06ac00501a9))) (q (q (w 0x1415e4181800a 0x2d600280b48313 0x52002c00517ad 0x81c04840158386) (w 0x3c24881c68123 0xd0c00585ae8327 0x3ac04141a1913a 0x3c05181070342)) (q (w 0x7415c408381c6 0x20c1a18853031e 0x5da041c56d0aea 0x11443c2414d829a) (w 0x11c56141778f3e 0x20c1a189910016 0x10c421980e0808f 0x7408e40838786)))) (q (q (q (w 0x20a0d2c4310343 0xd0c023837906fe 0x2041af81a48107 0xde442980470106) (w 0x55421840478686 0xde400889270d92 0x4a408380470686 0x6840c740838386)) (q (w 0x904282819500b2 0x11c2d7837901c6 0x41c03e800b10a6 0x13202cc1b90686) (w 0x1a203ec199035a 0x13603e804d139e 0x1a8c261806b038d 0x1f402681b10936))) (q (q (w 0x11c00585af06f2 0x41c1a180e30482 0x1fa023c0590106 0x9c2026c05310f2) (w 0x82a029c26f0076 0x11c4144887904c6 0x3ac03f80630212 0x207c41b85a51756)) (q (w 0x5344a740598ee6 0x56c0684069833a 0x20e334864880fb 0xd2083c10b0c01) (w 0x6140a5410b82b6 0x28c228414b8366 0x33e06780c8829b 0x20dc38183970191)))))))) (q (q (q (q (q (q (w 0x4f20aac1c30382 0x1e4a01dc03b007a 0xf63c4878d0172 0x4b205cc28d0181) (w 0x179c06940c191a2 0x195454d83190502 0x34e00b80490192 0xe144488645014d)) (q (w 0x233c3208893087e 0x18c03f80490192 0x5f44a487e6814f 0x18c05088cf025b) (w 0xe44190403d807a 0x6160a586008143 0x4420c7c58d0af5 0x41c0c2411184b2))) (q (q (w 0x1843db418582e2 0x2422030c7b5043a 0xa720cac3090226 0x141c25088510c3a) (w 0x188c42841a18a4a 0x68426e82cf0db6 0x4220d0c525051a 0x16943ce41a5843a)) (q (w 0xffc04341a79756 0x6b65db8908810f 0x9ba0d7c2410141 0xdfc06441b1831a) (w 0xc14095834706f2 0x139c26b41b58016 0xc4409e41c1831a 0x1af45da826909ae)))) (q (q (q (w 0xa1c14485bb0d3a 0x52a09ec06304c6 0x5bc5c0822903b6 0x14fc04040c5818a) (w 0x71e12088888297 0x6a0e4c5ab0f45 0x93c35341cd846a 0x74e043849e839f)) (q (w 0x92a026c4a10099 0x7c00141d584ae 0x7665d5883c8007 0x4e43b789190efd) (w 0x102431e4135826a 0x2b0a09cc48d03c6 0x9f20edc37d158a 0x48437b41df84a2))) (q (q (w 0x1d1a0f2c00703c3 0x7243bd884303fa 0x198458080e108b2 0x642e18017115a) (w 0x29a0f3c0390d9e 0x5b402d40a7805a 0x5b6223846a80b7 0x1ec460783270de1)) (q (w 0x22b42b6805a83d7 0x16e0918129002e 0xaa0b6c4df02d9 0x1edc3788735072e) (w 0x3dc421402b8f62 0xe5c0b6870a83db 0xac0648c1d03da 0x55401c805b0d9e))))) (q (q (q (q (w 0x2062015c1230252 0xaa02dc72d03e6 0x5ac3d1402b8386 0x52c2b141238de2) (w 0x10ec024414b8982 0x42408f895282ab 0x7b608f874a8387 0x47c38b40f781ee)) (q (w 0x7be1db808d1432 0x14420f9c1250e29 0x29c20fac48308fa 0xeb424981410942) (w 0x25c202840305da 0x19fc00c860b006a 0x4243cf414180c6 0x48437941f98056))) (q (q (w 0x506208814083f7 0x1f3c2c080070f7d 0xa240af85ba800f 0x8dc01b83af0422) (w 0x182c01c86190132 0x18c13181f50032 0x47c39d403783a2 0x2eac45f872c8133)) (q (w 0x7f606987be82bf 0x1e7a102c8eb0379 0x1eea0d2c02b034a 0x159a104c7c90206) (w 0x3520a5c0c70296 0x3563e787bf03de 0x7be3d3802d0f6d 0x81c04880d5007d)))) (q (q (q (w 0x4240b982948123 0x138c24784f701d6 0x62c08980ad05da 0x5e42b687a71712) (w 0x18c33f82070af2 0x6443d687a90ea6 0x18643d881cd0f5e 0x2b6015879f0072)) (q (w 0x62c19681db02f1 0x2b43db811b0cb2 0x1eb40c887af0f62 0x2b6039868d040e) (w 0x16fc1ce806b1185 0x45c034815b0166 0x2240128827006a 0x12a406e811d012e))) (q (q (w 0x15b45c4818b0226 0x6430582070056 0x19243dd40b383a2 0x1d1208dc7c901ab) (w 0x7840644173823e 0x19243f383770e76 0x20ba0c8c0390cd2 0x8240c8805980b2)) (q (w 0x2b401580b30ada 0x37407a814c8167 0x25c085414d8056 0x42e023811d129e) (w 0x1454196843301bd 0x1f1c460865908b2 0x19a43e787c90f76 0x1a3403182630072)))))) (q (q (q (q (w 0x2eac3fb40df80e6 0x37c02c81030323 0x53400c860b0216 0x2b4059802b03a2) (w 0x464303809280b3 0x12c02189270d92 0x45c03480bb0b7e 0x47408f8121004a)) (q (w 0x9bc06e82850146 0x2e240c581130952 0x642e182070056 0x16405980ad03a2) (w 0x79c01b867880d3 0x76441a87f71032 0x1a400381351756 0x2b4059802b00b2))) (q (q (w 0x204c0f281e6806f 0x76401b88430fe2 0xac02c8069000e 0x42a01bc0ad0166) (w 0x16600c860b029a 0x18640bd806508a1 0x74400c85c30072 0x60c0fe803e80cb)) (q (w 0x1f0424683690902 0xdc12082070412 0x86c1b040698056 0x1efc1db817d076a) (w 0xc0c09c803f0902 0x35400b8661040e 0x1a43e480390cd2 0xac3cf80370482)))) (q (q (w 0x2b610381a480d3 0x90401981bb02f1 0xe6a019c03700d2 0x303c0f58421065a) (w 0xedc0a58179023e 0x8dc000856d0e2a 0xcc01f8109045a 0x19a40348037040e)) (q (w 0x2b400b86610072 0x254c14581ec8067 0x2ce084823900ca 0xfa05dca350271) (w 0x81c1b480bb01a6 0x98c0e881f50482 0x5dc48d00c6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16980508762),(1,9187564043223360757814),(2,138550679658550),(3,9298239996920776360000),(4,138552290803856),(6,16107331696),(7,1581239),(9,98967590600843),(10,9335174030109829619916),(11,428),(12,432),(13,21475369016),(14,14161666199),(15,119309226369078),(16,21475369020),(17,9187320822454533054599),(20,131955221012561),(21,1581242),(22,1024091),(23,1117024664419778743),(25,9335133467469901414455),(26,1396146124410372118),(27,1080990366889304119),(28,413),(29,58830448975883),(30,69521278336098901424791577),(31,14362787926),(32,68725584314442),(35,14698537099),(36,92),(38,1049401942277414950),(39,126456119214201),(40,14362820694),(41,1414163272303001611),(42,1085494516138827890),(43,127005875134578),(44,623987976126245338768797524018),(45,846827157241300861127171432503),(46,1761467),(47,4612095889978306289720),(48,76171477085575593195364410),(49,420),(50,74960263522852124087509047),(51,1040449174217523315),(52,1080966172868345911),(54,1117019163707261062),(55,9335174029561080242357),(56,1099004767009914994),(57,416),(59,23622967313),(60,1117006519592108152),(61,15503646784),(62,752164366870962246),(63,424),(64,14228750536),(65,27649777743),(67,64987548226604016281632883),(68,126458401448087),(69,481935743771099215),(70,8043645193032022056987),(71,65289853396423623583121544),(72,6937208076052180844563835971395639),(74,1823976541990764550),(76,113259965956124),(77,1824012830304206920),(78,129361814882671981649944602),(79,1040449175492681843),(80,74962256293718160636829811),(81,1135012671697158205),(82,119859250954298),(83,4612199483766328647750),(84,1135020365459718225),(86,136351924568119),(87,119311441690777),(89,9150422793316909670455),(90,65894353303307921782210586),(92,4612231017208580890680),(93,75264155599081070829985847),(94,968387731620257906),(96,188574364868633),(98,118209782014066),(99,136903761952921),(100,80),(101,119860593131664),(102,69520318695538267999698986),(103,1695815),(104,517972787932479526),(105,4243210559096877670478),(107,8523413693231168536710),(109,1135012669683376192),(112,753744),(113,1794162),(114,1441218405574606873),(115,991312),(116,1139547611097399374),(117,532540),(123,136349710524536),(124,119860660584614),(125,1035945575932190859),(126,8117553796212875042955),(127,927847082529128465),(129,925775),(131,127005875413142),(132,532536),(135,13208337187767973437478),(136,136904701304985),(138,138553096405056),(141,1585399024055746624),(145,113262181089338),(147,517964540790104090),(149,76473708761179823164465352),(150,103371644061222677013782550),(152,56630687948822),(155,12081004712),(157,91819019944070),(158,33067857354168633469377840186987115144480955891746),(159,842273747645841542),(160,5050852361142391573011155040747558),(161,563016481592795165),(162,14905419600110310195234),(163,623997044324473768516387455091),(164,95117554827398),(167,4362567736),(168,98967590600871),(170,745501),(171,9187564043223227007144),(172,1532018),(174,1612345298024603689),(175,1134990673343635511),(177,105560767438912),(178,1837662170403078223),(180,96723216019005593306497079),(181,647185),(182,14020088508102268641309),(185,10268524572),(186,8523413693231168675955),(187,58035302350015978734583834),(189,1441218405574606903),(190,63228026216470),(191,463044889395429761359499436182),(192,9297996782740225589302),(193,74962256293718162583183475),(194,15503646870),(195,3514448),(196,517967839459205205),(199,856730677555827115299032498235),(200,1135020361030049851),(201,8855274925528133533811),(202,1040451375120113847),(206,102266125508746),(208,72845455040332552542363707),(209,968376186748067955),(211,1135007169776197691),(212,1121514517198987417),(214,1040443126836551846),(215,9150666051476583276659),(216,11585037196439035723821),(218,76473708761179823902679175),(219,12080783499),(222,10537320587),(224,13356005718149585920045),(225,136349978468407),(227,127558852468851),(228,1080977172749492282),(229,963870381386031127),(231,1121514516997644435),(233,571996610391704227035112325235),(234,1121498574078943347),(235,2072690),(236,138545579171899),(238,74962256289208513695506547),(239,1585405621930934350),(241,127008090284239),(244,119857035821072),(247,138553096355898),(249,102264312643608),(250,203417369485362),(251,1121523315238363340),(252,12482723896),(253,105563652882448),(255,120410953375858),(256,75264155630656302309892268),(257,136905640812658),(258,963870386352750731),(260,131955221332032),(261,276899572657911084732245871725231149004965029429477410),(264,11437499272096421175334),(274,1135012671898730676),(275,11806479223652350386231),(288,1859699),(305,3449203),(309,2883664),(310,103367400792108542871592982),(311,1414163272303001642),(314,8486466157489234174016),(316,131953946189936),(318,2883676),(327,1121514516997619865),(331,123617277192009961460531234),(337,8486367028814241333298),(346,13893214406),(353,8338887703498350567538),(371,138553096355955),(379,136905641074802),(381,4462655056206179551408873255616652),(387,12282183815),(389,8486488680436113793171),(395,986406528176316550),(407,13893034119),(412,569518312461471699435135221875),(416,1040455773166624934),(420,842273746773524594),(423,136904768463029),(429,132504037327000),(434,981890282352779328),(443,50032141623325),(462,1116998272919207993),(464,4362559517),(468,113809856536715),(469,837770146542215306),(471,1441187618846318617),(476,132505044328562),(480,1859763),(482,6863013045421294633075),(486,1558295503815794717),(489,9187460449436949430387),(491,15503540359),(501,8486367028261465620518),(506,188022327492630),(508,1540278906820018198),(524,968374537346556018),(526,563009333223759931),(555,50033282474013),(558,12765628834750780792858),(562,23623073872),(563,1585405621930934416),(569,203417369329699),(571,1884387),(576,120410416349248),(596,517946396431958042),(600,10537320595),(602,9298280537012527595635),(604,891425031574052344718489354278),(607,1085494518957400233),(611,74960485185570012660121622),(614,9187496482082192269426),(615,12282183827),(620,126456388042891),(626,127006076387463),(629,837770146072289395),(645,1035927977571672118),(652,134704335896755),(665,114363102224523),(670,9150404784419448447030),(683,8855473096552094556231),(719,10336018567),(722,8120705079),(727,1035945575932575878),(737,3547451),(739,14499591230488700059682),(748,3186971),(753,14794739135668052885538),(771,131954281717904),(773,3547447),(785,3547457),(789,1080944184179867760),(790,1116979029653635192),(792,1116972981198831736),(799,1558330689396105298),(804,23623245903),(805,7896143326083057901707),(810,3514711),(816,3514715),(827,105564727378072),(831,3449191),(832,9799024774),(838,3416427),(844,102816619585687),(859,127005942538418),(866,1135039612819472587),(868,1080985420496978064),(872,819741454247182390),(891,131955220938833),(917,127008022921399),(944,106392556324398745244098624),(960,1135006073687965820),(1013,927840490828922958),(1018,7932924208294927843466),(1043,11437499272096421175318),(1077,8855301932278463569979),(1082,23623245841),(1084,3481959),(1092,127558852821175),(1102,14429905050),(1104,118211393167510),(1106,1121523864993988761),(1110,3514721),(1114,3383643),(1120,1035933475129811008),(1127,3449175),(1140,7637816823416519590027),(1142,824241204979908742),(1144,12550586507),(1146,100615649837142),(1156,15503646890),(1160,8486340029205837258813),(1162,12550717579),(1171,131955691233424),(1174,119860660584586),(1184,8486484176286797348998),(1191,12483608714),(1192,11585073225236054728730),(1197,1035947225669755014),(1198,12550717595),(1212,12483608731),(1222,8486470663288824971398),(1230,14698070163),(1254,1558314196654440474),(1267,12282159242),(1278,127008761307271),(1280,1080992019110232231),(1284,9298023770806375309376),(1285,227054990180374),(1293,8597218683924583366790),(1301,118761685926041),(1302,127008761258150),(1318,1139547610493149365),(1326,100616790794378),(1338,13208413748962376736809),(1365,1116992773347090489),(1376,14698094739),(1377,126456052400262),(1390,1035930181091541126),(1400,102815814008966),(1408,138553096110173),(1419,12349530250),(1420,138548934844507),(1422,12483747975),(1428,1117005966950203473),(1434,56826413423925238221193367),(1446,136904701657257),(1476,1035947774955667626),(1478,1121530463808970936),(1479,101167351873674),(1493,8389140539),(1498,921139219441970303187357696050),(1514,1121528813870317752),(1546,1657393389933256721),(1561,8486484144393913065499)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457762 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x20c38d83770131 0x26608482370072 0x1c9c1e984111455 0x8dc1168099001a) (w 0x32204cc0bb0212 0x34c32487270052 0x15b405d8099007e 0xe433482070002)) (q (w 0x18c13181d103ea 0x2cc2468109046e 0xa601b80690066 0x1bc2019c11f0409) (w 0x7e460a823703e6 0x1e7c3d780390d42 0x1edc3d880698056 0x120408d40998052))) (q (q (w 0x20c3fb40918122 0x2eac42140839756 0xb9c0e880588177 0x24405d80390106) (w 0x19a401480370056 0x26400b86550072 0x1eda01bc1d70053 0x1663d8803700d2)) (q (w 0x1a618482b503ed 0x12043df81210ec1 0x38c00340838056 0x1b3c0b687370106) (w 0x16401480390cd2 0xdc3e787c70f92 0x28c01040078056 0x1640af802b023e)))) (q (q (q (w 0xdc01c8619000e 0x9ba014c1c5000f 0x47201bc18d0522 0x15b41b2405992f2) (w 0x20e3dd838b01c2 0x2460ad809700b1 0x12204cc211104e 0x20c015848106ca)) (q (w 0xa601580290de6 0xe7426380910421 0x643058029023e 0xac3cf81d1040e) (w 0x1ed42d2802983ae 0x2b0427286808107 0x2cc0144091808e 0x7e2014c1d70106))) (q (q (w 0x1e7c08f8715046e 0x15b405240838056 0x6f44a740838106 0x844413815b012e) (w 0xec03a80ec814b 0x63406684a9083e 0x1ad435c85d90bc6 0x294118823b176a)) (q (w 0x15e4086811f0e2e 0x7d400c860b0a96 0x230428a87c70eae 0x18c13181d10056) (w 0x182c04c403b8052 0xdc2f140a58032 0x7c40ae8bb50d72 0x230401d8737014a))))) (q (q (q (q (w 0x1d5c3e382a30f8a 0x170c2a585790056 0x7440fa867f0032 0x20c014806304c6) (w 0xee0d8820a806f 0x8dc39283a102e5 0x11c409e803a814b 0x1a3433f80190b86)) (q (w 0x98c0e881f500e6 0x30ca01dc23500c6 0x47c48889510ada 0x15e427a803b0e46) (w 0xa400c85c30a96 0x2ce0848237000e 0x34401a81410395 0x4cc239876b0e1e))) (q (q (w 0x8b411b80a50166 0x81c0e880370212 0x18c13180190c16 0xd60eb80290106) (w 0x1504108822d1719 0x2d3424d815702b6 0x75c25d81b90482 0x20c00c860b006a)) (q (w 0x182014c029000e 0xd601482070056 0xde3e68a090545 0xdc03281c30145) (w 0xa4015803503a2 0x47c05180ea806b 0x1e7c08482370e2a 0x20d201bc0290056)))) (q (q (q (w 0xee5d5877f0076 0x5dc02980750129 0xac3ab81d1040e 0x14c2bf804880a7) (w 0x171c34284b902c2 0x145404c815d028a 0x23043e7852d0382 0x1d5c3e382a30f8a)) (q (w 0x642e1860b09ea 0x152c039868d0cfe 0x18c13181d103ea 0x1c0148035006e) (w 0xec08440538056 0x13d401b805303b2 0xd42a58029000e 0x38c01687a6806b))) (q (q (w 0xee01487b7006a 0xac01a80e30229 0x3dc0b440538052 0x14a030c28d044e) (w 0x2c6402440658212 0x19411b872d023e 0x38c02980291032 0x14c01d8bab006a)) (q (w 0x1eec1c581fa806b 0x45413e848101b6 0xee01c86690192 0x2122029c0290056) (w 0x14c0148207034e 0x18640158061015a 0x18602980ad0072 0xde2032c10900a5)))))) (q (q (q (q (q (w 0x51c1bf82e7067a 0x1cb445280c70192 0x424116823717aa 0x12ec01480371756) (w 0xd4003824100a6 0x2eac3c0407380c2 0x2e3410181b9037e 0xa401b8065045a)) (q (w 0x14c01a800700c2 0x2eac3ce400780e6 0xac3c287830053 0xeac08e4035800e) (w 0x128c067848e806f 0x1e5c3cd87930a16 0x14e031867f000e 0x253c1be834301f1))) (q (q (w 0x14e017805280c3 0xd201bc1bd006d 0x14c017803583ae 0x2aac048878c80a7) (w 0x1e3c01f810901a6 0x90405081830f0a 0x12340158369000e 0x143c6406580a6)) (q (w 0x194039c1d701c6 0x61c3104075800e 0x24c08c82850042 0x4bc3648607124e) (w 0x10c299837f00d6 0x253c4bc81ad0162 0x1ec02b81851212 0x14c032807502e2)))) (q (q (q (w 0x21d437740218056 0x41bb87330242 0xa400b88ad0f2e 0x1c01587850f06) (w 0x6a401b867680a7 0x1bc09b802b0186 0x25c0be406583aa 0x1444a080fb023a)) (q (w 0xcbc000856d00ca 0x279c4ce868080cb 0x20e1738075808e 0x84029832f00ca) (w 0x280428c856480cb 0x2dc20882290806 0x107204ac28f04b2 0x1e543ce84df0872))) (q (q (w 0x1e5c071878d03ae 0x1c01587850f06 0x254097409980ca 0x1a0401b88a10752) (w 0xac05e80c3113a 0x114c17d4037865e 0x884038812f05ee 0x6dc0d9801d0162)) (q (w 0x11419f811d044a 0x250400880fb0096 0x11dc26680370b5e 0x26419781d700ea) (w 0x46010802b00ca 0x1e3c246836901a5 0xdc0008028806f 0x1c01587850f06))))) (q (q (q (q (w 0x44010806900a2 0x14cc03581928003 0x5c4484894f0332 0xd4000c0110002) (w 0x24c11281188053 0x249c30386c9025e 0x6b4299804300d6 0x15c4bc81b3129e)) (q (w 0xa40b881d70222 0xac01080110002 0x14cc1bf80e68003 0x15b40da8b8915ba) (w 0x46003879b0002 0x50c1ce811f0e65 0x1e14008879d0302 0x1c3cd87830056))) (q (q (w 0x159c0ad804c8023 0x604023822d129e 0x7c00880e905ce 0xac3c2800106d2) (w 0x1cc00387930f2a 0x3041fc4011800e 0x24b408e82ed012e 0x47c01986d10e26)) (q (w 0x1e341db84570e66 0x1e741ce80b88043 0x144010856d0122 0x27f43cd801f03c6) (w 0x43c287830006 0x90400880070056 0x1e3400380048023 0x1c00880e303ae)))) (q (q (q (w 0x286c5268150800b 0x256c02580610372 0x15b458e85af1282 0x73c47640118002) (w 0xde40448137067e 0x541cc82b50372 0x4658e80010022 0xc409780af011d)) (q (w 0x30c44e83a901e2 0x3bc1ad40158102 0x5458b8681049a 0x228402c816702a2) (w 0x401580c3113a 0x3ec0364015963a 0x5200fcb1d1282 0x7c06188a10256))) (q (q (w 0x2c7403a80010372 0x2c740414015800a 0x3a200ac005002a 0x75403a82e70022) (w 0x41b48015065e 0x6e40094011800a 0x1a02009c001037e 0x23a200ac941017a)) (q (w 0x30c44e8419037a 0x741618080803f 0x16bc08e833f0772 0x54009801f01f6) (w 0xac58e847700ea 0x4600280110002 0x28b44a785050c95 0x412088890682))))))) (q (q (q (q (q (q (w 0x4e002801102e2 0xbb400d8a0b0c31 0x14402c8061012e 0x5c403d80e3032a) (w 0x440098055045a 0x1d2a000c0050002 0x1b440b862d02aa 0x198404e4005809e)) (q (w 0x401582088023 0x560d781dc8027 0x41208175005d 0x72200ac053002a) (w 0x6e00083890322 0x7606183170239 0x7419c80851139 0x30c0d18001131a))) (q (q (w 0x1574201401f80a6 0x5c4395888903a6 0x5402980c3003e 0x5740a2401f8482) (w 0xebc0c4809b0212 0x67c092871b0092 0xe3c00d806f0fd6 0x11c406486f70726)) (q (w 0x1fbc3ad87e90fda 0x5d40ea80130f46 0xe430c824100a6 0x7c02880630cfe) (w 0x5608180150002 0xf140b8801d0671 0x7600081a30186 0x56c1e280970261)))) (q (q (q (w 0x20bc2ab883701a2 0x7402880010fe2 0x27c0298015001a 0x14c00a800d003a) (w 0x39439340158002 0x1f24090812510d6 0x75c00d80c8803f 0x2632009c0150026)) (q (w 0x227200dc1ff018a 0x30c4c683ad0c7e 0x1bdc311801e8043 0xac42080c90032) (w 0x7e00987b10002 0x2e3c45a800b0041 0x17c232822d0cd2 0x441e640218872))) (q (q (w 0x48444e874701ba 0x210c14680210dee 0x6c40981d70666 0x463f8800d0186) (w 0x75c2ab80a71085 0x1f2440f801100a2 0x1e5c3f887b10056 0x20dc0008015000e)) (q (w 0xf0435b40118026 0x35c48481990402 0x61405f80c30c56 0x400f801102e2) (w 0x1c0098797001a 0x4185801c801b 0x4e05f84ea8023 0x43d1810f0f59))))) (q (q (q (q (w 0x1c0e38002802b 0x32001c00d0976 0xe2c073401b838a 0x1c3c4879b0dde) (w 0x19a4233401f8002 0x6740d940218002 0x15b4002800b02de 0x6c00f800d0372)) (q (w 0x2a40d08b28800b 0x48c064803b06fe 0x14000800d0056 0x36413240058036) (w 0x1cac0438403020e 0x12fc24f81750186 0x6c00f81710482 0x3400280010056))) (q (q (w 0x4840b586ee800b 0x1e00380010f12 0xac3dd80770de5 0x4ec1e2400b8002) (w 0x7e4f3811c8037 0x12840ad8bab0029 0x3f402586c50366 0xdfc0548433075a)) (q (w 0x4135804907ea 0x21e401c8669001a 0x25c00b865500fe 0x19a4005801f037a) (w 0x15b400880510072 0x14003800301ea 0x3bc47a400b8242 0xfbc061801d037a)))) (q (q (q (w 0x12c400d4011800e 0x1e003801313ce 0x1c6c38f826d0e45 0x5c32a812c8027) (w 0x14400381bd012e 0xc000800b0022 0x7140654003800a 0x22002c00d0002)) (q (w 0x4002856d038a 0x38c001c003001a 0x48401c8020800b 0x1e001800503ae) (w 0x1bcc4e681210119 0x1e7c00b80ff0cc2 0xccc0eb87cf02c6 0xc3e380e30f7e))) (q (q (w 0x2601580010f76 0xc0eb800503dd 0x265d580088017 0x5c0048661031d) (w 0x140038b010002 0x600181d70016 0x41400040038aea 0x1e13d8000800b)) (q (w 0x2004c0f30001 0x15bc000400b8202 0x461418000801b 0x200ac1590001) (w 0x66c000401b832e 0x7e1a48000803b 0x2010c95d0001 0x23c40004029966a)))))) (q (q (q (q (q (w 0xbe13c80008057 0x2018c9150001 0x136400040338d32 0xde0bf8000806b) (w 0x201dc0790001 0x174000404395e2 0x11e0338000808b 0x2024c13f0001)) (q (w 0x14f428740018046 0x18c2011c50b0f3a 0x29d414b404b809e 0x20640bd847102ca) (w 0x1d8c405880f1022 0x188c3c687e7102e 0x21e401c86690032 0x13c01d401980fe))) (q (q (w 0xbb403e403b865e 0x1c49689410fea 0x1b400e88331076 0x1e197803b009e) (w 0x600d80010085 0x47201dc43b024d 0x250401380250042 0x1140018035125a)) (q (w 0x9e09484668043 0x20f200cc0190f7d 0x47c02d402d805a 0xccc04580411602) (w 0x641db8023005a 0xfc00681df004e 0x98c01c8669119e 0xc010804500c6)))) (q (q (q (w 0x10ec22e4019802a 0x1e00380148047 0x1cf2013c30700d9 0x20043fc87e50046) (w 0x1f9c01d873a8047 0x4bc0df8036805b 0xbc0dc81c50366 0x8c064802d0712)) (q (w 0x5bc00f80170cc2 0x14005804b017e 0x11401380dd0012 0x640018007001e) (w 0x24b40128940800f 0x660228035023a 0x4c05580431585 0xfc01e811d012e))) (q (q (w 0x6402280170caa 0x4a00fc0150006 0x47404b8015007a 0x5c00f86550b3e) (w 0xc022803f0032 0xe2c0f4871e8027 0x3458080e1024e 0xc01f802d007a)) (q (w 0x84009800901ba 0x12d2004c015008a 0x286c008821f069e 0x279c00080330062) (w 0xcbc267811d001a 0x1140048007002a 0x7452e811c8003 0x8b40a78114800f))))) (q (q (q (w 0x1240088285162e 0x4e0038003001e 0xa14075827507d5 0xcc0d9801102b6) (w 0x46022800f0056 0x1c00883070025 0x2400a8001001a 0x11419789408003)) (q (w 0x1c08480b4800f 0x1406e800f008a 0x1458b8015045a 0x600480030002) (w 0xe08e81ab0051 0x400d83d70291 0x6c001800b000a 0x4022804702a6))) (q (w 0x6c4844003802a 0x40018045008e 0x2a 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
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
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h23 h44 h48 h55 h59 h61 h71 h79 h80 h87 h88 h95 h97 h111 h112 h117 h119 h123 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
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
  have u24 := (R u88 Z1182 88)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457762 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4119 u117 117),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1329 82),(R (R Z2217 u111 111) u123 123),Z3572⟩,⟨(R u65 Z447 65),(R u125 Z1493 125),(R u34 (R u18 Z2560 18) 34),Z3789⟩,⟨(R u79 Z656 79),Z1777,(R u88 Z2898 88),Z3912⟩,⟨(R u82 Z998 82),(R u48 Z2013 48),(R Z3198 u61 61),Z4016⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4146,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1381,(R Z2297 u61 61),Z3618⟩,⟨Z522,Z1525,Z2647,Z3826⟩,⟨(R u80 (R u79 Z805 79) 80),(R u98 Z1826 98),(R Z2962 u123 123),Z3933⟩,⟨(R u18 Z1081 18),Z2053,(R u63 Z3269 63),Z4051⟩⟩,⟨⟨⟨Z218,Z4163,Z218,Z218⟩,Z1406,(R u48 Z2342 48),Z3684⟩,⟨(R u79 Z556 79),(R Z1628 u24 24),Z2681,Z3858⟩,⟨(R u82 (R u65 Z866 65) 82),Z1887,Z3004,Z3954⟩,⟨(R u88 (R u87 Z1216 87) 88),Z2089,Z3337,Z4071⟩⟩,⟨⟨Z353,Z1443,(R u48 Z2449 48),Z3739⟩,⟨Z625,(R u98 Z1736 98),Z2756,Z3882⟩,⟨Z937,(R u98 Z1943 98),(R (R Z3119 u123 123) u128 128),Z3996⟩,⟨Z1274,(R Z2140 u44 44),Z3488,Z4099⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4123,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1342,Z2252,Z3578⟩,⟨Z460,Z1502,(R u98 (R u82 Z2586 82) 98),Z3800⟩,⟨(R u79 Z660 79),Z1789,Z2912,Z3916⟩,⟨(R u82 Z1011 82),(R u48 Z2019 48),(R u125 Z3208 125),Z4038⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4151,(R Z139 u71 71),(R Z139 u71 71)⟩,(R (R Z1392 u95 95) u123 123),(R u125 Z2319 125),Z3635⟩,⟨(R Z538 u15 15),Z1534,Z2655,Z3830⟩,⟨(R u80 (R u79 Z811 79) 80),(R u98 Z1837 98),Z2969,Z3937⟩,⟨(R u88 (R u82 Z1103 82) 88),(R Z2062 u112 112),(R u63 Z3273 63),Z4057⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4167,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1413,Z2354,Z3706⟩,⟨Z565,(R (R Z1632 u16 16) u24 24),Z2696,Z3864⟩,⟨(R u82 Z902 82),(R (R Z1904 u97 97) u117 117),Z3017,Z3958⟩,⟨Z1235,Z2103,Z3384,Z4075⟩⟩,⟨⟨(R u88 Z395 88),Z1452,(R u48 (R Z2459 u16 16) 48),Z3758⟩,⟨Z638,(R u98 Z1742 98),Z2767,Z3886⟩,⟨(R u87 Z950 87),Z1958,(R Z3123 u128 128),Z4004⟩,⟨Z1287,(R u98 Z2154 98),Z3495,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4128 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1363 u59 59),Z2259,Z3596⟩,⟨(R Z507 u66 66),Z1508,(R (R Z2616 u55 55) u59 59),Z3806⟩,⟨(R Z693 u16 16),(R Z1794 u97 97),(R (R Z2934 u59 59) u61 61),Z3921⟩,⟨(R Z1044 u23 23),Z2027,(R u63 Z3235 63),Z4043⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4155,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1397,(R Z2324 u111 111),Z3642⟩,⟨(R u79 Z544 79),Z1548,Z2665,Z3837⟩,⟨Z830,Z1855,Z2989,Z3942⟩,⟨(R u88 (R u87 Z1156 87) 88),Z2067,Z3319,Z4061⟩⟩,⟨⟨Z261,Z1425,Z2375,Z3719⟩,⟨(R (R Z591 u16 16) u44 44),(R u34 (R u1 Z1663 1) 34),Z2707,Z3874⟩,⟨(R u82 Z909 82),(R u34 Z1916 34),(R Z3093 u59 59),Z3984⟩,⟨Z1248,(R Z2114 u97 97),Z3399,Z4079⟩⟩,⟨⟨(R u1 Z421 1),(R Z1470 u61 61),Z2499,Z3762⟩,⟨(R u79 Z646 79),Z1752,Z2794,Z3902⟩,⟨(R u87 Z961 87),(R Z1984 u55 55),(R u127 (R u125 Z3162 125) 127),(R Z4008 u117 117)⟩,⟨(R u18 Z1303 18),Z2185,Z3517,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4132,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1367 u59 59),(R Z2275 u112 112),Z3614⟩,⟨Z515,Z1515,(R (R Z2641 u119 119) u123 123),Z3813⟩,⟨Z722,(R u34 Z1800 34),Z2948,Z3926⟩,⟨(R u87 Z1052 87),Z2040,(R u63 Z3265 63),Z4047⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4159 u117 117),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1401,(R u48 Z2332 48),Z3670⟩,⟨(R u79 Z550 79),(R u63 Z1566 63),Z2673,Z3847⟩,⟨(R u18 (R u1 Z840 1) 18),Z1874,Z2994,Z3947⟩,⟨(R u88 (R u87 Z1212 87) 88),Z2077,Z3327,Z4065⟩⟩,⟨⟨(R Z299 u66 66),Z1430,(R u63 (R u48 Z2390 48) 63),Z3733⟩,⟨(R u80 Z610 80),(R u34 Z1719 34),(R (R Z2724 u55 55) u61 61),Z3878⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1936 98),Z3112,Z3988⟩,⟨Z1264,(R u34 Z2122 34),Z3441,Z4091⟩⟩,⟨⟨(R u65 Z437 65),(R u125 Z1480 125),(R (R Z2539 u97 97) u117 117),Z3774⟩,⟨Z651,Z1765,(R Z2880 u55 55),Z3907⟩,⟨(R u18 Z972 18),(R (R (R Z2008 u71 71) u111 111) u119 119),Z3177,Z4012⟩,⟨(R u82 Z1319 82),(R Z2196 u59 59),Z3553,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4120,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1332 82),(R (R Z2219 u111 111) u123 123),Z3574⟩,⟨(R u65 Z449 65),(R Z1494 u95 95),(R u34 (R u18 Z2561 18) 34),Z3791⟩,⟨(R u79 Z657 79),Z1778,(R u88 Z2901 88),(R Z3913 u117 117)⟩,⟨(R u82 Z1000 82),Z2014,(R Z3199 u61 61),Z4034⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4148,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1388 u95 95),(R Z2299 u61 61),Z3619⟩,⟨Z528,Z1527,Z2652,Z3827⟩,⟨(R u80 (R u79 Z806 79) 80),(R u98 Z1827 98),Z2965,Z3934⟩,⟨(R u18 Z1083 18),Z2056,(R u63 (R u48 Z3270 48) 63),Z4053⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4164,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1407,(R u48 Z2343 48),Z3686⟩,⟨(R u79 Z557 79),(R Z1629 u16 16),Z2682,Z3860⟩,⟨(R u18 Z885 18),Z1893,Z3007,Z3955⟩,⟨(R u88 (R u87 Z1217 87) 88),Z2091,Z3339,Z4072⟩⟩,⟨⟨Z354,Z1445,(R u48 (R Z2456 u44 44) 48),Z3741⟩,⟨Z627,(R u98 Z1737 98),Z2757,Z3883⟩,⟨(R Z938 u23 23),(R u98 Z1948 98),(R (R Z3120 u123 123) u128 128),Z3997⟩,⟨Z1277,(R u98 Z2145 98),Z3489,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4125,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1343,Z2253,Z3579⟩,⟨Z471,Z1503,(R u98 (R u82 Z2587 82) 98),Z3801⟩,⟨Z669,Z1790,Z2920,Z3917⟩,⟨Z1023,(R u48 Z2020 48),(R u125 Z3209 125),Z4039⟩⟩,⟨⟨⟨Z146,Z4152,Z146,Z146⟩,(R (R Z1393 u95 95) u123 123),Z2320,Z3637⟩,⟨(R u79 Z539 79),Z1539,Z2656,Z3831⟩,⟨(R u80 Z815 80),(R u98 Z1839 98),Z2971,Z3938⟩,⟨(R u88 (R u82 Z1113 82) 88),(R Z2063 u112 112),(R u63 (R u48 Z3274 48) 63),Z4058⟩⟩,⟨⟨(R u65 Z239 65),Z1421,Z2362,Z3708⟩,⟨(R (R Z587 u16 16) u44 44),(R u80 Z1644 80),Z2697,Z3866⟩,⟨(R u82 Z903 82),Z1905,Z3071,Z3959⟩,⟨Z1236,Z2106,Z3385,Z4076⟩⟩,⟨⟨(R u88 (R u80 Z399 80) 88),Z1455,(R u48 (R (R Z2460 u16 16) u44 44) 48),Z3759⟩,⟨(R Z639 u15 15),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2768,Z3896⟩,⟨Z951,(R Z1979 u55 55),(R u127 (R u125 Z3151 125) 127),Z4005⟩,⟨Z1288,(R u98 Z2157 98),Z3496,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4129,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1364 u59 59),Z2265,Z3602⟩,⟨(R Z509 u66 66),Z1509,(R (R Z2619 u55 55) u59 59),Z3808⟩,⟨(R Z694 u16 16),(R Z1795 u97 97),(R (R Z2935 u59 59) u61 61),Z3923⟩,⟨(R Z1045 u23 23),(R u48 Z2028 48),(R u63 Z3236 63),Z4044⟩⟩,⟨⟨⟨Z194,Z4156,Z194,Z194⟩,Z1398,Z2329,Z3651⟩,⟨(R u79 Z545 79),Z1552,Z2666,Z3840⟩,⟨(R u18 (R u1 Z833 1) 18),Z1866,Z2990,Z3944⟩,⟨(R (R (R u87 (R Z1181 u71 71) 87) u95 95) u119 119),Z2070,Z3321,Z4062⟩⟩,⟨⟨Z262,Z1427,(R Z2376 u112 112),Z3721⟩,⟨(R u80 Z597 80),(R u34 (R u1 Z1666 1) 34),Z2710,Z3875⟩,⟨(R u82 Z910 82),(R u34 Z1922 34),(R (R Z3094 u44 44) u59 59),Z3985⟩,⟨Z1254,(R Z2115 u97 97),Z3422,Z4081⟩⟩,⟨⟨(R u1 Z423 1),(R Z1471 u61 61),Z2511,Z3763⟩,⟨(R u79 Z647 79),Z1754,(R Z2804 u117 117),Z3903⟩,⟨(R u87 Z962 87),Z1985,(R u127 (R u125 Z3163 125) 127),Z4009⟩,⟨(R u18 Z1306 18),(R (R Z2191 u44 44) u59 59),Z3521,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4142,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1369,Z2276,Z3615⟩,⟨Z516,Z1516,(R (R Z2642 u119 119) u123 123),Z3816⟩,⟨(R u80 (R u79 Z751 79) 80),(R u34 Z1802 34),(R u125 Z2955 125),Z3928⟩,⟨(R u87 Z1063 87),Z2041,(R u63 Z3266 63),Z4048⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4160 u117 117),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1402,(R u48 Z2333 48),Z3680⟩,⟨(R u79 Z551 79),(R (R Z1574 u15 15) u23 23),Z2678,Z3848⟩,⟨(R u82 (R u65 Z859 65) 82),Z1877,Z2995,Z3949⟩,⟨(R u88 (R u87 Z1213 87) 88),Z2080,Z3328,Z4067⟩⟩,⟨⟨Z304,Z1433,(R u63 Z2394 63),Z3735⟩,⟨Z615,(R u34 Z1720 34),(R (R Z2726 u55 55) u61 61),Z3879⟩,⟨Z917,(R u98 Z1937 98),Z3113,Z3993⟩,⟨Z1265,(R u34 Z2125 34),Z3445,(R Z4093 u117 117)⟩⟩,⟨⟨(R u65 Z440 65),Z1490,Z2541,Z3784⟩,⟨Z652,Z1766,(R (R Z2881 u24 24) u55 55),Z3908⟩,⟨(R u18 Z974 18),(R (R (R Z2009 u71 71) u111 111) u119 119),Z3194,Z4013⟩,⟨(R u82 Z1322 82),Z2200,Z3559,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4121,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1337,(R (R Z2221 u111 111) u123 123),Z3575⟩,⟨(R u65 Z450 65),Z1500,(R u98 (R u82 Z2577 82) 98),Z3794⟩,⟨(R u79 Z658 79),Z1779,(R u88 Z2904 88),Z3914⟩,⟨(R u88 (R u82 Z1007 82) 88),(R u48 Z2016 48),(R Z3200 u61 61),Z4035⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4149,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1389 u95 95) u123 123),(R Z2300 u61 61),Z3620⟩,⟨Z532,Z1528,Z2653,Z3828⟩,⟨(R u80 (R u79 Z808 79) 80),(R u98 Z1828 98),Z2966,(R Z3935 u117 117)⟩,⟨(R u18 Z1094 18),(R Z2059 u112 112),(R u63 Z3271 63),Z4054⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4165,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1411,(R u48 Z2344 48),Z3697⟩,⟨Z558,(R (R Z1630 u16 16) u24 24),Z2690,Z3861⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1899 u97 97) u117 117),Z3012,(R Z3956 u117 117)⟩,⟨(R u88 (R u87 Z1218 87) 88),Z2093,Z3341,Z4073⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z1446,(R u48 (R (R Z2457 u16 16) u44 44) 48),Z3745⟩,⟨Z628,(R u98 Z1739 98),Z2761,Z3884⟩,⟨(R Z940 u23 23),(R u98 Z1949 98),(R Z3121 u123 123),Z3998⟩,⟨Z1285,(R u98 Z2148 98),Z3491,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4126,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1346,Z2257,Z3591⟩,⟨Z472,Z1504,Z2594,Z3803⟩,⟨Z671,Z1791,Z2922,Z3918⟩,⟨Z1032,Z2021,(R u125 Z3211 125),Z4040⟩⟩,⟨⟨⟨Z158,(R Z4153 u117 117),Z158,Z158⟩,Z1394,(R u125 Z2321 125),Z3639⟩,⟨Z541,Z1542,Z2657,Z3833⟩,⟨(R u80 Z817 80),Z1852,Z2972,Z3939⟩,⟨(R u88 (R u82 Z1114 82) 88),Z2064,Z3317,Z4059⟩⟩,⟨⟨(R Z244 u71 71),Z1423,Z2364,Z3716⟩,⟨(R (R Z588 u16 16) u44 44),(R u88 (R u80 Z1646 80) 88),Z2699,Z3868⟩,⟨(R u82 Z906 82),(R u34 Z1910 34),Z3086,Z3960⟩,⟨Z1242,(R Z2111 u97 97),Z3392,Z4077⟩⟩,⟨⟨Z406,Z1464,(R u48 (R (R Z2461 u16 16) u44 44) 48),Z3760⟩,⟨(R Z640 u15 15),Z1746,Z2779,Z3899⟩,⟨Z952,(R Z1982 u55 55),(R u127 (R u125 Z3153 125) 127),Z4006⟩,⟨(R u18 Z1297 18),(R u98 Z2158 98),Z3498,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4130,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1365 u59 59),Z2269,Z3610⟩,⟨(R Z510 u66 66),Z1510,(R (R Z2620 u55 55) u59 59),Z3809⟩,⟨(R Z695 u16 16),(R Z1796 u97 97),(R (R Z2938 u59 59) u61 61),Z3924⟩,⟨(R Z1046 u23 23),(R u48 Z2029 48),(R u63 Z3246 63),(R Z4045 u117 117)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4157,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1399,(R u48 Z2330 48),Z3654⟩,⟨Z546,(R u63 Z1557 63),Z2670,Z3842⟩,⟨(R u18 (R u1 Z836 1) 18),Z1867,Z2991,Z3945⟩,⟨(R u88 (R u87 Z1210 87) 88),Z2074,Z3323,Z4063⟩⟩,⟨⟨Z281,Z1428,(R u63 (R u48 Z2385 48) 63),Z3722⟩,⟨(R u80 Z598 80),(R u34 (R u1 Z1668 1) 34),(R (R Z2721 u55 55) u61 61),Z3876⟩,⟨(R u82 Z912 82),(R u34 Z1924 34),(R (R Z3096 u44 44) u59 59),Z3986⟩,⟨Z1256,(R Z2116 u97 97),Z3427,Z4083⟩⟩,⟨⟨(R u1 Z424 1),(R Z1472 u61 61),Z2513,Z3764⟩,⟨(R u79 Z648 79),Z1763,Z2859,Z3904⟩,⟨Z963,(R (R Z2005 u111 111) u119 119),(R u127 (R u125 Z3166 125) 127),Z4010⟩,⟨(R u18 Z1308 18),(R (R Z2193 u44 44) u59 59),Z3524,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4144 u117 117),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1370,Z2283,Z3616⟩,⟨Z520,Z1519,(R (R Z2645 u119 119) u123 123),Z3817⟩,⟨(R (R (R u79 (R Z776 u71 71) 79) u95 95) u111 111),(R u34 Z1811 34),(R u125 Z2956 125),Z3929⟩,⟨(R Z1074 u117 117),Z2043,(R u63 (R u48 Z3267 48) 63),Z4049⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4161 u117 117),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1403,Z2339,Z3682⟩,⟨Z554,Z1606,Z2679,Z3849⟩,⟨(R u82 (R u65 Z862 65) 82),Z1880,Z3001,Z3950⟩,⟨(R u88 (R u87 Z1214 87) 88),Z2083,Z3333,Z4068⟩⟩,⟨⟨Z307,Z1436,(R u63 Z2396 63),Z3737⟩,⟨Z618,(R u34 (R Z1729 u2 2) 34),Z2753,Z3880⟩,⟨Z925,(R u98 Z1938 98),Z3117,Z3994⟩,⟨Z1267,(R u34 Z2134 34),Z3449,Z4095⟩⟩,⟨⟨(R u65 Z443 65),(R u125 Z1491 125),(R u34 (R u18 Z2551 18) 34),Z3786⟩,⟨Z653,Z1769,(R (R Z2883 u24 24) u55 55),Z3910⟩,⟨(R u18 Z985 18),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3195,Z4014⟩,⟨(R u82 Z1323 82),Z2205,Z3560,Z4117⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4122,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1341,(R (R Z2222 u111 111) u123 123),Z3577⟩,⟨(R u65 Z452 65),Z1501,(R u98 (R u82 Z2583 82) 98),Z3799⟩,⟨(R u79 Z659 79),Z1780,(R (R Z2906 u119 119) u128 128),Z3915⟩,⟨(R u88 (R u82 Z1009 82) 88),Z2017,(R Z3201 u61 61),Z4036⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4150,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1390 u95 95) u123 123),(R Z2302 u61 61),Z3632⟩,⟨(R Z533 u15 15),Z1532,Z2654,Z3829⟩,⟨(R u80 (R u79 Z809 79) 80),(R u98 Z1836 98),Z2968,Z3936⟩,⟨(R u18 Z1095 18),(R Z2061 u112 112),(R u63 (R u48 Z3272 48) 63),Z4055⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4166,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1412,(R u48 Z2345 48),Z3703⟩,⟨Z562,(R (R Z1631 u16 16) u24 24),Z2691,Z3863⟩,⟨(R u82 Z901 82),(R (R Z1903 u97 97) u117 117),Z3016,Z3957⟩,⟨(R u88 Z1234 88),Z2102,Z3361,(R Z4074 u117 117)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z1447,(R u48 (R (R Z2458 u16 16) u44 44) 48),Z3756⟩,⟨Z637,(R u98 Z1740 98),Z2762,Z3885⟩,⟨(R u87 Z948 87),(R u98 Z1950 98),(R (R Z3122 u123 123) u128 128),Z4002⟩,⟨Z1286,(R u98 Z2151 98),Z3493,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4127,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1349,Z2258,Z3595⟩,⟨Z501,Z1506,(R (R Z2615 u55 55) u59 59),Z3805⟩,⟨(R Z692 u16 16),Z1792,(R (R Z2933 u59 59) u61 61),Z3920⟩,⟨Z1043,(R u48 Z2025 48),(R Z3229 u128 128),Z4042⟩⟩,⟨⟨⟨Z159,Z4154,Z159,Z159⟩,Z1395,(R u125 Z2322 125),Z3641⟩,⟨(R u79 Z543 79),Z1546,Z2664,Z3835⟩,⟨(R (R u80 Z829 80) u112 112),Z1854,Z2977,Z3941⟩,⟨(R u88 (R u82 Z1115 82) 88),Z2065,Z3318,(R Z4060 u117 117)⟩⟩,⟨⟨Z249,Z1424,Z2374,Z3718⟩,⟨(R (R Z590 u16 16) u44 44),(R u88 (R u80 Z1649 80) 88),Z2706,Z3873⟩,⟨(R u82 Z907 82),(R u34 Z1911 34),(R (R Z3092 u44 44) u59 59),Z3983⟩,⟨Z1247,(R Z2112 u97 97),Z3397,Z4078⟩⟩,⟨⟨(R u1 Z417 1),(R Z1469 u61 61),Z2488,Z3761⟩,⟨(R u79 Z645 79),Z1751,Z2793,Z3901⟩,⟨(R u87 Z960 87),(R Z1983 u55 55),(R u127 (R u125 Z3154 125) 127),(R Z4007 u117 117)⟩,⟨(R u18 Z1299 18),Z2170,Z3500,(R Z4109 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4131,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R Z1366 u59 59),(R Z2271 u112 112),Z3613⟩,⟨Z512,Z1513,Z2630,Z3810⟩,⟨(R u80 Z711 80),Z1799,(R u125 Z2945 125),Z3925⟩,⟨(R u87 Z1051 87),(R u48 Z2031 48),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4046⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4158 u117 117),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1400,(R u48 Z2331 48),Z3665⟩,⟨Z548,(R u63 Z1560 63),Z2671,Z3845⟩,⟨(R u18 (R u1 Z838 1) 18),Z1868,Z2992,Z3946⟩,⟨(R u88 (R u87 Z1211 87) 88),Z2076,Z3325,Z4064⟩⟩,⟨⟨(R Z296 u66 66),Z1429,(R u63 (R u48 Z2388 48) 63),Z3724⟩,⟨(R u80 Z608 80),(R u34 (R u1 Z1669 1) 34),(R (R Z2722 u55 55) u61 61),Z3877⟩,⟨(R u82 Z914 82),(R u98 Z1932 98),Z3111,Z3987⟩,⟨Z1262,Z2117,Z3439,Z4088⟩⟩,⟨⟨(R u65 Z434 65),(R Z1473 u61 61),(R (R Z2537 u97 97) u117 117),Z3765⟩,⟨Z650,Z1764,Z2871,Z3906⟩,⟨Z967,(R (R Z2007 u71 71) u119 119),(R u125 (R Z3175 u117 117) 125),Z4011⟩,⟨(R u82 Z1316 82),(R (R Z2195 u44 44) u59 59),Z3525,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4145,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1375,Z2294,Z3617⟩,⟨Z521,Z1520,(R (R Z2646 u119 119) u123 123),Z3823⟩,⟨(R u80 (R u79 Z804 79) 80),(R Z1824 u44 44),(R u125 Z2957 125),Z3930⟩,⟨Z1076,Z2047,(R u63 Z3268 63),Z4050⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4162,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1404,(R u48 Z2341 48),Z3683⟩,⟨(R u79 Z555 79),Z1607,Z2680,Z3854⟩,⟨(R u82 (R u65 Z864 65) 82),Z1882,Z3003,Z3951⟩,⟨(R u88 (R u87 Z1215 87) 88),Z2086,Z3335,Z4069⟩⟩,⟨⟨(R (R Z321 u15 15) u23 23),Z1441,(R u63 Z2399 63),Z3738⟩,⟨Z624,(R u98 Z1735 98),Z2755,Z3881⟩,⟨Z926,(R u98 Z1942 98),(R (R Z3118 u123 123) u128 128),Z3995⟩,⟨Z1273,(R u34 Z2137 34),Z3458,Z4097⟩⟩,⟨⟨(R u65 Z446 65),(R u125 Z1492 125),(R u34 (R u18 Z2557 18) 34),Z3787⟩,⟨Z654,Z1770,(R (R Z2884 u24 24) u55 55),Z3911⟩,⟨(R u88 (R u82 Z997 82) 88),Z2011,Z3196,Z4015⟩,⟨(R u82 Z1325 82),Z2211,Z3561,Z4118⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
