import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2500204 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 1835171) (lf 548871) (lf 548871)) (lf 8633913990596238000266) (lf 1513271052884082760) (lf 1135043461982748852)) (node (node (lf 3154239499) (lf 131955220676686) (lf 3154239499) (lf 3154239499)) (lf 92484965266054652776169490) (lf 8191327264458147414166) (lf 3490079)) (node (lf 118207768879239) (lf 8389107765) (lf 106993846205060452603936802) (lf 3359067)) (node (lf 1417385) (lf 14564270279) (lf 138004481532075) (lf 3539327))) (node (node (node (lf 4764917767) (lf 117659421818926) (lf 4764917767) (lf 4764917767)) (lf 15906218125) (lf 132506252353681) (lf 16712007896)) (node (node (lf 97316511015049) (lf 16644833400) (lf 97316511015049) (lf 97316511015049)) (lf 16443154581) (lf 119311441666201) (lf 3522863)) (node (lf 118757524684936) (lf 1056829) (lf 1612345848116297798) (lf 3408231)) (node (lf 127005338443943) (lf 7181262859) (lf 139104396091627) (lf 16107307120))) (node (node (node (lf 92919001391241) (lf 126456051843126) (lf 92919001391241) (lf 92919001391241)) (lf 96768768688270) (lf 14228807826) (lf 139105067180253)) (node (node (lf 5570453523) (lf 136355146301546) (lf 5570453523) (lf 5570453523)) (lf 100617260679318) (lf 190221686292506) (lf 3350935)) (node (lf 86322065875085) (lf 1876181) (lf 66527500755017) (lf 3244397)) (node (lf 7046832169) (lf 14027432139) (lf 13577380161132188991536) (lf 15704719466))) (node (node (node (lf 11476787339) (lf 13825065027) (lf 11476787339) (lf 11476787339)) (lf 132503030833297) (lf 16443416725) (lf 1056889)) (node (lf 117108525703317) (lf 103916399648923) (lf 1135028616360984732) (lf 3342667)) (node (lf 221199) (lf 127008023060679) (lf 8855486620552901755048) (lf 3252619)) (node (lf 58827831861259) (lf 1504245711217672206) (lf 203417436438578) (lf 15704752234)))) (node (node (node (node (lf 1138823) (lf 15704342563) (lf 1138823) (lf 1138823)) (lf 4094042157) (lf 123709085573321) (lf 66528306077753)) (node (node (lf 5301985295) (lf 14362124374) (lf 5301985295) (lf 5301985295)) (lf 102816619585683) (lf 1777753) (lf 3260709)) (node (lf 963853893275631750) (lf 139100906021045) (lf 827491) (lf 3490139)) (node (lf 1876141) (lf 15638077641) (lf 1126029664986939562) (lf 1335440))) (node (node (node (lf 11208302727) (lf 126455514972206) (lf 11208302727) (lf 11208302727)) (lf 26941189316623) (lf 8855446076609772716176) (lf 16846250171)) (node (node (lf 114908697043081) (lf 15705350250) (lf 114908697043081) (lf 114908697043081)) (lf 31339772796951) (lf 136903762026649) (lf 3408183)) (node (lf 221203) (lf 1441222253529727024) (lf 128108608643239) (lf 3178857)) (node (lf 100617059360903) (lf 129206375243915) (lf 139104127639725) (lf 1245219))) (node (node (node (lf 900812294115631238) (lf 138550679928886) (lf 900812294115631238) (lf 900812294115631238)) (lf 3288719405) (lf 6241853525) (lf 1139548161054703836)) (node (node (lf 10403111059) (lf 138555109113976) (lf 10403111059) (lf 10403111059)) (lf 66524279136297) (lf 8389369941) (lf 3178821)) (node (lf 121506572230797) (lf 56630151028807) (lf 108807456308923179341512744) (lf 3375473)) (node (lf 15637749927) (lf 14832771277) (lf 132507057856689) (lf 1277987))) (node (node (node (lf 13624500363) (lf 1876035) (lf 13624500363) (lf 13624500363)) (lf 1080961229026328720) (lf 47834326425623) (lf 3195139)) (node (lf 1237015) (lf 138001260109979) (lf 123160269340878) (lf 3457359)) (node (lf 319523) (lf 127008023044231) (lf 59930565173323) (lf 3187075)) (node (lf 102816082665643) (lf 114912858267791) (lf 8121131093) (lf 11677319203)))) (node (node (node (node (lf 1335435) (lf 16643981347) (lf 1335435) (lf 1335435)) (lf 12684992683) (lf 123709085573265) (lf 13872528070710125199416)) (node (node (lf 113809185431687) (lf 131955757547606) (lf 113809185431687) (lf 113809185431687)) (lf 4094074931) (lf 1549304248486494280) (lf 3309863)) (node (lf 84122774184073) (lf 139100905971869) (lf 1876195) (lf 3277149)) (node (lf 30239724216359) (lf 15638012041) (lf 62129722712141) (lf 1179715))) (node (node (node (lf 13355835527) (lf 138550143057966) (lf 13355835527) (lf 13355835527)) (lf 1360113478899384334) (lf 696403) (lf 68727329366077)) (node (node (lf 936828446616682632) (lf 16644874360) (lf 936828446616682632) (lf 936828446616682632)) (lf 1396146674501828630) (lf 136903761928345) (lf 3522871)) (node (lf 3959644179) (lf 811075) (lf 127558852821158) (lf 3342697)) (node (lf 6715398561535624495238) (lf 128656686538890) (lf 139104127393965) (lf 12483493946))) (node (node (node (lf 5033287691) (lf 15033909306) (lf 5033287691) (lf 5033287691)) (lf 7583703087) (lf 14832804051) (lf 1139544861982818492)) (node (lf 14161240211) (lf 33539064487979) (lf 123709890928797) (lf 3293509)) (node (lf 121508719730829) (lf 56630151012359) (lf 132506789404873) (lf 3359091)) (node (lf 1044931881915957384) (lf 14832738445) (lf 132506990543024) (lf 12483526714))) (node (node (node (lf 95118293049483) (lf 16643981379) (lf 95118293049483) (lf 95118293049483)) (lf 32439284441139) (lf 1540278906820018198) (lf 3416479)) (node (lf 3691175943) (lf 1126003273486450842) (lf 123709890961617) (lf 3408215)) (node (lf 1368227) (lf 1646665) (lf 1630362445917470794) (lf 3416479)) (node (lf 129205167038635) (lf 936862535504150670) (lf 68727597867093) (lf 12482723875)))) (node (node (node (node (lf 1543626759) (lf 100067235512366) (lf 1543626759) (lf 1543626759)) (lf 11879686285) (lf 132505178579089) (lf 136905574121688)) (node (node (lf 927820697673220230) (lf 1876192) (lf 927820697673220230) (lf 927820697673220230)) (lf 12148170901) (lf 123709622509769) (lf 3326251)) (node (lf 84122707067016) (lf 1135011022027194524) (lf 1892455) (lf 3228003)) (node (lf 56628540203047) (lf 7181279307) (lf 68727060930637) (lf 1179749))) (node (node (node (lf 7305658333200028598407) (lf 117659958689846) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318524477583) (lf 5839151123) (lf 14020102025498824769596)) (node (node (lf 936845489248239752) (lf 131956831289446) (lf 936845489248239752) (lf 936845489248239752)) (lf 12282380454) (lf 9150593986187708924056) (lf 3473723)) (node (lf 85772310036618) (lf 1745097) (lf 127008761233574) (lf 3457387)) (node (lf 3288670247) (lf 7315497035) (lf 1974385) (lf 1835160))) (node (node (node (lf 10403029131) (lf 128655343566906) (lf 10403029131) (lf 10403029131)) (lf 132503030849709) (lf 16443449557) (lf 8658067577)) (node (lf 99516071190675) (lf 1414163272303001626) (lf 139103053717661) (lf 3293511)) (node (lf 990895282651873420) (lf 98531217821732469624815622) (lf 136905372803273) (lf 3506547)) (node (lf 58827831877675) (lf 43435743043599) (lf 7852548147) (lf 1835164))) (node (node (node (lf 112711552966797) (lf 13825253454) (lf 112711552966797) (lf 112711552966797)) (lf 32439284424723) (lf 119311441649815) (lf 3547567)) (node (lf 10256777044238822162438) (lf 1548349) (lf 123709958062288) (lf 3178841)) (node (lf 10773348927599370633250) (lf 5973352521) (lf 130307900334283) (lf 3408255)) (node (lf 129205167022219) (lf 1712209) (lf 139104933028021) (lf 13825761358))))) (node (node (node (node (node (lf 548875) (lf 1876003) (lf 548875) (lf 548875)) (lf 1417261) (lf 123709085573325) (lf 1117027413064843444)) (node (node (lf 5301723147) (lf 136353267253326) (lf 5301723147) (lf 5301723147)) (lf 102816619602099) (lf 999917878962176150) (lf 3522847)) (node (lf 118209782161559) (lf 8389107757) (lf 126459139874978) (lf 3391835)) (node (lf 1482921) (lf 15638012103) (lf 1126029664987136202) (lf 1245328))) (node (node (node (lf 4765048839) (lf 15033810990) (lf 4765048839) (lf 4765048839)) (lf 8707709976289488486540) (lf 8855446076609906966728) (lf 136905574121688)) (node (node (lf 114908697059465) (lf 16913268860) (lf 114908697059465) (lf 114908697059465)) (lf 1098981675319574676) (lf 136903762043033) (lf 3277107)) (node (lf 118757524668552) (lf 466993) (lf 1612345848116297766) (lf 3424615)) (node (lf 100616656707719) (lf 99740291179273090748661770) (lf 132507057873101) (lf 16644178040))) (node (node (node (lf 110511187435657) (lf 128655075131446) (lf 110511187435657) (lf 110511187435657)) (lf 96768768655502) (lf 14363025554) (lf 139104664527069)) (node (node (lf 10134659219) (lf 138554169589866) (lf 10134659219) (lf 10134659219)) (lf 3825655861) (lf 190221686226970) (lf 3375425)) (node (lf 103914386186389) (lf 125358554317000) (lf 66527500754985) (lf 3309933)) (node (lf 7046897705) (lf 14832738507) (lf 13577380161132188794928) (lf 16107372656))) (node (node (node (lf 13624270987) (lf 14362001475) (lf 13624270987) (lf 13624270987)) (lf 132503030800529) (lf 9003002018649834406036) (lf 1056881)) (node (lf 117110136348821) (lf 138001394393267) (lf 15101321431) (lf 3359055)) (node (lf 188431) (lf 127008023109831) (lf 9150634525732254580904) (lf 3375481)) (node (lf 90067113590792198824411146) (lf 114912858300615) (lf 203416228479026) (lf 16107405424)))) (node (node (node (node (lf 1204359) (lf 15704809578) (lf 1204359) (lf 1204359)) (lf 7315267629) (lf 132505178595529) (lf 66528305946681)) (node (node (lf 96216999387275) (lf 15369683030) (lf 96216999387275) (lf 96216999387275)) (lf 819754100241744018) (lf 66526426882133) (lf 3309861)) (node (lf 963870386017198226) (lf 103916399599773) (lf 860261) (lf 3539291)) (node (lf 1876149) (lf 14027399305) (lf 1126029114627145898) (lf 11678122030))) (node (node (node (lf 13355786375) (lf 128654538260526) (lf 13355786375) (lf 13355786375)) (lf 25841409253391) (lf 1728595) (lf 138555311341754)) (node (node (lf 114910844559501) (lf 16107044965) (lf 114910844559501) (lf 114910844559501)) (lf 31339772698647) (lf 136904298930377) (lf 3424567)) (node (lf 3959644171) (lf 581699) (lf 128108608413863) (lf 3228009)) (node (lf 127005875364007) (lf 129206509461643) (lf 139104396091597) (lf 1335448))) (node (node (node (lf 900812294652502150) (lf 12482797626) (lf 900812294652502150) (lf 900812294652502150)) (lf 62125695688749) (lf 7852466261) (lf 1139548161054703804)) (node (lf 12013723795) (lf 8120639541) (lf 8389369933) (lf 3195205)) (node (lf 121508719730843) (lf 56630687899719) (lf 108807751456828358694338600) (lf 3408241)) (node (lf 11879653513) (lf 15906513101) (lf 132506789224625) (lf 1335452))) (node (node (node (lf 7453250302387237781643) (lf 15435874371) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1080961229026295952) (lf 1540279456911474758) (lf 3293443)) (node (lf 3691175955) (lf 138001260044443) (lf 123710025212121) (lf 3490127)) (node (lf 352291) (lf 963883583378350214) (lf 59930565173291) (lf 3219847)) (node (lf 96218878664843) (lf 122609439694991) (lf 8121131061) (lf 11678277678)))) (node (node (node (node (lf 1335443) (lf 16644333688) (lf 1335443) (lf 1335443)) (lf 11611234445) (lf 132505178595473) (lf 13872528070710125068344)) (node (node (lf 113811198713999) (lf 136353804124246) (lf 113811198713999) (lf 113811198713999)) (lf 7852171315) (lf 123709622509781) (lf 3162411)) (node (lf 119307280507029) (lf 139100905906333) (lf 1908965) (lf 3318163)) (node (lf 56628003282983) (lf 8560262142083443769480) (lf 62129722712109) (lf 13825605710))) (node (node (node (lf 11208417415) (lf 102266795671606) (lf 11208417415) (lf 11208417415)) (lf 1360112928808026126) (lf 5704933395) (lf 68726792364093)) (node (node (lf 7674638247921714299016) (lf 16912449637) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1396146674501730326) (lf 9150593986187843240136) (lf 3359035)) (node (lf 3959644171) (lf 696387) (lf 1044962122311188646) (lf 3359083)) (node (lf 8486285992611741450374) (lf 1679437) (lf 8855504637150434525356) (lf 1245251))) (node (node (node (lf 2885902347) (lf 12483076154) (lf 2885902347) (lf 2885902347)) (lf 7583703085) (lf 16443416787) (lf 3129472)) (node (lf 14161436819) (lf 33539064487963) (lf 139103322218701) (lf 3342661)) (node (lf 846763051944411276) (lf 56630687883271) (lf 132506789404841) (lf 3391859)) (node (lf 1400875) (lf 15906480269) (lf 132506722107568) (lf 1278019))) (node (node (node (lf 112710479093899) (lf 16912449603) (lf 112710479093899) (lf 112710479093899)) (lf 3691421747) (lf 119311441748167) (lf 3449251)) (node (lf 5838659591) (lf 1126003273486385306) (lf 1013431976714764496) (lf 3424599)) (node (lf 1400995) (lf 5436416071) (lf 1630362445917470762) (lf 3441021)) (node (lf 102816082649227) (lf 999913480378728590) (lf 68727597867061) (lf 12483584058)))) (node (node (node (node (lf 2617368583) (lf 102266258800686) (lf 2617368583) (lf 2617368583)) (lf 15906250925) (lf 132506252353737) (lf 16712106216)) (node (node (lf 927837190347636870) (lf 15436873830) (lf 927837190347636870) (lf 927837190347636870)) (lf 16443154611) (lf 136904298930391) (lf 3408175)) (node (lf 972861642219094152) (lf 4094107697) (lf 57731273482311) (lf 3260771)) (node (lf 88858040197222780681601030) (lf 7181295691) (lf 68727060930605) (lf 1876112))) (node (node (node (lf 84122371432583) (lf 15033876534) (lf 84122371432583) (lf 84122371432583)) (lf 96218744414351) (lf 679955) (lf 14020102025498287898684)) (node (node (lf 1204243) (lf 136354877866086) (lf 1204243) (lf 1204243)) (lf 12282380438) (lf 6241804315) (lf 3506491)) (node (lf 102265051635858) (lf 1876169) (lf 1908841) (lf 3506539)) (node (lf 3825541159) (lf 6241787981) (lf 62129722695761) (lf 1245285))) (node (node (node (lf 11476770955) (lf 131953878499386) (lf 11476770955) (lf 11476770955)) (lf 97318524493969) (lf 14564368533) (lf 8658067569)) (node (lf 117108257235091) (lf 1414163272302936090) (lf 139103053652125) (lf 3342663)) (node (lf 8117414155484147122316) (lf 118211393167559) (lf 136905372803241) (lf 3539315)) (node (lf 32438747488267) (lf 1504246261309063238) (lf 6644457523) (lf 1278053))) (node (node (node (lf 918828891648401546) (lf 15369617486) (lf 918828891648401546) (lf 918828891648401546)) (lf 3959873587) (lf 118211661586583) (lf 3383707)) (node (lf 100615582834835) (lf 4094124085) (lf 123709823844560) (lf 3211609)) (node (lf 1384611) (lf 7047094345) (lf 130307900334251) (lf 3441023)) (node (lf 6862972516324592599178) (lf 62127843434573) (lf 136905641074869) (lf 14362001443))))) (node (node (node (node (node (lf 548883) (lf 15435874339) (lf 548883) (lf 548883)) (lf 4094009387) (lf 132505178595533) (lf 1135041811574325428)) (node (node (lf 3154239495) (lf 138552290541646) (lf 3154239495) (lf 3154239495)) (lf 100617462112403) (lf 999917878962077846) (lf 3178789)) (node (lf 118209782145171) (lf 11658900734477227950124) (lf 128658163130530) (lf 3440987)) (node (lf 1876137) (lf 13490512009) (lf 1126029664987136170) (lf 1278096))) (node (node (node (lf 9597689991) (lf 11677769774) (lf 9597689991) (lf 9597689991)) (lf 1433647) (lf 8265082710607389065360) (lf 16980599019)) (node (node (lf 114910844559503) (lf 15435874405) (lf 114910844559503) (lf 114910844559503)) (lf 1499191) (lf 136904298930389) (lf 3309875)) (node (lf 1269787) (lf 1056825) (lf 1612345848116068390) (lf 3457383)) (node (lf 127005875314855) (lf 129206509478091) (lf 132507057873069) (lf 16912613500))) (node (node (node (lf 110512261177481) (lf 131953610063926) (lf 110512261177481) (lf 110512261177481)) (lf 96218677297294) (lf 1744981) (lf 139104664527037)) (node (node (lf 10403094675) (lf 136355548954736) (lf 10403094675) (lf 10403094675)) (lf 3825655849) (lf 190221015138330) (lf 3522881)) (node (lf 121506572230805) (lf 1630279) (lf 66528037642313) (lf 3342701)) (node (lf 11879653543) (lf 15906480331) (lf 13577380161131920359472) (lf 16644243576))) (node (node (node (lf 11476885643) (lf 1835075) (lf 11476885643) (lf 11476885643)) (lf 797232803100295312) (lf 1761367) (lf 3162371)) (node (lf 954862087250813074) (lf 102816351084699) (lf 15101321423) (lf 3408207)) (node (lf 1812127759) (lf 118211393151111) (lf 9150666052578913616040) (lf 3424633)) (node (lf 90068884478223274941366282) (lf 122609573945547) (lf 2007157) (lf 16644276344)))) (node (node (node (node (lf 1335431) (lf 16107044899) (lf 1335431) (lf 1335431)) (lf 7315365933) (lf 114912858284177) (lf 66527500640313)) (node (node (lf 113809185431691) (lf 126458199326806) (lf 113809185431691) (lf 113809185431691)) (lf 837768498751226002) (lf 66526426882121) (lf 3326245)) (node (lf 963870386017198214) (lf 139100906021037) (lf 893029) (lf 3178845)) (node (lf 1026919682631073954) (lf 15638143177) (lf 1941613) (lf 12214992950))) (node (node (node (lf 10134610055) (lf 131953073193006) (lf 10134610055) (lf 10134610055)) (lf 1360113478899417126) (lf 5839167571) (lf 2072701)) (node (node (lf 114910844559497) (lf 16108003440) (lf 114910844559497) (lf 114910844559497)) (lf 30239992635415) (lf 123709622395033) (lf 3473719)) (node (lf 221195) (lf 614467) (lf 127008828350631) (lf 3260777)) (node (lf 127005338427527) (lf 113263389532298) (lf 139104396091565) (lf 11678187566))) (node (node (node (lf 1812062219) (lf 113262180548666) (lf 1812062219) (lf 1812062219)) (lf 3288719401) (lf 7852499029) (lf 1139548161054572732)) (node (lf 14161207443) (lf 8120639529) (lf 1567320846287667276) (lf 3227973)) (node (lf 121506572181645) (lf 56630687948871) (lf 108807751488355205353373736) (lf 3457393)) (node (lf 15637815465) (lf 14027432077) (lf 132506990739664) (lf 11678220334))) (node (node (node (lf 86321394720907) (lf 15704342595) (lf 86321394720907) (lf 86321394720907)) (lf 1080961228892078224) (lf 1540279456911474710) (lf 3326211)) (node (lf 5838659603) (lf 846779546229620890) (lf 123710025212113) (lf 3178833)) (node (lf 417827) (lf 1035941177416278150) (lf 59930564976683) (lf 3375485)) (node (lf 129204361732267) (lf 999913480378728646) (lf 8389566549) (lf 12214255651)))) (node (node (node (node (lf 89070240874630) (lf 16912449571) (lf 89070240874630) (lf 89070240874630)) (lf 15906218155) (lf 132506252353741) (lf 13872528070709319761976)) (node (node (lf 113811198697611) (lf 138552827412566) (lf 113811198697611) (lf 113811198697611)) (lf 4094107701) (lf 136903762043093) (lf 3244331)) (node (lf 119307280507017) (lf 851282596235411612) (lf 1941733) (lf 3514795)) (node (lf 56628540153895) (lf 1663051) (lf 68726792478797) (lf 14362476630))) (node (node (node (lf 13355901063) (lf 12214362166) (lf 13355901063) (lf 13355901063)) (lf 97318524510375) (lf 712787) (lf 14020102025498824900700)) (node (node (lf 936845489248256140) (lf 16913309820) (lf 936845489248256140) (lf 936845489248256140)) (lf 1396146124410372118) (lf 8265118743802991411352) (lf 3391803)) (node (lf 102814874558611) (lf 11953940565911115726914) (lf 1044962122311188646) (lf 3391851)) (node (lf 8486322021408760414342) (lf 5436448843) (lf 9298226494919463764140) (lf 13825671246))) (node (node (node (lf 5033517067) (lf 15369453626) (lf 5033517067) (lf 5033517067)) (lf 7583703081) (lf 14295916693) (lf 2056415)) (node (lf 7748434236364146507923) (lf 32439015923739) (lf 123709890863261) (lf 3162439)) (node (lf 990878240020267148) (lf 98530627489893313900199942) (lf 136904835915977) (lf 3424627)) (node (lf 32438747504683) (lf 8707854109071898132620) (lf 1085497268139327664) (lf 13825704014))) (node (node (node (lf 95118293082253) (lf 117661569302606) (lf 95118293082253) (lf 95118293082253)) (lf 3959857203) (lf 119311441748119) (lf 3482023)) (node (lf 5838921751) (lf 9224218816401005428890) (lf 123709958095064) (lf 3473751)) (node (lf 1466531) (lf 5973286983) (lf 1630362445917274154) (lf 3359103)) (node (lf 129205167055019) (lf 999913480378695822) (lf 112434676557187076642734132) (lf 548899)))) (node (node (node (node (lf 4764852231) (lf 11677491246) (lf 4764852231) (lf 4764852231)) (lf 12684992653) (lf 123709085524113) (lf 16712106200)) (node (node (lf 79724190736521) (lf 15705309290) (lf 79724190736521) (lf 79724190736521)) (lf 12685058197) (lf 123709622509721) (lf 3440943)) (node (lf 118757524684948) (lf 499769) (lf 57731273252903) (lf 3309923)) (node (lf 100617059377319) (lf 5302214667) (lf 110016382146554406048989228) (lf 15436218470))) (node (node (node (lf 92919001325703) (lf 12214640694) (lf 92919001325703) (lf 92919001325703)) (lf 792729753094504590) (lf 118211795902611) (lf 139105067245805)) (node (node (lf 1812127763) (lf 138553901154406) (lf 1812127763) (lf 1812127763)) (lf 100617260679318) (lf 5570650139) (lf 3522875)) (node (lf 102265051635850) (lf 1745101) (lf 66528037642343) (lf 3539307)) (node (lf 7046766631) (lf 7315529805) (lf 62129722695729) (lf 1876120))) (node (node (node (lf 13624254603) (lf 136351925076026) (lf 13624254603) (lf 13624254603)) (lf 132503030849705) (lf 16443482325) (lf 1056893)) (node (lf 99516339626131) (lf 1414162721943142426) (lf 1135030266232471756) (lf 3162443)) (node (lf 990895282651824268) (lf 127007486189767) (lf 132506789159081) (lf 3277173)) (node (lf 58827831894059) (lf 1504246261309063182) (lf 203417436569682) (lf 1876124))) (node (node (node (lf 918828892453707914) (lf 126457662455886) (lf 918828892453707914) (lf 918828892453707914)) (lf 3691405331) (lf 122609976533143) (lf 3211543)) (node (lf 118207768879251) (lf 4094124077) (lf 1859683) (lf 3293529)) (node (lf 1417379) (lf 7047159881) (lf 130307900137643) (lf 3473791)) (node (lf 8633913991695816810658) (lf 62127843434569) (lf 139104664330421) (lf 14362632278))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15436374118) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7315234859) (lf 114912858316945) (lf 2039929)) (node (node (lf 5301723143) (lf 15034138710) (lf 5301723143) (lf 5301723143)) (lf 102816485367955) (lf 999917328870719638) (lf 3227941)) (node (lf 118209782145159) (lf 103916399665309) (lf 1876069) (lf 3473755)) (node (lf 1482925) (lf 14564335817) (lf 1062978719843958954) (lf 1179683))) (node (node (node (lf 10134560903) (lf 15369355310) (lf 10134560903) (lf 10134560903)) (lf 26941189349415) (lf 8855378520966094717072) (lf 16980598971)) (node (node (lf 97316510998665) (lf 15436914790) (lf 97316510998665) (lf 97316510998665)) (lf 31339772796967) (lf 123709622493337) (lf 3359031)) (node (lf 3959644179) (lf 1056817) (lf 1612345298024710182) (lf 3506535)) (node (lf 127004935774343) (lf 113813212455051) (lf 139104127639757) (lf 1278104))) (node (node (node (lf 900803498022609030) (lf 136351656640566) (lf 900803498022609030) (lf 900803498022609030)) (lf 1450033) (lf 7852433491) (lf 139104664395965)) (node (node (lf 12013707411) (lf 138554572243056) (lf 12013707411) (lf 12013707411)) (lf 8120639543) (lf 1810525) (lf 3547567)) (node (lf 103914386186381) (lf 47834058006599) (lf 66528037642281) (lf 3285391)) (node (lf 11342766217) (lf 13758980237) (lf 132507057856721) (lf 16912679036))) (node (node (node (lf 13624369291) (lf 827459) (lf 13624369291) (lf 13624369291)) (lf 1080961229026328744) (lf 48934106587159) (lf 3187075)) (node (lf 954862087519248530) (lf 138001260109995) (lf 14967038159) (lf 3440975)) (node (lf 157231907782670) (lf 127007486173319) (lf 1925227) (lf 3449251)) (node (lf 90068884532266470469812234) (lf 114912858300559) (lf 8389599349) (lf 16912711804)))) (node (node (node (node (lf 1204363) (lf 16107462768) (lf 1204363) (lf 1204363)) (lf 11879686315) (lf 132506252353743) (lf 13872528070710125199448)) (node (node (lf 96216999387271) (lf 128657222615126) (lf 96216999387271) (lf 96216999387271)) (lf 1482805) (lf 1549287205854937160) (lf 3260711)) (node (lf 963870385950048390) (lf 139100906021021) (lf 958565) (lf 3244381)) (node (lf 1368103) (lf 14564270217) (lf 68727060930667) (lf 12483428410))) (node (node (node (lf 11208351879) (lf 136351119769646) (lf 11208351879) (lf 11208351879)) (lf 1360113478899417102) (lf 5839167571) (lf 68727329366109)) (node (node (lf 792713258540826760) (lf 16643981413) (lf 792713258540826760) (lf 792713258540826760)) (lf 1396146674501828646) (lf 136904298930329) (lf 3506487)) (node (lf 483355) (lf 680003) (lf 127558852821190) (lf 3309929)) (node (lf 127005875298439) (lf 128656552321162) (lf 132507057627309) (lf 12215058486))) (node (node (node (lf 2885804043) (lf 117660227125306) (lf 2885804043) (lf 2885804043)) (lf 62125695688745) (lf 14564368595) (lf 1139548160517701820)) (node (lf 12013756563) (lf 1531963) (lf 139103322218709) (lf 3260741)) (node (lf 121508719730837) (lf 47834057990151) (lf 136905372803303) (lf 3482023)) (node (lf 15637749897) (lf 15906611405) (lf 132506990739632) (lf 12215091254))) (node (node (node (lf 112709673787531) (lf 16107044931) (lf 112709673787531) (lf 112709673787531)) (lf 1466419) (lf 1540279456911376406) (lf 3350935)) (node (lf 47832446984211) (lf 1126003273486450858) (lf 123710025179345) (lf 3244369)) (node (lf 811043) (lf 1035945575462789254) (lf 58830516477995) (lf 3391869)) (node (lf 102815948431499) (lf 8191291231262545068174) (lf 8389566517) (lf 12215148598)))) (node (node (node (node (lf 1105927) (lf 16912769148) (lf 1105927) (lf 1105927)) (lf 12685025453) (lf 123709085556881) (lf 136905641238745)) (node (node (lf 113811198697607) (lf 1835109) (lf 113811198697607) (lf 113811198697607)) (lf 12685058227) (lf 119311441764505) (lf 3309867)) (node (lf 119307280490633) (lf 1135011022429913260) (lf 2007269) (lf 3162467)) (node (lf 30239724199943) (lf 5302231115) (lf 68726792478765) (lf 1835152))) (node (node (node (lf 13356032135) (lf 113261912113206) (lf 13356032135) (lf 13356032135)) (lf 97318524510351) (lf 5839151123) (lf 14020102025498824900668)) (node (node (lf 936845489248256136) (lf 128658296356966) (lf 936845489248256136) (lf 936845489248256136)) (lf 100617327796375) (lf 9150562459341049888920) (lf 3440955)) (node (lf 102814874558603) (lf 1679561) (lf 127558852591782) (lf 3441003)) (node (lf 8486322024707295297670) (lf 6241755211) (lf 9298240007367613317292) (lf 14362542166))) (node (node (node (lf 9597722763) (lf 126456320278586) (lf 9597722763) (lf 9597722763)) (lf 97318524526737) (lf 14832836821) (lf 2048222)) (node (lf 86321931657363) (lf 1414163272303001642) (lf 139103322218653) (lf 3211591)) (node (lf 990895282651873428) (lf 98531217785703672605851654) (lf 136904835915945) (lf 3473779)) (node (lf 58827026571307) (lf 1695823) (lf 7852548179) (lf 14362574934))) (node (node (node (lf 112710479126669) (lf 15034073166) (lf 112710479126669) (lf 112710479126669)) (lf 3557187603) (lf 122610110881943) (lf 3514795)) (node (lf 47832446984199) (lf 1126002723126591642) (lf 123709958095056) (lf 3490135)) (node (lf 1859747) (lf 7047028807) (lf 1630361895557480490) (lf 3383707)) (node (lf 129204361715851) (lf 999912930287337614) (lf 139104933028053) (lf 13825064995)))) (node (node (node (node (lf 2617434119) (lf 113261375242286) (lf 2617434119) (lf 2617434119)) (lf 15906349229) (lf 132505178546321) (lf 136905574121688)) (node (node (lf 97316511015053) (lf 16107962480) (lf 97316511015053) (lf 97316511015053)) (lf 16443220149) (lf 136903762043081) (lf 3457327)) (node (lf 972861642219094152) (lf 499761) (lf 56631493189671) (lf 3342691)) (node (lf 96218610196615) (lf 58829174300683) (lf 110016824881924623227781164) (lf 15704653930))) (node (node (node (lf 110511187370119) (lf 15369420854) (lf 110511187370119) (lf 110511187370119)) (lf 96768768688294) (lf 14363033811) (lf 139105067245789)) (node (node (lf 3422740499) (lf 131957099724906) (lf 3422740499) (lf 3422740499)) (lf 12282282134) (lf 190221686292554) (lf 3277117)) (node (lf 102264984453258) (lf 1876173) (lf 62129454243881) (lf 3178861)) (node (lf 3825606697) (lf 7315628109) (lf 13577380161132188991568) (lf 15436284006))) (node (node (node (lf 10403045515) (lf 138550948364346) (lf 10403045515) (lf 10403045515)) (lf 132503030849681) (lf 14832803989) (lf 8658034801)) (node (lf 99516339658901) (lf 103916399648939) (lf 1008927826794610844) (lf 3293515)) (node (lf 221207) (lf 113812943986823) (lf 136904835670185) (lf 3342709)) (node (lf 58827026554891) (lf 1504246261309030414) (lf 203417436569650) (lf 15436316774))) (node (node (node (lf 1171471) (lf 128656685744206) (lf 1171471) (lf 1171471)) (lf 3959840787) (lf 999917878962176198) (lf 3440927)) (node (lf 100615582834823) (lf 8389107771) (lf 7181492323) (lf 3342681)) (node (lf 1482915) (lf 14027399367) (lf 129207851638955) (lf 3506559)) (node (lf 8633859947400709554314) (lf 1513254010252525640) (lf 1135043461982748884) (lf 1835043))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1482465c2510f15 0x148a466c32b0662 0xd0a467c16902de 0xdfc1f948d1870e) (w 0x232c2e248d387ee 0x1a763b3869c91ab 0x235e44d853d1141 0x24c46cc40707e5)) (q (w 0x1b1633c86c491b7 0x1d9246ec12505e1 0x4bc42847658ece 0x2386250834291bf) (w 0x215a471c53d0c1d 0x1dd432948e5825e 0x1ddc3ba467b8cf6 0x1ace3bb86b291cf))) (q (q (w 0x149c392c6750e49 0x239e473876291d3 0x7242b248eb8ca6 0x23be01683f491db) (w 0xfd4478c3c111a1 0x23d63bb874891e7 0x194c2e287758eea 0x101c206834291ef)) (q (w 0x23ee33c868291f3 0x8b247ec1f50489 0x6a415f48ff8332 0x494179490181fe) (w 0x24163bf86529207 0x241e32986790f01 0x3ec15d46838d06 0x242e07482ba9213)))) (q (q (q (w 0x1212486c18f0581 0x23cc1fb490f8202 0x235629e88d491e7 0xaba488c1dd045d) (w 0x14ac2b14913858e 0xbfc19449158706 0x174c1e585ce922f 0x93c2a385c09233)) (q (w 0xdfc1c38484849f 0x237617c88dc9237 0x23c248ec5a10b99 0x1d84366491f889e) (w 0x248e0d585309243 0x13e2492c4a30c41 0x10d42384927881e 0xc3c31382f09253))) (q (q (w 0x24b63fe80149257 0x1df4374c74f0dd1 0x24c620d84f8925f 0x1aaa375c7150dd5) (w 0x1ddc38046738ce6 0x24ce3b886b48e03 0x24d6428830f1145 0x5249bc65d1145)) (q (w 0x200400a4939902e 0x1fce3f980149003 0x1a3419a866f0da5 0x133c20483429277) (w 0x24f627a84f909a6 0x194a49fc36307d9 0x100c27b477b8ef6 0x12b4253834309a6))))) (q (q (q (q (w 0x1ac24a0c4e5127a 0x133c1a14907920e 0x125c470494389a6 0x25160d5823e91c3) (w 0x4ea4a3c6750d3d 0xd0a09dc13d001e 0x1ddc353413d8806 0x145428b86488d4f)) (q (w 0x1bce3b386f29293 0x324087467f8cfe 0x1fbe3f780149297 0x194c34f874f0ef9) (w 0x1a824a6c2310d3f 0x1bcc37346a18cf2 0x20e41638892929f 0x254e0d582c092a3))) (q (q (w 0x1dba4aac27b0569 0x19dc34049578ee2 0x1a06251861c8cef 0x256641d82c71141) (w 0x1ff644587fd0319 0x192a4adc6c90669 0x6324aec5150a2e 0x1a3240bc8b5102e)) (q (w 0x1782337c1790cde 0x912338c6710ea6 0x189c32b468d80be 0xbc403282ee92bf) (w 0x258e0fa823e92c3 0x259631481f50b11 0xb644b3c9330d51 0x9ec16c4969856a)))) (q (q (q (w 0x25b6272865692d7 0x1c0a4b7c41b1285 0x25c637887038ee2 0x250c1a1841509e5) (w 0x187431085f70ab2 0x25d621a84c092e7 0x22324bbc6611125 0x22824bcc8910a9e)) (q (w 0x16ac2e8497b8cbe 0x25fe33088a092fb 0x8c434ec69d0d55 0x260614b82b88d57) (w 0x14da4c1c7670dcd 0x6ac12249858356 0x262617f87e6930f 0xbca4c5c53d0a49))) (q (q (w 0x1a3632a81f30d1a 0x523f5c7eb0029 0x13fc44e47f98ff2 0x263e14c80e6931b) (w 0x2544c8c1f30481 0x265621e84829327 0x5c40d94997892e 0x26660e485d28367)) (q (w 0x17442e783890ac5 0x267614d828c9337 0x227a3bfc7150efd 0x145c30d497b92f6) (w 0xa2415d499f8a26 0xe342e949a181f6 0x19d43a649a3870e 0x19c2c485048ceb)))))) (q (q (q (q (q (w 0x84410f85888e9b 0x14541e585b6934b 0xce419e8428934f 0x1d8c3bb87328853) (w 0x26a61b383f48e67 0x1d524d5c2f110a1 0x26be35b89ad8ece 0xfd41fb83c1075d)) (q (w 0x16c03080ae9363 0x1d463bb87509367 0x18e23bbc58d0b9d 0x1dc435449b58bce) (w 0x9bc17749b78ea6 0x1d8c30a49b983a6 0x26f628a85b49377 0x19924dfc69d0465))) (q (q (w 0x1c34289c18ed2 0x75c0ef89c382f2 0x1d4e3b88752938b 0x23024e3c1dd0465) (w 0x199400349c9858e 0xdfc1b746658cce 0x1d2e4ab874a8ccf 0x17824e5c03507e9)) (q (w 0x273e13d89cd8bce 0x199e1fb866707e5 0x1a6a4e8c20f0401 0x1ad635a89d38ee2) (w 0x1f124eac27b0561 0x102c1a149d7858e 0x19e633c86bc93b3 0x140a35ec1990a4d)))) (q (q (q (w 0x162a281c1770a22 0x162a4edc06500ce 0x16124eec06100c6 0x17942ef49df8b42) (w 0x1b8e47a86e293c3 0x193247ac1d30489 0xaba4f1c5e505f2 0x168432449e592ce)) (q (w 0x27a613d85e293cf 0x19324f5c4590c05 0xb5a4f6c4c70bca 0x1d3c39c496792ce) (w 0x192235cc6b913df 0x9024f8c64f053e 0x9024f9c211042e 0x7742ba49f5838a))) (q (q (w 0x15d435c82da93ef 0x27e63b887348d73 0x1d9c39b49fb8d52 0x17742b887558eaa) (w 0x27fe33c82d693fb 0x1cd2500c5510b99 0x1174327473593a6 0x280e29d852093a7)) (q (w 0x221236ec7690db9 0x103c2794a058bce 0x282612887a0940f 0x18ea505c8cb0f41) (w 0x9bc15d4a0d8b1e 0x120c1c0836c941f 0x2c2204a11890e 0x28562c785c29427))))) (q (q (q (q (w 0xfda3b3c7670e45 0xdc2434a1786c6 0x115c1a14a198066 0xf2448d84831437) (w 0x28760c3826c9237 0x158a48fc91f0909 0x287e2e685d1039a 0x288622c838f0685)) (q (w 0x288e24984990685 0x8b2512c365090d 0x12ac1a1469d8d3a 0x9ac0c08268944f) (w 0x9ae29d862084d3 0x4f2514c4510881 0x251c117413d8812 0x28b620783ec9457))) (q (q (w 0x52517c6290b05 0x270436447ab8f56 0x270a364c335000e 0x13d24e0c27104f2) (w 0x52518c48308a2 0x344220417b82f6 0x28d620d83429467 0x121451bc44f0881)) (q (w 0x28ee0188a39890e 0x28f627c83c909e9 0x28fe19b833d096e 0x20da49dc93b02f1) (w 0xe1c27a4a4184f6 0x11643244a4389ee 0x291e2af8618948b 0x29260c280450685)))) (q (q (q (w 0x243a525c38106d5 0xa1415d490f91c2 0x194c4738612949b 0x1de2527c5e711cf) (w 0x194c25f8a518e06 0xe5c1ce86c894a7 0xe241bf853694ab 0x16d61e785b494af)) (q (w 0xb562bb82d50bc5 0x28b252cc58f0ae1 0x153c2e94a2d89ca 0xcd449086ee94b7) (w 0x10b436446ef87fe 0x129c1a1442d886e 0x12945134921895a 0x28d620a8a34944f))) (q (q (w 0x174c2e6821b0b69 0x1ce43a787068b6b 0xe6c39cc577097e 0xa6c14f82ee8e9f) (w 0x139c1b1848694bb 0x27d64fa824494bf 0x2986033805f07e5 0xe8c33686c10dc1)) (q (w 0x154c2984a63800e 0x7140d94a65834a 0x194c3bf86f694cf 0x194a534c46f0eff) (w 0xc3c3e64a6b8ef2 0x29be0d182be94db 0x1dbe3b787710ef1 0x1de631a87718ca6))))))) (q (q (q (q (q (q (w 0x462369c6d30669 0x8542c54a718076 0x1bde38a86f694e7 0x29d6329876f0c75) (w 0x1e0253bc0f514d1 0x194c16e8a798cf2 0x1ac636386b094f7 0x1b1e32982b10f02)) (q (w 0x120a53ec3f90b7d 0xfb253fc47f006a 0x18da540c3f30062 0x2a023b7c6530ede) (w 0xbbc40d4a83881e 0x2a1e35882b4950b 0x2a2653f836d08fd 0x2a2e1f68a8106dd))) (q (q (w 0x2a36273836f07e1 0x13ca547c49b0c39 0x23ac4714a918936 0xaec01981b29527) (w 0xbfc5424a958572 0x114c30e4a8585f2 0x1dd63ba8652952f 0x162a54cc53d0a41)) (q (w 0x155c3104a9b872a 0x1b363668334953b 0x14bc298803706d5 0x14e2550c53b153f) (w 0x23b429c4aa386ce 0x153c30c48ed8a5e 0x2a9e01783f4954b 0x2a2a554c12f05b9)))) (q (q (q (w 0x7242b04aab874a 0x2abe1fc84fa955b 0x11fc24381030971 0x1b4636883348973) (w 0x148429381bd0a99 0x4bc536881a9563 0x1c2638a870894db 0xac238aca790ca5)) (q (w 0x2a4c4164a7981ea 0x3842314ab39052 0x160c03483ac956b 0x1c5416c4ab78b0a) (w 0x1c8e4c187228e2b 0x260e3298a510981 0x294627b845709f1 0x281a55cc34d07b5))) (q (q (w 0xd8c23f4a0789ca 0x2af62a785cc9577 0xae2497c92f0ca5 0x263a55fc2bb0066) (w 0x5d4146498f818e 0x6c60b881b0851b 0x17fa0dbc171036d 0x145c30145ff8a2e)) (q (w 0x181628b86048c07 0xa2a282c1770a09 0x5cc0fd428b82ea 0x7f60b981fc83f7) (w 0x7fa100c1730401 0x5c40da41ff82e6 0x24562898914836b 0x16ca300c5170c01))))) (q (q (q (q (w 0x144c2b045b38a2a 0x159628985648ac3 0x158a2dbc5150b6d 0x5d44ce45638a26) (w 0x24fe273893e933b 0x27aa510c5171441 0x5cc4e849eb8a2e 0x2a462718a9093a3)) (q (w 0x238a0f2c16b03c9 0x142c2a448e38cbe 0xd6619583588a93 0x79a1d1c32d0745) (w 0x142c2a541e782d6 0x1536285854c8a97 0xa022fac50f0be9 0x5a40cd428182da))) (q (q (w 0x167e286859e8337 0x78a2cec50d0b39 0xcac1ab41e382d6 0xd56195835486af) (w 0x265a280c16f0a01 0x139c512499781fa 0x2a0e2728a82944b 0x93a537c0ff14dd)) (q (w 0x139449e424f8cbe 0x298e1968a62927b 0x27123a6c1770e99 0xcb452a49c582d6) (w 0x10b6197842c94ab 0x1a4b9c99f12e5 0x19b4003466b8cd6 0x1e33480068cdb)))) (q (q (q (w 0x5e2334c68502f1 0x1a240bc46858d0e 0x5e634581788d0f 0xcd2344c6cb0669) (w 0x1e0432943358d9e 0x194e3be86528d17 0x1b52365c7690e2d 0x1da434946cf8ed2)) (q (w 0x1e3b580068d27 0x1c62344c76b0d11 0x1d8439546d58ec2 0x1a163b086848e2f) (w 0x1c6a366c7610d99 0x1d1c34747198e8e 0x1c6e3a3872c8d1f 0xcd2343c7470d0d))) (q (q (w 0x1c4c36c43358e8e 0x1b7e38986de8db3 0x19aa37ec7130df9 0x1c4c368466b8e26) (w 0x1a6636086988da3 0x52336c6c10cd9 0x5fc00a417182e2 0x5de0bb801482ff)) (q (w 0x520b9c1730029 0x5f400a417582ea 0x1b06403801482fb 0x52389c80f0029) (w 0x204c00a472b8f96 0x1d1e40580148e5b 0x63200ac7890029 0x440c6400d801a)))))) (q (q (q (q (q (w 0x4e009818c8023 0x63628483310a01 0x2452280c5110a09 0x197448b45058392) (w 0x1da632f88d48ec3 0x1b423a6c0650e99 0x11ac3b5c48d0916 0xaf615e88188efb)) (q (w 0x1da61fc84170ed1 0xf823c0c34507d9 0x1e26262847102ca 0x194c38186f30dd2) (w 0x2ae23e5ca6b0ef6 0xc6c30848078736 0x255c3b185c10c6e 0x194c535867b0cea))) (q (q (w 0x203e01481b29017 0x204e008800d02e9 0x174246ac4d50f99 0xde449d4915879e) (w 0x2ae620a8ab2922f 0x15062a085431275 0x1302560c67b0d85 0x1c0c46ec63911ba)) (q (w 0x2b0e33d8a6b0eda 0x5e2562c7750b85 0x16ac50f4ac78ed6 0xfb403183ae9593) (w 0x4c40f14acb87ea 0x174c10d89bc959b 0x27bc3294acf8b9a 0x2b46415882d14b2)))) (q (q (q (w 0x256c34b8acd0cc9 0xd1c10383bf0da2 0x12fc262804f069e 0xf741ed85710aee) (w 0x241437489ef0e12 0x1fa440e88250ca6 0x87c2d94acd8736 0x232c2e14ad38c9a)) (q (w 0x2b5e181866e95ab 0x2b661a783470d91 0x29aa56dc5451275 0x10843c54add8e06) (w 0x2a8627e8aa095bf 0x2b8626a841709ed 0x1faa3a5c74b0c6d 0x1fae0088013001a))) (q (q (w 0x2b12571c1d91275 0x1dc431c4ac58b1e 0xd0c26887cc95cb 0x26b43734ae7904e) (w 0xd141ed4ae98bba 0x13f42c68ab695d7 0x26b43b685dd0c6a 0x1c0626087050e02)) (q (w 0x1de2576c4570c39 0x15a431a4aef8b1e 0x15a64ab84bf0bba 0x18c004836f07e9) (w 0x2a2c579c3af15e3 0x16fc37183da95eb 0x2bde13785e08dc7 0x2b0e5358ac30ea6))))) (q (q (q (q (w 0x1394380812f1036 0x2be62f384350cae 0x16dc10a8a9b0dc5 0x14f41a68ab70b1a) (w 0x207c41688290a06 0x1c741a2877c8dc7 0x177427e818d11da 0x29ac48287530dee)) (q (w 0x13941fc86e30a32 0x2be426584f509f6 0x209441388310bce 0x159c4178ae7103a) (w 0x10d44c146e3886a 0x1f3423081568efb 0x2a6e0928a6d0c9a 0x1b34246834708d5))) (q (q (w 0x13141cb84cd0e1e 0x29ac48287030dee 0x20744128a9b0efa 0x207c3168435088a) (w 0xd0c371865709ca 0x1b8e4178ae7104e 0x2084387c4e30cad 0x2a1431b46e38dc6)) (q (w 0x2adc2c685b7042a 0x17842ee826f09fa 0x8542db4a859062 0x2bee476882895f3) (w 0x2b343e584ff068a 0x208440f84350736 0x13ec27184e507f2 0x209c1a1844509ea)))) (q (q (q (w 0x1b8c280882b15ce 0x2bf601781708dc7 0x1eb2485c26f1215 0x209c1a18aff894e) (w 0xd1c52a46e38dc6 0x1cba581c34f1603 0x19b43984b058da2 0x2b9c56f84fa960f)) (q (w 0x2a8430746e38dc6 0x2bfc3714aa18bba 0x2ada371c8270686 0x27bc37a4b098b42) (w 0xd3427f846b0ae2 0x2962585c4350736 0x179c27f88e30e66 0x2c3607f811a8e67))) (q (q (w 0x209c1a2834d15f5 0x2c3e32a84f495f7 0xd0c57f8ae70dc6 0x166449d46e3904e) (w 0x179430e493b8b36 0x1882588c5dd15ff 0x2bfc5424b138a9e 0x19ec3bd876d135a)) (q (w 0x13ec56f862d086a 0x13d4271882109ca 0xd0c37184a515ce 0x1dd42df4b15904e) (w 0x14ec58bc58d0eeb 0x279c30c8649105a 0xfe458a88310bee 0x1b8c2528ae709f6)))))))) (q (q (q (q (q (q (q (w 0x16fa58ac8270686 0x2a6c29d88310b1e 0xd1441484c50a5e 0x13fc3a48709105a) (w 0x19ec4828adf0f96 0x20ac280839b159a 0x208440f8435162a 0x13ec27184e507f2)) (q (w 0x1294573844509ea 0x2a6e41383430dc6 0x1922566c5f70c39 0x2b7e2fb8ad395a6) (w 0x173a58ac54f153d 0x9ec3634b198b4a 0x2b9c5878a9a9637 0x1b8c4138343094a))) (q (q (w 0x1e2a573c8d51537 0x2b9c27d8b0f882e 0xa7c3274ae79536 0x2c7e14f8602963b) (w 0x2c86092826f05e1 0x121a591c9ad0e09 0x14ec2e64b258882 0x2ca624e87ac964f)) (q (w 0x2ae441084351541 0x1dec3b289ad0912 0x179c27b8b291536 0x2a8255cca9b11aa) (w 0x2acc3bd89ad0eca 0x2cae475860e9567 0x179c2d185cd0a76 0xd345508828965b)))) (q (q (q (w 0x1dec3e589ad0eca 0x2acc596882b0736 0x138c2778821086a 0x122440f8a9b1572) (w 0x294a550c82f0bce 0x2bec2354a538736 0x16ac280877b0de6 0x193a559ca9b0b4e)) (q (w 0x2aca55cc649163e 0x13dc2718821086a 0x2ace54d84d30796 0xd1447687691051) (w 0x19ec375874907b6 0x10541cd882d120a 0x13dc415850107f2 0x2acc55c86550c4a))) (q (q (w 0x134c417833d104e 0x207c55088311536 0x160a3b4cae70912 0x209c3f54aa18786) (w 0x183c0e185488fd7 0x13fc2b84ab391ce 0x136426d834295f7 0x1f34597c64f163f)) (q (w 0x1d12536c82714da 0x115c5224b318cde 0x1312599cab9148b 0x2cde21a8b35825e) (w 0x18d259cc5e70ef1 0x3342204b3b8b1e 0xbc259ec48508fe 0x13f42ef4b3f8536))))) (q (q (q (q (w 0x2d0e31486569683 0x17325a2c18d0bbd 0x173a5a3c38306fe 0x12125a4c5d10712) (w 0xedc1ed4b4b8206 0x643364b4d8776 0x2d3e1ef83db00a2 0x15c25a8c3c70161)) (q (w 0x1d025a9c3bf076e 0x19bc39847178e2e 0x2d5e02f80b096ab 0x74259dc5e71675) (w 0xe541ee4b598082 0x14e41c1853096b7 0x2c9e593852096bb 0xbcc5afc2970515))) (q (q (w 0xe3448e4b6185ee 0x9bc1584b63870e 0x2d9e09b82f296cb 0x33c15d4b6983f2) (w 0x2b9c2448b2c96d7 0x208c54d882f082a 0x2cb651a84f695cf 0x11c25b6c4ad0f59)) (q (w 0x9fc52a834d01e6 0x17742f084c5031a 0x29ac37989ad0e06 0x1324368871d0ef6) (w 0xdc409787010996 0x20744128769066e 0x179c2b383d70fd2 0x208c41084351062)))) (q (q (q (w 0xb4c31c4701905e 0x1c0c4ab85e10982 0x131c3bd8a6b135a 0x2dbe1cd8b3485a7) (w 0x29ac3818b71886a 0x1c0641087011056 0x10d43b482d31485 0xf5c2f387010caa)) (q (w 0x20844188823105e 0xd1429742d39036 0x95416687608e03 0x2dd64138b2c96e7) (w 0x294a5bbca9b067a 0x20ac5bb84c7086a 0x2b9e410882315ce 0x2dd6411833916e9))) (q (q (w 0x2dd45bbc4c71585 0x179c4108629086a 0x20c41698ae7105e 0x294c2638b2c96eb) (w 0xce45ba882b086a 0x20c4411882715ce 0x2ddc27d4ae79042 0x10d43b4841b16da)) (q (w 0xf5c2f38ae70caa 0xb4c4108831105e 0xd342354ae79046 0x208c1eb876896eb) (w 0x49431482f096ef 0x18e4260882b05f2 0x9bc52184c71676 0x208c5bb84350bc2)))))) (q (q (q (q (q (w 0x1dec4d682d31042 0x20b453589570e06 0x20bc41885e715ce 0x2b5620e8ad496ef) (w 0x7c42db4b798b1e 0x20ac1fc8b7896f7 0x10d45b68a8509f6 0x26b441688310bce)) (q (w 0x19d453589570ef6 0x208441783370ca6 0xf5c3b4865515ce 0x2b0a542c82316ee) (w 0x2a1426385e7086a 0xb4c4108831105e 0x28ba169cb770caa 0x16fa542c58b16f6))) (q (q (w 0x13d2561c3fb0b32 0x2b9e2718b2d0926 0x13cc20d84151535 0x138c59484f496ef) (w 0x2cf25bcc82305a6 0x2cf25bdc33906fe 0x13e25bec33906c2 0x1f3426a86e316f6)) (q (w 0xb4c2718b791652 0x154456742d39046 0x290c3b446e3866e 0x2de626b87cc9653) (w 0x208c16983d71652 0x2adc2a885029653 0x2dfe31285a1123a 0x13ec414838d0a5d)))) (q (q (q (w 0x1f2c2638345069a 0x20ac280839b14a6 0x1da419b841b16fe 0x208421a83d705a6) (w 0x2dfe4118b2909c6 0x13ec2c683f915a9 0x2db45bc83391572 0x2dfc41686530cea)) (q (w 0xf5c16987690caa 0x39a169c8231652 0x30e09081230186 0x160c2c583cf15f1) (w 0x1a1434a81e48ed3 0x2b5601b81b08d0b 0x14ba57cc5ab0c91 0xafa56ac53115aa))) (q (q (w 0x122430e4b29835e 0x10e4076847096db 0x2de62ac83428873 0x2dfe24f84950685) (w 0x2a7a5c0c5550a5d 0xd0a5c1c52f0702 0x23425c2c4b10952 0x1882468c4570792)) (q (w 0x168c2e64b878ab2 0x2e2e2aa86209713 0xafa5c6c6050c39 0x186a5c7c4850a56) (w 0x19ac3484b918bf2 0xc3432746918336 0xc243264b938b52 0x33c1454b958bf2))))) (q (q (q (q (w 0x78a5cbc2ef05e6 0x17725ccc6690d26 0x13fc5cdc77b135a 0x2e7e29d8524973b) (w 0xa0c1784ba18c32 0xa7c3024ba3860e 0x2e9e54e87ea974b 0x18942d483130c9d)) (q (w 0x2e9e2fc8ba69753 0x18825d5c6250cad 0x1040904bad8ab6 0x83c2fc87ea975f) (w 0xf041e185d113ce 0x2eb42c18ab70b0a 0x13ea5d8c6250b42 0x23545bb4bb3898e))) (q (q (w 0x12fc1ca85830caa 0x140c48287091766 0x168c20a86210a9e 0xb4c4118b871536) (w 0xcf454d48d5886a 0x2fc5a74b778672 0x1c7c368834708e2 0xe743484b4f8e3a)) (q (w 0x2fc0dc801f055a 0xd34238852507b6 0x17742f08b4f031a 0x2abc2e285bf0c5e) (w 0x207441284c70992 0x1a4656184350fd2 0xf3c561c3cb09f5 0x2c4627e8b10969f)))) (q (q (q (w 0x10d425f83950b06 0x2ed432a8a3c976b 0x1c245c58a9b169e 0x1dec3b389ad0d22) (w 0x1d2448286eb0dee 0x20b4310853b0cf6 0x208c169883111aa 0xff452a4b4f8ace)) (q (w 0x2ed631a85bf0bda 0x1634517812f1035 0x149405e801f176a 0x20a4281834d08e2) (w 0x130425f8395169e 0x1c243b389ad0d22 0x1d243b686eb0dee 0x14ec33d89050ef6))) (q (q (w 0x209446a8621105a 0x208c16985670fd2 0x2a6a348c4351062 0x2cf43108383147a) (w 0x1a4441084e316ee 0x1812348c82305a6 0x16123f4c5610306 0x2e9c2ee821109fa)) (q (w 0x169c32786490bca 0x18944138a9b1286 0x16a427e8ab69037 0x18642f28ba70bba) (w 0x26b440d83370aaa 0xb4c41183d70ef6 0x206e21a86910c4a 0xaf246ac5f90c39))))))) (q (q (q (q (q (q (w 0x17942f0826f055a 0x10d430e818f01d2 0x11c4310853b0a4a 0x1dec37b8767135a) (w 0x206c414834d120a 0x2a4215ec2d3086a 0xe0c54d8943161e 0x138c59e8691104e)) (q (w 0xaf4410882316ee 0x28d448e42bd85a6 0xaf431082d28d23 0x206e32a8a6c857b) (w 0x2aba536c3f915d5 0x175c31a4aeb898e 0x1db42df8aeb14a6 0xe6c33d8ad10e92))) (q (q (w 0x20ac416858f1046 0x188429d854f057a 0x2cf22ebc83105a6 0xd141a6882109c6) (w 0x2b44135852095a3 0x20a427f877b0ece 0xb4c15e882b0bae 0x1faa135c82316ee)) (q (w 0x232a2ebc5b111aa 0x171440d84f3082e 0xe6c21a84c5155e 0x250c54d82bd1056) (w 0x206e411882704d6 0x138c5488a6d1679 0x1c242eb881b1042 0x19ec48287490dd6)))) (q (q (q (w 0xaf4415839b05a6 0x9ac4a18a9b16ee 0x15544168823104e 0xb4c29d854f0aae) (w 0x167a2ebc2d30c42 0x16ec1038ab10e2e 0x15c42bb837b077a 0x1d9c4fc83db0a42)) (q (w 0x24143bd8a6b0dd6 0x175c41484ff15a2 0x208c5bb826b0c5a 0x209415e882b0736) (w 0x2dd2135c2d30c0e 0x28d45c442bd886a 0x208c25787ac8baf 0x9ae13582d30e2f))) (q (q (w 0x1dea169c77f0579 0x9842ea477f935a 0x209610f864c9037 0x192a465c075015d) (w 0x57c2604a6d8b5a 0x168c1a14a9188da 0x2abe1b1852e9537 0x2b461f683811515)) (q (w 0x1302587c21503f5 0x23bc2424b4f825e 0x2b341a148ef86ca 0x2e2604683f696eb) (w 0x1b764ad86dd0745 0x6ca5d3c5030b05 0x17d25dac55b0a9e 0x2ede2ee85e30526))))) (q (q (q (q (w 0x17425dcc5f70685 0x2ef62d28bbb84c2 0xbc256fcadf0685 0xd5a5dfc29b053e) (w 0x2f06236846b0042 0x2ae25e1c12f02cd 0x18941a18bc58b4e 0x2f2631289e6978f)) (q (w 0x2f2e19c835b1679 0x3525e6c06107e5 0x95433740db81b6 0x6542914bcf84a6) (w 0xe541f941958a86 0x2f461e18a1a8a87 0xfca5e9c2c502f1 0xe9446c4bd58756))) (q (q (w 0x2f5e1e285cc91b3 0x27625ecc3a507d9 0x156456749d9880a 0x2aaa5edc3430816) (w 0x29141a14aab866e 0x12ca5eec5a116c6 0x1225efc337067a 0x2f5c5674be18052)) (q (w 0x2f5e1bd8520959f 0x2a8a5f1c1e10aed 0x32452f4be5835e 0xe344764be781a2) (w 0x1bdc3ac4be98a5e 0x2fb62f285e097d7 0x2fbe19e85ab1571 0x6c25c0c35d1701)))) (q (q (q (w 0xcf42d94bf1838a 0x2fd621a846c97e7 0x1eb25fbc43508d5 0x13e457087ad9242) (w 0x207c5bb813d09ca 0x1e2c411882704d6 0x250c5e3426b8f9a 0x1f364a184f68f17)) (q (w 0xae25fcc3811595 0x12ac3e64bfb84de 0xe045b18aca97fb 0x234430c4b63866e) (w 0x19741354bff8c92 0x198c13548319062 0x2ff65fe84f89803 0x201a601c5a70c91))) (q (q (w 0x20b2602c2bd129e 0x2ff2603c26b0cc6 0x20ba604c823104e 0x9ac604882f8cc2) (w 0x10543d64c099062 0x133c27a47ad904e 0x30243d68827146a 0x1eb64118831180e)) (q (w 0x1732413c67905b5 0x2dd2603c343079e 0x2b42604c4050816 0x302e1e183cf157a) (w 0x14ba4b4c27b12d1 0x100c5134c0d8a9e 0x192430b85cc981f 0x1c5c4174c118b56)))))) (q (q (q (q (q (w 0x86c325471784d6 0x1bdc38487889827 0x13fc29087270dd6 0x2ec421a882b0736) (w 0x153c4148503069a 0x2084272881f0a76 0x20b4418882309c6 0x18843d687171802)) (q (w 0x9ae135882f0e2e 0x186c38bc4590c09 0xe340e685648f13 0x17cc2f8893a8f5b) (w 0x20ae4ac86109053 0x20b601980cd02e1 0xbca417c3650909 0x74c117483183e6))) (q (q (w 0x300624e84849763 0x1d8260ac1f505ed 0x113c4794ac19582 0x305e5128365090a) (w 0x30662a285471275 0x306e124824d0cd1 0x3076094812d0cd5 0x307e26a84d10685)) (q (w 0x5e24bec41912f9 0x236a610c249049a 0xa5c17b4c23874a 0x443f74c2585e6) (w 0x1772613c83f0026 0x8e45f84c298bce 0xc1c1794bf1805e 0x309e0068c269857)))) (q (q (q (w 0x14ba616c08f0485 0x97c1204c2f89fa 0x18a40fa82f29863 0x30d612c82409867) (w 0x91261bc09507ed 0x193261cc9f5036a 0x27441224c3b852e 0x189c3274c3d8486)) (q (w 0x12942eb8a26987f 0x310e12f82429883 0x11aa622c1a10a61 0xeb24b8c4c512e2) (w 0x311e2c58585078a 0x13da613c83f184d 0x1bdc5fa4c498822 0x55a626c9051897))) (q (q (w 0x572627c0dd026a 0x6d2628c159018a 0x68411f4c538392 0xbcc06782ee98ab) (w 0x316610b85d098af 0x5540ab821d00f5 0x256425187b898b7 0x317e0c7824498bb)) (q (w 0xb6a630c5010a71 0x2441f74c6385f2 0x1c9459343ef86ca 0x31960c78230964f) (w 0x1fa631087e90c39 0x187a633c40b07d9 0x16342e14c698bca 0x11fc416848498d7))))) (q (q (q (q (w 0x85c14b8318905b 0x31b606581748633 0x2d8248fc91f07e9 0x6ac15f4c6f83e6) (w 0x5cc0b8824498e3 0x14e40e481b098e7 0x9ec15741b18a5e 0x1ad635a82da98eb)) (q (w 0x121263bc0d70239 0x28961b28a25089e 0x160a4f2c9e505b1 0x15d2587c58b161e) (w 0xd8c29c47358e6a 0x31ee1b181b098f3 0x60c63ec28d0575 0x193a63fc2bf0366))) (q (q (w 0x9ec2f04c6398c6 0x17943a585c09903 0x1d2e310861d0a76 0x8b2641c5030b0d) (w 0x2abc4534c858d42 0x297a643c5110a26 0x247e1b18a17123e 0x285e19885091385)) (q (w 0x144c28a85cd1159 0x1b0c35382ae94bf 0xabc11382d69913 0x191e3238ba49917) (w 0x14e257fcaff0bc1 0x2fea5d2c02f0062 0x66444d4bfb831e 0x323e2a78530991b)))) (q (q (q (w 0x2ff2648c5b10c9d 0xd744a14c93981e 0x2a6e4d18a9a992b 0x186264bc3c3075d) (w 0xe0c1b74a039406 0x326e14b828c9933 0x25b264ec38106dd 0x13fc2ef4c9f8c4a)) (q (w 0x328e2ac85cc9943 0x32962c283c50b15 0xf7a653c0890f25 0x323441d4ca9869a) (w 0x32ae07a846c991b 0x1e5a656c5a50b09 0x198c4634caf8172 0x27fe4ff868a9963))) (q (q (w 0x19ac34b4cb385fe 0x343f94cb583c6 0x8fa65bc8550022 0x44006817302e2) (w 0x8fc02f8afc9973 0x4c65b4afd8482 0x32ee14582ec996f 0x2bf265ec1f302e5)) (q (w 0x4c65c4cbf98ae 0x32fe65f82f29973 0x11743014cc183d2 0xb02661c64f0c96) (w 0x26f2662c1a901fe 0x331e2e785d30796 0x332617b821105e1 0xdaa665c3670071))))))))) (q (q (q (q (q (q (q (q (w 0xd1429c4ccd96ba 0x33461868b96999f 0x46a4e9c9d30c05 0x16a42c2403f807e) (w 0x335631281ed19a7 0x335e0f489f305e5 0x174a4e9c9d30c01 0x14042984cd9946a)) (q (w 0x33762d085ce99b7 0xf7266fc39b07b5 0xd141f04ce18736 0x33963148c4699c7) (w 0x1382673c4410905 0x7fa270c4f5147a 0xd3441b4ce98c52 0xbb40658cba99d7))) (q (q (w 0x2dc1e6807c99db 0xbac1224cef815e 0xf3c2d94cf18cae 0x33d61e8807a99e7) (w 0x162a672c1f519c9 0x144c54f4cf783ea 0x193267cc5110676 0x33ee3258cf399e6)) (q (w 0x33f65d281ad0485 0x336a0cfc19f1859 0x32241944cdb8c52 0x105c20e83429913) (w 0xb4019824299ff 0xae4681cc6d1a03 0x250c26f4d05857e 0x341e22e8b1f0792)))) (q (q (q (w 0x2ab2656c1ed1959 0x342630d861d071a 0x116419c8aad0c41 0x245a685cd090c0a) (w 0x8240df82950776 0x170431b86350b7e 0xcf421241bf8cb6 0x10961a28c2e8413)) (q (w 0xa7c52e806505e1 0x8fa48bc6550536 0x1702617c2150436 0x343e1288d0d8a7a) (w 0xf6a688c0430235 0x1b8a4a7c46b129e 0x3002371c339146a 0x2c744f34c0189c6))) (q (q (w 0x341c32749e78b42 0x153c2e74b1d8c96 0x241437583dc9a0f 0x1fc1204d138736) (w 0x17e4184864a9a2b 0x26b42f14d178c4e 0x346e51a84f29a33 0xd0a68ec39b0985)) (q (w 0x11742704d1f883e 0xdb2690c65509ea 0x348e2208b3d0016 0x1dd632d858f0ee9) (w 0x14c2692c1dd0ae5 0x19c09f4d278aae 0x104404983f29a53 0x2a341f94d2b89ca))))) (q (q (q (q (w 0xdbc1e18aca9a5b 0x1942697c6551516 0x194a698cb1f0626 0x1592474c4ff11d2) (w 0x172c1204d338712 0x109a69ac3890ac2 0x13cc69bc339067a 0x34ee21a84c49a73)) (q (w 0xae269ec39b1185 0x1d242df4d3f8536 0x11fc1c18a889a83 0x3516030823e9a87) (w 0xa326a3c4530881 0x352615f82b90196 0x90a6a5c38b0091 0xf4c03d4d459a8a))) (q (q (w 0x55c0ae864f00b2 0xcdc49089309a9b 0x103c2108ca69a9f 0x186c22c8a9a9aa3) (w 0xae254dc621198e 0x178a6a9cd4905c6 0x2fae21a8bf517d6 0x35560e681c90485)) (q (w 0x34d664c8d3507e9 0x234e19b83af11a5 0x31b26abc55b198d 0x356617882f303e6) (w 0x1f234cc6990dc1 0x17ec1a146e180ba 0x357651184f89ab7 0x48a6afc0270091)))) (q (q (q (w 0x22441b4d6181be 0x35965c28d609ac7 0x2ab2323c45d0c8d 0x189c5ca4aad8a26) (w 0x2aee2738aba972b 0x2e4a5b4c62916d1 0x196c50a4b938c4a 0x313e1838c4e942b)) (q (w 0x204a1f7c4e707dd 0x102c65148138026 0x28962738a249acf 0x28324dac6591369) (w 0x7b461a4a0d8cb6 0x279e31289e69ad3 0x2dea3a6c5110e99 0x139c4774b7b870e))) (q (q (w 0x2f2e2738bca91df 0x285a5b1c38716c5 0x195451c4a1782de 0x343e32f8d0e9473) (w 0x1b725eec62517b9 0x18a454246dd865a 0x247e273891e950b 0x342265ac16b1969)) (q (w 0x6246984d09933e 0x355e0c08d569a63 0x3592549c65f1525 0x19645274d658316) (w 0x24ee286893a949f 0x20a260cc50b1831 0x142c2a048298a1a 0x202e32c880a8a83)))))) (q (q (q (q (q (w 0x4323a5c65b0e95 0x2f2a085c10b0016 0x197c59d410d893e 0x2cee0078c6e893f) (w 0x32ca60bc4e7182d 0x27d469a4c6f8cba 0x34d610a85b29967 0x148a65bc855196d)) (q (w 0x14ac6294d6b89fe 0x854100452b806e 0x15f62be806918a7 0x314e11f8d4518a5) (w 0x90a6b6c34d0a49 0x2ada6b7c07f031e 0x14446b8c33f0a2a 0xa3400581b29ae7))) (q (q (w 0x144c28a85ce9aeb 0x22141a688bc9aef 0x35ee14b82ba9af3 0x326a6bec0690ccd) (w 0x326e15f82b90196 0xfcc1a2839512e1 0x14c45ae85649aff 0x22f429e88c896bb)) (q (w 0x360e0d28d489b03 0x16142c1806903f5 0x152e5aa854a9b0b 0x272a5aac29f0c35) (w 0x32942db49cb812e 0x14f44604d878b0a 0x4c6394d89916e 0x44009872c98e7)))) (q (q (q (w 0x14e26c5c8b1001a 0xeac3334ccd999a 0x2fd44434d8d8012 0x36461cd84c49b1f) (w 0x15da6c9c5e71129 0x2c09c4d958736 0x366606481389b2f 0x1f26cdc1ed047d)) (q (w 0x1e243104d9d87a6 0xbb467482f08f13 0xaea674c00f0192 0x15ec2e74d9f8206) (w 0x330e3138cc29b43 0x17726d1c5ad0c9d 0x274c5364da5886a 0x8541774da78b5a))) (q (q (w 0x22c42f388b49b53 0x1cb42f389389b57 0x36ac00680110026 0x4400981769273) (w 0x204a6d6c511001a 0x4c0b84daf8506 0x36ce22986049b63 0xa2a6dac5e7118d)) (q (w 0x1a1c35f4db7851e 0xbcc03381388d7f 0x13fc54c4db998ae 0x36f622e87e89b77) (w 0x32fa6dfc53d0c21 0x17fa6e0c62903ea 0x261c2814dc388b2 0xbcc1858dae9b8b))))) (q (q (q (q (w 0x23c1224dc785ee 0x372e01a82be9b93 0x68c6e6cdaf0575 0x6ac2814dcf8066) (w 0x374e4b285009ba3 0x16126eac6270c95 0x274c6ea4dd78c52 0x121c1c08a1a93a7)) (q (w 0xbe41774dd98906 0x189c6798dd49bb7 0x274c5f9860299e7 0x2bb25f9ccf30c4e) (w 0xb415f4aed8bee 0xe1c3104ddd805e 0x12bc0844ddf8712 0x18126f1c49b1bc3))) (q (q (w 0x6a41224de58506 0x37a610b8d449bcf 0xa2417680c90575 0x37b64ee88fc9bd7) (w 0x37be6c3821b0b09 0xae26f8c1050575 0x6946d74df38356 0x33326fac2bb057e)) (q (w 0x1dc44da4df7834a 0x123430747718cb2 0x37e632c893b1832 0x37ee313830905e1) (w 0x37f648286eb07c1 0x1ef400880130f55 0x1d1a3d5c7bd001a 0x22a40098011001a)))) (q (q (q (w 0x38060ce82be9bff 0x380e009800d02e5 0x4c008800d0ff1 0x66441b4e0590f6) (w 0xa1415c4e0790fa 0x77439a8910850b 0x382607a87ae8e6b 0x13fc69287550bbd)) (q (w 0x277e31289de8eab 0x2b523aac27b0ea9 0x77435c4e0b8a9e 0x38361cd88768d73) (w 0x66469289fb055d 0x2c124fdc27b09fe 0x7042a683b9088e 0x15dc2f185df06ee))) (q (q (w 0x27ec11685230a4e 0x1c944a384ff03ba 0x1aa43a986ad13de 0x1ab60cc827b055e) (w 0x210a4fdc0f50f6d 0x2002582c83303ba 0x34960088013001a 0x5740ab805900f5)) (q (w 0x384609787d09c1f 0x524fdc9fb0f5d 0x22646924e138022 0x4c00686c09a4b) (w 0x2a5270ac8a70022 0x32143454e1784de 0x211c0cc88ba990b 0x386e20985d29c33))))))) (q (q (q (q (q (q (w 0xf8270ec65b0ca5 0x3d41594e1f8112 0x334e0f88cd29c43 0xad2711cdcf057d) (w 0xf4c2db4e2584f2 0x3f408081729c4f 0x24dc2fc897e9c53 0x5c2716c9051c57)) (q (w 0xa7c0c3891719d2 0xa6c15c82bb0066 0x38c604488769c5f 0x130426283b70db9) (w 0x363c21a848d0916 0x25d2719c887112e 0x2004036815d098e 0x1e5c3dc87d901f6))) (q (q (w 0xa7c2738887025e 0xae415d80330542 0x2245e14e358536 0x131c17f8ae49787) (w 0x4943ec81571c56 0xa7c2f2808902ce 0x2f0c43b4ae58542 0x19dc3848e351c6f)) (q (w 0x3a471788511c5a 0x38be411829b0576 0x1b1a71ac95913a9 0x9ec41d8e2b12b2) (w 0x38e6717883b0bf2 0x2b9433b89371209 0x208c0748e391146 0x59c33b8e2c95cb)))) (q (q (q (w 0x214417881250112 0xa7c14d865515ca 0x59a572c0e91046 0x4942b38e330102) (w 0x245c52e82f103fe 0x26b42f0827b10a2 0x1dec33b86f70e12 0x17940c38655120a)) (q (w 0x20ec411829f0536 0x17e445080e91c5e 0x21dc2738887086a 0x38b62fc897f15ca) (w 0x9c6b28dc30245 0x55c0ae894b00ee 0x42c150829f0f2e 0x1f6456e84c1098e))) (q (q (w 0x9e44384351c56 0x1954092812f1355 0x54c03b84dc8217 0x38bc013494b82ae) (w 0x21dc0858e2d09ce 0x9e14d829f15ca 0x184c308837d0a91 0x2a6a085c8a112b2)) (q (w 0x42c2fc8d070a9e 0x19bc44f889b0e62 0x6e412482510332 0x22641178233048e) (w 0xa3c0c387ff112e 0x1a2c35088230bca 0x20ec715877b0eca 0x255441d410b9c5e))))) (q (q (q (q (w 0x1c7c13c8b448373 0x7540bc866f0cd6 0x225c43281db03ba 0x26b42f2828f0ffe) (w 0x6640cb81910ef6 0x38ac34586b10372 0x9ec63741b99076 0x6e471a85f91146)) (q (w 0x20ec411868b0d62 0x1ee20dcce2b1c5e 0x25644738489023a 0x38bc15085e51142) (w 0x19aa013ce2b004e 0xc0c0bc837d8102 0x6440cb82290652 0x219436382b304fa))) (q (q (w 0x1ac436287ff112e 0x166c2e045498d16 0x1c7c44f853b0cde 0x13f40c68e0b0a62) (w 0x664153889b0bbe 0x1ffc44b822d031e 0x20ec411828f0306 0x194c33a868b0d42)) (q (w 0x1672398c77b135a 0x18e431b8745077e 0x924128831b0cde 0x1db42a482c50e62) (w 0x17e4451867b0216 0x74c0ff8567004e 0x6e4428891714ba 0x61c32a87ff112e)))) (q (q (q (w 0x20ec41185e5051e 0x8c2013ce2b1c5e 0x177c18f8a170322 0x4bc0ed81d50e2a) (w 0x74c177885104f6 0x1dec08586a1135a 0x139c43b80890d16 0x3ac07a80f1110e)) (q (w 0xa6c2f2828f0caa 0x9c7158823053e 0x3202013ce2f1076 0x17945b6410b886a) (w 0xe2c05180488373 0x145c2898618877f 0xd341cd88b68a93 0x22da31cc3df07ba))) (q (q (w 0x8c448888430332 0x13d431f8d208e63 0x197456047458caa 0x198c33088c49047) (w 0x1f5c26a892092ab 0x99a4d5c49d1116 0x285e05a80b10396 0x56254dc1ab185d)) (q (w 0xc0456b4ac1898e 0x2b9602781e695af 0x2d1612b825b0ff9 0x2b961168ae50461) (w 0x6bc5b6c0ff057d 0x2a8e0d68aa2985f 0x2d72640c28705e1 0x24b2690c5311aaa)))))) (q (q (q (q (q (w 0x182431b4dc3826a 0x4d41784e2d8b82 0x184431885c09c5f 0x38d604889a89c67) (w 0x9022a1c07f0a85 0x38ee4ee8e3983ee 0x2642142c2851a91 0x27bc2b949918116)) (q (w 0x38fe04a82409c7b 0x1992720cba51999 0x153c30d4e438256 0x391e257861c9c8b) (w 0x39260aa89ab0239 0x331a693c1a11a4d 0x3872725cd07042a 0x1a2a726c58f1c7a))) (q (q (w 0x14ec3bb4827904e 0x13e23bbc6110c6e 0x1c52727c4e50822 0xbfc32e8e51825e) (w 0x395641c8e5384f6 0x33fa72bc4891765 0x13e472cc4f509a2 0x1f5c72dcae11242)) (q (w 0x57c3634e5d8f2a 0x39544274e5f8e2a 0x222c72e88869cab 0x1944964e5d8f6e) (w 0x398e26384f29cc3 0x3241208d011cc1 0x39860c7823e9a03 0x1992732ccff09f1)))) (q (q (q (w 0x100c4904e6781e2 0xc4418987fc9cd3 0x33762a98cdc9cd7 0x16b43278b49163d) (w 0xe441c585d29cdb 0x48c06b810e9cdf 0x111c2fa4e718242 0x156c5c28620888f)) (q (w 0x632739c5ab0beb 0x108427d4e758e3e 0x20e413d884e9cef 0x39e472f88389cf3) (w 0x33fc27d4e7b909e 0x39fe25785f71cfb 0x3a0644589511c8e 0x224c44884af1ced))) (q (q (w 0x572741c6610cc6 0x3a406f8119014e 0x95c12d86c70ffa 0x1edc3ca8e830fae) (w 0x398463a4e85910e 0x29ec730c6b103a6 0xbe413d8e850d16 0x4bc7408e831cf6)) (q (w 0x1edc3ca87d709ae 0x225441c884f110e 0x129427a4e559caa 0x17945e44e7b965a) (w 0x13dc2538cfe9d03 0x9ec38a4e8389ea 0x3a1e32f8dbe9d0b 0x59a744c1db0cc9))))) (q (q (q (q (w 0x241472886770552 0x4bc17f865d1046 0x3a2e1cd86b88553 0x3c47444e8d8b1e) (w 0x9e40b382db1836 0xaa433b867904e2 0x218c482868b1ca2 0xbfc32e87fb1112)) (q (w 0x139443a8089025e 0x208444a88391cba 0xaa672a884f110e 0x148c29383770a99) (w 0x268c1e783428a9b 0x259c1574e518ba2 0xb240c882ae92cf 0x3a260ee888e8593))) (q (q (w 0x399a093c1271c85 0x6444e04e4381d6 0x399e0ea81db032e 0x27fa493c4e5124d) (w 0x6444e149ff83ba 0x2a1e543868a9387 0x135409e8a2709f1 0x13545134e8f89a2)) (q (w 0x178a748c4f709f2 0x1d7c0c685df088e 0x111e334866f0d96 0x19aa34ec69d1225) (w 0x177a749c1330262 0x1c740bc818d0bd6 0xdf6042837c9d2b 0x19aa74bc1d50459)))) (q (q (q (w 0x16842e8412b8256 0x22443ca84211d33 0x3a2474dc24704a2 0x244a4b3cc8912ce) (w 0x66413d8c89920e 0x19ac74a4e898cc2 0xb5c05e81db03aa 0x1acc3a882b105b2)) (q (w 0x3a6c19486c30d4e 0x1fec4448863111e 0x259c0c881971d12 0x198473c89ff0cc2) (w 0xaa4443889312a2 0x213c41c8e551042 0x6343bf85de8d4f 0x1a740c886690d96))) (q (q (w 0x179433087fb1112 0x1ace72186688d3b 0x76c48382c90562 0x189474d864d0d3a) (w 0x1fec4448863111e 0xb2626b8e890cc2 0x4aa34ec6611911 0x218c3638a7b017a)) (q (w 0x65c0c881790ff6 0x39e416481dd0d3a 0xbe417e82fb0fae 0x22244a886610d4e) (w 0x208441c884f0ff6 0x224c44382a91caa 0x4ae22b8e50817b 0x2782164c68302cd)))))))) (q (q (q (q (q (q (q (w 0x754359469d89fa 0x218c53d82c903b6 0x21d404487fb1112 0x1ace13d8e5e8d4f) (w 0x31d409781910d4d 0x222c4a0868b0d62 0x27ec363475184f6 0x9ec35982fb0ea2)) (q (w 0x1a7455246b39072 0x26b444689790a62 0x279435b818f0332 0x9ec257812f12d6) (w 0x198c3db83211122 0x1a9a34ec8390d66 0x20e413d888b1282 0xb0c3db8325025e))) (q (q (w 0x20e4427869d058a 0x221c1548e551042 0x250c27a40bd817a 0x1a763558c748553) (w 0x1a9e107821b0b11 0x17442e985af16f1 0x1aae20c8d1e8b5f 0x319415f45af8b5e)) (q (w 0x98c13087fc8d67 0x1d4603a80b48d6f 0x31c415c8d451a05 0x13fc72647fb8356) (w 0x342414d8d0a920f 0x25e66a28d0492cf 0x2c724f0c4ff0bc5 0xbe43284b799692)))) (q (q (q (w 0x8c3354c65898e 0x15841c6861c9913 0x340e0c18b910bf2 0x167a500c41f1401) (w 0x63c6a44b319662 0x347e29e88f69a0b 0x1882597ca01165d 0x15da726c5550962)) (q (w 0x13fc728ca6b13f2 0x397e0ce8d489cab 0xafa73cc55d0685 0xe6c4fb4e8981d2) (w 0x3a6e03183ac93ef 0x224a74eca2709e9 0x3a7e44a82ff0ee2 0x103c27b84c7109e))) (q (q (w 0x289a750c88709ca 0x103c27b8ea11816 0x221c44584e5124e 0x73c3fd85629817) (w 0x3a8612f85d30172 0x175c29d8d931655 0x24422ebc8931116 0x175c44781dd0d6a)) (q (w 0x1dc75088210112 0x12bc2538921095a 0x197405e888b0912 0x302c43a889505fe) (w 0x1edc3eb884f025e 0x175e44387950842 0x1ad65a4858d14e9 0xd0c0218d610d6e))))) (q (q (q (q (w 0x13ec26384d109aa 0x1e543db84210bae 0x1974443888b0fae 0x175e427889505fe) (w 0x3a844478e8b1041 0x268c49080770b46 0x2f4427888b095e 0x221c21085d10b1a)) (q (w 0x135435a83429657 0x2cac27d84c709a2 0x1f5c3ca87b70842 0x3974272812f10ea) (w 0x197417f85d7048e 0x221c427888b112a 0x17440e68e6a8baf 0x24842d585cd0c9e))) (q (q (w 0x1edc26b842109f6 0x397432a87d70f2a 0x175e443888b0bae 0x8e415d81150161) (w 0x37c0ae8981052e 0x33c49646b5968a 0x45c04582bb1c92 0x2e405a803b022a)) (q (w 0x13ec49080770d6a 0x2b46b046b59116 0x34040aa4b2b968a 0x47409180a30152) (w 0x13bc67f80e11656 0x1f5c05e888b0d6a 0x221c72e87b70f2a 0x1a9c06f83169657)))) (q (q (q (w 0x17c031815502b2 0x572605cddd0136 0x285c0588217022e 0x17c7244c0b9816) (w 0xec08a81170136 0x1dc60580b9016a 0xb22605c4fb1242 0x33fc070811d01d2)) (q (w 0x3a344478c0b09de 0x222c59588210112 0x225417f8663017a 0x21d4427812f0caa) (w 0x1f5c2eb889109ca 0x221c72e87b70f2a 0x2c403186a69657 0x1ff4447892d0172))) (q (q (w 0x163c06b814d01fe 0x1d2c09181210abe 0x225417f8e9f0c42 0x175c4488655109e) (w 0x10c6b084ed098e 0x222c26a84d10686 0x1edc59584eb0f2a 0x2f44438e5d0fae)) (q (w 0x34060a681229817 0x10c60582470172 0x13b426884d50686 0x1e543db8b2b09d6) (w 0x221c4458e5d0fae 0x2f1e4458bc69657 0x1cd4499858d18c5 0x774488839b0d36)))))) (q (q (q (q (q (w 0x20840448bc7111e 0x13ec35a84ad094e 0x213c43a8887017a 0x1a6e3db87950fae) (w 0x1040548e6b02b9 0x13bc67f80e10246 0x94434d47359116 0x13ec35a84af1042)) (q (w 0x1f5c3ca87b70e6a 0x397432a84e5025e 0x224444380bd109e 0x1f5a05ecb2b0bae) (w 0x221c59580bd09ae 0x175e21a89cc817b 0x2d9a34dc4350bc1 0x4dc6e346b583e6))) (q (q (w 0x213e2a98e1a8e6b 0x2cae10f821505e5 0x21125b3c4cb0da5 0x11c25e3cc270ab6) (w 0x9aa605c32b065e 0x1fc0c782290486 0x1afc1824c63848e 0x1afe2448bf4860b)) (q (w 0x47a6c9c09513e9 0x9444634e498082 0x37260fa8dc89cd7 0x341a745c55f0c41) (w 0x912746c21f042e 0x6e42f04e9f812e 0x1dec37b89ad08da 0x245c0084ea1920a)))) (q (q (q (w 0x258632a89609d47 0x227a752c45d1bc9 0x98c2e94ea78cb6 0x902754c4130ab6) (w 0x3ab60f48eab84ae 0x90a757c9d70f5d 0x380a758c25b033a 0x1d4c34d4e038022)) (q (w 0x3aca75aca6b1d67 0x1bcc5fa4eb38bca 0x3ae62448d8e9d6f 0x3aee00980110271) (w 0x2afc177896102e5 0x3afe2d685d09d7b 0x3b0618683091a49 0x2b52761c1991299))) (q (q (w 0x1b5c1ab4ec5838a 0x98413188128daf 0x23142d088c09d8f 0x19541868da89d93) (w 0x6641a688e89b53 0xbbc4b081fe9d97 0x98c2e74ecd8caa 0x380c2c24ecf8ab6)) (q (w 0x368a768c6551b5a 0x3b3a769c655061a 0xb1c3c64ecf9ce6 0x154c54f4ed58f46) (w 0x3b660b882b89daf 0x388a76dc00d0022 0x2e5a711c99f01fe 0x9442e24edd8caa))))) (q (q (q (q (w 0x39a770c6751dbf 0x263a073c0c508c2 0x19545954ee388c2 0x3b96332873e9657) (w 0x2cfe32a8307167d 0x226473985ad1a49 0x174420c84de9ce7 0x380c75d82f689bf)) (q (w 0x117426f4ebb8caa 0x195453685ad1da6 0x266415f44df84c2 0x26bc085499984c6) (w 0x76c4e049af92d6 0x3b9e137871494db 0x368a774c1dd14f5 0x7744134da38626))) (q (q (w 0x39cc5dd8d249dd7 0x16ac14b864a9ddb 0x23547228b85152a 0x3b3c2098eed0bf2) (w 0xbec2234eef8caa 0x6640c88e6705b2 0x21943ff88971076 0xafa778c60703aa)) (q (w 0x3bc60c78ef10206 0x1b22779c26f1b3d 0x2ec41794ef58252 0xbbc6d48e029763) (w 0x9843a84da98caa 0x18741e88b848ea3 0xc1c59f815702a6 0x1dc05843d181be)))) (q (q (q (w 0x2a745c28407167f 0x101c0584ef78082 0x388c0908075170a 0x2444cf803b01fe) (w 0x3be60f782f29c47 0x3fc04881af1995 0x19545d14ccb8076 0x370e09b8dc29747)) (q (w 0x365a77dc07502b1 0x7c42c24d978012 0x37ea77ec6551656 0x3aea77fc0111b5e) (w 0x84c0a94ebb9026 0x3c0632a830b05e6 0x3be632a830b1df1 0x384e00680131c25))) (q (q (w 0x1044d981cd0f11 0x3c0e4cf81ef0022 0x4fa782cee30245 0x1d42783c0090016) (w 0x2cfc6b24f098826 0x187259fc17f0076 0x35945c280431ab6 0x2c661308b189ab7)) (q (w 0x19326b2c12f1065 0x17e41888d5b09b6 0x1dc0aa4d5b8caa 0xd0c5c28acc9e17) (w 0x3bea786c40d080e 0x31446944efb8626 0x17c5464f0f87aa 0x34a6783813f1a52))))))) (q (q (q (q (q (q (w 0x2e2484c0cf1211 0x204c54a4f118086 0x3c4e4cf8e4d0abe 0x46278ac0e102a9) (w 0xadc0904f1781be 0xd0c7268391152a 0x2e14310861d0bee 0x136c6484f19933e)) (q (w 0x352278dc3130caa 0x61c0c08f1b1e32 0x18747898bb89e33 0x267c5c288d50c42) (w 0x18840e48d489773 0x4400681709e27 0x3c764cf8f131a92 0x31f276dc8131db5))) (q (q (w 0x5ec03981550226 0x267c78e8edb14de 0x71c08c4c7d89b6 0x35c07d8013057e) (w 0xa478b4c7d98fa 0x3fc53782bf001a 0x3b660ba8ed89e3b 0x31f278fc1c7057d)) (q (w 0xdcc1ac4c7d933e 0xabc4dc823286b3 0x3c862a985d29373 0x137e32a8e6d09bd) (w 0x8ca07cc67d01f1 0x5a4119467d8d3e 0x37c08e4e6d82d6 0x3b3c2098eec9e47)))) (q (q (q (w 0xbca792c8991ab6 0x258409b82831e06 0x268432a8e231002 0x285a793c2f90fb2) (w 0x200409b8ef900da 0x32794c9a11c46 0xfe459f80b7041e 0x14ec2a7889f0b8a)) (q (w 0xec1b38ef70a6e 0x4d40b9889b0122 0xbbc4b0818f0332 0x1d2413782b305e2) (w 0x1a2c33d86c70d62 0x2cfe44c865501ea 0x1b47778f0d142d 0x3c9c04681371df2))) (q (q (w 0x20ec71189a11002 0xc7418f87d9167e 0xbe427487970642 0x2284443889904d6) (w 0xdd426484908643 0x10dc65584710982 0x59c07a86fd06fa 0x1a4c5728197183a)) (q (w 0x166c2c781790cd2 0x1afc3a5469381ea 0xca416282c30d26 0x1bdc33b80f504a2) (w 0x1a8436289050e12 0x49459546938d16 0x98403f85d102ce 0x187237ec4131e12))))) (q (q (q (q (w 0x1bf469280271d72 0x225c349889f1d52 0x3d416788650ffe 0x13a448286f70cee) (w 0x1a4e443826b1142 0xa9c17781d31909 0x10d41948ea104de 0x24d4792889f04a2)) (q (w 0x1a2c36286931146 0xb3c135865509d2 0x1e5c44380f51142 0x3c9427442a78fb2) (w 0xa9c49b8663113e 0x1e5c19088a11076 0x3c0c03542a78fb2 0x3aa479483e51e1a))) (q (q (w 0x3be403683d11a4a 0x388c400808d026e 0xa9c27489a11132 0xa9e45087970fb2) (w 0x38ba190c263109d 0x19545b488010512 0x1a4e32a8ebc87a3 0x2c7c131855d1c35)) (q (w 0x228c6d3864d1a4a 0x9bc2f085e50bce 0x19544d084350d26 0x1d2e44386071132) (w 0x38cc2e0820d0609 0xfc42bf8ecc909f 0x213c44f84130dfa 0xd9c29c85370a76)))) (q (q (q (w 0x4d40b3880100fe 0x258417882ef024a 0x195417c831f0522 0x198416787ff112e) (w 0xd9e13787d90f2e 0x3074692828f1841 0x227c0b386fd0642 0xd9c19482510452)) (q (w 0x65c0cc81911136 0x1d243b18e21031e 0x1b1c33b86c50d62 0x13a4482868b0cf6) (w 0x21943ff889704d6 0x3d43ec87970cc2 0x181c4ac88871076 0x37544514229854e))) (q (q (w 0x1844719858d0bca 0x181c44d88d71a1a 0x4d4400436785f2 0x333c238457f826e) (w 0x8bc21a818f02c6 0xbcc0e98501045a 0x195466583d10afe 0x60c1418a9487a3)) (q (w 0xd9c44f874b0dfb 0xbe418e831f07a2 0x1a2c35089050dee 0x26b433d87630e92) (w 0x8a43ec87970ef6 0x221c153866104d6 0x213e2f388a286cf 0x10d42c685e113a6)))))) (q (q (q (q (q (w 0x226c37e826f1a1a 0x181c32a83d10d26 0x1a2c35089050dee 0x1dec4d6867b0e92) (w 0xf464d0888704d6 0x132437ecc190b89 0x179c3b883f90c6e 0x2004046806d0162)) (q (w 0xc1c6928f1d0082 0x26841e889350616 0x1ffc12883290596 0x1b14167889910ca) (w 0x19ec3b687490d16 0x198413587d90f2e 0x1d2c141869287a3 0x23405b46939342))) (q (q (w 0x3c7402082631002 0x1a4c18583071a4a 0xf4444f84131342 0x22643bd89ad06ce) (w 0x1f643cb82a70cc2 0xc7c5d842298452 0x13a2153c65505f2 0x9c69242298452)) (q (w 0xf462d0889c86cf 0xaca349c9bf0569 0x399c0b3837d17a6 0x1ac40ea827904e2) (w 0x1a2c41387150cee 0x9ac17f865d120a 0x4bc43287ff112e 0x9ec75042719076)))) (q (q (q (w 0x3c9444f8663086a 0xbf44e0427981ea 0x2047338191104e 0x1ac40b38e21010a) (w 0x241434586c70cee 0x228c13c897f12b2 0x20ec07a879704e2 0x21943ff889704d6)) (q (w 0x8a4428812f110e 0x31440d28d2884e3 0xf4c6a48d2518fa 0x193432780270796) (w 0x3c645dc833709b6 0x44c0ae42798caa 0x18ec2f284c70c3a 0xeac2c4858d0c6e))) (q (q (w 0xaec07d880100da 0x9bc3b6889d157e 0x1c5433d81d303ba 0x19741358655104e) (w 0x132c1d1474b85fe 0xdf421b84c50982 0x5e40c786df0462 0x2dcc41182cb0572)) (q (w 0x7540ee81db04a2 0xbfc38a826f104e 0x1b144828709025e 0x1b7e32e868b0d42) (w 0xfc4021852d06dd 0x1b41d580b10b16 0x3ec0b3880100fe 0x2afc15c82bb01d2))))) (q (q (q (q (w 0x227c20988238caa 0x9bc33b889d0dbe 0x1c5448281d303ba 0xbfc3a588a1104e) (w 0x1ffc44b826b0cba 0x4bc1eb888710ca 0x32145fd82dc8dbf 0x13023a5c68b0cf2)) (q (w 0x195421a85e113da 0x2c72260c88705a2 0x19541fc840d18d6 0x26fe03680b0881b) (w 0x208a4e0c1dd0e95 0x1d2c0e984c11dce 0x26b448287090cee 0x10344e0889d0ef6))) (q (q (w 0x94444c867b0e92 0x209a206c12f0f2e 0x13060ee89c1063e 0x98c32580271da1) (w 0x22745de8e990b42 0x103444f84130982 0x1b7c451827912fe 0x9ac32a82710f2e)) (q (w 0x8a4428812f1132 0x9e6331889e804f 0x1f62013c0270fb1 0x16dc2c4427184e2) (w 0xf942098407134a 0x774137889d1046 0x209c38a867703a6 0x4bc32a8937120a)))) (q (q (q (w 0x234400440d85f2 0x1dc50b89090983 0x3bbc7868f1d18fa 0x103418983111772) (w 0x1b7e428889904d6 0x320c44f858d1a1d 0x6941f284131136 0xc4469282b91046)) (q (w 0x9bc44e840d0626 0x19dc3a481d303ba 0x241433d88270e2a 0x9ac36f897f1142) (w 0x9c138879705f2 0x1f641148851025e 0x242c0b3402789d2 0x8a648286770e2a))) (q (q (w 0xe741ee835907c1 0x1b6c138c1671c86 0xa9c56b8669024a 0xa9e04483010606) (w 0x307431b859b02f1 0x153c0b385e5113e 0xb0c15589250c3a 0xa9c194895918ba)) (q (w 0x1db411881970322 0x19dc37586c50d42 0x225c482868b0cf6 0x228c23288650ffe) (w 0x24dc0448ec31136 0x9c27388771076 0x163457d42a784d6 0xfe452d85d11136)))))))))) (q (q (q (q (w 0x24143758e0d07ba 0xc0643b865313de 0xd9a1acc6551371 0x153c54e8aa51632) (w 0x34940a18e4886cf 0x74c185830705ee 0x8cc1ac80e904de 0x226c0cc82b3055e)) (q (w 0x128c180889d06ce 0x1a2c35886a10caa 0x2382180c26b09ce 0x46c65783678832) (w 0x34940a381430082 0x74c185830705ee 0x8cc1ac826f01d2 0x226432a89130566))) (q (q (w 0x1f6427388770112 0xf8427e8cce828f 0xd6643b8e0d0aee 0x1d40f885a50445) (w 0x1b6460e827087cb 0x9c60448c211836 0x66413885f30eed 0xc044508147032e)) (q (w 0x1db418f83230fb2 0x1bac35086b10ec6 0x2414345867b0cee 0x91c128889f0f2e) (w 0x225c49b88a3054e 0x22423288650ffe 0x9ac01384e710ee 0x295c58e42719076)))) (q (q (q (w 0x8146db8304854f 0x4940b382ab0652 0x6441798c5705de 0x1a84117823103a6) (w 0x241434586770d8a 0x2243ff88970caa 0x20ec42884e710ee 0x2c7a155c7d9126a)) (q (w 0x3b3c3278eed083e 0x198c6ad889f1ce6 0x1f6449a82ab12fe 0x18b444c86550f2e) (w 0x3b0426f8d248557 0xc0644c8ecf11aa 0x226c597835907a1 0x63c0cc8227126a))) (q (w 0x1ac44f781470fb2 0x1a2c32986eb0d42 0x25fc4508959120a 0x1e5c4be88e10602) (w 0xaac1238251113e 0x195441d82710c5a 0x139c43b80891132 0x51e428826b004e)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14499438098204019736582),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,80274013634694),(19,1008928926440210585),(31,7969898747490334834823),(94,14362820694),(97,7969948301930045579400),(109,64383048328715367900954771),(115,1103480875222524053),(124,14462634693044599930886),(133,1666395639640449079),(134,136903627759817),(147,14351864159359312551942),(149,8892357585753643548848),(157,12483526811),(158,1026944424327389391),(163,8265145747806019067962),(184,91819019944070),(185,94018043199622),(186,98416089710726),(187,124804368777350),(188,14905419600110310195234),(189,92918531571846),(190,95117554827398),(191,99515601338502),(198,194620672491619),(202,13208413748962376736809),(205,10846928735012546469894),(207,792729753027223687),(216,8523413684433464967302),(217,1035923583082487942),(218,1035927981128999046),(219,1035927981531652230),(220,16711065689),(223,34714767393885933500583382057903757640672481845282),(241,10994520702001000833034),(242,10994736874783114616842),(243,10994736881380184383498),(253,837765199746654346),(254,1053944579064430763),(255,1053937981860438154),(256,1053944578930204810),(260,8265100726655300206736),(276,6752084824719307784206),(295,13577348635934796931113),(308,131953275027600),(309,1425454),(316,16107962497),(320,11289668611578937106450),(322,102266863665299),(325,100067639189650),(326,102266662445202),(339,626473226450031993085559799974),(340,9335079445722031653064),(350,1540287703315832911),(356,70370489188366),(361,576517383058546767),(362,916185040805901156987932467227),(386,307039355139028688265558687778),(396,1135011021960126620),(400,1085494517682217105),(410,14794739153262386675778),(426,12027664488512367419398),(427,12027736546106405347334),(435,72846193324478349997973649),(446,14942159963120948363279),(465,12175328513094859710474),(479,941344690694856838),(498,596758130264273693579135918225),(503,7933036814230610911367),(530,127558851780679),(532,1080987070167130256),(534,247614305056154502556540813318),(540,188022327394323),(547,503638508511075218679651362702857299361826),(591,14020088512500718198876),(604,5030592245946530158944270576828599),(608,8265073670418825601158),(624,9298172445126060310684),(640,1917155),(641,1884387),(642,136355079839911),(661,128106460790951),(672,2454431560583041301546289728946210),(673,999913480377688079),(676,16711983320),(677,2434149150677748454006948261855266),(678,891425031574052344718489354278),(688,1080992019110232232),(689,1117020816129196200),(690,1117024664621220008),(692,8458680984928624074351454672617554),(702,130305752514731),(703,1008909131405549702),(718,13429734148749316948012),(719,13429788193594314162220),(727,75264524628591469214933137),(729,1080994218401956012),(730,76171219020335037466517712),(731,1135039063399170220),(747,1666400589724704818),(762,9187564041575570153625),(767,138555110105300),(768,138555110105268),(769,136355885252788),(770,138554908508340),(796,100953940049923780578500622),(803,16443482301),(809,3473536),(818,14351864145614343323654),(819,69521425946094037854437510),(820,14315123789751604543522),(821,14942159955973048975366),(822,15089733908562725388294),(823,15089887040847405711394),(824,229255959691314),(825,3449143),(826,3481969),(827,3514655),(828,3547451),(829,3383424),(830,576486593645559822),(831,2810143),(832,136905573982361),(833,2351232),(834,2150183021712667094620374800023562),(835,14794739135668052885538),(836,14499591248083033849922),(837,3539072),(838,8228094636420488282251),(839,3285287),(840,76473450479742294387597524),(841,16624574905800796888285198),(844,2711851),(845,203417436479538),(846,17833722122376406735568910),(847,2482304),(848,3547439),(851,1126029113016328365),(853,1085492868750647441),(854,19940691831599649017217128282678812719),(856,3547447),(857,11142657661718971670542),(858,9224218816400803995787),(859,8892294512816187121750),(860,32644945066126123295170586),(862,13208332681418425950255),(863,188031051685910),(864,1035908187906162790),(866,3547457),(867,576491542320398358),(868,2028448957264014187361744988487686),(869,3187043),(870,14647165200672710262850),(871,3187015),(872,14942313105852063088706),(873,15052993570294320398402),(874,3252579),(875,14462706763836066160646),(878,262473514573395310948597170186),(880,918845935957803149),(881,76171219020334487710736585),(884,3481935),(885,3514703),(887,30226244908204568443682882),(889,3449175),(891,3514711),(894,4103511361873140064044612982703355929691553826),(896,127558852821063),(897,3416411),(900,3514715),(903,16779059415),(905,1080944184179867760),(906,576493741612089370),(907,138554908549300),(908,3285347),(909,3285353),(913,2941263),(914,3481959),(917,85771705991302),(918,1116972981198831736),(920,747786514375139103323181146126),(921,37783396483988588098945098),(922,619038935314314707081465405579),(924,3948044635120364765226),(930,1130538211745661084),(931,1053922586415644778),(934,1126029664449683595),(935,3948044635120364806186),(936,8892267487368790024334),(937,3416435),(938,35062833747485956266975279),(944,1441220604195176496),(946,3449209),(947,3449191),(948,76171551088751611135893706),(949,122408203798455938494070850),(951,576529479565672508),(952,68727597662268),(954,563012083009781840),(956,576529479565672540),(957,3440768),(958,70374918905882),(959,3039360),(960,999913480378728519),(964,138555177107636),(965,76473708734157127096631496),(981,98967590600856),(982,1117024664621359281),(997,4722758341122505392198),(998,9335079445722031587528),(1012,76171514195260714266558664),(1013,810743601982406702),(1015,819735405792378934),(1017,837749804301860922),(1020,927821796849270862),(1021,127005875372207),(1022,963869287847886934),(1024,123155101335686),(1027,12322906983028797079631),(1029,4612231017761558331496),(1031,1035923583082487945),(1033,1026919683100868776),(1035,1135006073687965820),(1037,8892393620597372199057),(1042,9335178535360200933549),(1043,576493741612023834),(1044,2535600817311215543840439949131810),(1045,931005871208383144263899054184),(1046,8191327264457341853834),(1047,8191327264457945694343),(1048,9224218816400803971211),(1063,138553498476661),(1125,6494033123002691993736),(1126,196819561537603),(1127,196819561537571),(1128,125359158403281),(1129,8634076139426289926282),(1130,139104932790453),(1131,1117019166458388585),(1132,8670969627573977489550),(1133,8191286726563405881489),(1134,63145348132532910933272062195906871378),(1135,15033909275),(1136,1026940026482163865),(1137,13872496542763753201752),(1138,126456320278555),(1139,576527280542253112),(1140,576519583088295974),(1141,3088512),(1142,74962256293719262832951494),(1143,972895730972352647),(1144,1026940026280878283),(1145,68916963049800271264268430),(1146,96218408665131),(1147,576522881690370096),(1148,1026937277300465809),(1149,3547423),(1150,1058448728514674830),(1151,11142297321521979711530),(1152,100617059246215),(1153,1126003273486385179),(1154,3506304),(1155,563012083009773610),(1156,100615717068947),(1158,100617260548135),(1159,68916963040788673358667911),(1160,11142315338119512449038),(1162,1085489020191482032),(1163,1103504516803109003),(1164,132506722082992),(1165,68916963067816319242608790),(1166,1139543212648366288),(1167,8523422700980246069390),(1168,1026944424662892697),(1169,1044962122311065775),(1170,136904768675993),(1171,132506252411087),(1172,188022327394326),(1173,1139513522008596634),(1174,963850593868234838),(1175,2744448),(1176,1085491220154351817),(1177,3416379),(1178,1008910230916923450),(1179,16913268865),(1180,9298276004824792498293),(1181,2535581007851665260734022372622370),(1182,1139536065151566031),(1183,1040449725382910154),(1184,1139536065151492249),(1185,1139536065151606984),(1186,1040432131049119914),(1187,3481903),(1188,139105000005852),(1189,623989487467996328087736451217),(1190,576487143736918030),(1191,26599578134329822517215302),(1192,1117010367546572857),(1193,1040432131183337622),(1194,16644964481),(1195,3416445),(1196,136354475720761),(1197,14315123807345938333762),(1198,139105000005820),(1199,16980361403),(1200,1004406083547447435),(1201,1058448728581857446),(1202,1062978718233223343),(1203,76171514195260715071594663),(1204,2213875031462281166870),(1205,1414163272303042586),(1206,16779059407),(1207,9335137994166656278737),(1208,3247018815225405685786),(1209,9335174030110500831448),(1210,190221686333466),(1211,136353804197974),(1212,100617126535334),(1213,136355549806721),(1214,1139543210634641553),(1215,16644833409),(1216,103916131229862),(1217,70374918864922),(1218,1044962120432017583),(1219,1040432130981970062),(1220,138548934582331),(1221,13208413754460270542886),(1222,128657893679203),(1223,116560246309013),(1224,842269899086766219),(1225,932347939015483531),(1226,8191327264458348347539),(1227,999917329071677587),(1228,8892267492867153510545),(1229,74962293209726508034556072),(1230,134702658117778),(1231,2040037),(1232,102816619372691),(1233,132505715417264),(1234,1126029113016426669),(1235,1135039063399211180),(1236,8523395675534191083655),(1237,1013431426757107798),(1238,3449203),(1239,4280036471257505914906),(1240,8634076139426088599690),(1241,792727552393306248),(1242,1711436585998450748),(1243,3039543),(1245,15200693644016407478328),(1246,1135037413930401964),(1247,7674552679528794251400),(1249,136123914015001899112730721856100543578118),(1250,2170465435547780508135207559380998),(1251,11142315338119445266446),(1252,1117021357562339383),(1253,8191291231260732743815),(1254,1666400589724663858),(1255,13651153631024446398519),(1256,1053944579265749130),(1258,1396148323836420118),(1259,136349642858551),(1260,1085492868750647503),(1261,1126029114626760843),(1262,1126029114626662539),(1263,1139543212648317098),(1264,1666390692912054322),(1265,1139548159443116093),(1266,18136064262251954405949466),(1267,1139543212648267957),(1268,1666385743700254775),(1269,136355885293748),(1271,3481963),(1272,1139548160517701813),(1273,103915594293390),(1274,96218677321870),(1275,13355929156954645553199),(1276,3416427),(1277,117659959230487),(1278,4280131072690821414986),(1279,4722848401019082522671),(1280,1085497268072161425),(1281,108208048433055081740124230),(1282,1135020363916157006),(1283,1085491220020134095),(1284,131951059410991),(1285,131953073455153),(1286,14020088508102268911676),(1287,12282150963),(1288,69521425950599287017750662),(1289,14228807815),(1290,13577366650333239574576),(1291,72543223806133316550246540),(1292,999917328870465671),(1293,1026942225639637192),(1294,1080963428250878096),(1295,74962293209726508034818248),(1296,134704738697353),(1297,1026944424662982860),(1298,968391031765778567),(1299,1121521666642092236),(1300,14832787602),(1301,1914056233065988110),(1302,1085491219147604166),(1303,1062978719843958971),(1304,8302034751048260427926),(1305,14228807835),(1306,1085492869623087313),(1307,14564352146),(1308,1130521717258764434),(1309,8191322725120096723079),(1310,123709958062285),(1311,9150598492536249622680),(1312,927841584031424563),(1313,123709958095049),(1314,1139548160517677269),(1315,1121530462131003561),(1316,954875282531164297),(1317,977398780709625990),(1318,100617461874835),(1319,68727597629496),(1320,123709958037712),(1321,576519582350196815),(1322,247613398214211335395356065798),(1323,127007620407462),(1324,13356005721448725102666),(1325,1121528813870252208),(1326,1126034609567867050),(1327,15369633904),(1328,999913480378343563),(1329,262466865186225991416331452422),(1330,1085494518957400233),(1331,1035925232752582790),(1332,576509136654090262),(1333,3408000),(1334,136123914096138966376609638435557791252486),(1335,100616656593031),(1336,689133216293068935),(1337,9224439519174247137453),(1338,576529479028670524),(1339,576509136654090295),(1340,1396163716999209010),(1341,576493191252230170),(1342,13577744960948678787176),(1343,999917878962176135),(1344,999913480378728583),(1345,1085491219147604103),(1346,76171182131347189529133243),(1347,576490992228941846),(1348,69521425955105635693084872),(1349,69521425946094587946287304),(1350,569519823360496332880223518854),(1351,136905574064343),(1352,12766687180663011598418),(1353,544999334170386520),(1354,1035928531555958952),(1355,136903694917843),(1356,13208413754460270772294),(1357,1067480117562171565),(1358,136904701575337),(1359,8560329705974331457736),(1360,9224435015574619922637),(1361,1040455772629491847),(1362,1121530463808970968),(1363,8191291231262276378759),(1364,172627285393450),(1365,71032878404550149388493005),(1366,1080992019110232231),(1367,1044962122311327951),(1368,7302553858654636807934968194465862),(1369,7627077366491404415415201427030088),(1370,73752592536779443454320793),(1371,9224435015574619799756),(1372,9335178537559157080276),(1373,1040450275608510671),(1374,1121528814205984976),(1375,12282380423),(1376,846763051944345693),(1377,1067476821510652109),(1378,4722929494952654798896),(1379,20106601897586841678289148997976522786),(1380,626472622171585122908373622984),(1381,8634076139976448901318),(1382,139104932790485),(1383,9298244509318241714379),(1384,69521425959608685430431946),(1385,76473782561672416254984396),(1386,8560329705972183711912),(1387,15089999657227509891106),(1388,16617114724944771795730637837180223498),(1389,164715443065075300034506961113725666656290),(1390,2842752),(1391,5132068675008003069529822743593160),(1392,1013431975707648145),(1393,145657470096019569166547312004427082432546),(1395,1085492869623152855),(1396,184175983083602),(1397,123709554401361),(1398,139104932831445),(1399,4722929496602325114972),(1400,569519521350406864456052703371),(1401,4746653366775841286068112920764616),(1402,579425459811504063240736440520),(1403,203421664575570),(1404,9335178535360469369037),(1406,792729753094414482),(1407,1666468765820928050),(1408,2028456387322359833842423351623686),(1409,247614305093061503154592694290),(1410,8633913996085943459883),(1411,13318846477486608433158),(1412,76473782548158868056817868),(1413,3984978661712146915407),(1414,7969817682696907849863),(1415,75566534713553545852207242),(1416,1666468766560223314),(1417,136905372786904),(1418,75264524642109967228846280),(1419,1067423488015138896),(1421,576493191654989846),(1422,76473782525637020488368316),(1423,1139536064882999453),(1424,1126003273485410331),(1425,3039579),(1426,8191322759208446902418),(1427,128457260727661745998151750),(1428,127005875159175),(1429,1067475719784079514),(1430,8892357587953002447060),(1432,2515296122368525333366585419956258),(1433,9335178537559157080281),(1434,190221015138363),(1435,190221350682683),(1436,576529479901216860),(1437,9224214310052397531275),(1438,999917878962192582),(1440,203424885801010),(1441,15772401851),(1442,7896017208799139078230),(1443,132506990485703),(1444,132506990485680),(1445,8191327264457341984921),(1446,1504253408134668358),(1447,190221686292539),(1448,7674768884196946591880),(1449,1630361895557636173),(1450,136904768463029),(1451,7674543672329405292680),(1452,8560081976655523029137),(1453,1504313881341321230),(1454,9150666051479267508390),(1455,103916064104594),(1456,9224214310052061986962),(1457,9335137990867584409801),(1458,1396214294534086678),(1459,123315045737121698873409602),(1460,1058449279075721355),(1461,100615717044371),(1462,100616455266439),(1463,1558304300445851707),(1464,1558304300781396027),(1465,11806479223655571611689),(1466,9335174022963071123656),(1467,1013427025824710702),(1468,626473226634521951820792168624),(1469,122060220801225),(1470,1040453574210543817),(1471,1121521666105204940),(1472,1121523315976560841),(1473,8560329705974532849870),(1474,1121521666105114777),(1475,136905372664009),(1476,8191286724913869758603),(1477,136904701575369),(1478,1135044009792274612),(1479,70428452388232082201436310),(1480,139104932921525),(1481,1139539913106481325),(1482,1139547609687875765),(1483,9224218816401273946282),(1484,2028384577127457100133599765872650),(1485,70376529608786),(1486,576524531159326802),(1487,1612416766616059942),(1488,108208048433055081739894822),(1489,8228090130622240235674),(1490,127008760782983),(1491,1126029664987168970),(1492,1139539913106366621),(1493,16980467934),(1494,136905372663977),(1495,972870438513459345),(1497,123709555343453),(1498,9187564044322335940742),(1499,112443752373287389384835154),(1501,1085497266528428177),(1502,1085496716772614289),(1503,1126034609567867034),(1504,846849518089030855946956030024),(1505,1288072928097067030),(1506,76473782579684065045807309),(1507,75264229273503114548084790),(1508,1139544862318485724),(1509,118761685901513),(1510,8191291231262544846987),(1511,15089945614031377539106),(1512,1026942225639629000),(1514,8670969628123867496587),(1515,13208332681419164295238),(1516,8670969628123868012742),(1517,623997044324487280414646984908),(1518,9335137998015148269772),(1519,1117015867454570701),(1520,900812295659192457),(1521,13355924648406880313355),(1522,1040455772629557383),(1523,1040449725315375251),(1524,74962256293719262833090758),(1525,441401147832811542),(1526,203426093482034),(1527,9335178537559492624589),(1528,100067437764751),(1529,626472622134709627167821955244),(1530,188022394642454),(1531,188022394642502),(1532,70730351779220016003121353),(1534,9335174022963675250896),(1535,626473226929705890196754301137),(1536,1013428126947156118),(1537,9335178535360066715853),(1538,3948067150919813955663),(1539,72846340947973834312122568),(1540,76473745654666871675953359),(1541,188022327369750),(1542,1121528813870399686),(1543,9187505493132019638479),(1544,626473226929692370600772370637),(1545,9335178535356912246957),(1546,9224430485583491883162),(1547,8412683685340961161351),(1548,2535600816102142132265419658395682),(1549,14315123789751940145186),(1551,1026944424931295389),(1553,8670969627573977735313),(1554,1126002723327918234),(1555,819754099772031030),(1556,1666400589724794962),(1557,9224214309502306197658),(1558,792729752825897095),(1559,127005875183751),(1560,1085463728873414798),(1561,1058449279075868826),(1562,1085463729074946190),(1563,8191286724913870004363),(1564,8486322025257252274310),(1565,9335178535359059763379),(1566,8633913992245169733770),(1567,1139540462862303419),(1568,75264524660127665212891353),(1569,1085463728604979342),(1570,1044962122311000233),(1571,9224430507025847632010),(1572,1013431976714690705),(1573,235851150450710),(1574,70374650470422),(1575,990894734506696851),(1576,990895282651816076),(1577,8744810635517526139046),(1578,1040428282691272873),(1579,1126003273486385299),(1580,1085497266528559277),(1581,66498447057536491931697290),(1582,1008925627972501561),(1583,96218677100583),(1584,128658364219558),(1585,3288653839),(1586,1139544861981777981),(1587,8892330556458291241158),(1588,136904768684149),(1590,98416425255046),(1591,68723436568618),(1592,127005875363990),(1593,564555066033151200969620537478),(1594,1396148323836420134),(1595,972863841443692691),(1596,1040455773166624934),(1597,69823804979453883109982342),(1599,69520097640890996886749318),(1600,9224218816401206624403),(1601,1062978720112394410),(1602,576487143736950822),(1603,125908511481958),(1604,122406358970898688860373002),(1605,6369444156507045711141828766867503),(1606,1035951071811723303),(1607,1121528813870399654),(1608,9335178522163913654445),(1609,76473745596118427655413967),(1610,76473081513331774044364999),(1611,128657693171850),(1612,1049465171377447046),(1613,103916332572838),(1614,1035947225669755014),(1615,139103993340111),(1616,1666395640982986802),(1617,1121528814205796553),(1618,1126029114627170474),(1619,113259361722383),(1620,12322888959833724805134),(1621,1540279456911474743),(1622,9224457533572756398253),(1623,1008920677552586888),(1624,138554572284028),(1625,4726370957172189611122971573862534),(1626,163425616307353245215308726278),(1627,837768498281513018),(1628,8412526042313250930856),(1629,56826413423925238221193362),(1630,842269349062525062),(1631,9224218816400871252138),(1632,9224218816400871252141),(1633,9335169523759611076788),(1634,824256600088977543),(1635,9298244509318241452204),(1636,1126002723126616218),(1637,8523328107792261324935),(1638,8523413693231168536710),(1640,76473782304935348033396906),(1641,9335178530411660140717),(1642,1139539913509036205),(1643,9224214306203972616334),(1644,8892375604000980631728),(1645,1130531065322496166),(1646,9335137998015349260457),(1647,1504261104783188038),(1648,1504261104783187982),(1649,1504311682250915854),(1650,8670987641421523443850),(1651,8191327264458281238674),(1652,56826413405907541311021203),(1653,7600878270131204579382),(1654,56826413423925238221193367),(1655,53199082445646305766228104),(1656,8191196638075767971982),(1657,76473561182725831608721580),(1658,995390085313699978),(1659,9224430507025579335855),(1660,127008962691278),(1661,76473782561672416254722220),(1662,1040455770549117063),(1663,1026944424327389329),(1664,8154433744421065433224),(1665,1139547611030405301),(1666,102266863779879),(1667,1121528814205984944),(1668,1121530463741853863),(1669,76171514195260715071602855),(1670,111225898316026438285582384),(1671,13577348635934797389871),(1672,7969898747490334834833),(1673,576519581544865806),(1674,96768768688143),(1675,1139547610761617589),(1676,231453774987314),(1677,72846193360510996046348500),(1678,1558304301116940314),(1679,4722911480553876881456),(1680,74962256293718159898493070),(1681,569519521424225368697598492872),(1682,123157383315624),(1683,1121523315976298665),(1685,1013423729169260689),(1686,69520909405732027682111622),(1687,5091464235976343886985853390094470),(1688,9335151509361906786461),(1689,1117024664621293736),(1690,1080994218401956011),(1691,1080981022584717456),(1692,594279229125681134249270952080),(1693,190221350682650),(1694,1135035757279961163),(1695,134702456807590),(1696,15200693639618629533776),(1697,70428415494743934782554318),(1698,96768768655499),(1699,16443400338),(1700,102266863780006),(1701,941344690761965702),(1702,626473225859542497153061650576),(1703,8892357587953002291353),(1704,1085491219280551951),(1705,1130507422601216166),(1706,128104850071694),(1707,9298280541963685331113),(1708,75564800543955386132258950),(1710,8412728729587934691532),(1711,900812294585450633),(1712,972877035851686024),(1713,927841582420713487),(1714,102266795638811),(1715,1121528814205788361),(1716,1085496714558021774),(1717,1612347497450889254),(1718,13208337187767973437478),(1719,96768767614991),(1720,1126029114828669134),(1721,137454725931214),(1722,69520097627382948394500263),(1723,16175112368),(1724,9298194954321929101383),(1725,103916131229846),(1726,569519521350402341061121892486),(1727,4503209977636267161068575451136026),(1728,9298276032309361516649),(1729,1040433780786364585),(1730,75566571647587284057178284),(1731,76171551088751611135492266),(1732,9150639029324163661929),(1733,1116991675178483832),(1734,71032878404550149320851595),(1735,1540354232225038358),(1736,1558304300445851674),(1737,932341341543014539),(1738,1630361895557521450),(1739,10470252679),(1740,85772310077578),(1741,1058442681200779430),(1742,1067447680156934282),(1743,118209782366361),(1744,8892389116999019921579),(1745,9335178533709792256157),(1746,203417436569687),(1747,76473782579687361432944813),(1748,5132036482219493700179240542421160),(1749,138555109974133),(1750,124806650757288),(1751,8412557571359201657000),(1752,68915413320611904489603206),(1753,138554908500148),(1754,1135039055613829232),(1756,9224286370945775779996),(1757,13208413754460539248710),(1758,623997044472088255702203302088),(1759,113643749955257346237980728),(1760,1058449279075877039),(1761,7896048723000072126550),(1762,1022417732472488078),(1763,619038935314314707081465405594),(1764,8670811983992216232071),(1765,109413689245831),(1766,8412557571358731862166),(1767,8412557571358731853959),(1768,124806852108455),(1769,1062974320186712239),(1770,1139544861982556347),(1771,1062978719843836074),(1772,68916963067816319242567830),(1773,1126002723126591549),(1774,12282093703),(1775,16711819465),(1776,75263934283242612441890950),(1777,9187491977930661314694),(1778,9298262511619103187123),(1779,824254950485901447),(1780,851276548451647627),(1781,846779546565165203),(1782,75566534713545298776735883),(1783,76171551088751611135533226),(1784,118209782366355),(1785,127005875388591),(1786,8523422685585472848022),(1787,69823804974949733793865862),(1788,4192710258614144095408718211193115768867061794),(1789,1139513522210095258),(1790,576504187979350030),(1791,1053941280395296874),(1792,100617059377302),(1793,1026919682631098536),(1794,927840490828922958),(1795,8486430115490425069607),(1796,100065759387671),(1797,75264524642109965081100456),(1798,123159127613515),(1799,66498447197157976588845200),(1800,12483526683),(1801,1026919682631073936),(1802,1035926881885814886),(1803,1035928531287474227),(1804,9150620988537844391975),(1805,1085495067438088337),(1806,28455182449),(1807,1504245711217672239),(1808,1396163716999208998),(1810,11437247068317056942099),(1811,1135039063398908045),(1812,968367938397724810),(1813,134705208270977),(1814,63145794043468081231188187460934246448),(1816,123159127121935),(1818,8523395675534191108231),(1819,10552546529732051984406),(1820,1058442681200525451),(1821,9224430507023834407051),(1822,1914089222441812010),(1823,932341891634380939),(1824,8523413693231168536719),(1826,136905574195431),(1827,136905574064281),(1828,7969754632302258978961),(1829,623997044324487282614945054891),(1830,136904701452441),(1831,123709555335313),(1832,576519582752784426),(1833,8389091383),(1834,576519583088328746),(1835,123709017530457),(1836,68917073752784910815568017),(1837,8412728729584041926801),(1838,14899920982),(1839,837770148085883049),(1840,130872714015359928065515563),(1841,1013431976446263389),(1842,8412728729588001833105),(1844,8412728726838752960665),(1845,1135039055814598703),(1846,166029410197518),(1847,132504641470601),(1848,65289890285394977235206278),(1849,76473745654671820014911641),(1850,224307486441571),(1851,1085491220020134033),(1852,8892380107599735521449),(1853,9187564041576979874012),(1854,8412728728488490205329),(1855,626472924550604970307626410129),(1856,1139543212648267893),(1857,8412728729588269785233),(1858,576493741612130330),(1859,13872496542763753201720),(1860,12282282007),(1861,136903694819497),(1862,1121528813870096557),(1863,75264044999740254462795933),(1864,9187505493132355174557),(1865,14942159969718018203654),(1866,67133518578305132504567109716080394274),(1867,11142099159290017587238),(1868,1139543212648169648),(1869,113263389532303),(1870,9187505493132355272908),(1871,932341341542989959),(1873,74055119171099181291208843),(1874,9298262516566905512115),(1875,131956428775549),(1876,1121528812259319953),(1877,788225053955334286),(1878,842269349196734606),(1879,136351656902713),(1880,824254950418817166),(1881,229264616775730),(1882,70376529518642),(1883,231453103939606),(1885,68916999808162835327156380),(1887,1139543210835968173),(1889,4722830383871055749134),(1890,70126220951324129169359015),(1891,8892357563211104788625),(1892,9335169524304802873450),(1893,38689574294818503111663663),(1895,76473745654666868521377937),(1897,9335137991417541386413),(1898,136351656837177),(1899,72846304045474638944862377),(1900,100615112966278),(1901,8412539555310954938514),(1902,8228094636420958159018),(1903,13577380161131920359471),(1904,15680308985534809243695),(1905,134702188167317),(1906,13466420430076284846086),(1908,4722848400468722704410),(1909,4722848401019082498074),(1910,5132066196709482446609673809502353),(1912,33800726919231759489527032036037117270157290692634),(1913,118209782161459),(1914,2028448957264014187361745592467462),(1916,8228090125123071459467),(1917,9335043388333347782801),(1918,8670987650767372263578),(1919,626466575550026989830371754123),(1920,8228090125123071459476),(1922,9039877472053953241224),(1923,12483518599),(1924,8892262983769162653838),(1925,8117490716677812420753),(1927,4787193422950786419182439983440012),(1928,7674750854955567030412),(1929,9187451428493732511913),(1930,8117526745474831425676),(1931,815237854485725320),(1933,1139533315029967005),(1935,100616656568457),(1936,1085494517749383337),(1937,972877035851686038)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2500204,get4 s2500204 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2500204 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x48415f80291769 0x198c2518925113e 0x344a113c10312fe 0x224359427187f2) (w 0xaae27388770d3e 0x51c113810304d6 0xd9c4cc4301804e 0x26a1acc103175e)) (q (w 0x2d45958025026e 0x9c403a85d10172 0x1f6418583e5113a 0x89c27388770112) (w 0x1e5c1ac8dcd048e 0x9ac1808251113e 0x51c44c80270206 0x3c3c0ac414790a2))) (q (q (w 0xc06742883a84e3 0x4bc45182ff126e 0xbfc1144359828e 0x139c43b80891146) (w 0x9c1ac826b025e 0x29b21acc147126e 0xd9e413871501e2 0xbf417d81db1385)) (q (w 0x8bc11880eb01e2 0x1b1435081670652 0x2564482868b0cee 0x20ec43287ff112e) (w 0x774778823081e3 0x29ec3508679135a 0x3c413d868b0ef6 0x4bc27388770112)))) (q (q (q (w 0x1a72078c83b0c5a 0xa9c55e41db864a 0x76c0c781991136 0x128c46a889f1ce6) (w 0x1954078897f0cc6 0x139c43b80891132 0xc4c3ec40f19076 0x227c5d68d2503b7)) (q (w 0x25fc33184a311aa 0x4bc07882f90602 0x89c08182aa81e3 0x9c0a3826b01e2) (w 0xc7c1b340f186b2 0x224482867702ce 0x89e1268249025e 0x3b3c7398b791dd9))) (q (q (w 0x93644c865511aa 0x21943ff8897044d 0x20ec18f8228844f 0x224126897f044e) (w 0x238409784e710ee 0x91c128889f12fa 0x20ea126c8990f2e 0x21dc04482270452)) (q (w 0xbe4135812f09ce 0xd64078824d064e 0x9e1358027028e 0x3212078c655188d) (w 0xd342934147831e 0x21fc2c78880844f 0x1f541838e048453 0x20dc1638882849b))))) (q (q (q (q (w 0x309c1638d8a854f 0xc0607081228557 0x4400680130e55 0xc4c1888cb6864b) (w 0xd66070811c864f 0x4c38943678952 0x178a1e8c011001a 0x137e13d840d886a)) (q (w 0x17ce123807f0169 0x55234ec1c7101d 0x322a10ec317043a 0x9ec4f2469f84f6) (w 0x1b6678f81208d67 0x2e6a36fc5e71735 0x1954669472b8bca 0x1dde0ee8aa88e97))) (q (q (w 0x2a42407c5ab1579 0xe842624823886a 0x83c701490b825a 0x35aa4bec1cd1227) (w 0x13fc6ca49998332 0x216c6df885c9373 0xcc08d49c190ae 0x274e044822e9387)) (q (w 0xafa4f2c0131db5 0x4bc41349ed838a 0x3c46b88e0294db 0x5c2548cdad0caa) (w 0xaec15c8abf01f6 0x2b9607a8b649553 0x258617889610271 0x384a1e8c8ad07a1)))) (q (q (q (w 0x8a44424afb8f36 0x56422f80e49633 0x16846c2445f82a6 0x2cfe4ee8d8c965f) (w 0x2d960c18d830a05 0x217a5bcc3c300d5 0x153c3c44bb1825e 0x2e261d58b88976b)) (q (w 0x321c5f48b7d11d9 0x360a5dcc51906c6 0xe345c64bd38306 0xa0c3c485610672) (w 0x2aec2298b3c971b 0xd8c242445386c6 0x2fee0fc858a97d3 0x3076008800d1b61))) (q (q (w 0x33ea4ddc67b1375 0x14f44dd4c139826 0x311e1b188f29843 0x170a526c0fb1499) (w 0xdc0d946fd8dfa 0x2a546ba8d4898d7 0x22fc6da8ca098fb 0x6940e685309917)) (q (w 0xc963ee83249943 0x333e3f089f70fa9 0x2bc05a838b0095 0x34a61108d9c8097) (w 0x389a1dfc025077d 0xa840734d5b8442 0x35c61528e0881cf 0xc9a6bac1371df1)))))) (q (q (q (q (q (w 0xcec3714327861e 0x360e3148dec8dc7 0x33a26cec5171d45 0x197c6864ce98196) (w 0xf9613083e49a1b 0x311a597c625165d 0x35dc4cd4c4789ce 0x152e285854a9337)) (q (w 0x2e626d3c1871b4d 0x14546d44b9982d6 0x2cc62868b309b53 0x3a3a229c4e708a5) (w 0x6242d74db189ca 0x342e4cf8d0a8b5f 0x2ee24b3c99f12cd 0x196437e4bb989ce))) (q (q (w 0x353e19d8d4e8dfb 0x3c4a1f2c30b07c9 0x196c5624db78306 0x4ae6bb812a958b) (w 0x8222d7c2610b5d 0x322c45c42098672 0x5d417b4c8b918a 0x382610a8e029bdb)) (q (w 0x2272709c20f03fd 0x1d4c2b44e238b1e 0x294425b45698e06 0x129c5964a5189f2) (w 0x2942717c4f51c4f 0x28fe51f84f917f2 0x361a5fccc0b10c5 0x5c46664c0b843e)))) (q (q (q (w 0x36b400680110026 0x390e14481749c67 0x9aa733c1ab16b9 0x39bc0244e738ff6) (w 0x3a3e04a8d8c9cdf 0x352e27c8d4b0245 0xfca750c1d305b5 0x60c72f4ea3846e)) (q (w 0x6fe49d81be9cbf 0x105c67f8a231461 0x3ae62f782809463 0x1dda75ec19d0571) (w 0x397c7334ec184de 0x37c61448df09d9b 0x38e2767c19d1a89 0x5cc6c34e398116))) (q (q (w 0x904109804a9b0f 0x8b6128822c8097 0x3bfa6c6c08d1b19 0x3b4631382f3061a) (w 0x3b4676881ef1dfd 0xbcc178828902e5 0x3b9e0d982be9db7 0x4625eac08d17a9)) (q (w 0xc440094eed81ae 0x10c58f8efb02ae 0xbda777c0d70082 0x3b6a778c1f50512) (w 0x162a77bc627061e 0x10c0584ef98c4a 0x3c0e0208eec9dff 0x56a786c3951a75))))) (q (q (q (q (w 0x5bc2f1415b88c2 0x1a45e64f0f82da 0x3c4e0458c30979b 0x37b24f0c43513c1) (w 0x37b63148ef103ea 0x3b3a564cac90685 0x8446d34ecf84ba 0x2cbe3128b2f13be)) (q (w 0x3bc619e84051591 0x8fa78cc1e105b5 0x3b6a78ec25d033a 0xa6c61d48319062) (w 0xe041c2811e9877 0x15745248392870b 0xfb64ec83ec9493 0x3c7e033805f0ccd))) (q (q (w 0xeb21c2c38506dd 0x10d45ce43e787ce 0x3c962098bd4973b 0x152251dc00b1475) (w 0x12645e54f278936 0x3ca66ef84269797 0x3cae28985150b99 0x288a796c38306d9)) (q (w 0x168c5114f2f874a 0x1264797893f143e 0x91c11f493f940e 0xd6e1ad89429e5f) (w 0x361a6decdbd0c39 0x241d74d8782fa 0x5c40bd8b5c9e63 0x361e0bb8d869e67)))) (q (q (q (w 0x2c405b821900f9 0x398e2448e629e6b 0x15d279bc54f1705 0x163c42c4f398b1e) (w 0x355e0e28d569e77 0xbda79ec1f31871 0x22b41a14f3f96be 0x197c32c88c69e83)) (q (w 0xc401684849e87 0x196432d88c49e8b 0x19f60cc867c9e8f 0xf0c35383c91229) (w 0x3d0e7a188c8922b 0x2962711ce23113d 0x107427c4f498736 0x3d3633088829e97))) (q (q (w 0x14440c2851315a9 0x35c07e811a95ab 0x3d4612883289e9f 0x3d4e441865f1101) (w 0x23227aac4991285 0x3d0a7abc65d0cc2 0xe6c3f04f439e8e 0x3d6625f87d51e8f)) (q (w 0x3d6e3ce81990f19 0x2bf2616c1ad1859 0x3d7609b813502e6 0x3d7e036807503fd) (w 0x5da7b0c49d09f1 0x8a42b94f63826a 0x14e27b2c88510fe 0x3d8a7b3c369035a))))))) (q (q (q (q (q (q (w 0x388c4514f63826e 0x4dc09a87f89c47 0x32c632e8cb09ed3 0x3dae22884571511) (w 0x23727b6cca7045d 0x211246ec70312ae 0x228a7b7c8b90332 0x1b543a04ea79d4e)) (q (w 0x3dc62ad85cc8dab 0x13e47b9c4210f09 0x3dde50288829eeb 0x18727bcce011b99) (w 0x7346a24d9d9b3a 0x36740ce86211ef7 0x5d401682449b3b 0x379a7bec289056e))) (q (q (w 0x37a43464de7805a 0x3dfe6088a269bd3 0x22527c0c24104d5 0x19744244f838cba) (w 0x3e1e32e87c69f0b 0x21fa7c4c65d1179 0x144451a4f8b869a 0x3e3e32e88b49f1b)) (q (w 0x22126e5c0371b95 0x2464b4f918cba 0x230a64bcd2f1516 0x19fc2384d2f8cba) (w 0x18642ac89428cff 0x10542e38ab69f27 0xe6c31c888e9f2b 0xd343ef463987ba)))) (q (q (q (w 0x2a5c2204f978faa 0x3e6624d8b12952f 0x28ea7cdc34d1251 0x189c6684a3b805a) (w 0x3e76036815499a3 0x153c3148d5719b5 0x203e20a880e9aaf 0x333269fcd3f0c39)) (q (w 0x379c7be80631ba6 0x3524107821b130e 0x6ac63887fb0572 0x4ae09584f88ff7) (w 0x20ba082c1051329 0xf7a417c4e7020e 0x3c08449958112 0x16b462c4dd38012))) (q (q (w 0x6942a98b5898b3 0x3e7e2fb8aa496b3 0x3e8655e821b14b5 0x152a5f4c4e717d1) (w 0x2344091454b8386 0x2ac0ae4fa382aa 0x3e9e09281669f4b 0xacc0bc80c11911)) (q (w 0x151c149846d08de 0x26ec47386f70d62 0x197c36389050d16 0x11be1e585888183) (w 0x5524dfc08d137d 0x2d5e089811516ae 0x2e2644cc2d1eb9 0x3d7603b8155022e))))) (q (q (q (q (w 0x13ea7d4c5a70b11 0xf041f34fab9242 0x18941d28fa887cf 0x3a7c04a81749f53) (w 0x3ebe38184c49f5b 0x178c591cb230989 0x342414f8d0a9f63 0x6a414481709f67)) (q (w 0x30527dac2bf0576 0x6ac29c4c158c52 0x3ee63138c569f6f 0x59a7ddc0371361) (w 0x140c7ca467f8cfe 0x195468385cf0ba2 0x234430e4f9589ca 0x3ef632a829f13e2))) (q (q (w 0x19543248b1f0fb1 0x227c65189371132 0x1e5a7dfc97f0cc6 0x17dc6928fc18b5e) (w 0x17342ad8fbf0bf2 0x198c44f893712fe 0x38ac7de864a9f7f 0x226449b897f0caa)) (q (w 0x9c3dc4fbd9f7e 0x156c2e7825d1f87 0x1e5a7e2c663113e 0x227c44c85f70d56) (w 0x25fc49b8fbf0cc6 0x3efc0ed864a9f7f 0x19547de8fc51a4a 0x186a7dec93712fe)))) (q (q (q (w 0x23546924fbf8ab6 0x1ee45c28bad1f8b 0x198c44f85ad0b56 0x3ef428a893712fe) (w 0x13ac2778f7e9f7b 0x26527bfc655175a 0x2c8c2f04fc7868a 0x2204448839b086a)) (q (w 0x204c5d485ad117e 0xbcc6d4812504de 0x179433184e509c6 0x193c4a48e090c9a) (w 0x2c8e7de84d70caa 0x9ac4228a9b1171 0x15c44fb810b09fe 0x1c1c38289ef135a))) (q (q (w 0x22fc1cd8435098a 0xf44440885b1752 0x193c2c6866309ca 0x135c32a864d0bca) (w 0x3ef42718b23017a 0x2c8c331885b025e 0x289c51a84fa8e0f 0x16ac2d68d8b0bee)) (q (w 0x193c4a486610e0e 0x3ef426b86550c9a 0x19544a48f7e8e0f 0x13fc76b88ba9537) (w 0x140430189fd0672 0xe6c44985e5086a 0x168454d8ec91106 0x198c33084e509c6)))))) (q (q (q (q (q (w 0x1954326864f0b1a 0x22e42ab8a9e9647 0xcdc1cd89fd09fe 0x16342d988bf0a02) (w 0x224421a88810302 0x289c7458f409b53 0x25542fb8da90b4e 0x19342f287071646)) (q (w 0x198c27284e30c9e 0x19547de84d71292 0x2c8e25787c28e0f 0x17944d788451b6e) (w 0x18726d4c85b025e 0xf444aa8da91646 0x3ef427180bd0cc6 0x9ac2e48cb89647))) (q (q (w 0x289c1cd86b90c32 0x13947df8e051bfe 0x3d44b44da98b1a 0x314c0c7819d108e) (w 0xe6c35c826b04ba 0x36a46c58ec91106 0x1ae62c684e5025e 0x1ae465b8f7f10b9)) (q (w 0x198c5e48af90c92 0x138c05e86551292 0x1ae67de86611646 0x156c2e684ef0c41) (w 0x26bc4f28c2692d3 0x25244b48327025e 0xc4c17c865509ae 0x1e8a4f2c6450bca)))) (q (q (q (w 0x19840e685d10842 0x35244d7884695f3 0x4bc57c85cf038a 0x19144f28d8b10ba) (w 0x2f459186b90bca 0x1c1c17c830f0626 0x3ef426b866109c6 0x15445c184fa8d73)) (q (w 0x14044fe84ff1176 0x159c1cd8343086a 0x23144418bef146a 0x17e42fe88931d92) (w 0xc442c6864d0bca 0x135c4a486b913e2 0x3ef427284e30caa 0x23022a8c6630cc2))) (q (q (w 0x19843f246b98736 0x2f45ca87fc8e0f 0x2be675d831493cb 0x2c8e32a894913e2) (w 0x13ac2a488d515f1 0x19144b44af99646 0x2c2c3ef49699f7e 0x1f8446a84891c8a)) (q (w 0x87c2d08645064a 0x3dcc62c4b238b1a 0x1f5c4b48b2315f2 0x1c1c27284e30faa) (w 0x250a4b4cfbd0aa2 0x257432784ed1946 0x190c7c94af98caa 0x2a6c1924b2389d6))))) (q (q (q (q (w 0x16b432a864d0bf2 0x2574591870715f2 0x25a43838af90caa 0x15443f185511f7a) (w 0x19743f345518cc6 0x1f1a4aec5510e0f 0x39dc3d24969895e 0x25744b48b87183e)) (q (w 0x3d5c33188c71f1e 0x154632e8fbd0aa2 0x3e1a4aec5011705 0x25a649b8f57095e) (w 0x188254dcee50b3d 0x24da591cf5712d2 0x314e6588969124e 0x217a651c3c30759))) (q (q (w 0x18a45fd4cb78cba 0x1c1c5c38c1e97f7 0x24dc7c7855109e6 0x1c1e7ab8cb112d2) (w 0x3a407a82bf1f09 0x14940c7843508e2 0x32a437386f30ece 0x14ec2a78f89069a)) (q (w 0x3e0c7ab807f1646 0x1c1c1fc8c531f22 0x154432b46e79962 0x1bc43a98afe9647) (w 0x3d5c07a827b08e2 0x35a465c4aff92d2 0x18742e585fb18fa 0x2eb431486211626)))) (q (q (q (w 0x440068c729b53 0x3e126b4cd6918e7 0x3e3c51a8aff1b52 0x32dc4b486e70e0e) (w 0x3e0c59184350c52 0x1b9e49b8f571962 0x1b9c1a68b131f11 0x3e447c189691eae)) (q (w 0x3e22373ccb118a6 0x32c41a2834d181a 0x314c7c88f831eae 0x10d45748cde95ff) (w 0x3e0c4b486190bca 0x13fc57f83f91f22 0x106c2808b151f12 0x1b9c6978c530e0e))) (q (q (w 0x2ba649b8f571962 0x148439386eb19bd 0xfe47c88ae90a76 0x2c547c484ff15fe) (w 0x314c383841b0a02 0x3d5c65886e71a5e 0x2c4c7b546e7926e 0x15442078a3515ce)) (q (w 0x24dc3738b871f1e 0x13e46588f5712d2 0x1b9e2a8893712d2 0x1b9c383c9730f2d) (w 0x2f2c4a149378aa2 0x25fc2078a071e56 0x24de49b89698dce 0x13cc1ad85511679)))))))) (q (q (q (q (q (q (q (w 0x25542a48279027a 0xd6e2a886e7126e 0x24de4aa8acd0dcd 0x226c44e86ad1075) (w 0x25a2356c89710ca 0x1b9c1ad8937159a 0xd6c24d879686b7 0x25a662c8264926f)) (q (w 0x62c0c281891a49 0x37541868d2492e7 0x3182574c6e71a2e 0x27ac32842398472) (w 0x8e4132818718b2 0x16ac2e885cd0aa6 0xd0c1b18c47127e 0x12647958ac91286))) (q (q (w 0x25fc4aa840f0926 0x8e6373835b126e 0x25fa1adc66110b9 0x7fa249c955124e) (w 0x83c5e683af1d46 0x24fe3318f40926f 0x172c4ec85f70c31 0x2f344af820095ff)) (q (w 0x2f2e10786e70aa2 0x1b9c207897315fd 0x188c2fb893e95ff 0x102420182371aaa) (w 0x2bfc13c826904da 0x124c373820f1796 0x100c566893e8c47 0x2f2e37382790812)))) (q (q (q (w 0x35f2576caed0dcd 0x7f41008009012a 0x311e2ad8ae883fb 0x188c6bb8aed13b1) (w 0x1942576c4931796 0x7f2629c5ad0422 0x3e7c5768c5312be 0x2f2c6bb89d90bee)) (q (w 0x124c11c86e70aa2 0xebc54541fd8c46 0x174c5e685ab0ab2 0x124a576ca5b0ba2) (w 0x10d44484bcb8c32 0x7c5834c538cc6 0x1bdc2938ab108e2 0x1d5c3ac83a10e4a))) (q (q (w 0x22e427f85dd0e72 0x203443788ab117e 0x179462986631122 0x5cc1b880bb1796) (w 0xd145408a8b1932 0x181c5e68acb075e 0x13cc26984c703a6 0x188c0fe8aed04f2)) (q (w 0x1b9c2a882390926 0x152464a8aca803f 0x9e427984d3003e 0x154431181fd15da) (w 0x7e24982390dce 0x9e400f8c9f0dcd 0xd0c55e8aaa8177 0x15445668d6713b2))))) (q (q (q (q (w 0x2ec2d082390926 0x3caa00fc01f0dce 0x2ec00f8d7715fe 0x103c4b9401f8926) (w 0x8fc13540bb9e56 0x1b9c2028b7483fb 0xdc624980bb0816 0x174c2d5855915e9)) (q (w 0x102e74c85d114b6 0x1882311ce2b0c31 0x316469247398b92 0x1d5e373864f13e2) (w 0xb141618b310ea9 0x31f435687ff1076 0x3494101825904d6 0x187442885e50bf2))) (q (q (w 0x227444d87570c4e 0xebc1d983c309e6 0x140c2ad8af113be 0x359c55e85cd1516) (w 0x16e41b8840b0e72 0x8e4373862d0aa2 0x7e00f84930c0e 0x13cc30e863f12d9)) (q (w 0x124c00f82790aa2 0xc3417942038dce 0x1b9c566849286e3 0x80c2048403127e) (w 0x9e200fc01f04f2 0x2302101c9550956 0x19846c544938cc2 0x15445b182028d5b)))) (q (q (q (w 0x9aa39cc01f0dce 0x9bc16e4755848a 0x25fc20787cc8eaf 0x2ec39c86e70aa2) (w 0x2a2c40783428f9b 0x3912407c40f094a 0x16ac1a18aab88b2 0x1f345458ab1957a)) (q (w 0x8e400f87390176 0x2762576c5510dce 0x2aae00f80bb1556 0x2bd62d68d310fb1) (w 0x7c22c87390dce 0x194418887d895ff 0x156c2e38b079a4a 0x2bfe57f86e70c36))) (q (q (w 0x2bb44ec845911a2 0x7c39c80bb101e 0x1f342a886e70472 0x100e201893e8f9b) (w 0xcfc5fe480f84f2 0x12944078aed927e 0x15443e6895504f2 0x1f3639c801f0dce)) (q (w 0x185c2ad89690ca1 0x10142d5840b0b9a 0x7c11c86e70aa2 0x25542528278880b) (w 0x1b9c1d28bdd127e 0x203e3e68739003e 0x103c4078ef115e5 0x15444bf89551162)))))) (q (q (q (q (q (w 0x1f3439c82390dce 0x15445fe49698cc2 0x198c52f89690dce 0x100e207840294bf) (w 0x1ce400f84a514be 0x116457f4a5f92d2 0x2f4413c896911e2 0x25cc39c801f0f9a)) (q (w 0x185c58348f194be 0x10142e6825904ba 0x2bc420583af078a 0x25cc5e8880f11e2) (w 0x15444b48a5f04f2 0x1ce400f82390dce 0x4bc4b844058f9a 0x2aac55848f1886a))) (q (q (w 0x1b9c4bf827912e6 0x25a62028739003e 0xc243568a651e7d 0x189c324864d0b5a) (w 0xd6a4b8c9550dce 0x14044b880bd11e2 0x19c20783f5068a 0x2554007806900c6)) (q (w 0x115c252880f075e 0x15441a0833d08b2 0xe5400f84890472 0x8e64b484050f9a) (w 0x13da1adc6630fc5 0x203e4b484058aa2 0x8e44b487390805 0x134c795893e8807)))) (q (q (q (w 0x100c40786e717a2 0x1ce43e689690472 0x198c3e1401f803e 0x104c20882788473) (w 0x12945764403803e 0x154420186e70406 0x2b2a101c27912aa 0x134c4a186190706)) (q (w 0x80c27985490c7e 0x1b9c312895504f2 0x80e2a884031646 0x18fc727861d12fd) (w 0xe0e59186e7003e 0x9846928e2b0c39 0x13cc4bf8ea90ba2 0x7c2a884030706))) (q (q (w 0x18f430e46638406 0xe0c279897f0cc6 0x15442018b230dce 0x102c2e48b908707) (w 0x16b42d58d2516fe 0xe0c05d85510806 0x7c4bf8ea90dce 0x3cc4568440b8406)) (q (w 0x18f65658b7f193a 0x148403f834511e5 0x1cdc35087670e62 0x27c1f946638e7a) (w 0x198c2bb839507aa 0xa5c54a863d067a 0x9ac32884ff03ba 0x14ec30b889b1a4a))))) (q (q (q (q (w 0x2af4123826104be 0x3aa420585d10b9a 0x7c4bf8851113a 0x2c8c37386250c4e) (w 0x80c05d85510806 0x154420184f70706 0x326425187a6803f 0xfb4540897f0a9e)) (q (w 0x2f444a18b1f0b9a 0x2d8c00f864108ae 0x2c8c10180bb0706 0x7e37385510806) (w 0x2c9c37a40bb90ee 0xd3458582bd0b1a 0x97c3cb420389fe 0x27e46ca81dd04d6))) (q (q (w 0x2ec13c85210e42 0x10ec262438389fe 0x1cfc3a186651d26 0x5ac0f081d90b3e) (w 0x1c8438489f91b2a 0x3ec21f6c39b0e4e 0x2a6a201c43b04fe 0x3472205c1e103b2)) (q (w 0x1c2431ec2db18ca 0x365439e873b0cf2 0xe6c31684030816 0x26b422685dc8cc7) (w 0x365421887370e9e 0x4c4332840b12b6 0xfb446786630266 0xe0c195834906a2)))) (q (q (q (w 0x16e4373862d0a1a 0xe0e27f80bb04f2 0x12ec5db844d13f9 0xfb62b88737135a) (w 0x4ce09981e10c79 0x12fa098c1310805 0x1b4c21884c507da 0x4cc098866d0ebe)) (q (w 0x148c29080230692 0x1d9c38488cd119e 0x1cf439b873b0cf2 0x14ec30b83830ae2) (w 0xecc2d585d10b9a 0x13fc101888716fe 0x9e424486e70c5a 0x225c4bf860712e6))) (q (q (w 0x226c44e80bb0736 0x30441e18ba68047 0x8c3128bdd0b42 0x25cc13c897f0dce) (w 0x3dc430b8ae88047 0x25fc37385a1123a 0x185c623413184f2 0x4ce13c897f0b9a)) (q (w 0x221c05d84891615 0x4cc2c685ab16fe 0x8c4288131113a 0x9e44bf86e71136) (w 0x2dfc4ae402392e6 0x153c55e891d0b56 0x25fc00f86e70046 0x226a011c97304f2))))))) (q (q (q (q (q (q (w 0x253c1a2834d181a 0x221c1fc8489086a 0x1aac1cd897f092a 0x8c20c8bdd113a) (w 0x2ec13c86e712e6 0x1e5c20c8bdd0a02 0x25cc01182790dce 0xf7439185228047)) (q (w 0x90411f807f031e 0x148c6b783dc8177 0x1cdc39d87670dd6 0x124a098c4ff1b2a) (w 0x4c2099c023144e 0x289c7a641318736 0x2ea0f0c023003e 0xe6c27f813103a6))) (q (q (w 0x198451388ba8177 0x2ec09941318046 0x7841fc86e70c4a 0x2ee01184151aee) (w 0x1b9c2a88a451659 0x1f121c1c02309e2 0x153c49083ed8cc2 0x14ec1c180bb0262)) (q (w 0x8c20a8d770b9e 0x253c1a681308177 0x140421a839b1706 0x288c0998627017a) (w 0x1ab40c589e713e2 0x122400f86e71e9a 0x8c20a84f107f2 0x37fc6028e148707)))) (q (q (q (w 0x289c28b8bc91e6e 0x2e444f28f8d1c0a 0x9741c1849b094a 0x1b9c05d85cb04b2) (w 0x13c41fc8489003e 0x289a05dc023082a 0x8c20a80bb0a2a 0x100e00f895c8707)) (q (w 0x100a205c00f18b5 0x1b9c2d08a230b8e 0x8c20a80bb0a2a 0x4c458589768807) (w 0x4cc1c18a230806 0x14542c685a103c2 0x105424486e70176 0x19843d140bb8046))) (q (q (w 0x4ce0118421094a 0x35da0f0ca350045 0xe0e0c2818904ca 0x2ec1c1813303c1) (w 0xfb205dc0230842 0x4ce01184a5094e 0x78605d84050045 0x81e106820705b5)) (q (w 0xd0c511838d1705 0x83426981e0841b 0x3cac0998023003e 0x25da0f0c6e70176) (w 0xcdc24c81310406 0x124c28081e11592 0x122437386251e56 0x3d3401181330176))))) (q (q (q (q (w 0x131c25f41e1803e 0x16343818b330407 0xaf458584350de2 0x288c09889770736) (w 0x3d3401184890dce 0x1ab2098c493003e 0xaf60c581850312 0x8321c1c4d317dd)) (q (w 0xe0c5ee81310a02 0x7c37381e1057a 0x2ff200fc0230266 0x1b9c2a8801f1e56) (w 0x8e200fc0bb0046 0x7c0118955095e 0x8e47e826a803f 0x9e42a8801f09e9))) (q (q (w 0x2ec26b835a8177 0x186205dc6e704f2 0xaa2098caa51a86 0x348c21f41339262) (w 0x836026866483c3 0x4ca11cc44308c5 0x1b9c2a8897f057a 0x11c213cc0bb003e)) (q (w 0x4ca154c4c502ca 0x154427c84210f36 0xaf605d801f0dce 0x9e405d801f1759) (w 0x16b413085ce86b7 0x7c37386231a4a 0x1e5c1ad82790176 0x17dc2d74383857a)))) (q (q (q (w 0x3f141f6c5ad1a62 0x1e5c3ec83830ab2 0x2ec00f86e7057a 0x28d200fc35b04f2) (w 0x16ac5ba40bb8a92 0x9e631085591e56 0x148c0cc8ed9178d 0x7c3f5877b0ece)) (q (w 0x3400880130a76 0x97c00a42bd89fe 0x38544ef8747057a 0x4c008800d1c06) (w 0x156c79585b91b5a 0xaf613c85d10c42 0xe9c1ea89430f2d 0x98430e85f70686))) (q (q (w 0xaf40be85d10432 0x3cac310855904f2 0x299c7dc8d4886b7 0x3b0c41943838ba2) (w 0x1c1a201c73110ae 0x174415e82610caa 0xf0c696440584f2 0x192c32785f70686)) (q (w 0x251c201807f080a 0x1564795801f0ca6 0xd6c1c1826b048e 0x140c4ef82590c42) (w 0x174415e820f18b2 0xd6c1c18cd104f2 0x31642e88259041e 0x2a021adc279057a)))))) (q (q (q (q (q (w 0x250c1a183c31f86 0x3cac325864f0bee 0x325c50387968707 0x18842ac83830caa) (w 0x140c4ef825904c2 0xd6c47785d1041e 0x235413c82bd18b2 0x10d45cd42799626)) (q (w 0x9e42a48c08857b 0x160c1e08ab684f3 0xe0e12c8cc086b7 0x1dec4d68e170bbd) (w 0x2454108864e8787 0x148a201c5ad13be 0x13fc3bd87671a0a 0xc341c183c2880b))) (q (q (w 0x100c43f84ff080a 0x188429d85590686 0x2354702887d10f6 0x140c2fb85e5175a) (w 0x9e400f8b130c3a 0x18fc68d88768787 0x18742fb83c30caa 0x21d21e1c27910f6)) (q (w 0x137c2f2842b0262 0x1dec4d685df0bc6 0x213443f827b09fe 0x21f432a86270c4a) (w 0x21d438788768263 0x20dc589801f0262 0x2e6c21a82790786 0x13fc30e801f0bca)))) (q (q (q (w 0x100e589827910fa 0x160c0348ca31791 0xf0c41b81310b42 0x21fc4ef801f1626) (w 0x21da202c2790806 0x844702855b0d22 0x17e42fb8ca30c9e 0x277c2c18069080a)) (q (w 0xf0c41b813110f6 0x21fc2d0801f1626 0x2c4c28182790806 0x163455b82288263) (w 0x2b342e18503110a 0x347c32988830cea 0xaf213cc88110fa 0x3dda1e1c6190bca))) (q (q (w 0x10d45cd85e50c92 0x19d42e1858d0807 0x2a7c27e83c30ca6 0x13b41fc865504f2) (w 0x138c43a888109de 0x21ec67f8417083a 0x14ec47b427989ca 0x139444083f904f2)) (q (w 0xfe4770865284f3 0xf0e29d84e51102 0x1ed2202c19d12f1 0x9e2249c1d10082) (w 0x3d4c69b8493048e 0xc043ea427989ca 0x9e40e384938f6a 0x124a13cc4e509de))))) (q (q (q (q (w 0x13942778279039e 0x2a7c1bf852e84f3 0xdac01888fc8927 0x3cba2a8c52d06fe) (w 0x15ec41b85c30356 0x13f420184df0b1a 0x194c33a877b135a 0x8fc05287928af7)) (q (w 0x163458e4619848a 0x209c7b2857305f2 0x21ec52b861903a6 0x3d4c53589f9109a) (w 0xb1c710461990fe 0x63c0d588370c47 0x220c440857b0c32 0x213409784fd07f2))) (q (q (w 0x15ee7a9877b0ce6 0xa4c1db824b15b5 0x93c2e185bf0bd2 0x16345cd84c50bc6) (w 0x9ac20184350efa 0x1c244d686750af6 0x24143bd8653025e 0x1fdc4308879109a)) (q (w 0xfe47a988831102 0x9442e1424b89fa 0x100c33a858d0af7 0xfe47a988810ca6) (w 0x138c43a84ed09fa 0x3aea30cc65509ca 0xc3c184824718aa 0x3ddc2e1864d1726)))) (q (q (q (w 0x2e6c33a858d0bca 0x7d421a86530806 0x92c30c881f0a02 0x220443d865509fa) (w 0x13947a984e310ea 0x1e4a125c4ed07f2 0xe242b2827919fe 0x21ec271824b0926)) (q (w 0x13fc201424b89ca 0x194c33a85bf0b1a 0x138c43a865510fe 0x14f427683f91ea6) (w 0x220c440824b10fa 0x2c5c1ad427989ca 0xfe47a9865504f2 0x2204125887d0a7a))) (q (q (w 0x92c28184e51106 0x17943248a048497 0x195427d848911c6 0x16343bd876509ca) (w 0x14f432986750b7e 0xe2626b87d484f3 0x18542468829110a 0x218412a83230c22)) (q (w 0x220c29e88750fee 0x1394271877b0eca 0x194c33a85bf04f2 0x9e627288830a7a) (w 0x6ac41b82a71c41 0x3ec6fa4403831e 0x18441498ac68c2b 0xa9c07a86c70182))))))))) (q (q (q (q (q (q (q (q (w 0xe843da8615106e 0x15cc2bb85bd0b22 0x7a40fa817310fe 0x218443c81d303e6) (w 0x1d94441887b0fee 0x94c12a8a6b13f2 0x19cc2018ccd09fa 0x30b427188750ef6)) (q (w 0x91c2728251103e 0x4bc18f82da8183 0x8fc0e980c1109a 0x21d4128881f0806) (w 0x24cc3bd8673048e 0x21f427284e314d6 0x2212060c4e504f2 0x16342f286310c96))) (q (q (w 0x135c442417385f2 0x122c14884fb1276 0x151c30985e10912 0x170c3ea81730a8a) (w 0x26b433a83290b8a 0x1dec32986c50eca 0x218432a84350d16 0x220c43a88810fee)) (q (w 0x92c2728f5309c6 0x2e6c2128bf682e7 0x171429d86090c1a 0x241432986f70cea) (w 0xcdc55b4253886a 0x2204129817284f3 0x3d4c271888310ea 0x92c06084e510fa)))) (q (q (q (w 0x5ce2728f531102 0x94e4a180430185 0x22040608d1f02e5 0x92c2728f531106) (w 0x10d457b88dc8183 0x29ac4d688851eee 0x131c7a988750ef6 0x139427186550712)) (q (w 0x2134097877c82e7 0x138c43a84c702e6 0x21d20b9c4e51ea6 0xe2627284e3086a) (w 0x4b4549844d1305 0x1bb436786651782 0x3cc1b986ef07fe 0x1224236846b01da))) (q (q (w 0x1ed47d584fb0766 0x5cc1c489050dee 0x1fdc43088790182 0x220c43a888110f6) (w 0x92c2728f5309c6 0x5ce27287928183 0x395c5a740c18182 0x10d437b870917ea)) (q (w 0x13f472082448497 0xb742f1818f03a6 0x1abc35d8759056a 0x4bc21a827b0496) (w 0x1394271887501ea 0x39046aa85308713 0x1a640f243a196ba 0x81402a83b70746))))) (q (q (q (q (w 0xb7416c8b4f098a 0x1d6c3ac86790e12 0x29020f2c12f0bc6 0x159c0f2826f1be6) (w 0x21d421a84fd0a02 0x23544d341e5844a 0x20dc1c484ef06b6 0x83c4e882bf1c06)) (q (w 0x9141218009006a 0x349c7208539199a 0x30443d865503ca 0x79627284e3109a) (w 0xdd41db856f0db9 0xb7426f804f0892 0x32ac2388b4f098a 0x1c24499875302ce))) (q (q (w 0x1abc35486770dee 0x20dc07a827b056a 0x21e40f2818f0356 0x21d421a884d025e) (w 0x1b720f2c4e509c6 0x11241ba83b709fe 0x131416e84df009e 0x59c6558471169e)) (q (w 0x1bdc38489330ea6 0xad435786a90cee 0x10d409780f504f6 0xb7600f8a7a841f) (w 0xe2632a858b03a6 0x1c0c1d1c01f14d5 0x100e3a983a287ff 0x21fc27f84258bc6)))) (q (q (q (w 0xffc26283950712 0x21d44268435025e 0x18821c4c4e509c6 0x15be2778ddf155a) (w 0x92c2f0c01f1209 0x9bc15d856f01d2 0x63c10788370712 0x21d442680c110f2)) (q (w 0xe26272887d09c6 0x15be30d84ab0ac1 0x397c6a4829b1a7e 0x15bc30e46098572) (w 0x1866201810a8adf 0x13942718875109a 0x1fc28f867e8c63 0x15bc2448d5517d6))) (q (q (w 0x18c42f2861d0c36 0x9ec21a812f0182 0x21d4426887d041e 0x3d4272887909c6) (w 0x138c43a8609106e 0x79428183890182 0xf0c31041e589ca 0x304482824b09de)) (q (w 0x9ac2718875109a 0x391a0f2c4e503ca 0xaec3da826f17da 0x1dec0f289ad01d2) (w 0x138c43a84350182 0x792107c01f09ca 0x83c41b80f5003e 0x79627284e310ea)))))) (q (q (q (q (q (w 0x1ed2107c1ed1d55 0x13943108389895e 0x1bdc23843c38182 0x17945d98aee8a3f) (w 0x1dd41fc83890c3a 0x30444088850cb6 0x139443f83c30a76 0x18261868c908adf)) (q (w 0x155c4a18adf1c0a 0x139443d86550aaa 0x18c61e181e50182 0x13fc31ec01f1735) (w 0x17942fc863110fa 0x138c43a84350182 0x15be2b784e510fe 0x15bc1c4c3890c39))) (q (q (w 0x289a2b7c4e50182 0x195430e84eb1806 0x18fe1ad84fa8c63 0x157c4a183430b4e) (w 0x185c2fb85f91c0a 0x21ec32a874b0c62 0x195431f466189ca 0xf0c30b84e50ade)) (q (w 0x185c561463f8182 0x185e31f80c10786 0x16dc1d689db1df9 0x195431f8617150a) (w 0x7941e1856f0cc2 0x328a2dbc4e50182 0x11743b48605122e 0x15bc33086550b6e)))) (q (q (q (w 0x139406081e50786 0x16de27280c10712 0x1cac27283890181 0x10d444088850cb6) (w 0x13f427284e310ea 0x2e4c70243898b6e 0xe2431889430bf2 0x16dc28185550aae)) (q (w 0x304272887b0ade 0x3322060c3c303ca 0x11a41f041e58caa 0x18e21c4c6eb02ce) (w 0xf0e37584fb07f2 0x2e2c2abc089120a 0x32fc301826b144e 0x7c27186550672))) (q (q (w 0xf0a2b7c189030e 0x15940448905153e 0x2b7c65f845916ee 0x139406084e30686) (w 0x86c2d8864d0a02 0x61c0c081891c12 0xf0e18686550c9e 0xf0a2d8c67114d5)) (q (w 0x242c77a43c3803e 0x1c0c26584c9098a 0x29ac529834f068e 0x2e6a2dbc39b0f96) (w 0x15da30bc50f0a12 0x16da318c16b02de 0x10d43e586170656 0xe6c53589f90c62))))) (q (q (q (q (w 0x185e04481668b6f 0x13140b383d908e1 0x18c6638826a87b3 0x339231fc3450a6d) (w 0x104c2e846618a06 0x23c01d80b68cc7 0x24b46e18c808ce3 0x19fe12f86b50ce2)) (q (w 0x35644968f031c05 0x1ad465f867f0706 0x97c3388dc31116 0xe0c32a8e5c8707) (w 0x7d44de43838fae 0x72405c823f07a6 0xc1c18787fd0082 0x17441c1821f0fae))) (q (q (w 0x221a1c1c25f0ba6 0x1edc05e83830842 0x18461587fc8707 0x1b405c80b50082) (w 0x10c60f8faa8cff 0x1a4605a80b707a6 0x370c04d8b2b0cfd 0x9c34884e50caa)) (q (w 0xf4c49046999116 0xec01680b90242 0x10842e886910d32 0x1edc3eb8e5d004e) (w 0xe0e05e83831116 0xb40ae84eb0235 0x3582348c03b013e 0x2c434cc0771242)))) (q (q (q (w 0x37c183803b0d22 0x54c05386988d23 0x1edc06f86911b86 0xe0c35b83071116) (w 0x221c72e8421017a 0x27408d40a78fae 0x48a1c1cd5902a6 0xc1c3fe86918082)) (q (w 0xe0e3eb80bd0706 0x1aa62758f0b1241 0x3c0432a83830135 0x1f5c3db892d01ae) (w 0x3c2a1c1c0bd1cba 0x2d1478846ad89aa 0x5541838c1f09da 0x46a35bc88b02a6))) (q (q (w 0x307c0a880431ab2 0x3eac05481228d77 0x195435b86bb0dbb 0x397444586a9017a) (w 0x1edc49680d70d5a 0x222c36e46b78fae 0x46a35dc0d70d5a 0x307c0a8804319d2)) (q (w 0x1aa405e8f010d76 0x1f5c3db892d01ae 0x54672e86b71116 0x5440aa84ed142d) (w 0x3c0435483830d6e 0x2f4445892d01ae 0x397427280a70fae 0x10c09141518f6e))))))) (q (q (q (q (q (q (w 0x222c3548155183e 0x39743eb806d0f6e 0x14dc610888c8707 0x292c15f889312a2) (w 0x13ec2448b57095e 0x2c403082f3029e 0x19fc0e281cd0396 0x38406f8cff0ffa)) (q (w 0x5440368d750706 0x7c05388911116 0x139432a87d7017a 0x22320a7ce5d0f6e) (w 0x377429b88391d86 0x13ec25781518f5a 0xc403f801f014e 0x208405c8247005e))) (q (q (w 0x33fc01d80b1011e 0x222c3eb87b701c2 0x26ac0904383829e 0xec058802d0706) (w 0x1edc0708cff029e 0x3eaa1c1c88b0fae 0x33fc1c18077029a 0x1edc3eb888b01c2)) (q (w 0xe0c35481228707 0x39743db814f0076 0x48a0a7c7d71116 0x1edc01d8e5d09de) (w 0x2f43eb814f1b86 0x2c401681188707 0x222c1c18fab00ee 0x53c6e187b70076)))) (q (q (q (w 0x2c21c1c0bd0fae 0x13b40a4811b005a 0xec72e83831356 0x1f5c0a78dc30f6e) (w 0x5444104149817a 0xc40178247095e 0x2e427d807f011e 0x5040a28cff0162)) (q (w 0x1edc01d814901c2 0x29c445814f1b86 0x221c3eb80bd003e 0x353c60f8e2e814f) (w 0x51605387948283 0xf601e80ff0231 0x52603b84190171 0x53e17c84c702ad))) (q (q (w 0x99a0a8c0d702a9 0xdaa1c1c183030e 0x9c25a467f8062 0x163c32d876e8d53) (w 0x1aee2568f4a8d6f 0x19ea36ece831286 0x94c73f46e7803e 0x94e46a861d0bee)) (q (w 0xe6c6ca85db0989 0x1c1e0d68e9e8deb 0x1c3e0c385f919f5 0x189c1848a5d1ba9) (w 0x27bc1cd85748e43 0x8ec65f47238ca6 0x14cc1bf867e8e4f 0x154c0d08f210486))))) (q (q (q (q (w 0x19fe5f883f48a67 0x1cae18583071971 0x210c398c4351b21 0x182c0854737906e) (w 0x1ac407a8cab13aa 0x1c144d686f30e16 0x24bc4034705886a 0x1ce61a68a688e17)) (q (w 0x2f4239dc2ff14e9 0x1cf61f983f50702 0x32fa3a1c6551cb5 0x26b42ef85e51826) (w 0x7c45f877b09fe 0x9bc28180671df2 0x22e462b82ef0e26 0x6a431388310356))) (q (q (w 0x7c5ce88908e97 0x22fc6798d9f0bca 0x1d2c0fa81e905ca 0x189c41881ab1172) (w 0xf423a5c7c30352 0x6743a58309061a 0x1d3e4568dcc8e97 0x259c6454759833a)) (q (w 0x1dec4d682bb04de 0x84400f85031bae 0x1d2c0d58759043e 0x322c7a1877e8423) (w 0x7a4176826f12ce 0x67441886290e9e 0x8440d5874b0352 0x4d409b87128423)))) (q (q (q (w 0x8443a7c7e30e97 0x9b2108c2bf0352 0x9b66a282450116 0xbdc15c81a90e9d) (w 0x1d6e04587a08eb3 0x1d6415b82451efa 0x1d3c17647598422 0x8446f38245056e)) (q (w 0x379c6f587130eb6 0x1cac3f1474f8422 0xc1c3f1475b915a 0x6743ad821707a2) (w 0x1d643a782e30572 0x31b407f87c28e9f 0x1d3c10881f30572 0x1c4c07d87c28eb3))) (q (q (w 0x8440f987590352 0x16dc44842118e9e 0x1d6620185de8e9f 0x13da3adc2c710b9) (w 0x63c4a6475f8e7a 0x1bdc41181448edf 0x7c53589050e06 0x127424484c70f5b)) (q (w 0x1f362728e831c9e 0x63c3f5c0f50569 0x203e12c826a900f 0x207e0c085ad1335) (w 0x3152410c27b14f5 0x13f46c1482984ba 0x16dc201879f0bc6 0xc3c3ca87a5086a)))))) (q (q (q (q (q (w 0x1e4c3cb878509c6 0x7c0f9868d1b26 0x20c60ce82b904de 0x20c400a89010f05) (w 0x20c60ce82b90512 0x21b241cc625075d 0x21e619683310ae2 0xeae1d581f70b15)) (q (w 0x2d4246ac1c7015d 0x140c58748dd8782 0x23c626b84f691df 0x7d412081c511f9) (w 0x193452e8edc922b 0x22c62a8660922f 0x24540fa825b0126 0x4741c78a1a925b))) (q (q (w 0x18c1f349318232 0x24fe09a815287cf 0x253625384ad0f15 0x88c2c4805d1945) (w 0x253e0f885a91726 0x254624d8e470211 0xadc1418f7b0f11 0x2576045879692ab)) (q (w 0x8fc4b4c2591025 0x379211fc2831e3a 0x126c30e8ea51a72 0x204c5c68de90ff6) (w 0x7cc4cf823f0506 0x2544ae8955056e 0x378435447fb8116 0x3b4c1e1447788ee)))) (q (q (q (w 0x28247b643c39726 0x19544d3835a92ab 0x21f44f0887492bb 0x179434d497190fe) (w 0x5145fa84890c3a 0xe8c3bd87530de6 0x41c074826f003e 0x263444d469b9c86)) (q (w 0x25de1288a1492e7 0x25e660f8ae11d39 0x7fa1e3c3c70dc1 0x24f2059c0b30426) (w 0x189c30441ff9926 0xf04237460989a6 0x2be42578d4a88df 0x88c13087d90f4e))) (q (q (w 0x192c02c813701ce 0x16b418681ef1da2 0x189c4cf80090302 0x28d47bf8bfc8dc3) (w 0x17524bfc2630f2e 0x288402385ab0832 0x25fc0e8838f022a 0x156c5d6861b08b2)) (q (w 0xadc14186e11026 0x11e4cf869b0012 0x4220e8c1f3047d 0x195a1c7cb7f170a) (w 0xe3c19e847788ee 0xadc0e880090512 0x267c02387890ab2 0x39ba370c69b0506))))) (q (q (q (q (w 0x1f6427d81230842 0x9c32b497f8f4e 0x266e2ad897e931b 0x19c5468ca70591) (w 0xbcc32b812500be 0x266c13083190b96 0x3a946f284610e6a 0x2407486e10c3a)) (q (w 0x204c0f7801f0ab2 0x2ed413587890ab6 0x267c0e88283008e 0x1f620e8c2b70d36) (w 0x3b8c4bf85cb09e6 0x156c004861d1d4a 0x1a6c14180470f12 0x1f6218cc1d10caa))) (q (q (w 0xa2418c871712a2 0xa0c34d80470012 0xe3c19e8fc08633 0x267c004861d12a2) (w 0x3a940ad8de48dc3 0xc6403886e102b7 0x204c0e882e91aa6 0xa2402387890ab6)) (q (w 0xadc34d899f0506 0x1bcc5fa8144808f 0x24a2038c01f0ef6 0x164c5cc41d18dee) (w 0x261c4af87fa85d3 0x18743108d471a86 0x7cc3dc849b09c6 0xa2434d80090212)))) (q (q (q (w 0x1a344af431984d6 0x1a36135869b056e 0x261c11e81cd1719 0xadc14187890ff6) (w 0x1b8634d81f3008e 0x1f623fdc26b0d1a 0x9ac37087fb061e 0x191c6ce84f48ff7)) (q (w 0x9ac370869b061a 0xc643fd84af1c8e 0xc6613586e10d1a 0xd0c6a586430add) (w 0x17dc073894f0446 0x94c30e82690f26 0x16409b838f0f4e 0x204c76881ef0c12))) (q (q (w 0x1a6c00482830512 0x11c18c8225133e 0x73c06140e78c4e 0x391c25785f70c42) (w 0xf4c69a42238f4e 0x4dc61f815905e6 0x39c1118b6909ae 0x11c34d82830c4e)) (q (w 0xe3c79484fa81cf 0x307c0ac807300da 0x3c12129c009026e 0x94c3d38e47095e) (w 0xe3e4cf855f039e 0x179466684fd0eb1 0x94c3d381031c8e 0x1e241c78b8d0aaa)))))))) (q (q (q (q (q (q (w 0xa0c144826f01ce 0x267c34d8009056e 0x3acc30e40e7808e 0x1b40a981130746) (w 0x1e5c0818137014e 0x9bc07387b90fb2 0x3a2c58f40a78d36 0x54c0ac845f0226)) (q (w 0x11f429c40e7933e 0x1c5c4a84253999a 0x117e1288880871f 0x186c22b838d08ed) (w 0x11de00486470c3a 0x162223eca37152d 0x26343dc461b8752 0xc6411280a705c6))) (q (q (w 0x1d4c5a082528c87 0x48c0e783a3171a 0x9bc27a84e30212 0x29c1718477056e) (w 0x1e240238319044a 0x18746f284610bca 0x1a6c0048643071e 0x1872023c2890506)) (q (w 0x88c768410992a2 0xb843218047061e 0x1a6c141899f014e 0x1e5c09b8f9c808f) (w 0x73405740a78fb2 0x4dc6e3806d039e 0x94e28987d90f2e 0x13d218cc0af0f2d)))) (q (q (q (w 0x13940848de31d4a 0x73c0e683190213 0x11c00482890f12 0x7bc409805b00c2) (w 0xe3e141899f0d36 0x39c111c2230fb1 0x7bc02d8813071e 0x1a6c141828905ca)) (q (w 0x13940ff40e7933e 0x189c17981370fb2 0x24144810883ff 0x1872084c0470d36) (w 0x1b40ad81530226 0x1ee43ec8797026e 0x1a6c07381ff0212 0x94a073c99f008e))) (q (q (w 0x1e240848797011a 0xb7c023869b0506 0x3b42023c0e705c6 0xa0c023830f0446) (w 0x39c170899f0d36 0x7d46eb4047857e 0x4260e9875681cf 0x1074208887b0685)) (q (w 0x7fe2a48e6482b7 0x9aa111c01f1dbd 0xdec2a5425384ae 0x268c51a84b485c3) (w 0x39145898a5b08b2 0x261c78f42e59aee 0xf041fa438f80ca 0x4940aa43c187ee))))) (q (q (q (q (w 0x6cc6358aa688b3 0x13dc5b189428367 0x11de2078f2b127a 0x3342023c0470571) (w 0x39e466c44b5830e 0x190e0d180468a97 0x33da346c5151c11 0x105c0ad469b8c52)) (q (w 0x1b861318b5882b7 0x17d238bc62919a5 0x189c6ab45f5830a 0x11de27284768eaf) (w 0x287a2dacf2b0b69 0x2bc454547599e56 0x24a619c8f6a8ff7 0x1a1249ec6251611))) (q (q (w 0x138c6ae468582d6 0x2536257894c929f 0x2bba1c7c05f071d 0x138c518465b8cb6) (w 0x25fe32f8d1e92a3 0x39fa4c6c3391491 0x974299499b8a2e 0x12e0c0804a8a67)) (q (w 0x30824d1c1f50481 0x6147bf49ab8cbe 0x196632c8b3893bf 0xe3a32ec65d0e75) (w 0x107c4c6438f8012 0x245e31389168e77 0x11c2025c2570095 0xd7c1a1498d868a)))) (q (q (q (w 0x27f661a826a93cb 0x423b7c2470edd 0x2b02503ca911ae6 0x285626284bf024a) (w 0x9aa503c655140d 0x7c4078419d833a 0x287e4ee89149437 0x3392510cc3b1025)) (q (w 0x37bc1204a1f943e 0x25f42e64a3193ba 0x32942d1835b0ba2 0x4ec02c815c92fb) (w 0x8740ab413b827e 0x31140e68c54843b 0x2916756826a9483 0x1922524c12f1099))) (q (q (w 0x28c40784825904a 0x17c09f4a318caa 0x29a603183b094bf 0x266005800f0131) (w 0x21dc44e8e230e45 0x5841ee4a759d4e 0x9c0818e0094f7 0x5643ec4a8589c6)) (q (w 0x228446b882a951b 0x20ca415c97b113e 0xb1c462475b8eb6 0x25f449e497b908a) (w 0x258632a896092fb 0x3bb20cfc25b033d 0x23847a74a9781fa 0x17440e685cc9537)))))) (q (q (q (q (q (w 0x26264c487d0954f 0x25a209dc13b02ad 0x3eb4122496984ba 0x3ec63681f71557) (w 0x2ac66388df30356 0x1a362c1868d0b15 0x12663ac849909e5 0x140c2f1826f12a5)) (q (w 0x3cac0a04ac189fa 0x29344808ed89587 0x2b4607a8840958f 0x2b6e22b88d1180d) (w 0x11ac6558ceb15a1 0x7dc1364adf88da 0x101612e840484db 0x1c8a574c30f0f4d))) (q (q (w 0x179c35b4aed83a6 0x3a4420e897895df 0x3a0c35d8bd092f3 0x2bc62728d2b1c9e) (w 0x196a49fc0d7127d 0x288c72c4af38bca 0x152a4a7cae1129e 0x10840a48fab09a2)) (q (w 0x19042da454b8082 0x255c1d145b58b9a 0x153c56d8b128c83 0x2be60818b8e95ef) (w 0x1e143d384af1c9d 0x2c1e13785b095ff 0x2c262558ddf09f5 0x294a585c2171b4d)))) (q (q (q (w 0xffc25f4b17803e 0x2c8e00f877c963b 0x36ea56ecadd1a39 0x3644b04b27869a) (w 0x25860618123131e 0x162c1c18df30a05 0x24121c1c6550b42 0x17241c9834503a2)) (q (w 0x16c08783830b66 0x2dc03e83c70012 0x61c074801f0162 0x1dbc135405b817a) (w 0x15c04582b90172 0x1fc016817f021e 0x3644b0864b00b6 0x30c14e82a1131e))) (q (q (w 0x138c32a81230242 0x13b426984cf09ae 0x250a02dc01f09d6 0x135c02d80c38fba) (w 0x30a02dc4d70f0a 0x1e1402180c389ae 0x135c3d3805b09ae 0x42c72f87ce80b7)) (q (w 0x7c3bd89ad064a 0x1f3c4a686d881b3 0x3a407a8325199e 0x364135808902ce) (w 0x19dc327858d1c22 0x7c32989ef120a 0x1e9c32685e50fa2 0x16c4a484e3017a))))) (q (q (q (q (w 0x92a06cc4e50caa 0x1f3a0e8c78519fe 0x74407480f50576 0x138c05e801f120a) (w 0x36461d85fd03a3 0x16c4a4864d0fa2 0x36627287d50caa 0x24143848b710fc1)) (q (w 0x92c39888588497 0x16b406089050e12 0x195432780d90b52 0x2f4708801f00b6) (w 0x8e40e840d989c6 0xc54322829d149a 0x1f3c1ca89a50b12 0x253421a8e85098a))) (q (q (w 0x74c48287090496 0x1f4438a826f104e 0x195402d89490f4e 0x138c05e80d905f2) (w 0x13943ea8e11003e 0x7462578b1281b3 0x211a11cc6770711 0x20f43f68a55091a)) (q (w 0x3d407980ed0576 0x11ac238844901d2 0x1fc0448f808497 0xc5667f8faa853b) (w 0x10b2192c4211f55 0x42a041c083010e 0x1d4c499896b13c6 0x4ec0648156810f)))) (q (q (q (w 0xc4432682a10576 0xe0e4a487ab1442 0xe0c77d8f070095 0x2243c1826b1d62) (w 0x1a0c097816700fe 0x19543da87af003e 0x12e06c805b09ca 0xb4c1c1c18d1735)) (q (w 0x1c74266844d0892 0xe74332866b0e1a 0x2dbc2628b4f072e 0x4bc21a85e10e12) (w 0x1ed43d487b3003e 0x18b402580f301da 0x12e27180bd09ca 0x275c1c4c01f1635))) (q (q (w 0x138c05e804b1ae2 0x42e3a9810a8727 0x12c27186190179 0x122462643c78bca) (w 0xe4c00f83c70c3a 0x138c05e804b1ae2 0x104009404b8f62 0x324110807b0236)) (w 0x4ec0ab815d001e 0x180c4f5833d01c2 0xf7 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14499438098204019736582),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,80274013634694),(15,129),(17,1058448727910498350),(19,123160269013145),(30,824251650810216583),(31,7969898747490334834823),(35,136901748514982),(37,1139534415749660824),(45,139103322235101),(56,14362017814),(61,41211037646537782229674341539209519257),(65,247614305056168015556996513807),(67,1032518466546460651166682767386),(76,113259563843727),(83,1008927275360616587),(89,4746598883509989897574609851596936),(93,9187564039927108370641),(94,14362820694),(96,131956496654414),(97,139103322218696),(108,1139534415749660828),(109,64383048328715367900954771),(115,1062978719843836079),(120,8670987650768647307402),(124,14462634693044599930886),(130,8191327264458348617875),(132,1414228700761120794),(133,1878064822126862391),(134,136903627759817),(147,14351864159359312551942),(149,8892344075504785686704),(152,1139547611097399374),(153,9335137994166656286936),(157,8117414171427267051666),(158,1026944424327389391),(160,8892357587953001930905),(162,1753174),(163,752171509736661034),(164,8892253978219175354504),(167,707149813825380413),(168,8117274542246364078220),(173,1013426478417846350),(184,91819019944070),(185,123710024581198),(186,98416089710726),(187,124804368777350),(188,14905419600110310195234),(189,92918531571846),(190,95117554827398),(191,99515601338502),(198,194620672491619),(202,13208413748962376736809),(205,10846928735012546469894),(206,100616656707630),(207,96218610016391),(216,8523413684433464967302),(217,69521425919072438211379367),(218,1035927981128999046),(219,1035927981531652230),(220,16711065689),(223,2329668603827925542803029412029136331589442111276283396130),(232,1121528813870391449),(237,139103254847661),(240,69521425955103986492752072),(241,10994520702001000833034),(242,1004405533187612826),(243,10994736881380184383498),(253,837765199746654346),(254,96768433111086),(255,9187491980683803000977),(256,1053944578930204810),(257,190230343336010),(259,1414190210337841178),(260,1008923428546789520),(262,117570471080877648846643206),(263,1058442131310518414),(264,1080966727188471920),(270,76170444040882567483965588),(273,1657386792259289135),(275,13208332681419566997542),(276,8855491110951476633678),(278,1360149213027319846),(284,129660504260980009196535822),(287,596756014607177867081553363110),(293,6937198156508987292713271016644678),(294,7600909841513789587534),(295,13577348635934796931113),(297,97318390079534),(308,131953275027600),(309,1425454),(310,72544219934816898037104779),(312,584374197137547170310356443276),(316,9224435015574619799753),(320,11289668611578937106450),(322,102266863665299),(325,100067639189650),(326,102266662445202),(334,96768432398351),(339,1117005969499996217),(340,104584701361470093469990927),(341,9150404814659709632569),(350,70376529608791),(356,70370489188366),(361,576517383058546767),(362,916185040805901156987932467227),(366,32438948806682),(368,297137347494756763937762803746),(370,9187564043225508741272),(372,18777556488058128429460754557214982154),(384,972894628037730440),(386,307039355139028688265558687778),(394,68917073743775512201994385),(396,1008903083084841096),(400,1085494517682217105),(402,72846193360509895460462737),(403,1139514620849135674),(410,14794739153262386675778),(426,12027664488512367419398),(427,12027736546106405347334),(428,972894628037730454),(429,9224435015574619824334),(435,1121513415740956822),(440,9335178504019824165018),(446,14942159963120948363279),(449,13060871328717454753874),(450,69521130730605173787492486),(452,32439351566358),(455,67103279127421206809239691),(464,614090803558139187331616596134),(465,416),(469,9224430507025914781835),(479,114910240563337),(480,999912930488664206),(481,76472860129882141204373677),(488,1080962878159519856),(492,856757880894989669439354650646),(498,8892389092256384262289),(499,14027415695),(502,76473745654651475627057297),(503,7933036814230610911367),(511,347),(513,371),(514,132503433502889),(517,66498447057536491931721872),(518,203416228519986),(530,6577340466),(532,1080987070167130256),(540,188022327394323),(547,503638508511075218679651362702857299361826),(553,1103508916796055759),(556,990878239617548315),(559,1080977165501472815),(567,1126029113486319786),(571,139104395993295),(574,16711835794),(585,8560329705974331482318),(588,5030634340139659691400424112971984),(591,14020088512500718198876),(602,1139513522277163178),(604,5030592245946530158944270576828599),(608,8265073670418825601158),(623,1666385744035799095),(624,9298172445126060310684),(640,1917155),(641,1884387),(642,136355079839911),(655,1932092074401251350),(661,128106460790951),(665,72846304045474638944657577),(672,2454431560583041301546289728946210),(673,999913480377688079),(676,16711983320),(677,596756016009098885987321454737),(678,891425031574052344718489354278),(680,4766938253770728806273945974562991),(683,4746653367682757047740609524785199),(688,1080992019110232232),(689,1117020816129196200),(690,1117024664621220008),(692,126035239624321693385457746),(695,22381853315108865939763858421855506004458270441551),(701,13577380161132188794927),(702,130305752514731),(703,1008909131405549702),(718,13429734148749316948012),(719,13429788193594314162220),(727,1121528812594897041),(728,70376529477682),(729,1080994218401956012),(730,9261351021170822717648),(731,576529478961520719),(747,1666400589724704818),(752,428),(761,936828446481719311),(762,1121528812057993369),(767,138555110105300),(768,138555110105268),(769,136355885252788),(770,138554908508340),(772,1139534414541709485),(778,69823878640316193571020947),(779,1288072927291588630),(781,9224435015573210218635),(785,1396182410777255974),(792,127005875159086),(796,100953940049993599566864398),(798,7785431122),(799,127558852329543),(800,381),(801,1121499123834757255),(803,16443482301),(809,3473536),(812,68727597793372),(813,563013732679901276),(814,68726725247035),(816,8671005655820032925834),(817,1085497266461343889),(818,14351864145614343323654),(819,69521425946094037854437510),(820,14315123789751604543522),(821,14942159955973048975366),(822,15089733908562725388294),(823,15089887040847405711394),(824,7674638264415126954119),(825,3449143),(826,3481969),(827,3514655),(828,3547451),(829,3383424),(830,4722830383870988599310),(831,67103057766500569101770919),(832,136905573982361),(834,262473513392659557448776220682),(835,14794739135668052885538),(836,14499591248083033849922),(837,3539072),(838,9224430507025579278504),(839,3285287),(840,972870438513442961),(841,16624574905800796888285198),(844,564568666669915232191804186760),(845,1058470170803527855),(846,126455515504777),(847,777520038636113978410867761199),(848,3547439),(851,1126029113016328365),(852,67708074123674889355853998),(853,1085492868750647441),(854,8301958157414907936913),(856,3547447),(857,2213875032013177929754),(858,9224218816400803995787),(859,563013732679901244),(860,1117021358502043723),(861,1013431975439179921),(862,13208332681418425950255),(863,188031051685910),(864,1035908187906162790),(866,3547457),(867,576491542320398358),(868,2028448957264014187361744988487686),(869,3187043),(870,14647165200672710262850),(871,3187015),(872,14942313105852063088706),(873,15052993570294320398402),(874,2990435),(875,14462706763836066160646),(876,972878136168620182),(878,9335079445722031136913),(879,576529479901134930),(880,8892371075658583056529),(881,9298244509318174744777),(883,413),(884,3481935),(885,3514703),(887,30226244908204568443682882),(889,3449175),(890,109420552303951541581463578),(891,3514711),(894,61147023406922231373257586619848196130),(896,127558852821063),(897,3416411),(898,1562815596989997111),(899,1040445325121503367),(900,3514715),(901,4722848424660461813839),(903,76473782584190414391574709),(905,1080944184179867760),(906,576493741612089370),(907,1139539913509134509),(908,3285347),(909,3285353),(912,1139540460647653546),(913,576520133112619050),(914,3481959),(915,75564800543955937297490063),(917,68915745429563624255717533),(918,1116972981198831736),(920,1558304300781395994),(921,37783396483988588098945098),(922,619038935314314707081465405579),(923,104580717400733504317603866),(924,4722830402015615115286),(925,72845750544066088493457553),(926,68916963067817418620002446),(929,9261292469422830854289),(930,1130538211745661084),(931,1053922586415644778),(933,8855279414832968810608),(934,1126029664449683595),(935,72543444959870777467691087),(936,8892267487368790024334),(937,3416435),(938,93469629595694),(939,9261387053816064991401),(940,9150670557827942711496),(941,1116994974383554617),(943,68917073752785460504682638),(944,1441220604195176496),(946,3449209),(947,3449191),(948,76171551088751611135893706),(949,122408203798455938494070850),(952,68727597662268),(954,563012083009781840),(955,1414189110826254383),(956,576529479565672540),(957,3440768),(958,70374918905882),(959,3039360),(960,999913480378728519),(964,138555177107636),(965,76473708734157127096631496),(982,14362050648),(997,4722758341122505392198),(998,1026944423991386257),(1012,76171514195260714266558664),(1013,1396163716932059174),(1015,819735405792378934),(1017,837749804301860922),(1020,927821796849270862),(1021,69521425946094587946270859),(1022,963869287847886934),(1024,123155101335686),(1027,1396207699544694834),(1029,4612231017761558331496),(1031,132503030833198),(1033,1026919683100868776),(1035,1135006073687965820),(1037,8892393620597372199057),(1039,9335169526511208628397),(1040,576493191587774490),(1041,1558433493733277783),(1042,1139548161054572717),(1043,576493741612023834),(1044,1085494515534741673),(1045,113648177709826071799971956),(1046,8191327264457341853834),(1047,972895730905047175),(1048,8228090130621837680784),(1052,1139548708125892746),(1063,138553498476661),(1084,199027308986435),(1125,6494033123002691993736),(1126,196819561537603),(1127,196819561537571),(1128,125359158403281),(1129,8634076139426289926282),(1130,6494015114101740650636),(1131,1117019166458388585),(1132,8670969627573977489550),(1133,8191286726563405881489),(1134,923349533773119624),(1135,15033909275),(1136,1026940026482163865),(1137,13872496542763753201752),(1138,126456320278555),(1139,576527280542253112),(1140,576519583088295974),(1141,3088512),(1142,74962256293719262832951494),(1143,75566534731567944361689226),(1144,1139534415682732189),(1145,68916963049800271264268430),(1146,96218408665131),(1147,576522881690370096),(1148,1026937277300465809),(1149,3547423),(1150,1058448728514674830),(1151,11142297321521979711530),(1152,100617059246215),(1153,1126003273486385179),(1154,3506304),(1155,563012083009773610),(1156,100615717068947),(1157,190222692925451),(1158,100617260548135),(1159,68916963040788673358667911),(1160,11142315338119512449038),(1161,1026919682966642856),(1162,1058448728514699406),(1163,76472786329377454425555114),(1164,132506722082992),(1165,68916963067816319242608790),(1166,1139543212648366288),(1167,8523422700980246069390),(1168,1026944424662892697),(1169,1044962122311065775),(1170,136904768675993),(1171,132506252411087),(1172,8486502194534135013582),(1173,1139513522008596634),(1174,1058448728514699409),(1175,2744448),(1176,8412710705289659334804),(1177,3416379),(1178,1008910230916923450),(1179,70730351738687069399425195),(1180,9298276004824792498293),(1181,2535581007851665260734022372622370),(1182,9335137998015013961932),(1183,6936818031167041331340),(1184,1139536065151492249),(1185,1139536065151606984),(1186,1040432131049119914),(1187,3481903),(1188,139105000005852),(1189,623989487467996328087736451217),(1190,9335110972568892022937),(1191,8412728729587934273681),(1192,8412728725739240865937),(1193,1040432131183337622),(1194,11142914397690499817514),(1195,3416445),(1196,136354475720761),(1197,14315123807345938333762),(1198,623994324019996187068489908396),(1199,16980361403),(1201,1058448728581857446),(1202,1062978718233223343),(1203,9298280541413661106343),(1204,8892357563211104788655),(1205,1414163272303042586),(1206,16779059407),(1207,9335137994166656278737),(1208,111834272426525270594928690),(1209,128658297323619),(1210,190221686333466),(1211,13577366650333239574575),(1212,9187505493132354756753),(1213,1117024661197946937),(1214,626473226634517448222305796276),(1215,544997684231667760),(1216,103916131229862),(1217,70374918864922),(1218,1044962120432017583),(1219,1040432130981970062),(1220,138550948626493),(1221,13208413754460270542886),(1222,1540340479806816278),(1223,116560246309013),(1224,842269899086766219),(1225,932347939015483531),(1226,1504246261309030447),(1227,999917329071677587),(1228,13208350699117684908079),(1229,76473745672679621185970321),(1230,134702658117778),(1231,2040037),(1232,102816619372691),(1233,1058448728581857422),(1235,1135039063399211180),(1236,8523395675534191083655),(1237,544997684231733304),(1238,3449203),(1239,4280036471257505914906),(1240,8634076139426088599690),(1241,792727552393306248),(1242,1711436585998450748),(1243,3039543),(1244,1630361895893065770),(1245,576527279736946744),(1246,1135037413930401964),(1247,7674777866107433869448),(1248,7626800101776549144912080545464376),(1249,7969745625102869921927),(1250,2170465435547780508135207559380998),(1251,11142315338119445266446),(1252,1117021357562339383),(1253,8191291231260732743815),(1254,1666400589724663858),(1255,13651153631024446398519),(1256,1053944579265749130),(1257,1360130521396797482),(1258,1396148323836420118),(1259,136349642858551),(1260,1085492868750647503),(1261,1126029114626760843),(1262,1126029114626662539),(1263,9335174030110500839593),(1264,1666390692912095282),(1266,8412670174545703395463),(1267,1139543212648267957),(1268,1666385743700254775),(1269,136355885293748),(1270,100617193595030),(1271,3481963),(1272,1139548160517701813),(1273,103915594293390),(1274,96218677321870),(1275,13355929156954645553199),(1276,3416427),(1277,117659959230487),(1278,1085462629361762350),(1279,4722848401019082522671),(1280,1085497268072161425),(1281,108208048433055081740124230),(1282,1135020363916157006),(1283,8670974130622171545768),(1284,131951059410991),(1285,131953073455153),(1286,14020088508102268911676),(1287,12282150963),(1288,69521425950599287017750662),(1289,14228807815),(1290,12765993662058014064714),(1291,72543223806133316550246540),(1292,999917328870465671),(1293,71032730835096759883374730),(1294,1080963428250878096),(1295,75566534713555744942579881),(1296,76473782489603823409397928),(1297,1026944424662982860),(1298,968391031765778567),(1299,1121521666642092236),(1300,14832787602),(1301,1914056233065988110),(1302,1085491219147604166),(1303,1062978719843958971),(1304,623994324019996187068288327850),(1305,14228807835),(1306,1085492869623087313),(1307,14564352146),(1308,1130521717258764434),(1309,122060220260487),(1310,123709958062285),(1311,614088989948030822104964915352),(1312,1040455770481967273),(1313,123709958095049),(1314,842268247806033966),(1315,1121530462131003561),(1316,113262180548635),(1317,977398780709625990),(1318,100617461899411),(1319,68727597629496),(1320,74961702850856957110714520),(1321,576519582350196815),(1322,247613398214211335395356065798),(1323,127007620407462),(1324,13356005721448725102666),(1325,1121528813870252208),(1326,1126034609567867050),(1327,102264984453263),(1328,999913480378343563),(1329,262466865186225991416331452422),(1330,1085494518957400233),(1331,1035925232752582790),(1332,128656686538895),(1333,3408000),(1334,70372771192874),(1335,100616656593031),(1336,689133216293068935),(1337,9224439519174247137453),(1338,9298240005718077456426),(1339,576509136654090295),(1340,1396163716999209010),(1341,1504246261309063195),(1342,13577744960948678787176),(1343,999917878962176135),(1344,999913480378728583),(1345,1085491219147604103),(1346,1004420926685913241),(1347,576490992228941846),(1348,69521425955105635693084872),(1349,69521425946094587946287304),(1350,1008927275427774604),(1351,136905574064343),(1352,71032620078056829302931594),(1353,544999334170386520),(1354,1035928531555958952),(1355,968360241816297608),(1356,13208413754460270772294),(1357,68916704736806203980669064),(1358,136904701575337),(1359,8560329705974331457736),(1360,9224435015574619922637),(1361,1040455772629491847),(1362,1121530463808970968),(1363,132506990543017),(1364,100617260572810),(1365,7637758287067730985106),(1366,1080992019110232231),(1367,1044962122311327951),(1368,71032915230467257751773318),(1369,7627077366491404415415201427030088),(1370,73752592536779443454320793),(1371,9224435015574619799756),(1372,9335178537559157080276),(1373,1040450275608510671),(1374,1121528814205984976),(1375,12282380423),(1376,13651613032277540520018),(1377,8892344075503912853657),(1378,563012083009585200),(1379,824258249356419210),(1380,626472622171585122908642083016),(1381,8634076139976448901318),(1382,139104932790485),(1383,9298244509318241714379),(1384,1035927976699158551),(1385,76473782561672416254984396),(1386,127008962429102),(1387,15089999657227509891106),(1388,16617114724944771795730637837180223498),(1389,8892375604000712237256),(1390,576519582350172186),(1391,103371644007166285533864018),(1392,1013431975707648145),(1393,145657470096019569166547312004427082432546),(1394,1396214296614469687),(1395,1085492869623152855),(1396,139100906021016),(1397,123709554401361),(1398,770185912273166415),(1399,563016481458970684),(1400,8412728721338912678033),(1401,1103450635766685788),(1402,9335151512112296689837),(1403,9187564043226448634056),(1404,70428452388232082201436313),(1405,98967590600848),(1406,792729753094414482),(1407,136904298848412),(1408,2028456387322359833842423351623686),(1409,247614305093061503154592694290),(1410,8633913996085943459883),(1411,98414881570898),(1412,136904298954953),(1413,9335178537559492272301),(1414,7969817682696907849863),(1415,75566534713553545852207242),(1416,1666468766560223314),(1417,136905372786904),(1418,75264524642109967228846280),(1419,58830046773327),(1420,9298240005716868702286),(1422,6174687306),(1423,1139536064882999453),(1424,1126003273485410331),(1425,6174728218),(1426,8191322759208446902418),(1427,108203325476540737525571663),(1428,127005875159175),(1431,76473708761182573218447534),(1432,307042983687456028022492430370),(1433,9335178537559157080281),(1434,190221015138363),(1435,190221350682683),(1437,9224214310052397531275),(1438,999917878962192582),(1439,619041052521112706395909251211),(1441,15772401851),(1443,132506990485703),(1444,132506990485680),(1445,8191327264457341984921),(1446,1504253408134668358),(1447,190221686292539),(1449,1630361895557636173),(1450,136904768463029),(1453,1504313881341321230),(1454,9150666051479267508390),(1455,103916064104594),(1456,9224214310052061986962),(1458,124807053500585),(1459,123315045737121698873409602),(1460,1058449279075721355),(1461,100615717044371),(1462,100616455266439),(1463,1558304300445851707),(1465,11806479223655571611689),(1468,66800715464475091397607563),(1469,122060220801225),(1470,1040453574210543817),(1471,1121521666105204940),(1472,1121523315976560841),(1474,1121521666105114777),(1475,136905372664009),(1476,8670969627573507727499),(1477,136904701575369),(1480,139104932921525),(1481,1139539913106481325),(1482,1139547609687875765),(1483,9224218816401273946282),(1485,70376529608786),(1487,1612416766616059942),(1488,108208048433055081739894822),(1489,8228090130622240235674),(1490,127008760782983),(1492,1139539913106366621),(1493,16980467934),(1494,136905372663977),(1495,972870438513459345),(1496,138550948364315),(1497,123709555343453),(1499,112443752373287389384835154),(1500,9150666051479267893455),(1501,1085497266528428177),(1502,1085496716772614289),(1503,1126034609567867034),(1505,1288072928097067030),(1506,76473782579684065045807309),(1508,1139544862318485724),(1510,999913480378474635),(1511,15089945614031377539106),(1512,1026942225639629000),(1513,127006076756137),(1514,8670969628123867521163),(1515,13208332681419164295238),(1516,8670969628123868012742),(1517,623997044324487280414646984908),(1518,9335137998015148269772),(1519,1117015867454570701),(1520,900812295659192457),(1521,13355924648406880313355),(1522,1040455772629557383),(1523,1040449725315375251),(1524,1040450275608486038),(1527,9335178537559492624589),(1528,100067437764751),(1529,626472622134709627167821955244),(1530,188022394642454),(1531,188022394642502),(1532,188030850195478),(1533,1058470170803527819),(1534,9335174022963675250896),(1535,626473226929705890196754301137),(1536,1013428126947156118),(1541,623997346519062210572633743530),(1543,9187505493132019638479),(1546,1058448728716075162),(1547,8412683685340961161351),(1548,2535600816102142132265419658395682),(1549,14315123789751940145186),(1550,1026919682631073959),(1551,1026944424931295389),(1553,8670969627573977735313),(1554,1126002723327918234),(1555,819754099772031030),(1556,1666400589724794962),(1558,1040428282691068039),(1559,127005875183751),(1560,1085463728873414798),(1561,1058449279075868826),(1562,1085463729074946190),(1563,8191286724913870004363),(1564,8486322025257252274310),(1565,1139548159443640499),(1566,8633913992245169733770),(1567,1139540462862303419),(1568,75264524660127665212891353),(1569,1085463728604979342),(1570,1044962122311000233),(1572,1013431976714690705),(1573,235851150450710),(1574,70374650470422),(1575,990894734506696851),(1576,990895282651816076),(1578,1040428282691272873),(1579,1126003273486385299),(1582,1008925627972501561),(1583,96218677100583),(1584,128658364219558),(1585,3288653839),(1587,8892330556458291241158),(1588,136904768684149),(1589,1035937327380496551),(1590,98416425255046),(1591,68723436568618),(1592,127005875363990),(1593,8412526041763293757582),(1594,1396148323836420134),(1595,972863841443692691),(1596,1040455773166624934),(1597,69823804979453883109982342),(1598,8486340044054479618216),(1599,69520097640890996886749318),(1600,9224218816401206624403),(1601,1062978720112394410),(1602,576487143736950822),(1603,125908511481958),(1604,69822365957758154433585297),(1606,1035951071811723303),(1607,1121528813870399654),(1613,103916332572838),(1614,1035947225669755014),(1616,1040455771018895529),(1617,121509860958346),(1618,1126029114627170474),(1619,113259361722383),(1620,12322888959833724805134),(1621,1540279456911474743),(1622,9224457533572756398253),(1623,1008920677552586888),(1625,4726370957172189611122971573862534),(1626,163425616307353245215308726278),(1628,8412526042313250930856),(1629,56826413423925238221193362),(1630,842269349062525062),(1631,9224218816400871252138),(1632,9224218816400871252141),(1633,9335169523759611076788),(1634,824256600088977543),(1635,9298244509318241452204),(1637,8523328107792261324935),(1638,8523413693231168536710),(1642,1139539913509036205),(1643,9224214306203972616334),(1645,1130531065322496166),(1646,9335137998015349260457),(1647,1504261104783188038),(1648,1504261104783187982),(1649,1504311682250915854),(1650,8670987641421523443850),(1651,8191327264458281238674),(1654,56826413423925238221193367),(1655,53199082445646305766228104),(1656,8191196638075767971982),(1658,995390085313699978),(1660,127008962691278),(1662,1040455770549117063),(1663,1026944424327389329),(1664,8154433744421065433224),(1665,1139547611030405301),(1666,102266863779879),(1667,1121528814205984944),(1668,1121530463741853863),(1669,9298280541413661114535),(1670,13577348635934797389872),(1671,13577348635934797389871),(1672,7969898747490334834833),(1673,576519581544865806),(1674,96768768688143),(1676,231453774987314),(1678,1558304301116940314),(1680,74962256293718159898493070),(1682,123157383315624),(1683,1121523315976298665),(1684,130302598029450),(1685,1013423729169260689),(1688,9335151509361906786461),(1689,1117024664621293736),(1691,1080981022584717456),(1693,190221350682650),(1694,1135035757279961163),(1696,15200693639618629533776),(1697,70428415494743934782554318),(1699,16443400338),(1700,102266863780006),(1702,626473225859542497153061650576),(1703,1085491220154228889),(1704,1085491219280551951),(1706,128104850071694),(1709,138554573168781),(1711,900812294585450633),(1712,972877035851686024),(1713,927841582420713487),(1714,102266795638811),(1715,1121528814205788361),(1716,72846451628415734097707150),(1717,1612347497450889254),(1718,13208337187767973437478),(1722,1004405532851937419),(1723,16175112368),(1724,9298194954321929101383),(1725,103916131229846),(1727,4503209977636267161068575451136026),(1728,9298276032309361516649),(1730,75566571647587284057178284),(1731,76171551088751605766504582),(1732,9150639029324163661929),(1733,1116991675178483832),(1734,71032878404550149320876171),(1735,1540354232225038358),(1738,1630361895557521450),(1739,10470252679),(1740,85772310077578),(1741,1058442681200779430),(1743,118209782366361),(1744,8892389116999019921579),(1745,9335178533709792256157),(1746,203417436569687),(1747,9335178537559492362413),(1749,138555109974133),(1750,124806650757288),(1751,8412557571359201657000),(1752,9187505493132288057501),(1753,138554908500148),(1754,1135039055613829232),(1756,9224286370945775779996),(1758,76171514195260714602135752),(1759,113643749955257346237980728),(1760,1058449279075877039),(1762,1022417732472488078),(1764,8670811983992216232071),(1765,13356163207),(1766,8412557571358731862166),(1767,8412557571358731853959),(1768,124806852108455),(1769,117657945956491),(1772,68916963067816319242567830),(1773,1126002723126591549),(1774,12282093703),(1775,16711819465),(1782,71031291808897980798419078),(1783,76171551088751611135533226),(1784,118210050842771),(1785,127005875388591),(1786,8523422685585472848022),(1787,69823804974949733793865862),(1788,4192710258614144095408718211193115768867061794),(1789,1139513522210095258),(1790,576504187979350030),(1791,1053941280395296874),(1793,1026919682631098536),(1794,927840490828922958),(1795,8486430115490425069607),(1797,75264524642109965081100456),(1798,123159127613515),(1799,66498447197157976588845200),(1800,12483526683),(1801,1053939631262097546),(1802,1035926881885814886),(1804,9150620988537844391975),(1805,1085495067438088337),(1806,28455182449),(1807,1504245711217672239),(1808,1396163716999208998),(1810,11437247068317056942099),(1811,72846193360510996046356633),(1812,968367938397724810),(1814,63145794043468081231188187460934246448),(1816,123159127121935),(1817,69823878761926028430770344),(1818,8523395675534191108231),(1819,10552546529732051984406),(1820,1058442681200550027),(1821,9224430507023834407051),(1822,1914089222441812010),(1823,932341891634380939),(1824,8523413693231168536719),(1825,842273747645841542),(1826,136905574195431),(1827,136905574064281),(1828,7969754632302258978961),(1829,623997044324487282614945054891),(1830,136904701452441),(1832,576519582752784426),(1833,8389091383),(1834,576519583088328746),(1837,8412728729584041926801),(1839,102266863739049),(1840,130872714015359928065515563),(1841,1013431975908450393),(1843,74962256293718160435437736),(1844,8412728726838752960665),(1845,1135039055814598703),(1846,166029410197518),(1848,65289890285394977235206278),(1849,127005875372078),(1850,224307486441571),(1853,9187564041576979874012),(1854,8412728728488490205329),(1856,1139543212648267893),(1857,8412728729588269785233),(1858,576493741612130330),(1859,13872496542763753201720),(1860,12282282007),(1862,1121528813870096557),(1863,71032878404550149321121931),(1864,9187505493132355174557),(1866,67133518578305132504567109716080394274),(1867,11142099159290017587238),(1869,113263389532303),(1871,932341341542989959),(1872,1414224295265525786),(1876,1121528812259319953),(1878,842269349196734606),(1879,136351656902713),(1880,824254950418817166),(1882,70376529518642),(1883,231453103939606),(1884,92487437413490605116776466),(1885,68916999808162835327156380),(1886,100617260753065),(1887,1139543210835968173),(1888,1414228696466153519),(1889,4722830383871055749134),(1890,70126220951324129169359015),(1891,8892357563211104788625),(1893,38689574294818503111663663),(1894,74962256293718160636829871),(1895,1085468127255666827),(1896,76472970648196653763477643),(1897,9335137991417541386413),(1898,136351656837177),(1900,100615112966278),(1901,75564800543959784178663558),(1902,8228094636420958159018),(1907,8486326528306989678726),(1908,4722848400468722704410),(1909,4722848401019082498074),(1910,707149264204226696),(1911,626466574443091730571835089033),(1913,118209782161459),(1915,76471457997153916479946886),(1918,8670987650767372263578),(1919,7674750842310646415500),(1924,8892262983769162653838),(1925,8117490716677812420753),(1926,190229135417370),(1927,24830951459),(1929,1085463728873414795),(1930,8117526745474831425676),(1931,815237854485725320),(1932,11585037196439035527179),(1933,1139533315029967005),(1934,1085468127255675049),(1936,1085494517749383337),(1937,972877035851686038),(1938,8892389111500119351435),(1939,136904567431383),(1941,16175112400),(1942,1049465170840576134),(1945,74962256293718157952106630),(1946,62871669594184056575180936),(1947,75264524642109967430238414),(1948,13356005721448724906026),(1949,8633913964753821999162),(1950,69520134529876093897367686),(1952,1080980472493310064),(1954,999917878961627271),(1955,128653330079819),(1956,13356005721448725102671),(1959,7969961800084342595720),(1960,11806492730052850417711),(1962,9335079445721964552407),(1964,12766200854579981811794),(1965,1035927979517403175),(1966,4462667441652123926058495919726737),(1967,8633859946850014077069),(1968,1013431976379154585),(1969,1022419930287661190),(1971,1040455773166362759),(1972,7600900817820719300686),(1975,8855473083357954695207),(1978,1085491220154351772),(1979,1135043459364593742),(1980,8412557571358933221526),(1989,8634004026300337676359),(1994,75264524664632913906360496),(1995,1035941174462570567),(1996,1121528813870391511),(1997,1540287703248658454),(1998,8117274542246028517515),(1999,9335174030110903435477),(2000,1121528813870252205),(2001,564563830081179547338366091400),(2002,66498631664601462463430801),(2003,157240564826126),(2004,1139539912234213546),(2005,8412728728487953268889),(2007,229253677924378),(2009,9298280541413661188263),(2010,842273747377504394),(2011,1040455772025577647),(2013,70730351734161475378430087),(2019,1504311682318065711)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2500204 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5746a680770629 0x12c32a805b1292 0x24bc31c422181b2 0x193c03d864c8727) (w 0x12c32a805b1292 0x16ac490407b81b2 0x16c4a484fb154e 0x21a1e3c04b0caa)) (q (w 0xa741c94087825e 0x2d945e981c512fa 0x209c3c681d31936 0x19544a4812f010e) (w 0x1e3c05e801f05f2 0x1ec02d84e50f26 0x252419284e30746 0x195402d8bef0096))) (q (q (w 0x21c1fc83c6810f 0x4bc3988dfe810f 0x21c7028a07064e 0xc4c27283a30e06) (w 0x138c05e80d900f6 0x6940d38e70810f 0x138c180878b14ae 0x19544a4894d09f6)) (q (w 0x69e06c804b00b6 0xe2c0208d370f15 0x195402d894909ca 0x10b60668442878f) (w 0x133e070811b08c6 0x16fc3d1853d0f39 0x19142678cff0f42 0x69c281835b0b1a)))) (q (q (q (w 0x253427d83f9078e 0x195402d894909ca 0x21c03d80d90096 0x138c00f86530cea) (w 0x3d415d8736834f 0x31c0aa43c781d2 0xf1a2d4c28d019e 0x3a415d80f51aca)) (q (w 0x13ec24485a9189a 0x2ae456983cb07a6 0x195402d84e50c06 0x1c0c043801f01b2) (w 0x69c27180bd0746 0x13ec3488426834f 0xce419e84a701c2 0x12c02d84e5034e))) (q (q (w 0x1b020d3c08701b2 0xf446ff8b5d164e 0x44009800d1b5a 0x69c6c58a07183a) (w 0x21c060877b0ece 0x2524272807b0626 0x138c05e865500b6 0x88203dc01f01b2)) (q (w 0xc4406f864d0bfa 0x12c02d8655030e 0x2c241a1408781b2 0x13ec32783cb1292) (w 0x19342fb804b095e 0x21c03d865500b6 0x886322861c834f 0x281c1ad8a9d0a05))))) (q (q (q (q (w 0x355413543c78caa 0x188431c807f0112 0x12bc27d83f9153a 0xf1c48286eb15f6) (w 0x30411086491336 0x13ec00f865509ca 0x16c043807b095e 0x3640d383130096)) (q (w 0x124267422189c6 0x108420d800d0bee 0x138c1108bad146a 0x12bc27d86551292) (w 0x12c02d808700f6 0x12e06c81a70626 0x2b4203dc34d0f39 0x16c423882ad0a4a))) (q (q (w 0x266c3c6807b086a 0x11c37b8767028a 0x14ec0e489050ef6 0x188406085e5003e) (w 0x138c54e8bad0c3a 0xbba03dc05b0096 0x3aec5108e03064e 0x21e16786551292)) (q (w 0xfe41e585bf1e81 0x194c33a84fb0b1a 0x188429d855b0abe 0x1954187864f003e) (w 0x2e54043861d0bee 0x1e9a06cc05b0096 0x12c5ca808700f6 0x312a03dc0d900b6)))) (q (q (q (w 0x11c482814513f6 0xb4c3df40d98392 0x7c24484af028a 0x169c28041a789c6) (w 0x13940d38a9f144e 0x12ac32a805b1292 0x7c24484af01b2 0x11a06cc4e30096)) (q (w 0x2ba432741a7834a 0x12c32a805b01b2 0x1ec4ef80c1095e 0x12c02d8b95010e) (w 0x36612e8cdc80f7 0x5dc02f883116c1 0x31540e685370062 0x245428180990342))) (q (q (w 0x19540fa892d143e 0x8866e98df48133 0x3eac1108ddd0135 0x16242c585a70a06) (w 0xf7c1f083f9072a 0x1bac32a805b1292 0x30404c807f0bc2 0xc9e272804b09c6)) (q (w 0x88429d8a7d1f55 0x16342d381a50a6e 0x18c4ee85890a06 0xc9c1a28ddd0136) (w 0x26432a805b1292 0x19ec3a484e50096 0x512110c4e3003e 0x1d4c15c826f081a)))))) (q (q (q (q (q (w 0x13f40d284e30746 0x69627184e51bee 0x11620e80450161 0x1e1450b83f90af5) (w 0x276c02e82f3061e 0x1614078858b0b1a 0x9ac32a81a50a06 0x19ec3a484e50132)) (q (w 0x12c0438221003e 0x3f1c29b41a580b6 0xc9e00f85bf0a76 0x9bc05b840d0f29) (w 0xac01a82bb13da 0x2822015c3f909c6 0x7340e785c1016e 0xfe401585370a76))) (q (q (w 0xeb42c4858d064e 0x1d4c00f80c10caa 0x68c2f086eb0746 0x24078850309fa) (w 0xcf43c5402b89ca 0x8840d2802b066e 0x26413586551292 0x1394025805b010e)) (q (w 0x1ec00f867b0e92 0x2c6cb8b608057 0xc9c12388d4806b 0x1e1450b83f90b86) (w 0x276c3a685030b1a 0x2d8409c805900be 0x19ec3a485e10dd6 0xac48b830f003e)))) (q (q (q (w 0x21c04c826b0caa 0x139402580c100b6 0x118c2778a1680b3 0xeb403e85890c8a) (w 0x16c2728655067a 0x11203ec04b061e 0x1f455c878b1a52 0x252406280d10f0a)) (q (w 0x1ec04c865500b6 0x1394007804b061e 0xbdc137840c808b 0x3c404d84fd008a) (w 0xc3c01a8059001e 0x19540158145122e 0x21c04c83a30ea6 0x138c272804b00b6))) (q (q (w 0x33fc18087e28057 0x25343d0804109f6 0x19544a4802b0f86 0xae025805b010e) (w 0x304022c25113a5 0x16600f868b0d42 0x118402c86910f85 0x1954326860313d6)) (q (w 0x21c04c826b12aa 0xac0e9804b00b6 0x1ec00f868b0d42 0x1143f1405989ca) (w 0x9ac3508059061e 0x21c04c801f0d16 0x139402580c100b6 0x1f0a015c02b03a6))))) (q (q (q (q (w 0x1a844aa8045062a 0x7d400f868b04d6 0x193417785fd03a6 0x27c461d83090b4e) (w 0x16c4a484e50056 0xae060804b0caa 0x10d41a6824b0989 0x1c8c44788b70efa)) (q (w 0x241437b83a30e06 0x15940928a9f003e 0x30ec19b81d31bf6 0x16342d98a5d0306) (w 0x1954327864d17e6 0x1c8c3f040458a02 0x3af41354059803e 0x1e9c348878480fb))) (q (q (w 0x105c2308ad28133 0x252404c84fb19fe 0xc3c3c2865500b6 0x17c04d40998096) (w 0x74c12d803505ee 0x16405880b90576 0x31342c683d301d2 0x12242778b331242)) (q (w 0x1e9c3c280410132 0x21c32a8949028a 0x12c022830f0612 0x304015801f00b6) (w 0xd627284e300f6 0x10408c80e900e1 0xcf425b898f0f0a 0x122459985b3066e)))) (q (q (q (w 0xc3c18480870caa 0xac02d804b008a 0x1394271807b0182 0x1a445744035806a) (w 0x33fc20b8ad308c2 0x21c01a878509f6 0x13940228309061e 0x304271804b1292)) (q (w 0x195402d807b0056 0x1e4c391879e8057 0x139417781d3064a 0x16345f7804b1292) (w 0x7c32a805b0c9e 0x223a01ac07b0056 0x11600f87231d6a 0x1e1202cceb510e9))) (q (q (w 0xbcc5378175026e 0x1140e98b9718ae 0x288461d832500b2 0x2524272803504de) (w 0x193c2c68bef0096 0x195402d864d0bca 0x138c03d802b003e 0x29942ab826a806b)) (q (w 0x2e5c04389eb1e3a 0x1934280804b14ba 0xac00f865500b6 0x163457684e300f6) (w 0x195402d87c10c9e 0xd43da801f006a 0xc943c2403589ca 0x1c618780458f4e))))))) (q (q (q (q (q (q (w 0x2fbc0258949006a 0x1ec32a805b0056 0x1684038864e806b 0x25240158bef006a) (w 0x1ec025865500b6 0x178411c8fae8057 0xd6044839b0746 0x16c02583c30055)) (q (w 0x193c10d82150ade 0x2e4c304830d0182 0x12c01588251da6 0x257c015c65500b6) (w 0x1df459085b08097 0x2c4134405b886a 0x1d3c45f40718432 0x7c73582511102))) (q (q (w 0x306c74b866880f7 0x3892043c2c3058a 0xef42b8409981de 0x6ec29140c5876a) (w 0xf2c52d41398386 0x13fc42b41a59a0e 0x77447f41bb90b2 0x8e600f868a8443)) (q (w 0x18942d08aa11279 0x14c1a886c88497 0xdcc21d84311b2a 0x13fc68e83e1018a) (w 0x1ba41cd8ce114a6 0x2414384865313de 0x341c0e28e0a818b 0x36bc1604269991e)))) (q (q (q (w 0x1e0c3cd8140862b 0x10d43828b4e864b 0xdce01d89c2864f 0x15d472a858f1179) (w 0xf0e227811a876b 0x1402059ce130165 0x22221e3cbe51686 0xf4e28785091b4a)) (q (w 0x10363d185d70f49 0x3a446d88c0f09e9 0x1e744f0879e8837 0x7c53587530f2a) (w 0x9bc55f43c7878e 0x1e121e3cb43078e 0x1e5a253c797064a 0x1ee21e3c3c709ca))) (q (q (w 0x12de1e384ab8822 0xd2c1de85e90ddd 0x9444bf8d0f11c6 0xef437744cf97ee) (w 0x122c128897f1a1e 0x1edc3d987c3091a 0x1f143d987c3099e 0x1d4c1e981450f7e)) (q (w 0x29ac37b87490ec6 0x9ac00f85e10cf6 0x13943af43bd87ae 0x2443de87b9124e) (w 0xef625b83bd078e 0x10d469d815f08e1 0xe542f086f70e12 0x2a0420983f5068a))))) (q (q (q (q (w 0x221c1e380910826 0x3cd225bc3bd004e 0x13945418ac311ba 0x2440048413096e) (w 0x12de1e383bd0076 0x1f34038818504cd 0x2792267c411016e 0x2ebc01c8bdf08b6)) (q (w 0x99c0c281c5007a 0x133c07f80b700e2 0xf1c25b80910076 0x235c47b4071877a) (w 0x116e44f801f04a2 0x12dc267807107f2 0xf1c04883bd0076 0x332c255407184d6))) (q (q (w 0x1ee21dec3c700e2 0x332c1de89a909ca 0x1c61e3809100e2 0x24dc4e5833f0629) (w 0x372474f841109ca 0x3ab40d482431d62 0x1c41e387b90122 0x34ac46e8936877b)) (q (w 0x349225bc41109ca 0xec25b83150316 0x90c75683bd01fe 0x6a474f8dc91d62) (w 0x1c61e3809100e2 0x12c425486a911e5 0xec0488121095e 0x3fc0048fb5078e)))) (q (q (q (w 0x1c44cf80711b96 0xebc78d8db8862b 0x195438b830d0166 0x16bc1f883f512ce) (w 0x140c048800911f2 0x17dc68440b38052 0x3b1c05b43bd92ce 0x24405983bd0826)) (q (w 0x372c6e782830052 0x190c1e38047152a 0x6bc02340b380e2 0xc543de80710166) (w 0x2cc0d480468167 0x2db43dc40b380e2 0x11841a143158352 0x2e1408f8ddf0c3a))) (q (q (w 0x3fc0d983c1133e 0x6bc0178315004e 0x2db401480370346 0x267407f82ba862b) (w 0x1e9a1dec00b1c8e 0xef427287bd0836 0xf1e24d882e877b 0xef61e380b30779)) (q (w 0x1ee21e3c99f16fd 0xfba18ac3bd062a 0x139c48788f911ba 0x226401d809106ca) (w 0x3e921b2c0ff144a 0x23e4070811b08ae 0x232c03a82170162 0x3841af84b2877b)))))) (q (q (q (q (q (w 0x68c01e8baf0072 0x226478b83bd001a 0x24401d83650fb2 0xe607f83150f2e) (w 0x1ee201ec4550785 0x25479e40398072 0x1f744a840918012 0x1274271878509f2)) (q (w 0x40c0d1c7d90f4e 0x138c7b0435f8f4e 0xef627c87d886cb 0x1e9c3ee87cd0fb1) (w 0x2f3403543c38f0a 0x23453083a700de 0x18dc5b98df880df 0x106e01586dc87df))) (q (q (w 0x1f52254ca7b0985 0x60c50e44b38786 0x2e940d68d20896f 0xe440e78564899f) (w 0x239c2248634839f 0xca456b86d30be2 0x151433d876d0d86 0xe4633d87490b82)) (q (w 0xb2c166860d037d 0x30641488e94837f 0x197c3088dbf0a8e 0x1b440df859b0bce) (w 0x1d243b689ad0b32 0x19ec3bd87710cb2 0x197c3e987c90fb6 0x2e6a2abc5e70cb6)))) (q (q (q (w 0x19bc38f818d0862 0x196414a859b1832 0x1f4c3e487db0ee2 0x70c2f3865b0cbe) (w 0x2a4c32f86130c1e 0x1f9432f88eb0bce 0x184418d85c4852b 0x157e32f854506f2)) (q (w 0x122c3eb84e309c1 0x1d8c2af8557088a 0x122433d87710e92 0x179c316865f052a) (w 0x2d9a14ac7d90fca 0x15142a38ad70992 0x1f243ed86331016 0x23b47cb44e18fa6))) (q (q (w 0xe5419b87cb068a 0x2e6c27e8583156e 0x30427187d7086a 0x16e43ee865509ca) (w 0x30622a3c7e50cbe 0x293c30782cb0992 0x16342a384f50912 0x138435b86370fc2)) (q (w 0x1d8c26387d30f92 0xa5432f867b0eda 0xa563f285e70fb2 0x1612270c4891955) (w 0x39a427a45479816 0x36b4647455789ee 0x172c33f455f983a 0x15be1b18aaf18f2))))) (q (q (q (q (w 0x13e21e0c3c10685 0x321c1e045758936 0x17b41c143c186c6 0xe6c3358a550e3a) (w 0x36544044383873a 0x21da2bdc16b02de 0x31ba2d4c89d15ba 0x27bc2c785730bb2)) (q (w 0x15ce17f86b71c3a 0xeec2b9837b15c5 0x1d8456285c1058a 0x1a2c3628e1d0cea) (w 0x197417f86b7089a 0x37bc6e0437b8b1e 0x15ce31481f50a8e 0x23f2095c12b09ed))) (q (q (w 0x2e5a2d7c033005a 0x1cf427c45b38c52 0x3b41ec45d789ca 0x154c6d043d9886e) (w 0x162a21bc5331052 0x154e32a824107d6 0x26c221bc25d086d 0x392a034c3f700d2)) (q (w 0x14ac1fa45d98a9e 0x14ba2f8c5d30486 0xfa652d854f07d2 0x161a2fec1ad1b91) (w 0x14a420a840f1d36 0x26ea20ac5cf0ba2 0xe6c1f045d1803e 0x9dc21985e28c07)))) (q (q (q (w 0x1cfc3a086650d9a 0x7042de859f1662 0xddc028801d0416 0x1a846b58233190a) (w 0x1d4c32987250d16 0x13fc72883b914d6 0x9de5a38b3c8383 0x37ca1dcc4e309f1)) (q (w 0x24bc66f443384de 0x16f626b84f48b3f 0x1ef43c1894f0f4d 0x1712306c4e30c13) (w 0x3d22309c6110646 0x12ec2d8461989fe 0x179c13d87711d0a 0x4cc7aa8ae68977))) (q (q (w 0x250c71346358056 0x15d2321cd4f0266 0x1c245a7457589c6 0x19264cf8e908c8b) (w 0x3e52327cec50a61 0x4d43f2465b8b4a 0x1cb409b87e48cbb 0x1a6c460465f8e0e)) (q (w 0x63c1a2850311d2 0x2540338245186e 0x3a7a33fc01f1176 0x1e8a341c0971f76) (w 0x1f92348c9f50126 0x1e8a354cd8b060e 0x1f9445087c51cb6 0x1f92368c6551162)))))))) (q (q (q (q (q (q (q (w 0x315c6128d8b0616 0x1976348865d0da2 0x27cc71f809702f9 0x30941798d8b042e) (w 0x1aa2368c65d0d22 0x197457e8691042e 0xa408c87c48d53 0x1f9435a872d0066)) (q (w 0x2aac3488d8b0532 0x197436886a905de 0x1aa412b87a28d53 0x1aa632e86d115fa) (w 0x19fa341c6830e59 0x195431486830cbe 0x231232fc65d0d52 0xfd4207839514b2))) (q (q (w 0xd1445089ef186e 0x22ec27f88e90ca6 0x34ca33fc01f012a 0x1b4629783f50b96) (w 0xf8c03580ab0f45 0x1a442808e3f0da2 0x9140c7865f0cfe 0x230432e8683012a)) (q (w 0x195431388c90c52 0x398c450406b8d52 0x1bdc384846b097e 0x1ac1f98395120a) (w 0xd141b18893086a 0x9140c7867f0da2 0x140434180951c7e 0x189c31488c91182)))) (q (q (q (w 0x1a4432e86a90caa 0x344c460406b803e 0x29bc3e240ab803e 0x6a411e82171b16) (w 0xd8c04787a286c7 0xd8e0058b5f052e 0x10ac51d8a190489 0x26b44f085e31126)) (q (w 0x195446084ff0ef6 0x22ec1b182f31866 0x27821b1c01f04de 0x230450888930efe) (w 0x1ac45d8c331dba 0x34c1448c6d04de 0x7c1b1872d050e 0x3144b48d1481a7))) (q (q (w 0x21c430c862f118a 0x177c4588811115e 0x15c4137877b135a 0x194c4f784ff0736) (w 0xc3c3f240c5803e 0x220c06288c90513 0x34c1b1872d050e 0x3394460806b1176)) (q (w 0x1e8a069c50300d6 0x27bc30c88c51e26 0x18a432988c91182 0x7c03588830c4e) (w 0x287c6b4857286c7 0x232406288c113ba 0xd8c03588831162 0xbcc61285030512))))) (q (q (q (q (w 0x31606988bb06c6 0x15c4529862f1735 0x7c1cd865313de 0x1b345eb859e81a7) (w 0x78c65a869506a2 0x1dec3b3839b1ca2 0xfe424c41e3803e 0x347405584c71142)) (q (w 0x224c0f18053009e 0x34c21d84350862 0x23142c685950b2e 0x1c244f786190ae2) (w 0xe6c48286531ca2 0x195431384ff1192 0x31460a82f71182 0xb3c45788711176))) (q (q (w 0x7c0358883044a 0x54c67a8c4e80d7 0x61c09a830701ba 0xe6c25440ab8f0a) (w 0x171419189ba818b 0x19ec3a4854507fa 0x24ec71641e3803e 0x7c19482cb059a)) (q (w 0xb363698bcf0513 0x3c521a8c1ed1461 0xeb402e8cff00ce 0x3a41b34363882e) (w 0x241433b829d02ce 0x3840aa812500ca 0x108406084ed00da 0x22431c43ad803e)))) (q (q (q (w 0x1bac111853b0926 0x19ec48287e30e92 0x30428083f909c6 0x31ca1f1c01f09ca) (w 0x26cc0208e470bf6 0xf8c135824103d6 0x152467f8421075a 0x17ec72341eb89de)) (q (w 0x96c12b8c72882f 0x9ac21083e28933 0x13bc2a480a50932 0x105c27780ad0602) (w 0xc06045826a814b 0x2941d681eb07c6 0x13bc2a4842119fe 0x27cc109815c814b))) (q (q (w 0xefc09141eb8482 0x7ae0f58cb88427 0x9ac65386390f25 0x1e14070821303d6) (w 0x140458a89050dd6 0x152427683f909c6 0x34dc5d684170672 0x84e00f84ef09ca)) (q (w 0x105c109865b140d 0x13bc2728d37175a 0x13bc2e586208427 0x84e2728d370426) (w 0x1e3205dc4ef0175 0xac3f443ad9c42 0x84c27780bb1bbe 0x4746af8122877f)))))) (q (q (q (q (q (w 0xefc54e86050542 0x13bc0158e471bbe 0x1a3431c42138426 0x138c32a807f07ce) (w 0x1042b043bf87f2 0x187423086210246 0x1084277802b0fd2 0xaf21f1c213083a)) (q (w 0x3cec42f43e7803e 0x26243f18a6d0b7e 0xf9c0a24417803e 0x35043f143e789fa) (w 0xd6c1b1858d0cf6 0x139432a83e70d1a 0x152427683f909c6 0x17941f18a9d0842))) (q (q (w 0x13bc72386210a76 0x105a1b1c01f0426 0x90433d81d30e92 0x3240d881e502aa) (w 0x31b460e81711552 0xd8c28080a5199a 0x28c01d80a906d6 0x118408e8123015a)) (q (w 0xac27184e50c0a 0x10842a484ed07f2 0xf8c54e8213083a 0x13bc310853b1c8e) (w 0x17ec67f40a3803e 0x13bc2a48e470146 0x7c7a840a38426 0x138c2728e32814b)))) (q (q (q (w 0x205c2db8dfe815b 0x7c01584e5140e 0x9ac11187c283cb 0x84e00f867b0e92) (w 0x7c45f85b7118d 0x21242db88428447 0x33f4666818f0566 0x84c11185c5048e)) (q (w 0x19ec3bd87490ce6 0x138c4fd81450a02 0x7c272802b0182 0xf8e00f88f686c7) (w 0x1fc6a881eb04d5 0x11847ca839309da 0x13943c980bb0bf6 0x18742a483f909c6))) (q (q (w 0x156c2e38b130842 0x7c27786210b96 0x1a3205dc4210f0a 0x74c1ca807b14ba) (w 0x195411983dd0462 0x30401584e309ca 0x241437580c10112 0x9ac00f868b0d42)) (q (w 0x72455681ab0a52 0x18741fc8047031e 0x2ec27786211bbe 0x2ab419183628393) (w 0x390431c41eb8a76 0x138c272824300fe 0x1634135835b03d6 0xf8c2df824704a2))))) (q (q (q (q (w 0x28c1fc84e50caa 0x13bc310853b1bbe 0x1d240e480bb0182 0x7c48286eb0cf6) (w 0x72605d80a30f86 0x5140e484fd0579 0x13bc30e85e509c6 0x14ec10941c9803e)) (q (w 0x15413a868483d7 0x4bc16d87151a76 0x1ec43e382ff0eea 0x1c0c49981eb044a) (w 0x82c1d1875307a6 0x95433d87490b7e 0x13bc310853b07c6 0x2f401587c307f2))) (q (q (w 0x28c05d84e30392 0x1d421340a3803e 0x318c0b3407980f2 0x1e3c7108761025e) (w 0xac07a8ed50f4a 0xfba05dc4e3017a 0x1d8c3b682750992 0x19ec2d8877d0d86)) (q (w 0x1e442f382ff025e 0x1e843c387a50f1e 0x2f400f84350f46 0x72601580a309c6) (w 0x6140c481e510f5 0x72451a81eb8316 0x72627180bd09ca 0x102a0f5c4e503d5)))) (q (q (q (w 0xa7c231844301a2 0xcf40c380e31c1e 0x46c5f082c081c7 0x358418b420b8db2) (w 0x1fc7678c350092 0x59c00a813b04d6 0x3a407f80fb1786 0x13bc27680e10416)) (q (w 0x209c0e98d370672 0x1e0c17f871504de 0x1e9409789050cee 0x7c272802b0392) (w 0xcf41a084ed008a 0x1e4c27281c91a6e 0x1e3200ac78f09ca 0x1b0c33986770176))) (q (q (w 0x5433d877b120a 0x31200ac01f0146 0x74c3cf87230c66 0x318c12288fd0652) (w 0x51416383ad031e 0x1e343d2879309c6 0x1dec339867b0d86 0x1fc48287090dd6)) (q (w 0xac2728ca704d6 0x1e8c00a83f9003e 0x122c23640458146 0xd3c25e812914aa) (w 0xf7c1ee82c9068e 0x241437986eb008a 0x28c3d183f90ef6 0x1e1c27287930f32))))))) (q (q (q (q (q (q (w 0x138c0a2878d01ea 0x5a43494045803e 0x16ca024c16b02da 0xe2c58640bb83e2) (w 0x57409a807902fa 0x51a03cc30b02ae 0xb041358a0b03a6 0x3fc32a8cc505de)) (q (w 0x35c0be8b07003e 0x13bc27684e500f2 0x546ba830b008a 0x3442214079803e) (w 0x3160708ab502ae 0x28d403c85e70f45 0x13bc276830b018a 0x61c30084e3002a))) (q (q (w 0x1f8a03cc02b0146 0x1e43c240c5852a 0x110a03cc43503d6 0x180423186d901f6) (w 0xac07180e103ca 0x28c27784ed09c6 0x1e1451a8173008a 0x295a071c07903d6)) (q (w 0x109c3a682f7056e 0x3fc0bb81f908de 0x257428186151bea 0x1e407189a70f3e) (w 0xac27286550b6e 0x7ac0b98045002a 0x51401587a5003e 0x257200ac78309c6)))) (q (q (q (w 0xe4c1ca835b14e6 0x138c272865507ba 0x108406083f90056 0x22fa03cc01f002a) (w 0xa745ad40e39b12 0x60410a821b0d1a 0x19541ad895d030e 0x3041fc802b09ca)) (q (w 0x230a0a3c0150842 0x4bc5b782db05fe 0x3ab412081bb03a6 0x22421a826b0932) (w 0x34cc2498079077e 0x138c27281870302 0x19e438481eb0146 0x241437581470d16))) (q (q (w 0xac00a84210182 0x35b445b4173803e 0xe6c1da417d81c6 0x318c1f141c9803e) (w 0x1e40e480e302fa 0x1dec3b380a307f2 0x51c111865313de 0x108406089050dd6)) (q (w 0x5f600f802b002a 0x26cc67783a11ebd 0xdac01881cd015e 0x23b42b281cf0a0a) (w 0x13940e9817d0926 0x107421080a309c6 0x1bac0a381eb002a 0xf7a018c01f120a))))) (q (q (q (q (w 0x15941a281cd053a 0x138c272849311da 0x30420e80a307f2 0x36220e4c0150842) (w 0x91c2e183e30ad6 0x72403c817d053a 0x51c11181730062 0x19ec48287490dd6)) (q (w 0x28c1fc802b03d6 0x7c00a84210182 0x223a018c4e3028a 0x27e43758f49028e) (w 0x225444883a3120a 0x1084060802b09c6 0x1e600f8031002a 0x5ce00f84350dbd))) (q (q (w 0x5f609782ff05b1 0x28c46081731185 0x72601580790062 0x124c45d81731179) (w 0x9ac14e825b1a66 0x33846ca808903a6 0xfe427184e50e16 0x5421080c10146)) (q (w 0x194c4f780790062 0x7c0a381c90056 0x1de2018c01f125e 0x1e600f84cb0b32) (w 0x51e096839d0989 0x5ca0e4c12907b1 0x2d9c25f41cf89fa 0x7240a38a550cda)))) (q (q (q (w 0x241437986770e12 0x22bc40884350ef6 0xcac1a3834f039e 0xbfc16d41f1803e) (w 0x5cc051885d025e 0x259427e868b0cf2 0x83c4d3858903a6 0xf7c03f899504d6)) (q (w 0x7c41ed83950caa 0xc42888cff088a 0x28c00a84210182 0x7c600f802b07f2) (w 0xc427e84330bc5 0x9ac58189948417 0x137c69d88490416 0x111427e885f1762))) (q (q (w 0x1084060851119fe 0x205445983f9002a 0x82e01884350056 0x2654109cb0307b9) (w 0x182c15942158112 0x21240c780f51956 0x15446998df30a6e 0x178c137820b125a)) (q (w 0x19cc27e84351736 0x85413588c9135a 0x7240f888b3102a 0x1dec37986770e12) (w 0x138c05189050dd6 0x144467f844509ca 0x5421080c10062 0x82e00f802b07f2)))))) (q (q (q (q (q (w 0x360445e8d790a41 0x13f40f888c70416 0x2414375877b0ece 0x28c00a84210062) (w 0x51400f802b09ca 0x56018850109c6 0x2a1a018c2591b35 0x7c410827b0456)) (q (w 0x7c600f83288147 0x1842105c01f0c1d 0x7c2e14215803e 0x8ae00f85be8437) (w 0x1702119c01f0c75 0x7c31b4241803e 0x96600f85c484ab 0x29da15bc01f0d8d))) (q (q (w 0x7c3e542bd803e 0xca600f88e685b7 0x1dea1b1c01f1565 0x7c329436b803e) (w 0xb4e00f82d2873b 0x1c521d0c01f11d1 0x7c6fe43ad803e 0xefe00f89fe876b)) (q (w 0x32121ecc01f1ca9 0x7c76143e7803e 0x102e00f882687df 0x270220bc01f1d95) (w 0x7c742441d803e 0x110e00f85688867 0x260a231c01f0cf9 0x7c410446d803e)))) (q (q (q (w 0x12a600f87388933 0x394225ec01f0b6d 0x7c39144ed803e 0x141600f870a89df) (w 0x16c2164c01f0591 0x7c1c94529803e 0x151600f8ee88727 0x16a02cc01f00b1)) (q (w 0x7c775405b803e 0x154600f85a88a93 0x3ad21bdc01f06f5 0x7c1c84561803e) (w 0xe0e00f83828723 0x167a0e0c01f0381 0x7c3094565803e 0x7e00f84ba8ad3))) (q (q (w 0x11627a804509f5 0xdaa258c4b11a21 0x179c10a44bb8ce6 0x1626244861e8ad7) (w 0x166612d82570021 0x167e1ce84ff1c79 0x17622d4c87d10fe 0x215a11acc8f046a)) (q (w 0x5622d8c8590742 0x35aa09fcc51027e 0xb8412045b38a7a 0x2664419421b8436) (w 0x2f7a170c85910ae 0x1bdc35f44d389a6 0x3c640c645b78bc2 0x49e3658665024e))))) (q (q (q (q (w 0x1ca4334859b06c5 0x49e17f8255024e 0x6341b1830315dd 0x1a8c38c871b0d0e) (w 0x18f428d81270502 0x20f42348377139a 0x26b43b688350fda 0x70c11c867906d6)) (q (w 0x179c37387630416 0x3cc2448a4f0596 0x2fdc0a2412781da 0xb2c0938bf48597) (w 0x178437b849d028a 0x181c5278eaf0912 0x312c2f041278912 0x514181c9fb0597))) (q (q (w 0x49c423849b095e 0x106c3c641278912 0x20fc09388490f5e 0x2c21b1c83b024f) (w 0x49c27d449b822e 0x3eac00a8e828a37 0x7c437386c28b37 0x248468084fa8b7f)) (q (w 0x20fc72d883a8b83 0x1ab449045c38f9e 0x3840a68e7c8b8b 0xc5e10b83168b8f) (w 0x307c03b80a91f55 0x170c3c640a98086 0x170c272883a8b87 0x170603b85c08b97)))) (q (q (q (w 0x2102307c0410162 0x14dc2c687491a1a 0x292c1ea86e7108e 0x4842758921095e) (w 0x26c0078063021e 0x73412d81c5108a 0x20fc123809f04c6 0x43e02084e3002a)) (q (w 0x172c08785c10171 0x170c00a860f0082 0x43e41f87cf1076 0x1dc49085c70235) (w 0xb40938120838b 0x20fc020860f021e 0x170c41d80150f9e 0x736374839c821f))) (q (q (w 0x2852087c10f0f19 0x19543538395086a 0x1f3c03a84e3028a 0x178438482170f1a) (w 0xd2275c5c31076 0x13ac4218b051206 0x8e4350822f03a6 0x91c27181450caa)) (q (w 0x20ec2e58d63106e 0x16e413382170b86 0x358201ac819021e 0x99e27d8c1f0086) (w 0x1f3c3c68015107e 0x309c09385c31076 0x20ec01a884504c2 0x99a01ac78d021e))))))))) (q (q (q (q (q (q (q (q (w 0xd412b8c2706c6 0x20ec00a87cf107e 0xd63c6810f0b86 0x307c02186990171) (w 0x1f3c41f836309f6 0x1e342e1883b002a 0x307c28d4127806a 0x309c03a80b90086)) (q (w 0x43c3c68035024e 0x20fc2e1883b002a 0x30fa01ac7af0f9e 0xac18788f10796) (w 0x26f41e283f0821f 0x104c70d86630a56 0x206a093c0930486 0x9ec4284267883e))) (q (q (w 0x47407482b7856e 0xd8e0c481330f72 0x2d241e2c2610f2d 0x2eea275c5ad083f) (w 0x6241a187970832 0x9ec29444198b5a 0xca415b885108ce 0x10642308d310fca)) (q (w 0x5142d6836309d6 0x2bd215bc1890266 0xadc2f281890266 0x16b40c48133083e) (w 0x369c2da86508267 0x34c4189838d070e 0xade0c389eb0b5a 0xe342da8b0b0ba9)))) (q (q (q (w 0x234422b84d30686 0x1742194c5ad0312 0x194410b85cf0a76 0x27ac15b87e50652) (w 0x16b40c381330912 0x61c1868cc28267 0x85c5d58132842f 0x76c6d341338b5a)) (q (w 0x4ce09986550056 0x76e0c4863503b5 0x18d215bc0c30ca1 0x4ea186c1330312) (w 0x8243ec807518a2 0x19444f5846108a6 0x13643ec4209830e 0x2d2440f84190412))) (q (q (w 0x16b41e282171d7e 0x4ce09981db061a 0x369a0edc2a512b2 0x190c0ed42098caa) (w 0x4cc0c489d70412 0xc4c16387e483b7 0x2ff2099c1db0266 0x99a0edce7b12de)) (q (w 0x1e5c2d683ed0ab2 0x76a104c1330fb2 0x62409982090056 0x76e1fc85648267) (w 0x2a2a104c19907cd 0x85e32a87fb1072 0x51424480e90595 0x10c54b8d611dda))))) (q (q (q (q (w 0x1ee43cb8899163e 0x98403a80b884cf 0x98c2ae85d2861b 0x10c133830d0026) (w 0x22643dc8b1f0d56 0x99e3ec84d90f2e 0x3492194c1011001 0x10c18682631ac2)) (q (w 0xb4400430d8fb2 0x2dc0a6806d0236 0x1ee4021830d195e 0x99c1a187970d56) (w 0x99e3ec84d909b6 0x99c24484a10f59 0x136426387b90686 0x99e44c87d909b6))) (q (q (w 0x1ee2186c0a30591 0x54a1b1c7a709ae 0x1aec06143c5824a 0x1f643c2802b06c6) (w 0x10bc226863c8187 0x2d4036817086c7 0xfb612f8c430ce2 0xc740e98c5f055d)) (q (w 0xdac339896b0932 0x106613d83a31266 0x140220fc44f087d 0x5dc672442f83ea) (w 0x147c2f0443f8bfa 0x1c1c2178aa288a7 0x63436a859c885f 0x2c5479b8b8688af)))) (q (q (q (w 0x134e3208a0c88cf 0x25b42638b1710f5 0x39c45486271292 0x22d2275c5150a22) (w 0xcec17c82ff056e 0x2bea15bc5150a2e 0x62c12385d50842 0x14542898189030a)) (q (w 0x1ef228dc251115a 0x5ca28fc5171c8e 0x13ac454881709fe 0x6240c2818b01ce) (w 0x13ae28884350a2a 0x1c416580e91dcd 0x38543fe82d310f6 0x1c60c581850312))) (q (q (w 0x7c2295cb431151 0x182c313864b05f2 0x13fc0b9863d116a 0x9ac28d80710a56) (w 0x10d437386c309d6 0x22c428a851703d6 0x6243fe8e150a3e 0x31f2038c1850316)) (q (w 0x62c0c281f1844a 0x22b41fc822a89d7 0x15045168949042e 0x5cc1b1887b116a) (w 0x13fc5b781d90ada 0x24041b78c831152 0xe541db84eb04d6 0x74c2638d3b0f7a)))))) (q (q (q (q (q (w 0x2c8c381867504ea 0xe8c1ce83ad0816 0x200c28a833f0676 0x4bc15b8e1510d2) (w 0x6243fe843510aa 0x22c403881850316 0x108479540718a3e 0x6240c5818515f6)) (q (w 0xb341ba8a9883b3 0x132c54984310bb6 0x205c49c84c50986 0x16146418625072a) (w 0x200c28a85070a22 0x6140c48e1510d2 0x16ca10bc8b10316 0x22b410b88a91a0a))) (q (q (w 0x1c0c1b5876703b2 0xe7433a83a312ae 0xeb413a86e70d86 0x385420581d31162) (w 0x6240c58185056e 0x76628f8855025e 0x6142438c6b057d 0x40c3de421789c6)) (q (w 0x39c6f88441042e 0x76403885150682 0x12743de41d98a22 0x13fc54c8345167a) (w 0x22c41a081d91152 0x1d9c03884e30a3e 0x6140c48e1506d6 0x10847b041d98316)))) (q (q (q (w 0x138c3ee83250f7a 0x1c40ec88ad042f 0x35dc210826480e3 0x144c0c481850b9a) (w 0x63c31f41d98a2a 0x56c0448231132a 0x146c1a083f90f36 0x1444289892304d6)) (q (w 0x8c40c7853082b7 0x99628985110112 0xfcc1ca84350551 0x63c1a2823100fe) (w 0x2abc298852f0ffa 0x56c132887b0182 0x1bcc38189470dd2 0x7641b583a3073a))) (q (q (w 0x1c4491826b0a36 0x62c0c285130a22 0x187c15540718312 0xaf433984891c42) (w 0x614289851706d6 0x1ff441f81890316 0x6240c58185155e 0x144c298818f00e2)) (q (w 0x2ecc68e415b8a22 0xacc3de8165093a 0xe8c1fc86730e06 0x20fc4548cdf06d6) (w 0xadc09786b282cb 0x145428880e710aa 0x39c0e6816481cf 0x21ec67c8f270556))))) (q (q (q (q (w 0x6240c5818502b6 0x2b54298818f107e 0x1c04288851300e2 0x1ef20adc5130a22) (w 0xaac15980e91802 0x6240c581851e4e 0x267c1554165907e 0x7660c481850316)) (q (w 0x321c0ad860310f5 0x39c56a415b914e 0x262c453815b1152 0x1d9c3748217115a) (w 0x5941a2836b073a 0x76425d8e211116 0x1c441f899f1162 0x8544af8daa81cf))) (q (q (w 0xd1429a8e150a3a 0x9ec21a885508e2 0x614288818b03d6 0x63c45885130312) (w 0x1ff407a86f30eca 0xdac0c2818b0312 0x8e407a86b10562 0x6140c481d90ffa)) (q (w 0x1c441f899f0316 0x14c4453415b81ce 0x144c28889391d0e 0x6240c5818503b2) (w 0xdac3b280e7031e 0x85c456899f1162 0x30a073c07102b6 0x10ca0adc94909ae)))) (q (q (q (w 0x215415b8165825e 0x1c441f815b0c4e 0xbe42df407181ce 0x1c6038889881cf) (w 0x3a47d3415b8836 0x13043cb418580fe 0x23447c83f08313 0x76608187828317)) (q (w 0xfd20f5c4f90f71 0x23408184e70956 0x11d44178ed903b2 0x5520ecc42d019a) (w 0x62a10bc05d00ce 0x11ec216418b80e2 0xca421641d983b2 0x2e24132c7b9019a))) (q (q (w 0x10b423d84e70f2e 0xaae47a85768553 0x15bc04a80691c7d 0xac628084e718f6) (w 0x6dc04a80691871 0x6de273882d0562 0xfdc0338f9d0fb1 0x2b2c0db8429011a)) (q (w 0xaa40ec882d0066 0x2cf42288455067a 0x10b4273847508f6 0xac610b87d8836f) (w 0xade04a80690489 0x55410b805707ed 0x59c051885080af 0x15e01a80571c22))))))) (q (q (q (q (q (q (w 0x15c02f806707ed 0xadc13585e10cee 0x2cf4228845501d2 0x6dc273847508f6) (w 0x15e0ec82a9085a 0x13fc1b5827b1a31 0x19e3a386c10fe6 0xb6273802d07ed)) (q (w 0xebc01680670fdd 0xcf4066842b00ae 0x139c23a847b167a 0x140421681b718f2) (w 0x992016c1d90552 0x1154228802d014e 0x11ec23a84e7167a 0x3bfc1a1402d885a))) (q (q (w 0x2340c583a700ba 0x13ca02bc07111f2 0x160432b405d9452 0x4f4228804480cf) (w 0x76402e80710822 0x139c23a802d019a 0x125c479402d885a 0x11603884e708f2)) (q (w 0x1760398b7902b1 0x852039c071129d 0x1c41a140a3909e 0x62e0388940819b) (w 0x246a0dbc07111c1 0x1c409e41d980e2 0x85e0388a22827b 0x23ca132c07111d9)))) (q (q (q (w 0x1c451342a980e2 0x4e0388012856f 0x32008c0710021 0x1c45ed400d80e2) (w 0xb360388bdc857b 0x2ffa192c07111a1 0x1c45c2433b80e2 0xd060388c40867f)) (q (w 0x305a1a1c071163d 0x1c448f43a780e2 0xfc60388812875f 0x276220dc07119fd) (w 0x1c45e8442980e2 0x11d60388cb8885b 0x373a23cc0711b5d 0x1c46ec447b80e2))) (q (q (w 0x12ee0388db08957 0x396a260c0711d05 0x1c46e644c380e2 0x13ce0388e0289d7) (w 0x3b42283c0711591 0x1c460f451180e2 0x145603886aa8a27 0x31ca28bc0711ef1)) (q (w 0x1c47d1451b80e2 0x147e038859a8a3b 0x502295c0710e55 0x1c43a1414180e2) (w 0x14d6038873c8a63 0x244a29bc0710f99 0x1c4498455980e2 0x15b603888f88abb))))) (q (q (q (q (w 0x30722b7c0710e69 0x1c411f457780e2 0x152e038854a847f 0x25e22c0c07115b5) (w 0x1c44b4459b80e2 0x16b60388af08b3b 0x175a2dac07112f9 0x1c457b45c180e2)) (q (w 0x157e038855e8b87 0x39ea2abc0710aad 0x1c405645c780e2 0x16660388598815b) (w 0x17122e6c0711ddd 0x1c405445c580e2 0x71603881c48153 0x54a038c0711535))) (q (q (w 0x2b9417845cf81be 0x29e22ebc2f9063a 0x84c1ef45fd92b2 0xf7e23d80468427) (w 0x2fe2301c4731939 0x30a2305c86301ea 0xdac4d6832f0662 0x9ac0ee84ec8c1f)) (q (w 0x18464258331065a 0xb655d802d17d1 0x1bac0e98d1507c1 0xcb419585e109da) (w 0x97c3c846138662 0x1bac70f46158c26 0x187e196832b0bc2 0x1856430861504d6)))) (q (q (q (w 0x1f4c43281410f65 0x18cc27288648c67 0xb6c43146158c2a 0x219427284e310c2) (w 0x18ce197832d0656 0x18d6197833113d1 0x18de197832d1669 0x114a201c4030c69)) (q (w 0x2d0c436463581ea 0x100c42586330c2a 0x18ce30f88608c2b 0xe7231cc4031095) (w 0xcac35e463b8e4a 0xb142df463f8662 0x192c3ae82f90d0e 0x1fd44338607176e))) (q (q (w 0x18f42f282510666 0xdac4d685e304e6 0xcbc198861510de 0x376c2df433390e6) (w 0x189c1998871058e 0x2964137858d10e6 0x74c0eb85e30ae2 0xe7427689ad13de)) (q (w 0xcbc198832d06d6 0xcce30a886f04a2 0x179438482030c99 0xcc4196863d0bc2) (w 0x21cc0738629065e 0x94443882c70c1e 0x1eca073c61510de 0x18fc435802d0946)))))) (q (q (q (q (q (w 0x1bcc3b388610c16 0x39c40e836b0c3e 0x18e440e833310da 0x80e1ff863681cf) (w 0x21b443c82e909d9 0xab45fc84e71686 0x149c2f1853f04e6 0x1d9c4d689ef0a42)) (q (w 0xb3c1b5839d0de6 0x219c198832d0656 0x39c112832f0006 0x21ac31c861510de) (w 0x16ec47e88788007 0xf841ed818f00fe 0x1ba44f785210a4e 0xcac1b5839d0ece))) (q (q (w 0x21ac0738331065a 0xc430861510de 0x1bdc30540038c72 0x1143d942ad8bc2) (w 0xc156802d075e 0xc04987908007 0x1c84439400381ce 0x16340e9825b0aee)) (q (w 0x13b430982ab14b2 0x27bc198886d10f2 0x212c3c88ead073a 0xf8403f80e70806) (w 0xc43085e10dd6 0xcb4195861510de 0x212c30584e31686 0x178437b840310ca)))) (q (q (q (w 0xcbc19884248007 0x39e101884a808b 0x1842101cb691db5 0x21cc5d5886d0096) (w 0x1eca155c8650c1e 0x21c431e85e51c8e 0x219419783310556 0xaac27286328557)) (q (w 0x66a155c81d10ca 0xcac29388cd037a 0x89400180010662 0x37cc43540018556) (w 0xa04351868f0002 0xdac13782930ece 0x1419880450c7a 0xaac0018835065e))) (q (q (w 0x109a000c0e7059e 0x62c08784f70282 0x135c0158a4302b6 0x161838c808007) (w 0x11629481b90595 0x392073c6290a01 0x84442d40e58242 0x66e2fd80cc821f)) (q (w 0x6d647e89150369 0x146a0dcc3c70c41 0x7d448a8cd7184a 0xaae30487b8837b) (w 0x12aa06dc43d01b5 0x2eb2156c4dd08a2 0x80a174c55b0682 0x141f842038c52))))) (q (q (q (q (w 0xbc41798cd7197a 0x92e12589e68657 0x1b22196c62706e1 0x12fc262804d169a) (w 0x12342458a55076a 0x1be2026c001086a 0x12441f084c5041a 0x3e6a106c00114aa)) (q (w 0x89c402432f8dee 0xc2113c16902de 0xcc632a8cad1ba2 0xac199c4bd1179) (w 0x22dc43e888d09d2 0x92e12585b486e3 0x12fc22484cb12b5 0xd1c1a786650706))) (q (q (w 0x2b440e4814708a6 0x138c446843515be 0x19dc37b87091136 0x22f445288050bc2) (w 0x140c1eb86550496 0x456c43af8002 0xffe24484fa87b7 0x132426583db08d6)) (q (w 0x7244528805098e 0x1c240a386770dee 0x196445d44038bc2 0x160c548858d05d2) (w 0xe5477e8bfb1746 0x2d3c25f812510ae 0x1c243ef84031646 0x138c44684350bc2)))) (q (q (q (w 0x195412588bd002a 0xba61d7850307ae 0x163411982f902b1 0xba451787691ab6) (w 0x8ce314862d0a06 0xebe3d08531113d 0x4720e6c1cd1329 0x2ea201c0d7093a)) (q (w 0x2a40e240bb8616 0x71625685128153 0x10962f086eb0425 0x7142ab44ab87f2) (w 0x13d4268813c838b 0x7160e284ad89f2 0x3c00581351ded 0x1f0c26187a089a3))) (q (q (w 0x13ec68885128ab7 0x16d448485c48b6b 0x35c07d855b002a 0x216a2adc7a10f86) (w 0x1d2c3788db50216 0x12bc2e28cab118a 0x156c422800b0912 0x42e21a815b01ae)) (q (w 0x140c5c581731189 0x144c651876909fa 0x2244111810b09f6 0x138c060801509ca) (w 0x56c4638531001e 0x2c8a085c7a10986 0x3f42014223898e 0x156e2728c488a63)))))))) (q (q (q (q (q (q (w 0x1f0a039c4e300e5 0x2712085c7e30216 0x43b545b58002 0x1716000866a8b77) (w 0xcd2304c0010cd9 0x44ad43358002 0x183e00086d28c17 0x1992308c0010d11)) (q (w 0x400346138002 0x15060008540800f 0xdf230ac0011bf1 0x437e437d8002) (w 0x18ce00086ee8c3f 0x6fa1bdc00106f5 0x41c841bf8002 0xe0e00083828723))) (q (q (w 0xa220e0c0010381 0x18a40de40018002 0xa262728556837b 0x92a05dc1870175) (w 0x3c055424b8c4a 0x1e142d687a68157 0x115408e45578fb2 0x9f415a444f889e)) (q (w 0x16b6309860a88ab 0x138c3e3849d1479 0x2546e246379146 0x35aa04ac1f70756) (w 0x63c1d046398c76 0x6ac0498c428c77 0x1ec40be87c68c7f 0x2c2321c3a31266)))) (q (q (q (w 0x2dc505464b8152 0x1a740448231048e 0x3fc13582bf031e 0x190c06080151202) (w 0xac1ce89471bba 0x912321cabf04de 0x1f1c13582ff1d42 0x2ca407480ff0c2e)) (q (w 0x17841d186771266 0x4bc0d78ddd0056 0x193632180c1035f 0x1934328cc2f0f61) (w 0x6bc3da46438c86 0x6be3288c2f09ca 0x14ec3c98d6d0f39 0x1f52326c5d3016e))) (q (q (w 0x22405887b50152 0x19341238231194e 0x540c7869d0066 0x192a054c4e5044a) (w 0x1e4c07f864b8076 0x139400a87b50faa 0x1946137817c8c9b 0x2a43268e891785)) (q (w 0x138c05e8ddd0c86 0x1c944a385e10cee 0x1e0a054c1af073a 0x9742ac81af958e) (w 0x6a412282431886 0x377400480a904d6 0x192c3c740a98c86 0x2a43d880ff0fa2))))) (q (q (q (q (w 0x114a054cddd002a 0x3ae42f14643886a 0x1c7c352818d0bba 0x51c3d486090b8a) (w 0x19dc21a84bd0392 0x26b42f087090dee 0xb3c00b82a506d6 0x30bc3e385190152)) (q (w 0x139461787b50056 0x1ed200bc4e3028a 0x1bdc3df81451f36 0x138c07480ff0bc2) (w 0xafc325c4e5002e 0x11ee054847b0c9b 0x86411880b1194d 0x8e43508015048e))) (q (q (w 0x2dc653421989ca 0x8e435080150462 0x5405b465389ca 0x1f04072811e816f) (w 0x158c31c8339071a 0x2dc50485d30a76 0x1a7401782190ca6 0x2c1b8864d031e)) (q (w 0x138c3258225002a 0x6040c384e5002e 0x2423d8a1b08f6 0x5c28180a909ca) (w 0x14947c5814481cb 0x28242e9853b0c72 0xbc10c8653016e 0xdc4326818f0d3a)))) (q (q (q (w 0x1c9407283df1436 0x241128503073a 0x2a427184e5002a 0x377412240b7802e) (w 0x2dc13581a903d2 0x3a47da40e58152 0x223a08fc0091f36 0x43c08f88950c32)) (q (w 0x2dc13582cf0182 0x27bc2f086f706e2 0x5c27284e3073a 0x310a087c0a90056) (w 0x6bc28d408f811e 0x23c004824304ba 0x3940878ddd0352 0x9ac33080b704d6))) (q (q (w 0x13940548017016e 0x41c1d340098012 0x23e1cf8be2802f 0x14e16b805305b1) (w 0x1e8444f84c30f85 0x107c06a40a98fc6 0x3562198034816f 0x157a072c33f0245)) (q (w 0x43e5528bad0bf6 0x19e44ea831d05ad 0x9ec1b582390ce6 0x48e0e0859e823f) (w 0xed20d7c0e91f35 0xf1c55241c1869a 0x195471d4219834a 0x1f547b482f084bb)))))) (q (q (q (w 0x33541a842d9849a 0xd461318f2085e3 0x3e20d3c1a717a5 0x22c1f640f9800e) (w 0x176453a437182fe 0x131c15789f112b2 0x13bc2c685510dea 0xe3641d81d3113a)) (q (w 0xe3409280050fb1 0x30b40d088011a4a 0x22741cd84ed12e6 0x74c0f481f3031e) (w 0xa7412189a30f2e 0x1784384865500fe 0xe744f782390d62 0x14ac393832a871b))) (w 0x68632a81a1035a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,517290348698313165347014244998051808018466),(1,1139534413333504153),(2,9224214309501433757843),(3,1769933346462318598),(4,123710024900743),(6,98967590600839),(8,98967590600843),(9,98967590600851),(10,15101321425),(11,968387731620216967),(15,563016477901807671),(17,1058448727910498350),(19,123160269013145),(21,16980386015),(22,127008090284239),(24,1085496714558021798),(26,1490998),(28,123159195345031),(30,959382729375531144),(31,7969898747490334834823),(34,1121444141474398230),(35,136901748514982),(36,247723820377620494),(37,16980385979),(38,471006293541822030622522963700111489777670),(41,1414163272303001611),(43,7822351841237635571851),(44,963883577740214322),(45,9224218816396844040279),(46,61964384996719718646792331),(51,129207516094635),(52,8634076139426088837262),(53,74961887160650264221007992),(55,8191291231262745960587),(56,7933018772341022417032),(57,123709487816849),(60,68727262289997),(61,76171182126836992964960303),(62,100617260703790),(65,247614305056168015556996513807),(67,7870322672225898957079418149060642),(71,13355924648407215857675),(72,8486434621845811880075),(74,9224430496578943705227),(76,11437373171306787553299),(81,13873086573689103515704),(82,1441214007192518703),(83,1008927275360616587),(84,16107946096),(85,102816485105808),(86,8523409194577598709928),(89,963884132261617799),(91,65592121722282586550730899),(93,1058448728984494237),(94,14362820694),(96,131956496654414),(97,16980353180),(98,136355549249661),(102,14228750536),(105,563008783870738511),(106,100059585142810),(108,9335137998015349252265),(109,64987621918987124745617555),(113,9150666053128802877545),(114,1121508467670155400),(115,16846184635),(120,8670987650768647307402),(124,25993897523209520810115078),(130,8191327264458348617875),(132,1414228700761120794),(133,131956496031856),(134,136903627759817),(135,9187564043225643262124),(143,32439284350998),(145,2515283741154743727621145616498722),(147,5111763977948954719381432126767249),(149,1085491220154286256),(152,1139547611097399374),(153,139104395567159),(156,1612345298024603689),(157,8117414171427267051666),(158,123709286916303),(159,8117414171427266986122),(160,1085491220153868441),(162,1753174),(163,190221015179275),(164,8892253978219175354504),(167,707149813825380413),(168,8117274542246364078220),(173,139103321661585),(178,4027015223),(184,91819019944070),(185,68727597711447),(186,98416089710726),(187,124804368777350),(188,14905419600110310195234),(189,92918531571846),(190,172631714652210),(191,99515601338502),(194,157240565883023),(196,1008920125783531654),(197,139103322103961),(198,194620672491619),(202,13208413748962376736809),(205,1121531011081502901),(206,100616656707630),(207,96218610016391),(208,571995702664164215900150669466),(209,14429683862),(210,1121528813870227632),(211,136904701305001),(215,1540314092601532495),(216,8523413684433464967302),(217,69521425919072438211379367),(218,71032878246906568029356166),(219,119311441690777),(220,136904768676044),(221,1053968769124950074),(222,1058448728514576526),(223,4237642504136567911247601883830629527078772770),(224,463918595677175822),(226,1013431975841865881),(228,12766687287315572318227),(230,43985767284783),(231,124802959351895),(232,1121528813870391449),(236,8191349782456284356758),(237,114906146398278),(240,69521425955103986492752072),(241,544997683225026633),(242,68010305411922267738923087),(243,10994736881380184383498),(245,122060287901848),(248,8486340044054479568943),(253,837765199746654346),(254,96768433111086),(255,9187491980683803000977),(256,1053944578930204810),(257,71031328720404924974973062),(259,1414190210337841178),(260,463901001410535466),(261,1693419988130267224),(262,31608697295081083497559548320765085310624253231110),(263,1058442131310518414),(264,1080966727188471920),(265,6774572421924750987607332689690638),(266,1693419988130267192),(267,123709622509772),(268,9187577559523090161840),(269,61146921975065661993044060364001869858),(270,76170444040882567483965588),(272,91277847448039477437923375),(273,14831771674),(275,1612415116274950179),(276,8855491110951476633678),(277,1657386792527921232),(278,1360149213027319846),(281,34713284537266938283679008282407652727526427164751),(282,623997044324487282064853688491),(284,432),(287,72844680538322124993282214),(288,1657386792527921200),(293,1139543212648317134),(294,7600909841513789587534),(295,13577348635934796931113),(297,97318390079534),(298,1711436585663037500),(300,1657386792259289136),(302,8670987650766634082443),(306,9150666051479267770566),(307,139104395985117),(308,75264524664630714949877934),(309,1425454),(310,72544219934816898037104779),(312,584374197137547170310356443276),(315,72846488494902077646602441),(316,9224435015574619799753),(320,11289668611578937106450),(322,102266863665299),(324,123709823770777),(325,100067639189650),(326,102266662445202),(330,136349911851121),(334,96768432398351),(339,1117005969499996217),(340,8191331766408306016398),(341,14899929240),(342,76170591776987287626809494),(344,1008927276434358411),(347,136904298930380),(350,76171514199766512648708300),(356,1745010702),(357,5906292758),(358,1139543212648243404),(361,56630755123279),(362,916185040805901156987932467227),(364,619032286222284309722379108430),(365,391858252860178502),(366,32438948806682),(368,886435798775119776134115835951),(370,9187564043225508741272),(372,72846451637447675584757839),(376,72544220164528519129718957),(384,79724190720046),(385,963870386016682071),(386,307039355139028688265558687778),(390,265742617738952726),(394,136903090692231),(395,1135011022429913265),(396,1008903083084841096),(400,1085494517682217105),(402,14832836817),(403,544986138285662263),(404,8265109703064537940106),(406,1139513521673158810),(407,1932100870829891606),(408,8892389112048264798381),(409,9298194899894627131471),(410,1805998431794724936),(413,76473782584192613549408465),(415,136903761952921),(416,9187564045425740357849),(417,139103053611165),(424,1085494517749325969),(426,12027664488512367419398),(427,12027736546106405347334),(428,972894628037730454),(429,9224435015574619824334),(431,14429905052),(433,53882311598165),(434,123709488234649),(435,1121513415740956822),(437,420),(440,4888575752246745695502678029901958),(441,7969745625102869995655),(445,2535581007247792588184224021217314),(446,1823983689890152463),(449,20771256487531676735806756017280270342),(450,69521130730605173787492486),(452,32439351566358),(454,4543811934742075066755660116516879),(455,67103279127421206809239691),(456,20771641885508445931559939152342745122),(457,8634112172063478898702),(462,424),(464,58830784872486),(465,416),(469,9224430507025914781835),(470,32989308665882),(471,1130535458402672752),(474,43435675926542),(476,123709555400912),(478,122060287901852),(479,481918149437308975),(480,571995401465889127551577735270),(481,1695900),(482,846763051541692443),(483,136903762043084),(488,1080962878159519856),(489,24832032869),(492,58830784905258),(493,2028456387322359838346022978994186),(497,62129386946608),(498,8892389092256384262289),(499,26391433527334),(500,75264524642109966758838415),(502,596749969535240828280741437582),(503,463901001410535438),(504,98968060395688),(511,123709823778905),(513,8302003193411114549395),(514,132503433502889),(517,32989308600346),(518,13651725658000271794226),(522,4888645093211510583189242364878991),(523,3948067150369521066031),(524,788208004075282458),(525,123709286916241),(526,931005871798895159290219675704),(530,247614305093066008950760161294),(532,132505379938511),(534,121510599155912),(535,1040445325926850695),(537,32989308706842),(539,72846451641945226757922985),(540,188022327394323),(543,581901641531112301753147728010),(545,15385147571206043172946),(547,503638508511075218679651362702857299361826),(551,117112149581974),(553,47834259308566),(554,1396146123604934675),(555,33853944816855327812714540),(556,990878239617548315),(557,9150666050929376755759),(559,1080977165501472815),(561,463901001343385614),(563,9187564043226314358990),(566,6174687258),(567,1126029113486319786),(570,810744701695393960),(571,139104395993295),(572,842273747646120104),(574,16711835794),(585,8560329705974331482318),(588,32439284351002),(589,65591900248760962237186188),(591,14020088512500718198876),(595,16175054992),(596,463919145969901590),(597,517489162776891135264353828878),(598,1013431976446255261),(600,9187383856355165241489),(601,1278030),(602,1139513522277163178),(603,131953543487632),(604,5030592245946530158944270576828599),(605,1121520017106133149),(606,68726658097231),(608,1013431976714248337),(609,1013431972486389905),(615,9150666051479267565703),(616,1139513522344140947),(617,563012083009683516),(623,1666385744035799095),(624,1540350375411466295),(629,842273747176325270),(630,58830449360938),(633,98967590625448),(640,1917155),(641,1884387),(642,481941790816600143),(643,76473708761179823500034248),(648,9334894775043940892811),(649,123709890822301),(650,132505379938449),(651,842273747377684630),(653,810744151738220686),(654,63172167046141984365445256),(655,1013430876128878737),(660,7785300018),(661,6973711529761297465501),(664,1013428124195692691),(665,72846304045474638944657577),(666,8191349783555661750414),(667,123708950913169),(672,299613227610234533879222730786),(673,999913480377688079),(674,481917599077490714),(675,76171551088751611135631530),(676,481918149437284378),(677,72846082459341030761373841),(678,891425031574052344718489354278),(681,71032730835097308901007530),(683,13892968604),(684,98967926169768),(685,123709823770769),(686,995407678103797908),(687,9187564043223227007144),(688,7785340978),(690,58829241442374),(692,113652604392412726822764624),(693,1693422187489067064),(694,116562259992721),(695,75564763632450092364177547),(697,9298240006267967332527),(698,136904298914000),(699,98967590600871),(701,199027308748835),(702,130305752514731),(703,1008909131405549702),(704,1085495068377948360),(708,136905574121561),(716,810745251450986635),(717,1121520017172832401),(718,1085466478256726191),(719,59380809392170),(724,8634112167667311427626),(726,247613398103517339262421909510),(727,1058448728514551943),(728,8634112156669644849190),(729,13208413754460539248678),(730,264949393471234821048244518918),(731,14563336214),(733,14942407690241203429452),(734,1139534415682797725),(735,4026990640),(736,1013431426153570446),(737,1121528813870358728),(738,1823976541990764550),(739,1121528813467713756),(741,113811668541494),(742,76470351061902905220145289),(743,6936791009569344266380),(744,66527433523256),(747,93700975234428414368129079),(752,428),(760,596754201993319784273983955086),(761,936828446481719311),(762,1121528812057993369),(766,93700901614100698905370674),(767,138555110105300),(768,138555110105268),(769,1035947225468428422),(770,138554908508340),(772,1841990940500246534),(773,1747451636638908488),(774,15101255832),(775,1837523629186318408),(776,1769969634775760968),(777,1751918947952836614),(778,511805451490984386646572047264783700131874),(779,1288072927291588630),(780,13356005721448725143631),(781,9224435015573210218635),(783,7464236255727811446930856802123810),(785,1396182410777255974),(792,127005875159086),(793,3689727161646065483848),(794,47834259308599),(795,138552895185020),(797,91816402411590),(798,7785431122),(799,8892371088853662294161),(800,381),(801,5839044630),(802,235851418845243),(803,16443482301),(804,1121520017173250205),(807,8560329705972183736494),(808,172635339071547),(819,69521425946094037854437510),(820,14315123789751604543522),(823,15089887040847405711394),(825,3449143),(827,3514655),(828,3547451),(832,136905573982361),(838,9224430507025579278504),(845,1058470170803527855),(846,126455515504777),(847,777520038636113978410867761199),(848,3547439),(856,3547447),(858,9224218816400803995787),(859,563013732679901244),(860,1117021358502043723),(862,13208332681418425950255),(866,3547457),(871,3187015),(875,14462706763836066160646),(880,8892371075658583056529),(881,9298244509318174744777),(883,413),(885,3514703),(891,3514711),(897,3416411),(898,1562815596989997111),(899,1040445325121503367),(900,3514715),(903,76473782584190414391574709),(905,1080944184179867760),(914,3481959),(920,1558304300781395994),(921,37783396483988588098945098),(925,72845750544066088493457553),(930,1130538211745661084),(931,1053922586415644778),(934,1126029664449683595),(936,8892267487368790024334),(937,3416435),(938,93469629595694),(939,9261387053816064991401),(940,9150670557827942711496),(941,1116994974383554617),(944,1441220604195176496),(946,3449209),(947,3449191),(952,68727597662268),(955,1414189110826254383),(960,999913480378728519),(964,138555177107636),(1013,1396163716932059174),(1020,927821796849270862),(1024,123155101335686),(1027,1396207699544694834),(1029,4612231017761558331496),(1031,132503030833198),(1035,1135006073687965820),(1041,1558433493733277783),(1044,1085494515534741673),(1045,113648177709826071799971956),(1127,196819561537571),(1129,8634076139426289926282),(1131,1117019166458388585),(1132,8670969627573977489550),(1133,8191286726563405881489),(1135,15033909275),(1138,126456320278555),(1143,75566534731567944361689226),(1149,3547423),(1150,1058448728514674830),(1151,11142297321521979711530),(1152,100617059246215),(1155,563012083009773610),(1157,190222692925451),(1158,100617260548135),(1160,11142315338119512449038),(1162,1058448728514699406),(1164,132506722082992),(1166,1139543212648366288),(1170,136904768675993),(1171,132506252411087),(1172,8486502194534135013582),(1173,1139513522008596634),(1177,3416379),(1178,1008910230916923450),(1182,9335137998015013961932),(1183,6936818031167041331340),(1186,1040432131049119914),(1187,3481903),(1189,623989487467996328087736451217),(1193,1040432131183337622),(1195,3416445),(1196,136354475720761),(1199,16980361403),(1201,1058448728581857446),(1203,9298280541413661106343),(1206,16779059407),(1208,111834272426525270594928690),(1209,128658297323619),(1210,190221686333466),(1211,13577366650333239574575),(1213,1117024661197946937),(1216,103916131229862),(1218,1044962120432017583),(1219,1040432130981970062),(1220,138550948626493),(1221,13208413754460270542886),(1222,1540340479806816278),(1224,842269899086766219),(1225,932347939015483531),(1226,1504246261309030447),(1227,999917329071677587),(1228,13208350699117684908079),(1230,134702658117778),(1232,102816619372691),(1237,544997684231733304),(1238,3449203),(1239,4280036471257505914906),(1240,8634076139426088599690),(1241,792727552393306248),(1242,1711436585998450748),(1243,3039543),(1244,1630361895893065770),(1247,7674777866107433869448),(1251,11142315338119445266446),(1252,1117021357562339383),(1254,1666400589724663858),(1255,13651153631024446398519),(1256,1053944579265749130),(1258,1396148323836420118),(1261,1126029114626760843),(1262,1126029114626662539),(1264,1666390692912095282),(1270,100617193595030),(1271,3481963),(1272,1139548160517701813),(1274,96218677321870),(1275,13355929156954645553199),(1276,3416427),(1278,1085462629361762350),(1280,1085497268072161425),(1281,108208048433055081740124230),(1282,1135020363916157006),(1286,14020088508102268911676),(1287,12282150963),(1288,69521425950599287017750662),(1289,14228807815),(1290,12765993662058014064714),(1291,72543223806133316550246540),(1301,1914056233065988110),(1302,1085491219147604166),(1304,623994324019996187068288327850),(1305,14228807835),(1307,14564352146),(1308,1130521717258764434),(1309,122060220260487),(1310,123709958062285),(1311,614088989948030822104964915352),(1312,1040455770481967273),(1314,842268247806033966),(1315,1121530462131003561),(1316,113262180548635),(1318,100617461899411),(1319,68727597629496),(1320,74961702850856957110714520),(1325,1121528813870252208),(1327,102264984453263),(1329,262466865186225991416331452422),(1330,1085494518957400233),(1331,1035925232752582790),(1332,128656686538895),(1335,100616656593031),(1336,689133216293068935),(1338,9298240005718077456426),(1340,1396163716999209010),(1343,999917878962176135),(1346,1004420926685913241),(1348,69521425955105635693084872),(1349,69521425946094587946287304),(1350,1008927275427774604),(1351,136905574064343),(1353,544999334170386520),(1355,968360241816297608),(1356,13208413754460270772294),(1358,136904701575337),(1361,1040455772629491847),(1368,71032915230467257751773318),(1370,73752592536779443454320793),(1371,9224435015574619799756),(1372,9335178537559157080276),(1374,1121528814205984976),(1376,13651613032277540520018),(1377,8892344075503912853657),(1378,563012083009585200),(1379,824258249356419210),(1381,8634076139976448901318),(1382,139104932790485),(1383,9298244509318241714379),(1384,1035927976699158551),(1391,103371644007166285533864018),(1392,1013431975707648145),(1397,123709554401361),(1399,563016481458970684),(1401,1103450635766685788),(1404,70428452388232082201436313),(1406,792729753094414482),(1407,136904298848412),(1408,2028456387322359833842423351623686),(1415,75566534713553545852207242),(1416,1666468766560223314),(1417,136905372786904),(1418,75264524642109967228846280),(1420,9298240005716868702286),(1422,6174687306),(1425,6174728218),(1426,8191322759208446902418),(1427,108203325476540737525571663),(1431,76473708761182573218447534),(1432,307042983687456028022492430370),(1435,190221350682683),(1437,9224214310052397531275),(1438,999917878962192582),(1439,619041052521112706395909251211),(1441,15772401851),(1445,8191327264457341984921),(1447,190221686292539),(1449,1630361895557636173),(1450,136904768463029),(1454,9150666051479267508390),(1461,100615717044371),(1463,1558304300445851707),(1465,11806479223655571611689),(1469,122060220801225),(1470,1040453574210543817),(1472,1121523315976560841),(1475,136905372664009),(1477,136904701575369),(1480,139104932921525),(1483,9224218816401273946282),(1487,1612416766616059942),(1488,108208048433055081739894822),(1490,127008760782983),(1492,1139539913106366621),(1493,16980467934),(1495,972870438513459345),(1496,138550948364315),(1500,9150666051479267893455),(1502,1085496716772614289),(1503,1126034609567867034),(1505,1288072928097067030),(1506,76473782579684065045807309),(1508,1139544862318485724),(1510,999913480378474635),(1511,15089945614031377539106),(1513,127006076756137),(1514,8670969628123867521163),(1516,8670969628123868012742),(1519,1117015867454570701),(1523,1040449725315375251),(1527,9335178537559492624589),(1528,100067437764751),(1529,626472622134709627167821955244),(1531,188022394642502),(1546,1058448728716075162),(1553,8670969627573977735313),(1554,1126002723327918234),(1558,1040428282691068039),(1559,127005875183751),(1560,1085463728873414798),(1564,8486322025257252274310),(1566,8633913992245169733770),(1570,1044962122311000233),(1575,990894734506696851),(1578,1040428282691272873),(1582,1008925627972501561),(1583,96218677100583),(1584,128658364219558),(1587,8892330556458291241158),(1588,136904768684149),(1591,68723436568618),(1592,127005875363990),(1594,1396148323836420134),(1595,972863841443692691),(1599,69520097640890996886749318),(1604,69822365957758154433585297),(1606,1035951071811723303),(1613,103916332572838),(1614,1035947225669755014),(1616,1040455771018895529),(1618,1126029114627170474),(1619,113259361722383),(1620,12322888959833724805134),(1621,1540279456911474743),(1622,9224457533572756398253),(1625,4726370957172189611122971573862534),(1629,56826413423925238221193362),(1630,842269349062525062),(1631,9224218816400871252138),(1632,9224218816400871252141),(1635,9298244509318241452204),(1638,8523413693231168536710),(1642,1139539913509036205),(1643,9224214306203972616334),(1645,1130531065322496166),(1647,1504261104783188038),(1649,1504311682250915854),(1650,8670987641421523443850),(1651,8191327264458281238674),(1654,56826413423925238221193367),(1656,8191196638075767971982),(1665,1139547611030405301),(1666,102266863779879),(1668,1121530463741853863),(1669,9298280541413661114535),(1670,13577348635934797389872),(1672,7969898747490334834833),(1682,123157383315624),(1683,1121523315976298665),(1691,1080981022584717456),(1693,190221350682650),(1694,1135035757279961163),(1697,70428415494743934782554318),(1699,16443400338),(1700,102266863780006),(1709,138554573168781),(1712,972877035851686024),(1715,1121528814205788361),(1725,103916131229846),(1727,4503209977636267161068575451136026),(1728,9298276032309361516649),(1730,75566571647587284057178284),(1731,76171551088751605766504582),(1734,71032878404550149320876171),(1735,1540354232225038358),(1740,85772310077578),(1743,118209782366361),(1745,9335178533709792256157),(1750,124806650757288),(1753,138554908500148),(1758,76171514195260714602135752),(1760,1058449279075877039),(1769,117657945956491),(1775,16711819465),(1782,71031291808897980798419078),(1783,76171551088751611135533226),(1784,118210050842771),(1785,127005875388591),(1789,1139513522210095258),(1791,1053941280395296874),(1794,927840490828922958),(1795,8486430115490425069607),(1797,75264524642109965081100456),(1798,123159127613515),(1800,12483526683),(1802,1035926881885814886),(1804,9150620988537844391975),(1808,1396163716999208998),(1812,968367938397724810),(1816,123159127121935),(1818,8523395675534191108231),(1819,10552546529732051984406),(1820,1058442681200550027),(1825,842273747645841542),(1826,136905574195431),(1827,136905574064281),(1828,7969754632302258978961),(1830,136904701452441),(1833,8389091383),(1839,102266863739049),(1840,130872714015359928065515563),(1843,74962256293718160435437736),(1846,166029410197518),(1849,127005875372078),(1850,224307486441571),(1856,1139543212648267893),(1859,13872496542763753201720),(1862,1121528813870096557),(1863,71032878404550149321121931),(1876,1121528812259319953),(1879,136351656902713),(1880,824254950418817166),(1883,231453103939606),(1888,1414228696466153519),(1894,74962256293718160636829871),(1898,136351656837177),(1900,100615112966278),(1910,707149264204226696),(1913,118209782161459),(1924,8892262983769162653838),(1925,8117490716677812420753),(1926,190229135417370),(1927,24830951459),(1931,815237854485725320),(1937,972877035851686038),(1938,8892389111500119351435),(1942,1049465170840576134),(1945,74962256293718157952106630),(1948,13356005721448724906026),(1954,999917878961627271),(1955,128653330079819),(1959,7969961800084342595720),(1964,12766200854579981811794),(1965,1035927979517403175),(1966,4462667441652123926058495919726737),(1968,1013431976379154585),(1969,1022419930287661190),(1971,1040455773166362759),(1972,7600900817820719300686),(1975,8855473083357954695207),(1978,1085491220154351772),(1979,1135043459364593742),(1996,1121528813870391511),(1997,1540287703248658454),(1998,8117274542246028517515),(1999,9335174030110903435477),(2000,1121528813870252205),(2004,1139539912234213546),(2009,9298280541413661188263),(2010,842273747377504394),(2011,1040455772025577647)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2500204 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x227429c839b19c5 0x6860d089630a02 0xc7411c8e610931 0x1ee4013812f0866) (w 0x32240d0432b89c6 0xe3427686eb12e6 0x74c44e839b0bc2 0x21dc32a8cbf1b82)) (q (w 0x1e5c3ec87b9004e 0x67c54b88008343 0x26440d0852b0082 0x1f643cb832b10a2) (w 0x139c3dc8027054a 0x3bcc1d6419f89c6 0xbe42958851025e 0x1ee4542835f004e))) (q (q (w 0x686271819f1076 0x59c1f0802101f1 0x26e404781d3053a 0x4bc3ff889b12e6) (w 0x4244a940218736 0x10ec010408f928a 0x3492010c89d16de 0x38e40788ac703da)) (q (w 0x27bc04785030042 0x19dc37587090cf2 0x21dc2f08239073a 0x20ec3cb87b9004e) (w 0x330428b4021825e 0x2a140d0802110a2 0x11940cf883b0206 0x139c3dc80270caa)))) (q (q (q (w 0xbfc31b402189c6 0x10c0db83ad0686 0x47413782970276 0xaec06f8f17025e) (w 0x13ac6928851149a 0x40c542879704ae 0x138c3dc802706be 0x12841a1408f8042)) (q (w 0x22c4518121027e 0x106417f80a1013e 0x1ee401387970fb2 0x10cc17c82cf0042) (w 0x138c097808f006a 0x28612b8796813f 0x2752078c25b0f2d 0x1ac404f80e9063a))) (q (q (w 0x23c01a82390866 0x3f4194408f825e 0x27c06f8a70813f 0x214418386550d6a) (w 0x34943cb87d9011e 0x8401380a101e2 0x200204fc4e30f72 0x1ad404f857f000a)) (q (w 0x1f640478851060e 0x8405080f11a4a 0x138c32a87b9004e 0x23e01d81208043) (w 0x228204fc7711141 0x8451d40f1803e 0x4265bd851281f3 0x8a2062c0c50fcd))))) (q (q (q (q (w 0x1db43758255132a 0x228c37385e10bce 0x22c4d9826b0c36 0x28ec243817b068a) (w 0xfe420383cb146e 0x1dc0a480af0172 0x2be0208021036e 0xfe2508101007d)) (q (w 0x5ee24180e10881 0x2c201ec03d0881 0x67e010803b1e8a 0x840cf84f90f2d) (w 0x7aa0cfc02103d6 0x53401f41a18042 0x1e5a01fc4fb0a26 0x684080803f011e))) (q (q (w 0xfe01083bd033e 0x1dc01d80f90161 0x12743cb87d9036e 0x18343dc403f807e) (w 0x13d201fc03f011f 0x1e5c3c2849d0a26 0xfc1c580210f06 0x53603987a681f3)) (q (w 0x3e401d819f8f72 0x40424e812081f3 0x29fa0d0c0f90c1a 0x40408d80e11426) (w 0x843ec87b901f2 0xc8c1f140f98342 0x2c9208dc53d1356 0x2c08d889b06d2)))) (q (q (q (w 0x2284244810107f2 0x8428a80a90946 0x3e401f8797092e 0xc5a01fc1a10f72) (w 0x1b47ce815901be 0x85c08484f481f3 0x5943e841018042 0x1cc4c4835f006a)) (q (w 0x1c4a039c14d02b6 0x28f421341098216 0x120208dc49d0042 0x46c1bf838b007a) (w 0xe2201ec49d0042 0x3a408dc433063a 0x5043c7812f007a 0x843c187850a62))) (q (q (w 0x40c673403d80e6 0x50469b803d006a 0x1e0c3c2849d0a62 0x110201ec02100e6) (w 0xcf41e483cd02a2 0x3847ce880080e7 0x1cc06682ad020a 0x1e5c3ec803f0042)) (q (w 0x9aa082c7b90206 0x297c0328987039a 0x18b408280d11002 0xdb41a2887707f2) (w 0x11cc01e837f007e 0xcf45e48422820b 0x17320a6c4411a8e 0x420a8cf4f01a2)))))) (q (q (q (q (q (w 0x28540b2c3130622 0x337c1cd86e50e06 0x2004036814d113a 0x414451834302a2) (w 0xfe42158473175e 0xd1443b87970fb2 0x1ee4081837f007e 0x76c43b4105807a)) (q (w 0xafa0a6c03d068a 0x686312835b0a5a 0xc8c26487ff0001 0x1dc436287490eda) (w 0x78c11c86e7149e 0x68445182ff0152 0xf2c450814d113a 0x125c0db84a30a2a))) (q (q (w 0x40c08284830912 0x21443cb87b90042 0xfc1b6803d10ee 0x128c078400186fe) (w 0x41645180f18f72 0xd442882ff003d 0x1694087401f9146 0x43e1e580cd0846)) (q (w 0x170c0a6c0e11f39 0x44418c41a18a2a 0x11bc7ce80f900c2 0x1d340d084230792) (w 0x1f6403687b906b6 0xc8c1c441a18f2e 0x14ec2a783af07c6 0x3f440081a10c42)))) (q (q (q (w 0x228408783f901d2 0x228c17f8105003e 0xdb44288001006a 0x1ee43ec837f007e) (w 0x28cc039410f807a 0x2c4c211833d00e7 0x7c450810f0906 0xdb43ec87b90042)) (q (w 0xbfc082837f007e 0x214400080351146 0x159444e4001807a 0xf443b83f90002) (w 0x845d54001868a 0xfe41a28565113a 0x6000803d10ee 0x3c200fc021090d))) (q (q (w 0x1cc00f40f185fe 0x1ee40db84970fb2 0x16fc1238318803f 0x55416382f914be) (w 0x3f408980350276 0x1f6400f81150206 0xc9425188a10002 0xf43dc81b7079a)) (q (w 0x4160108b4a803f 0x3a422884590235 0x43e010848508fe 0x4010801f1679) (w 0x44c070810e8227 0x1f6401f880100da 0x41401a88510f2e 0xf43dc8001003e))))) (q (q (q (q (w 0x10f403980cc821f 0x3f47a784810086 0x84000801f021e 0xf43cb87d90f72) (w 0x172c081811c8003 0x2b3445182ff0866 0x1ee409787d901c2 0x123c1ba898a803f)) (q (w 0x2f3c11e86ff031e 0x102c2e8829303a6 0x91c18f8323075a 0x9ac12c85690126) (w 0x7c450845b11ae 0xdac3a487630ece 0x225c44f812f0dce 0x1114016889b0ffe))) (q (q (w 0x101c209856d036e 0x11943dc879710a2 0x1e1200fc00107f2 0x7c2088783038a) (w 0x1e5a000c0210002 0x7e01087831ec2 0x2562016c0010771 0x24c135403d9b3e)) (q (w 0x1d642be8c3080e7 0x19c4e8410f8126 0xfcc1218245179a 0x4010801f0126) (w 0x43c054898b031e 0x24c1f983f5068a 0x400f836b0ece 0xb444d88a10042)))) (q (q (q (w 0x43e07e8c7680cf 0x44e3ec803f0312 0x172c0818ec10575 0x2d444e82470442) (w 0x43c400806d17aa 0x1a84033826b0226 0x841d182391266 0x1f64000801f007e)) (q (w 0x19e016889b10a2 0x10c4df80711001 0xb43ec8067066e 0x19e000801f007e) (w 0xbf417f8a991661 0x13fc2cf82910326 0x7743bb83a10a92 0x1d9c1d18933113a))) (q (q (w 0x228a089c12f06d6 0x23bc31282bb0ca2 0x1ffc1a28113074a 0x3f41d988510972) (w 0x7c010806f1002 0x128424b80cd0002 0x9ac1d18933007e 0x19c24e889b1142)) (q (w 0x329448c83ae8227 0x74c123853b09fa 0xfbc4c585250a4e 0x2f6403f834508c6) (w 0x6641b5876711b2 0x8842f989c68327 0xd40cc8193113a 0x9ac11c86a10226))))))) (q (q (q (q (q (q (w 0x1dc44d88510042 0x7c2508497019a 0x127445087d90002 0x1ccc054411380ce) (w 0x4fc00983111146 0xe54020825f0142 0x2c405a8535113a 0x44c0498c2311b6)) (q (w 0xfc010806f1002 0x1dc450889b0912 0x7c2508497019a 0x19c24e87d90002) (w 0x178426386448227 0x200406b80d102aa 0x44c215860300ae 0x1f6442880cd00ee))) (q (q (w 0x19c24e84970942 0x67c000801f007e 0xd9200fc001003e 0x202a02bc08f0002) (w 0x38a463b40678bce 0x2adc2c283a91002 0x14f4033858d0b06 0x1f64281808f007e)) (q (w 0x15c450801f1136 0x44e13c875880cf 0x64e2f382ff04a9 0x8403381130151) (w 0x64c2c685030002 0x7c373876d1146 0x19e02b88511142 0x843ac833904ed)))) (q (q (q (w 0x3584146803c8227 0x1f6419b804300e2 0x273c01a419f8f2e 0xdb454481050856) (w 0x44c0548e87033e 0x23c000803f0042 0x179c1d187530ec6 0x1b9c3b681930b1a)) (q (w 0x2144450801f1136 0xf410a419f80ae 0x10c413782750a82 0x16542cb80d30bbe) (w 0x27e444e857b09fe 0x22842f383a30ea6 0x97c1308d84807b 0x2a4c29d80a90baa))) (q (q (w 0x8403384890416 0x179c3cb85030002 0x1db40c9803d0b1a 0x1b9c3b188a31142) (w 0x214400f88771136 0xeba01ec08f00ae 0x12242508a930eb2 0x64c2c6803d033e)) (q (w 0x23c00088a30bce 0x1db445088510fb2 0xf602b889b0dce 0xf542d98a6918bd) (w 0x141c1a180770152 0x8424b84a1036e 0x22c07e880080cf 0x63c1a28245090a))))) (q (q (q (q (w 0x44c05485b31532 0x7742c6826b00ce 0xe6c4dc857103a6 0x84312889d09fe) (w 0x22843cb87d9007e 0xdac3b383a313f2 0x183a033c8771136 0x177c2f585e90cde)) (q (w 0x41401a827b032a 0x164c54c83450692 0x14f446784ff0b22 0x34e286836b0ece) (w 0x38a41b681510901 0x16141d483371002 0xfc0108583156e 0x15c2082c7970fb2))) (q (q (w 0x34e27f839b01a6 0x112c24786110df5 0xfec1fe89ab042a 0x343411588970646) (w 0x34c44e81050b1a 0x228428184650a7a 0x27e437387630e92 0x21dc44d83a30ea6)) (q (w 0x15c428803d00ce 0x227c000801f011e 0xce43ac40d380ae 0xe6c2b8858d1572) (w 0x2fbc49e889d09fe 0xe8c4fc850304ce 0x2d2082c8771136 0xc4453483b10b32)))) (q (q (q (w 0x1634135827107aa 0xe6c4dc857103ba 0x21dc428889d09fe 0x2f143ec879700ee) (w 0x125c25081b70686 0xf4033810501a6 0x214444d83a313f2 0x7c00080570fb2)) (q (w 0xfbc135401f811e 0x2c4123859900fe 0x1b406f81110172 0x187457980a8807b) (w 0x441a18f091146 0x26fc44e80410086 0x1f643dc808d17aa 0x43a02bc4c70f2e))) (q (q (w 0x17ec34040678946 0x2f5402b806f057a 0xd0c6de80671002 0x1f6401f8021021a) (w 0x15d43dc84a30f2e 0x2cf4796862080af 0xfc01080571252 0x15e2ba87b90946)) (q (w 0x8423e8d431249 0x34440f040678946 0x3f406b89971422 0x1f6401f802100ce) (w 0x19e3dc84a30f2e 0x120c06680d11e15 0x8407e80d7132e 0x351c1a28a02811b)))))) (q (q (q (q (q (w 0x34e0108483090a 0x4ec14f8165062d 0x1d9c06981110d02 0x227402084ff06d6) (w 0x1b45ea89bf016a 0x43404688010312 0x1f6401f802100ce 0x1ee4251889b0f2e)) (q (w 0x400f857500ae 0x31c40788034803f 0xbfc3b840579146 0x43c25188a100cf) (w 0x144c1a188511146 0x128468840d3898e 0x228c2d58a1681e3 0x255c4a981930136))) (q (q (w 0x87c21983a3006a 0x41617c803f0b1a 0x352086ce310769 0xe54086826b12a6) (w 0x21dc1a2810507aa 0xbe442888a1090e 0x49406880cf17ce 0x5540ae849d0946)) (q (w 0x3340698077011a 0x3f4007800101e2 0x35c010801f132e 0x2342018796811b) (w 0x23607e81a301fa 0x843108af901a9 0xbfc263812f013e 0x2df41a188a310a2)))) (q (q (q (w 0xb43ec801f0042 0x3a40bd815c81a3 0x84219811b05f2 0x1b44288035025e) (w 0x1f6401f808d1002 0x34601680d10f2e 0x40c24183590881 0x23401687d90042)) (q (w 0x97c135402d81a2 0x57452f849a81a3 0x34e3cb87d9151a 0xd0c45184c700cd) (w 0x2144250800101a6 0x200403684a31142 0x1e5c3ec803f011a 0x228a033c02d093a))) (q (q (w 0x1f642638343136a 0x169c4fb889c81a7 0xf547ae80f90b1a 0xe8c4fc895701a6) (w 0x1e5c3ec806d10a2 0x297c43b80d384d6 0x40c480630116 0x228424b84a1019a)) (q (w 0xfc04688010946 0xbe4016849d0f2e 0x19040c9406380ce 0xac41ea408b8b1a) (w 0x3563cb87d900da 0x10b40a5805701a5 0x594451808b01aa 0x21dc0208115022e))))) (q (q (q (q (w 0xbe403183c10162 0x334450806d00ce 0x1f643cb88511002 0x127424b84a10946) (w 0xfc010808d005a 0x23c00f85190002 0x37c18381528003 0x1fc1cd83b4803f)) (q (w 0x1bc02e834510ee 0x137451c889d03b2 0xcb408182030882 0x54c0708cbb0ade) (w 0x200409b81ef02b2 0x60403a830b127e 0x401f8021030e 0xb63cb87d90f72))) (q (q (w 0x2ebc4f683250171 0x7c0ac8cbb0206 0x367a02bc0410002 0x40c4f680af05c6) (w 0x418782f90f2e 0x1ee425188a10fb2 0x18e131814880bb 0x1742448c5d149d)) (q (w 0x4400784a31142 0xc3c45187b9005a 0x95202ec7d90002 0x18a430d858d0c82) (w 0x19e2f38aef113a 0x227c033861d1141 0x443dc804100c6 0x43ec8797005a)))) (q (q (q (w 0x19e0818bae80c7 0x228c19e860500c5 0x181407080a680c7 0x1f6418787b90c8e) (w 0x394263809e8117 0x1e5c3dc8041014e 0x2ebc01e889a811b 0x33401a837f06c2)) (q (w 0x228c033808d01c2 0xbe4187805d00c6 0x3c016801100ae 0x1f6409b801f0f2e) (w 0x20aa01ec0010f72 0x8430385e716fa 0x23c52388a0811f 0xf439d86e70ec6))) (q (q (w 0x22c04680e1019a 0x228c02e806700c6 0x1e5c02b82f9061e 0x4dc00f8011001e) (w 0xb400087b90fb2 0x6645be889a807b 0xe1c033803507ce 0x15e3cb87b90042)) (q (w 0x2a341878ac51145 0x38402b80cd0792 0x98c1fc851d113e 0x9ac44e80b1048e) (w 0x7cc0fc80611366 0x44020803d03a6 0x1ee40008137003e 0x4601687970fb2)))))))) (q (q (q (q (q (q (q (w 0x7c0098041152d 0xfc0088801026a 0x1e5c3ec87b90002 0xa1c06d4011805a) (w 0x344402080cd0026 0x1c409a80fd01ae 0x1b403b8801036e 0x1f643cb802d0022)) (q (w 0x46000803f0f72 0xaac001815b0f09 0x600880010042 0x106c22e8a8f0189) (w 0x13e427a87851eea 0x4401082ab093a 0x13e451e81010002 0x4401082ab093a))) (q (q (w 0x182c36783568003 0x6c00e83a08007 0x6e0f4826a8023 0x1872016c02109d1) (w 0x1ec201ec655177e 0x2d3c2f382f900b6 0x1f143e38771086a 0x13ec263802b0caa)) (q (w 0x17843848489002a 0xfe01081450f72 0x3e6c2898b8b0465 0x1e9c3d887c1072a) (w 0x12f425f812502be 0x1ed421a8975169e 0x1c243b6803f0f8e 0xac2f086e70dee)))) (q (q (q (w 0x131c010814509ca 0x12243dc801509f6 0x106267826a807f 0x220a02bc1bd04d5) (w 0x16e46088c9097a 0x1a6c1f589150a35 0x2fdc2648b0080bb 0x1bdc3848823098a)) (q (w 0x178407680f302be 0x1eec01f84350596 0x1f1c01087b70f52 0x1ee427287b50056) (w 0xf466b851a807f 0x254563403d8caa 0x90c5ae85590a02 0x6ac31f89871d62))) (q (q (w 0x186049803f0caa 0x63c1a288fd18c1 0x38844ea845310a2 0x1842e5895901ea) (w 0x9c04982390d62 0xb421a8797007e 0xb72030c021028a 0x74c137885111be)) (q (w 0x6ac4c38df3008e 0x15fa031c03f004e 0x2a74428803d085e 0x32ac022848904f6) (w 0x18403185cb01ea 0x24c2f086f70fb2 0x10d43cb803f004e 0xf60108145005a))))) (q (q (q (q (w 0x18666a8def0aa5 0x11d2002c1350009 0x18e01f8ac7080a 0x18745c3819b1c09) (w 0x19e01f85f5067e 0x18632a81ed00c1 0x397c34683eb0a35 0xeac01f8ac700ba)) (q (w 0x32b403040718caa 0x9c32a802d00e2 0x18601e8503007e 0x3c241f6800f0401) (w 0x1c601f8c310826 0x63c68485b31141 0x227401e889b0572 0x18a045c89f00c2))) (q (q (w 0x97c78480711326 0x18f413785e50116 0xb4049843513c2 0xfc01387d90f2e) (w 0x25cc44e889b028a 0x1d9c1d1875300c2 0x186010803d06d6 0xd442888df0831)) (q (w 0x9c016809300c2 0xdca038c797007e 0x23f40da805d01be 0x176049803f041e) (w 0x182c1cc8b53097d 0x18f413e86130896 0x22744b989e11216 0xd2c1a9807100ba)))) (q (q (q (w 0x363c21a848908a6 0x1f643cb80f5005a 0x514281803f004e 0x225c3ff8061006a) (w 0x178438486f71136 0xf41d1875313f2 0x98c2a540278042 0x397c56381e4805b)) (q (w 0x15cc17881f7017a 0xac01f80211462 0x82a01ec0c109ca 0x3ddc441851307fe) (w 0x139401580150faa 0x17947238f7680bb 0x21fc21a84ff0bba 0xac01f802110ea))) (q (q (w 0x1ec118406189ca 0x12f442140718112 0x1e00386d680f7 0x22e42480f51f35) (w 0x12240af822309f5 0x178437b8bf708a6 0xedc266408d886a 0x4bc5a785e91a76)) (q (w 0xa4c72382811192 0x6342f185dd0bca 0x1714386871d0d4a 0x2341a6834f0c26) (w 0x205421a81c9028e 0x1c2437b8677110a 0xa941d187530bc2 0x1f941b887a2811f)))))) (q (q (q (q (q (w 0x2b42a7817301f6 0x10dc4c284fd1582 0x139401f83311f6e 0x10d400483a30ea6) (w 0x840a2808d068a 0x132c2004095802a 0xe0c37684bf07ba 0x178438486eb0c26)) (q (w 0x132c26483da813f 0x2247368383097e 0xd1c04a80a784d6 0x7240468147069e) (w 0x1bdc33b8015086a 0x8e435085e10e12 0x5141d1875307a6 0x159c04785190042))) (q (q (w 0xac2728021028a 0x2be01f8027002a 0x2bc174834d0119 0x9c00a8021028a) (w 0x36142e480b4815f 0x13f416c852f13ba 0x1b402c863d04de 0x29340e887f91eee)) (q (w 0x19543708095015a 0xac3ea8009007e 0x2341a28435177a 0x54010814509ca) (w 0x97c12e806280b3 0x168c263851e80c7 0x19544268d85169e 0x545de84e5007e)))) (q (q (q (w 0x80c016824c812b 0x140c03180951ed2 0x1f545de843500b2 0x178438480af0f26) (w 0x5142b3808f0012 0x5401584e50042 0x1242016c03f004e 0x17b416586130df2)) (q (w 0x178c2ee80e902da 0xf427e8ac102e6 0x29c21a83a30ea6 0x2340a3834f068e) (w 0x19dc00a84350392 0x1a842f087090dee 0xe8c3a983d30472 0xd340608021028a))) (q (q (w 0x840a28015011a 0x159c047802d0182 0x13940158015007e 0xb60138021028a) (w 0x131c0af85b709f5 0x34f421a84bf1a76 0xf62f08709110a 0xe0c69d8161013d)) (q (w 0x51c1a6834f068e 0x1bdc33b857b0392 0xe8c4fc85e10e12 0x14ec02e403f886a) (w 0x21f429786e308ce 0x1d8c2dc803f00c2 0xe8c3a983d30dce 0x1394016803d0a02))))) (q (q (q (q (w 0x51404683450056 0xfe01380150042 0x3edc0c7807104d5 0x12f41a688b7199a) (w 0x2341a2803f0182 0x140400482390d42 0x840a2802d007a 0x9c00a802b09ca)) (q (w 0x17742258b008013 0x1c74263818d097e 0xd3c24485c509f6 0x23416581c9028e) (w 0x221440a808b086a 0x178438486f70cee 0xd407a83a30ea6 0x3e6c1a78382805b))) (q (q (w 0xb2c1ba85e10dee 0xe8c3a984351e1e 0x3045de8066807f 0x175c26a87711106) (w 0xfc3c987d51492 0x2c8c25f81250252 0xb2c24484fb098e 0x1c2432a8435011a)) (q (w 0x3d411c86b10bc2 0x242b3802d006a 0x5141d1875307a6 0x5401584e50042) (w 0x144c27d402d804e 0x110c5c38f7680b3 0xfc060887f0a26 0x3d6459184bf0252)))) (q (q (q (w 0xb2c24484fb098e 0x17843848435011a 0xf41d1875307a6 0xac2728021028a) (w 0xd407a802d002a 0x9c01081450012 0x562f389ae8013 0x1522010c0cf0439)) (q (w 0x27c46d6402785fe 0x2df405e402b9b46 0x136c1a18b23059a 0x92c06c802b098e) (w 0xb600486250b42 0x64c0b9820708ad 0x22741cb802d1146 0x10d40978b6f098a))) (q (q (w 0x40a288511142 0x1f641eb85b90a32 0xe8c4ab87031266 0x18f474088a2805b) (w 0x182438f818d02e6 0x51c07984c7113a 0x7245e18b4f16de 0x51442888a1086a)) (q (w 0xe8c38185190002 0x39b42f086f70cee 0x1a84016826b0112 0x245d5402d8472) (w 0x131c2448822807b 0x13e438186f7007f 0x10841d185e109ee 0xb40008145094e))))))) (q (q (q (q (q (q (w 0x35fc1fa402d8012 0x1d94105405d8012 0x95429787730a76 0x1862f3858d0af2) (w 0x1ed443b81410fa9 0xac59740638012 0x2442015c5a10c4a 0x1a8418f84c50a86)) (q (w 0x178411c85490e12 0x99c46f802b113a 0x104c23b832110a2 0x18c31f826b0786) (w 0x51421a84a7005a 0x1ec2015c0090002 0x19e00488510282 0x1c607d84890239))) (q (q (w 0x2f7c2ae8b6b02a9 0x3ec08c811d013a 0x35c038805d01ae 0x104c71a8f251002) (w 0x1ee40008145086a 0x152444e40718012 0x9ac45182ff00e2 0x18463340718c7e)) (q (w 0x122417f835d1402 0x1f143e38a3f14a2 0x4bc0388141124e 0x104c000802b00ce) (w 0xb403183c3094e 0x237c08d402b8012 0xb4031847710a2 0x514015803501ea)))) (q (q (q (w 0xbfc00a40618002 0x214445088a311be 0xc9a00ac001028a 0x13dc3e287b1098e) (w 0x51403080150a6e 0x18c25384130002 0x240158035005a 0x97c3a88126802b)) (q (w 0x195a015c4130126 0x135c2ad402d8012 0x2400a80a880c3 0x8c4074890c80cf) (w 0x37cc1358e310c2e 0xc7419183ad04de 0x1c611c88fb0d42 0xd8c07483db08a5))) (q (q (w 0x51476684fd1582 0x39d42f1408b8002 0x8bc07982d10c12 0x38c41288617014a) (w 0x1464038808b04d6 0x1b1444b87ff028a 0x411c88fb0d42 0x23e07a811a80e3)) (q (w 0x51c1cb8071006a 0x1d4c0e484c516de 0x2c8c47d86f70e12 0x10d411c85e10746) (w 0x5443b885111be 0x1c60338001028a 0x16ec2e2834f17ed 0x7240a3818d0e3a))))) (q (q (q (q (w 0x179c25e817300f2 0x217c47d86f70e12 0x1ec40ad82390bc2 0x1fc4426885d0f1e) (w 0x133204ac43510a6 0x1c7c0c6817306c6 0x27630986090e1a 0x22c1358bc301e6)) (q (w 0x1e8c0e48b6f028e 0x8e447d85190f26 0xe8c3a98f0f0dee 0x178438484c5076e) (w 0x40a28b23086a 0x130c3e2408b825e 0x184a04fc0090fca 0x59c386801d00a2))) (q (q (w 0x3a4266827f08a6 0x2b040b983630bc6 0x8e447d8ecd09fa 0x1c2426283b71e1e) (w 0x4bc59184350bc2 0x74245800280a3 0x114c165816706ea 0xedc11c88fb0c2e)) (q (w 0x10d42f08709098a 0x15404e40039646 0x3cc076822f1222 0x9ac128800302c6) (w 0xedc045809f00a2 0x1d4c26283d31e1e 0xe8c59186a10e12 0x10d400a82390bc2)))) (q (q (q (w 0x19c0388095025e 0x7628c8001028a 0x352464d82990275 0x46a045c2850572) (w 0x51407a8095025e 0x1c400e80350002 0x298a00ec51900ce 0x3b4488822f00aa)) (q (w 0x944001816301e6 0x131402883b704d6 0x2c8c35087090ea6 0x146411c85e10746) (w 0x1460008145086a 0x1ffc450885107ae 0xfda02ac89f112e 0xe5437b8093131a))) (q (q (w 0xc3426286af04d6 0x256407a870513aa 0x237c21a8055006a 0x5442888a10f2e) (w 0x2400e8001028a 0x1e8429b87c280ab 0x1e3c29b87b080cf 0x10443c0808c80e3)) (q (w 0x3c3c1ca80510f46 0x1c243a984c507a6 0x10d41eb85e10746 0x1c40978001028a) (w 0x5400e805500ce 0x130c3d840158012 0x1032028c0090f1e 0x3b540c589d5136e)))))) (q (q (q (q (q (w 0x9ec00081450f06 0xd7402c4067806a 0x24c02e83f50912 0xc3413580670822) (w 0x3d42598051025e 0x51421a8015006a 0x15400e83d70002 0x143412040158012)) (q (w 0x26042e7401d8a16 0x1664032806d1ba6 0x90c61e898718e2 0x1a5a028c0930356) (w 0x3d41c440558b8a 0x185202cc03512b2 0x1640a2405d84ea 0x152202cc00110a2))) (q (q (w 0x8b4406406585f2 0x93c1c8406782d2 0x156c3c1409587f6 0x27e00481c5013b) (w 0x243ef81410f7d 0x2421483f4814f 0x29e053889a815b 0x226c3df815b0f39)) (q (w 0x3e6c079804c815f 0x19dc169834d0392 0x178438486f70dd6 0xaec5268020809b) (w 0x35c07d8b0f0c4a 0x363433388010126 0x1e5c3ec87b90002 0x59a010c0090072)))) (q (q (q (w 0x1c34309801101e6 0x5cc1b1827f099a 0x22744b989e11216 0xedc02688770042) (w 0x26b42638d3b072a 0xdac59186770e12 0x226c28180590bc2 0x1ffc4508851002a)) (q (w 0x40a28435112e 0x3e6c472401191be 0x1bdc0a2815f1492 0x12aa010c0010bc2) (w 0xb4c046844902c6 0xd345918f9b0392 0x51440888bb1106 0x178438486f70cee))) (q (q (w 0x41b589ad07a6 0x1f7c26187be80b3 0x2400a80110f3a 0x123424581be8163) (w 0x89c02680b08173 0x26b41e98767028a 0x8402c800106d6 0x172058c0150022)) (q (w 0x132429e880b16e6 0x22045028885139a 0x18c0ad84351646 0x1e4c426887d0fee) (w 0x8402c80b10f6a 0x1d8c3618011028a 0x41b589ad0dce 0x4bc0384021802a))))) (q (q (q (q (w 0x27202ec0210022 0x51459184c70512 0x44010805d0002 0x2429b84a68023) (w 0x133419a87108043 0x51424681e280bb 0x2405440718002 0xcec2fb8514813b)) (q (w 0x2a62d08625123a 0x3e841a88b910abd 0x12547cf40b18a9e 0x153c05885150926) (w 0x2f62fb80cc8163 0x3061078eb10a35 0x8641e38db30905 0x2c2069c009034a))) (q (q (w 0x2a62a780a90a02 0x190a058cc6f1179 0xaa409040d5868a 0xcc014802f06ce) (w 0xbe00485390362 0x2c8a019c0090389 0x17c206cc4c71c22 0x24e00484130126)) (q (w 0x16d206dc9070245 0x9f413980db06a6 0xb8415a85b10a7e 0x215c3f888530332) (w 0x1d9c33988591066 0x2424240db86d6 0x3b600484f881cb 0x13d2078c00907e9)))) (q (q (q (w 0x2427b40f98012 0x40600483f681fb 0x120a081c00907e5 0x2454541058012) (w 0x43e0048a3c821b 0x257a088c00915c1 0x245ec41138012 0x45e0048aca822b)) (q (w 0x33c208dc0091685 0x24469411d8012 0x48e0048cb28243 0x38d2093c0090ccd) (w 0x24260413b8012 0x52600486488283 0x2cfa0a5c0090985 0x2452841518012))) (q (q (w 0x5660048a3e82ab 0x36320b2c0091d1d 0x2479241678012 0x5ee00489b082d3) (w 0xe3a0c6c00903fd 0x240d941938012 0x66e0048ac2832b 0x1ba0cfc0090b35)) (q (w 0x242e3406f8012 0x1a600480688343 0x12b2095c0090255 0x2425341a38012) (w 0x2600485bc834b 0x9aa0bbc1771e65 0x7d413541b183ee 0x6a60d4826a8367))))))))) (q (q (q (q (q (q (q (q (w 0x9aa04bc09704d5 0x8940fd41ad835a 0x6de0f9826a836b 0x9aa0d5c1ab04d5) (w 0x89404d41bd8476 0x6fe11b826a8137 0x9aa0e2c25b04d5 0x30e413541cd93ea)) (q (w 0x7661128c7e83a3 0x9aa0edcb3b04d5 0x47413541e198aa 0x78e57e826a823b) (w 0x9aa0f2cce504d5 0x89450b41238246 0x7ae1128e0a83d3 0x9aa0f6ce6704d5))) (q (q (w 0x37b4135416582ca 0x7ce71c826a83df 0x1a720fac22514cd 0x349c13541f7844a) (w 0x7ee7b3826a83f3 0x9aa0ffcc2d04d5 0x146c13542019f6a 0x82e60a826a840f)) (q (w 0x9aa107c21104d5 0xeac13542118a66 0x85e414826a842b 0x9aa10cc70704d5) (w 0x64c135421f988a 0x88e6f9826a8327 0x652113c23f04d5 0x26441354195844a)))) (q (q (q (w 0x8ce558826a8457 0x9aa11bc26d04d5 0x2904135423b8b3a 0x8fe1128268847b) (w 0x9aa121c90104d5 0x15cc13540918122 0x91e2d7826a848b 0x9aa125c2250c9d)) (q (w 0xc4135406b80d6 0x93665e826a8063 0x9aa12acaa304d5 0x8d41354257887e) (w 0x9662ab826a846b 0x9aa050c0a104d5 0x30413540938126 0xae015826a8183))) (q (q (w 0xba028c05104d5 0x40a2402f844a 0x11621a8044844b 0x2f62aa80bd0c39) (w 0x16b212dc62b0059 0x30c07c425d891a 0x170407e40098012 0x217c2f3841c84bf)) (q (w 0x143c28485de84c3 0x79c05f805484c7 0x13c00c816b040a 0x23fc63a82af0566) (w 0x111a027c19907de 0xbf463a82fb0322 0x13c42b880504f6 0x29202ac251014a))))) (q (q (q (q (w 0x1e9a027c251009e 0x12bc15b87830222 0x184a088c009017f 0xfbc04c82b50032) (w 0x75422386690332 0xb0c02982d702d6 0x94402a831d058a 0x6613d8263044a)) (q (w 0x1494294853b18d1 0x39408283450856 0x8e435882b501d2 0x228a02ac36b0ece) (w 0x79e01e88511ca6 0x9a63e8819f0f1d 0x23e1128bb1011d 0x23a135c4bb013d))) (q (q (w 0x79c01e82691ca6 0x14c30941e78022 0x21c15a809901ee 0x21e1ca810080a7) (w 0x42049c0d10125 0x1a7c3b0409984d2 0xbfc36286b10cf2 0xcfc05e86208203)) (q (w 0x9061288240817b 0x962136c33f1625 0xd04589427184d6 0x5f60be88a284ef) (w 0x226c42884ff09bd 0xdac4d68225113a 0x62c3d8427983ce 0x9e4088801084ff)))) (q (q (q (w 0x21743ad82608503 0x1b9c3b182a504d2 0x42130c28104f2 0x67c3cf426984e2) (w 0xa4625e82898fc2 0x25c40088225011e 0x9e4140826904f6 0x4130836b135a)) (q (w 0xc6c63a408f83ce 0x9ec1df81990442 0x178c149863c8443 0x3bc11684690b6a) (w 0x66435e853f01ee 0xb8442c885b01b6 0xa9442988570376 0x26b43b382390d42))) (q (q (w 0x36e04781e706d6 0x22dc00c82c7009d 0x1a8437386c3117e 0x26b411c86790d62) (w 0x18b404781e706d6 0x47a00cc22501b6 0x640ee822115a2 0x1a84152822501b6)) (q (w 0x6604782390d62 0x9ec0ee82210161 0x66402982248163 0x230c45b810105fe) (w 0x9ec13180b11012 0x26b4047801904c2 0xdac35086b10cf2 0x5600a81e70472)))))) (q (q (q (q (q (w 0x3e200cc0f50089 0x10d425f84c709c2 0x214413f884d0736 0x1c2437b822510b2) (w 0x52029c1e70bc2 0x14c13d82250032 0x14e04c88508033 0x17bc1bd832314f1)) (q (w 0x8e435882250d6e 0xbfc1b589ad04c6 0x9ec4518c6f02d6 0x640f3889d113e) (w 0x67c3d2408f80a6 0x106c3c140998fce 0x3e407e84af094a 0x26417f8a0d098e))) (q (q (w 0x23c00a8289013a 0x1b9c3b6801900a6 0x5ac033401583ce 0x19e1ae80cc8033) (w 0x23e0eb824911fd 0x2a7405e83c705c9 0x8fc0f5824b0b56 0x17e472240b18a9e)) (q (w 0x1404058821f0abe 0x153c09981e7054a 0x5614080150022 0x40c1a28b9f159d) (w 0x4aa056c429015a 0x96a058c42101a2 0x40a00ac1e7002a 0x153c52d8acf17e2)))) (q (q (q (w 0x14047cc846681b7 0x1c2416a8d3a81df 0x27e41b589ad0bc2 0x30207bc4350746) (w 0x1ee44008073149a 0x40b280390f2e 0x3da060c015006a 0x1cc27f8127072a)) (q (w 0xe400087971136 0x2144060889d044a 0x1ee2060c015006a 0x1f6207bc0390466) (w 0x3dc000879700a2 0x1460608015006a 0x3060bd812106dd 0x97a028c26900a1))) (q (q (w 0x1843d340f7881e 0xd2030c18b0f06 0x4540664101802a 0xd9c02183850ada) (w 0x200407d8eed01ae 0x1f64000831502ce 0x6d2021c7b90f2e 0x3ea4203806f1752)) (q (w 0x4402880bd09b6 0x161c27e863c8207 0x2cdc2c6862f072a 0x9d40e981d50436) (w 0x2c8c2df87030e92 0xe8c37383ad0816 0x237c3ff889f04a2 0x10d428c860700a2))))) (q (q (q (q (w 0x228c428822505fe 0x1e5c00880430206 0x40e08087b90fb2 0x40c08ac26b15fd) (w 0x1bc03341038022 0x8b2033c56d01e2 0x7740808d031a0a 0x8e43508851113a)) (q (w 0x4404e80510206 0x4bc032813e823f 0xd0c203807700de 0x4408f8b81017a) (w 0x1e5c3dc83c300a2 0x40c280889d10a2 0x144097802680cb 0x228c081889d10a2))) (q (q (w 0x441e1826b00ca 0xe546b3810c804f 0x7742cf83d90b1a 0x444d8043113a) (w 0x572021c7970826 0x157c150807716aa 0x2c4c722858104da 0x10c2a78fa11c9a)) (q (w 0x1e5c42884131d52 0x14408087b90fb2 0x4408a8011004e 0x10e1a280f0804f) (w 0x3ddc44282291015 0xe74392853d164e 0x259c0d782ba80a3 0x226c18081b10eaa)))) (q (q (q (w 0x342a032c03d044a 0x1944008285149a 0x178437b8877007a 0xd40088243004e) (w 0x12a2032c7b9002a 0x14ec074899d0b12 0x148415f82b9050a 0x22741d084ff031e)) (q (w 0x1c9443b834d00ca 0x9c112889b073a 0x19600a80350022 0x5401a81af03b1) (w 0x178437b802710ee 0x7c205ec2251136 0x3fc01d8a6f1e2e 0x3bb201dc015006a))) (q (q (w 0x2f414280fb03ee 0xd43dc87d90076 0x63201dc065002a 0x12bc723814108ba) (w 0xec032c19f0f4e 0x43c066403b8022 0x5242578d371bbe 0x9c3cb87850f06)) (q (w 0x8dc28040bd8022 0x2840e280fb02ea 0x18c41118243199a 0x401381ab1ce6) (w 0xd43dc80bd0076 0x17c0f440a1802a 0x3c8c0a9815d064a 0xa340c38d7b01be))))))) (q (q (q (q (q (q (w 0x1b400a80350576 0x21440138e3680bf 0x1f64400805f01d2 0x1ee461785e10cee) (w 0x2f401d8015006a 0xc5c05a405f8142 0x1d40a9821d0792 0x12c41f880cf019a)) (q (w 0x293404d83670576 0x17c00780fb01ae 0x2843ec8027007a 0x2f401d8bd3185e) (w 0x4400a80350f72 0x1b41e28544801f 0xa1406f817f04de 0x63c64d8d490572))) (q (q (w 0x3c44e81dd045a 0x1f6405e803b185e 0x5401a87b910a2 0x2741ce89470142) (w 0x3e00880bd00ca 0xee06780c702a5 0x3c3dc80b10f05 0x22c31d889c80bf)) (q (w 0xd40078267007a 0x283a032c7d9002a 0x7cc400817d01f6 0x3c0d280d100a6) (w 0x1943158015006a 0x226c1a682390cf2 0x17c01680b10486 0x6941128015006a)))) (q (q (q (w 0x56007802700c6 0x3cc22483790419 0x10d47cd82d31646 0x32a421c83d3025e) (w 0x181c428889b069a 0x1c2437b86eb0002 0x39b41d187530bc2 0x4411282390d42)) (q (w 0x5400780630112 0x67c06c4015804e 0x3c0d280150342 0x57200ac2250022) (w 0xcfc5aa80df00ee 0x393458987890b86 0x2a42a787b90fb2 0x440078015004e))) (q (q (w 0x9c233850104ee 0x54008854f0002 0x6940074011801e 0x46167800f8022) (w 0x230c07189c90ad5 0x1b9c3b188431182 0x9e141800e802b 0x3a029c287001d)) (q (w 0xc1c007405f8612 0x1d6314800e80cb 0x3a045c1b3001d 0xbac007409b826e) (w 0x2a609a800e8143 0x3a05ac2ef001d 0xbd400740bd85e6 0x33e313800e819b))))) (q (q (q (q (w 0x3a06cc30f001d 0xbb400740df85ee 0x6e00d800e81c7 0x3a07fc1b7001d) (w 0xb7c007410185ce 0x436185800e8207 0x3a087c0111269 0x44c007411f9342)) (q (w 0x46e08d800e8227 0x3a090cc4f001d 0x474007412783b6 0x4be676800e823b) (w 0x3a09accbb001d 0x8c007413783ca 0x4fe66d800e8047 0x3a0aec479001d))) (q (q (w 0x37ec007416597e6 0x46008830482cf 0x3a0b5ca45001d 0x15fc007417587ca) (w 0x62e6f8800e82fb 0x3a0c6c511001d 0x3da400741a183de 0x6c67b1800e835f)) (q (w 0x3a0d9c201001d 0x82c00741b5972e 0x6ee3ab800e836f 0x3a0eac20f001d) (w 0x89c0074047808e 0x76625a800e83af 0x3a0edc22b001d 0x244007404b8096)))) (q (q (q (w 0x776122800e8123 0x3a059c0b3001d 0x1ac00741e5848e 0x79e612800e80d7) (w 0x3a055c0ab001d 0x95c00741eb849a 0x7c6721800e83df 0x3a002c005001d)) (q (w 0x15c00740e781ce 0x7ce101800e80af 0x3a05dc0bb001d 0x24ac007420189a2) (w 0x7e00f800e8407 0x81a007c93f001d 0x3ce446441cd839a 0x25c00b420b9182))) (q (q (w 0x67402340178166 0x8364b38046833b 0x82e10586b91105 0x83e0e9808b14e9) (w 0x4da050c0a10059 0x5ea10dc07513b6 0x49c09b40d581aa 0x7940d841278436)) (q (w 0x2c642d441b19b32 0xf428181dc83cb 0x8761378202807b 0x894048807301a9) (w 0xde41fd808281ab 0x141425481c105b6 0x35443b8e0d069a 0x3d401e889d0f2e)))))) (q (q (q (q (q (w 0x226c44b87ff044a 0x49a01ec83b113e 0x1e5a041c0750a06 0xcba01ec03d0126) (w 0x226c43b85e101ea 0xf601e8225006a 0x8540d0817d0fb1 0x140c03a803d002e)) (q (w 0x86c4ee805681ab 0x1d428180d5026e 0x49e10e88a281ab 0x1f640b989e102fa) (w 0x22744508973044a 0x5c1b589ad1136 0x5fa06ac03d01aa 0x89209bc09b0152))) (q (q (w 0x1ffc4508877009a 0x35606a889b112e 0x64c071812316a9 0x81c060815d01fe) (w 0xc540ce807302d6 0x48e039816a8183 0x46c00080c10f2d 0xb6a01ec03d01aa)) (q (w 0x21dc1a684350736 0xf4112889d1136 0x40c0b2403d8236 0x5ec01b87548183) (w 0xf201bc09103a2 0x71c0fe40d58096 0xa401141038396 0x7143c14023804a)))) (q (q (q (w 0x50c0868dad0232 0x16dc0d1402580ca 0x1e7448387a48053 0x1a404b80730212) (w 0x10d437b8471068a 0x89400a85e101ea 0x2460e98091006a 0x103c09581bf01ed)) (q (w 0xf408d80610122 0x25e01987828123 0x24401b80730f0a 0x56201bc11b007a) (w 0x27c0d1803309e2 0x2c40d240338002 0x7944dc83328123 0x12240048091002a))) (q (q (w 0x89401e80f51d6e 0xe744f7836b006a 0x21f204fc11b006e 0x5404e80510666) (w 0x46c08980b1844a 0x27c0e9806b006e 0x2c2035c03d0122 0x16456f84890012)) (q (w 0x1ac0928091086a 0x89401e85e10dee 0x22da01bc11b006e 0x1ae0f28f9b0666) (w 0x27e01e8271006d 0x264562831f09a5 0xfe4088809d0512 0x2c607c84c701da))))) (q (q (q (q (w 0xdc04f80830122 0x12bc1814083807a 0xf401b80830912 0x205a01bc001044a) (w 0x37fc1e88e050c32 0x3d1c69d40839c2a 0x3e60c581ea813f 0xf413880330785)) (q (w 0x9c06041098236 0x59c03e84f2804f 0x6c08d8037004e 0xdc08381b2804f) (w 0x30601b80ff01f2 0xff469e804d0705 0x3cc1c984c500b2 0x1ac21a816302be))) (q (q (w 0x178438486f7044a 0x7941ce89ef0af6 0x1361b589ad07a6 0x13207cc40d0f29) (w 0x19dc0f282250392 0x1362f087090dee 0x13207fc1a902e1 0xf40e980270182)) (q (w 0xdc0ea811b0212 0x43403e8082804f 0x27bc07180c500ca 0x94c0ae404d873a) (w 0x6a40f8407d838a 0x3e403e81db03fa 0x354000804d04de 0x424013836b135a)))) (q (q (q (w 0x892013c0370236 0x178407486f700d6 0x13cc0ae8d030576 0x67408d81d30036) (w 0x3ecc15c404d806e 0xf405f80b080d7 0x1ac071407d8236 0x9c026804b041a)) (q (w 0x2440848037007a 0x61408e4027807a 0x2a404d80ff0582 0x19dc06a8027018a) (w 0x64a025c0370bc2 0x9c00b81f10002 0x34f200bc0370096 0x10d469d8059139a))) (q (q (w 0x5c000822512e2 0x1c244d6804b04de 0x49401e85e106d6 0x24406a811b004e) (w 0xf4048807d007a 0x9e21a8634802f 0x14e201bc1451076 0xdc1a28069037a)) (q (w 0x5c0db85011772 0xce0198258807b 0x1e7a01ec1b7007a 0x1040f5404b897a) (w 0x1360db8501002e 0x274577814f093d 0x228406b82031146 0x6dc44e87b90fb2)))))))) (q (q (q (q (q (w 0x1e9c0a0878480b3 0x188a034c2030186 0x1a4666820b031e 0x89401a80590216) (w 0x27bc026800b0002 0x1b9c1ce86b10eda 0x74c00b85010472 0x15da005c1b7007a)) (q (w 0x31401ec10d00ca 0x39c067823d16ba 0x5c00580df01c6 0x1362fe883a8017) (w 0x16600581010059 0xfc2034c1190f05 0x1ae06781d903ce 0x79c6d680bb0189))) (q (q (w 0x1f6035807503ba 0x8e4358880716b9 0x9bc00b807d0a02 0xd411280590016) (w 0x31c065806880fb 0x784081828b038a 0x2c00b807d0306 0x1ec41b400b80b2)) (q (w 0x12f445140599092 0x7ac2798005019e 0x24c0ff821100c6 0x22743ec879701a2) (w 0x140400082250122 0x2c00b808b0036 0x33c03580de800b 0x169420a87d880d3)))) (q (q (q (w 0xfc411d80bb0062 0x1d402b81b703ce 0x1400b800b042e 0xac25e80628063) (w 0x22743ec87971146 0x1a401882250122 0x2c00b8005042e 0x6d2005c0a1000b)) (q (w 0x26c0bf8d8701b2 0x5da015c0750152 0xc600b80a90136 0x46c1e1803302f9) (w 0x2c00280170432 0x12dc01281b48067 0x78c0f781b10046 0x2a404d802b0436))) (q (q (w 0x1f92011c075002e 0x56c0ee87e7039e 0x8c3ec87a70f0a 0xcc112800b000a) (w 0x5c02080308047 0xae04f87d4804b 0x17843848225024a 0x8c0198501004a)) (q (w 0x1cc43a34023800a 0x494054809b035e 0xc60488796804b 0x1f6406880a903c5) (w 0x1401180910062 0x328473940058016 0x39c016400b83da 0x5c002800b0047))))) (q (q (q (q (w 0x29940ae82228017 0x2c045801b0a02 0x88a018c017000a 0x2c0d5803103ae) (w 0x162002c017000a 0x14e40a28345004e 0x44c0d6825503f6 0x2e0458501002e)) (q (w 0x1944a585fb0545 0x9c43ec879701ba 0x9e02980050226 0xa2404c84bd0965) (w 0x9c055820f033e 0x44c00581eb044a 0x22c28081f909e6 0x28400d8017000a))) (q (q (w 0x9bc3f580588017 0x1d540118ba48037 0x1cc0e64023835a 0x9c43cb40318246) (w 0x38a018c0050062 0x63c01e801b8036 0xce11282390d62 0x1f543ec82910fcd)) (q (w 0xc466680330083 0x44c08d8501047a 0x2c01182250002 0xaa019c017000a) (w 0xc42f08709004a 0x89401981250236 0x9600b800b0046 0x1ee43cb806d003d)))) (q (q (w 0x9c13882591002 0x19400d401f800a 0x33340c782250226 0x5c2808001003e) (w 0x7c11c86b10082 0x8c01282250226 0x46c00280170016 0xb43a28e468037)) (q (w 0x4dc3ec87a7095e 0x2c01180250036 0x78a005c017000a 0x2c54069812f0192) (w 0x203c4fe8ddf07d2 0x6ec2af8fa11d1a 0xb40898501046a 0xdc0170236)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,215),(1,36573769629541363930578966),(2,2031662),(3,252563344724350982228952563718),(4,16980386008),(5,16107618350),(6,98967590600839),(7,846763051877294220),(8,37480390031616413851254818),(9,98967590600851),(10,76171477301774766809989226),(11,1884206),(12,166042362306595),(13,1121528810581688366),(14,202317723639856),(16,132506252337305),(20,1013423726148640790),(22,250),(23,5050891987919362433335725405708335),(26,1490998),(27,123159665098822),(28,123159195345031),(29,846775146773635212),(30,103915124482205),(31,1558433502391378007),(33,114363101986887),(34,136895036538902),(35,16711606438),(36,247723820377620494),(37,1053921486031216719),(38,11438098341565026721842),(39,6491138687270960293936908026175535),(40,41875712499088504228768605128285282391),(42,75263602232781057076641830),(45,9298276034513887756375),(46,4575242941375634309192),(47,16980091061),(48,16980385999),(49,16174923854),(50,12685058205),(51,8523350638984000815243),(55,936862535705043083),(56,66528037429321),(58,2056427),(60,68727262289997),(67,113812742193227),(70,123709017481286),(71,11142315362309238022189),(74,4103507277819960743231643685759862435976962082),(75,123708950945936),(76,138555177050236),(77,10537361547),(78,1966192),(81,13873086573689103515704),(82,1441214007192518703),(83,16175120486),(86,7261726632733512506316498951528486),(87,16980426854),(89,117661637206151),(90,137451571396778),(91,65592121722282586550730899),(92,517290344743233387603467026834793844645922),(94,137451571331226),(98,138555110064284),(102,1126003272882405530),(103,2072827),(104,132503030603822),(108,16980091037),(109,5111783787106199814665387959042215),(111,137450900242586),(113,103366039781530),(114,118761685827734),(118,15101264080),(119,9187564044875917435086),(120,114363102445710),(123,132506252337294),(126,15101296848),(130,118761685926038),(135,123157987172476),(136,16980582625),(137,253),(138,16711950543),(139,1053956675907190982),(141,235),(143,12282175635),(144,120958427046035),(147,1008892638529552435),(152,1139547611097399374),(153,139104395567159),(154,6936795525814429106322),(155,99516339675270),(156,1612345298024603689),(157,1040445877024596103),(158,123709286916303),(159,138004280434854),(162,1753174),(163,190221015179275),(164,136904298856605),(165,123705595469969),(166,66498779098929819039178891),(168,75566534731581140380541067),(170,9150598488137800417432),(173,139103321661585),(180,1085496716705276043),(185,68727597711447),(186,1085496714423672977),(188,14905419600110310195234),(190,123155839672454),(191,99515601338502),(196,1008920125783531654),(198,1139511322314227851),(202,8486439136439615938607),(205,1085491219214344345),(207,136904298438801),(209,123709555335325),(210,1974416),(211,136904701305001),(213,127005875298350),(214,127004801294382),(220,136904768676044),(228,12766687287315572318227),(243,137451101569178),(244,72543223797111273687187503),(248,100617327558790),(249,8670816491989286207622),(250,1035925232282550319),(251,126455045496879),(256,139100503122067),(260,463901001410535466),(265,6774572421924750987607332689690638),(274,86),(278,1360149213027319846),(282,623997044324487282064853655598),(284,432),(288,1657386792527921199),(295,13577348635934796931113),(302,20106601897586841973482080276253327366),(306,9150666051479267770566),(310,1121528813870219417),(324,136904902975594),(330,136349911851121),(339,1117005969499996217),(356,1745010702),(357,5906292758),(396,1008903083084841096),(426,12027664488512367419398),(437,420),(446,1823983689890152463),(449,20771256487531676735806756017280270342),(456,20771641885508445931559939152342745122),(462,424),(464,58830784872486),(465,416),(483,136903762043084),(489,24832032869),(493,2028456387322359838346022978994186),(503,463901001410535438),(523,3948067150369521066031),(530,247614305093066008950760161294),(540,188022327394323),(545,15385147571206043172946),(551,117112149581974),(553,47834259308566),(554,1396146123604934675),(557,9150666050929376755759),(559,1080977165501472815),(566,6174687258),(591,14020088512500718198876),(606,68726658097231),(640,1917155),(641,1884387),(649,123709890822301),(650,132505379938449),(667,123708950913169),(675,76171551088751611135631530),(678,891425031574052344718489354278),(685,123709823770769),(687,9187564043223227007144),(688,7785340978),(730,264949393471234821048244518918),(738,1823976541990764550),(752,428),(767,138555110105300),(768,138555110105268),(772,1841990940500246534),(779,1288072927291588630),(783,7464236255727811446930856802123810),(793,3689727161646065483848),(825,3449143),(827,3514655),(848,3547439),(856,3547447),(862,13208332681418425950255),(866,3547457),(880,8892371075658583056529),(883,413),(885,3514703),(891,3514711),(900,3514715),(903,76473782584190414391574709),(914,3481959),(937,3416435),(1024,123155101335686),(1041,1558433493733277783),(1131,1117019166458388585),(1151,11142297321521979711530),(1157,190222692925451),(1171,132506252411087),(1187,3481903),(1195,3416445),(1196,136354475720761),(1206,16779059407),(1209,128658297323619),(1210,190221686333466),(1211,13577366650333239574575),(1213,1117024661197946937),(1228,13208350699117684908079),(1238,3449203),(1252,1117021357562339383),(1254,1666400589724663858),(1264,1666390692912095282),(1301,1914056233065988110),(1302,1085491219147604166),(1318,100617461899411),(1353,544999334170386520),(1370,73752592536779443454320793),(1374,1121528814205984976),(1384,1035927976699158551),(1397,123709554401361),(1399,563016481458970684),(1408,2028456387322359833842423351623686),(1416,1666468766560223314),(1417,136905372786904),(1420,9298240005716868702286),(1422,6174687306),(1450,136904768463029),(1488,108208048433055081739894822),(1606,1035951071811723303),(1614,1035947225669755014),(1619,113259361722383),(1621,1540279456911474743),(1635,9298244509318241452204),(1670,13577348635934797389872),(1682,123157383315624),(1693,190221350682650),(1709,138554573168781),(1728,9298276032309361516649),(1753,138554908500148),(1795,8486430115490425069607),(1804,9150620988537844391975),(1808,1396163716999208998),(1816,123159127121935),(1826,136905574195431),(1828,7969754632302258978961),(1876,1121528812259319953),(1879,136351656902713),(1883,231453103939606),(1898,136351656837177),(1900,100615112966278),(1926,190229135417370),(1927,24830951459),(1965,1035927979517403175),(1975,8855473083357954695207),(1997,1540287703248658454),(2000,1121528813870252205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2500204 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1f6200fc29b1c89 0x1e5a011c0db081e 0x38c09b802301de 0x2d5466380d1003e) (w 0x8d40d6801b030e 0x46c0168501027e 0x14089800b0a9e 0x6ac023400b802e)) (q (w 0x1600b80050016 0x22f44618d811331 0x25ec710400b9092 0x54c3ec40179ede) (w 0x2b440b080028037 0x8b411788ff1c32 0x8941ce894704a2 0x1d4c00083d3006a))) (q (q (w 0xe00b80050746 0xdac3398225006a 0x256200fc1d3000a 0x13c7578ed502b6) (w 0x19cc01a8005015e 0xe741b586c3128e 0x2446b40238dce 0x3adc05784891332)) (q (w 0x8c112800501ea 0xdac3928673002e 0x141128035073a 0x4d401d80cc804b) (w 0x1d42c285471ab6 0xae13780cc804f 0x9e28180270189 0x34343e285370f45)))) (q (q (q (w 0x93c2658390805b 0xb445d82c7093e 0x94400e83a312ae 0x142c7824111ae) (w 0x220a016c6e70e92 0x252018c41700a2 0xc445d887d058e 0x2c2c78977005a)) (q (w 0x6400e8027002a 0x89401a801704a2 0x1d244a387250ce6 0x94373839d06d6) (w 0xaba005c005003e 0x37a00fc2730586 0x67c3ef402583a6 0x140cc8f5b191a))) (q (q (w 0x8b41378024804f 0x89407a8027056a 0x19cc1ce8947006a 0x27403a800506d6) (w 0xb6144889c804b 0xb1413e80850b6a 0x7c11682b50462 0x94400e80271c42)) (q (w 0xd4112800501ea 0xe744a386e70e92 0x9400fc36b0ce6 0xaa005c00b013a) (w 0x104c021402783a6 0x5141e380548057 0x19cc0cc82b501ea 0x3882018c00506d6))))) (q (q (q (q (w 0x15341bb83550386 0xce0cc86bd0a46 0x3946d983451741 0x3d40a283c7020a) (w 0xee002819901d2 0x114c29d81b90289 0xac1ce87250a4a 0xcc27f85db0f3e)) (q (w 0xdf4304872f0db6 0xec018816d04fa 0x181c2dc80ad067a 0xdac339839d0e4a) (w 0x224042807f0332 0xfba015c0050102 0x4e42a640318646 0x16e44e484ff058e))) (q (q (w 0x3c40068c9c8067 0x104c75481330262 0x69403180330056 0x1fc044837d0e5e) (w 0xad40b6827d0062 0x3d400081990566 0xe743928225006a 0x29c002836b0ce6)) (q (w 0x79a005c00b0236 0x28ac1ce400d80ea 0xc607584548057 0x5843848f0d0b15) (w 0x8241f785e103a6 0x8942818005014e 0x2272019c03500ea 0x18c16280f70b6a)))) (q (q (q (w 0x3884018807f010a 0x66410483ef1f36 0x1bdc11280f5014e 0x26b41e986730bc2) (w 0xcc000800506d6 0xce01a800b051e 0x66401dc3231c41 0xdac3398225014e)) (q (w 0xce01a8033000a 0xdac01286730005 0x894005800d03a6 0xe0028033006a) (w 0x1efc00f814b0529 0x226c45e879d1172 0x52006c0330006 0x21400f82c50b6a))) (q (q (w 0x19cc1478e210062 0x664005822506d6 0xd400683ef0412 0xc3738749003a) (w 0xcc04e80050066 0xd401d8224802b 0x66400a836b0ce6 0x360028035001a)) (q (w 0x5e41a980310b89 0x77c00c850b0a7e 0x8b44cc808f0742 0x1c3c0cc80170046) (w 0x34067805f015e 0xdac4a387250ce6 0xd40198003073a 0x14005828f044a)))))) (q (q (q (q (q (w 0x143412088aa8007 0x264451400b8a16 0xac0928026801b 0x43c7188617008a) (w 0x18b408887d910ee 0x8942f0867701ea 0x5e03c83da802b 0x122c1ed83fb0849)) (q (w 0x7240448453028e 0x221440a84350596 0x1bdc33b88c71192 0x4200ec5e10e12) (w 0x9cc0c8802b040a 0x388412880a50023 0x256444f8e31009a 0x1b1401a862d0012))) (q (q (w 0x8e435080190d62 0x89437387490016 0x7240968016803f 0x2742f3848b0c2e) (w 0x4450803710ee 0x178438486f70cee 0x7411c86a10032 0xdac75b8489003e)) (q (w 0x3d437387490016 0xf7200bc225006a 0xd3c1c184bf15d6 0x10d40e4845306ea) (w 0x1bdc37586770112 0x1a8400c85e10e12 0x1b9c3a4800b0472 0xdac75b8489000a)))) (q (q (q (w 0x1f8200fc22501ea 0x8943ea87e7097a 0x5606780148047 0xfe40a484bd10ed) (w 0x54011800d12ee 0x1d2404e802d04a2 0x5600282250dce 0x220458c80790721)) (q (w 0x38840c8801f08be 0x16c00e82c70bce 0x3adc00b84890012 0x1d2400c800b002a) (w 0x1b9c1b586a10d62 0x3d4002811b0472 0x2628c8225006a 0x2c0410983bb097d))) (q (q (w 0x1f92005c34f07b6 0x145445087c50336 0x2c4c00584450916 0x4b4229848907a6) (w 0x1bac38489ad0252 0xdac16484350596 0x18c04480490bc2 0x40028009034a)) (q (w 0x26112803501ea 0x1f54710819f054d 0x329c0448e311c0e 0x3d411c82c90d62) (w 0x4940028225006a 0x2272004c0090006 0x113402e400b8236 0x13142368561072e))))) (q (q (q (q (w 0x2f405a812504de 0x1c2431680cf01b2 0x2a00ac4350bc2 0x54005c8a3097a) (w 0x63c02388a100e2 0x944015823103a6 0x1f6443b889f1c62 0x26b41e982390d42)) (q (w 0x56000822506d6 0x12f41fc81490fa9 0x46c006802d12ee 0x1b9c3a4809d0222) (w 0x140048015044a 0x1e9c0ad80c4801b 0x12f43e040178f0a 0x52c025401d844a))) (q (q (w 0x1e9200ec225003a 0x46c00e87c70296 0x5400680170226 0x1ed200ec009000a) (w 0x5c00e87930296 0x240028015001a 0x18c089800a8013 0xfc076400b844a)) (q (w 0x1c24005842101fa 0x240d285e10dee 0x2c440174009844a 0x114c1a2836b135a) (w 0x21a005c225086a 0x1c2416484c500fe 0x1224005400d8bc2 0x2401a80f51956)))) (q (q (q (w 0x1bdc21a87b90fb2 0x2e11280050bc2 0x1b404d80e10035 0xf40c4880100ce) (w 0xe40d38047023e 0x1f643cb80090016 0x584008400b8f72 0x340268e21014a)) (q (w 0x641e98251058e 0x1ac44d68345113e 0xdac01b86c50d42 0x228421a80010472) (w 0x46112803501ea 0x1e413986330c3d 0x122c2f389cd04a2 0xdc165801106ea))) (q (q (w 0x10d41eb803501ea 0x6437387491142 0x26b41e982390d42 0x4112889f06d6) (w 0x26c26c814c8023 0x8040c4880100ce 0xe43dc87d90f2e 0x94418e8390802b)) (q (w 0x163c5778079049e 0x227400a88a30bce 0x641e980110236 0xdac3508749135a) (w 0x228444f82390dce 0x2400080050016 0x45403080c48017 0x3d401440118012))))))) (q (q (q (q (q (w 0x440048225006a 0x113c55a40178016 0x1224208813d0f06 0x11ac046851301d2) (w 0x241a2835d08a6 0x89421a85e10dee 0x2c03a896c8037 0x1940ab401d8012)) (q (w 0x144c2ff860108c2 0x454030835d0036 0x102408b401f8012 0x1802011c265066e) (w 0x8c00d801f026e 0x454030801d0a02 0x24059800b0022 0x32005c0170002))) (q (q (w 0x17200bc453068a 0x34ec1ba8449076e 0x32ac092845312ea 0x1bdc01a800301ea) (w 0x26b41e985e10e12 0x10d4000800b06d6 0x1b418c401b844a 0x760fb81f50312)) (q (w 0xc07a8125002d 0x10d40058009006a 0x7476c4003844a 0xc01c8047023e) (w 0x1e5c0058009000a 0x7a2001c7b90fb2 0xfe4036818d0302 0x116c400818902fa)))) (q (q (q (w 0x18b400d80390402 0x1e5c0058009000a 0x2a4a00dc0030fb2 0x228c05185e70172) (w 0xc450853d0036 0x1d8c3a4889b113e 0x26b41e986e70eda 0x1a8400c800106d6)) (q (w 0x14112800b0472 0x208c263855a8007 0x1c2437b81a30912 0x4404b82250bc2) (w 0x5fa001c0090006 0x157c03783cf0242 0x3aa455e8fa104da 0x1a005c4130276))) (q (q (w 0x38840968129032e 0xdd478782c7001a 0xb2c35889ad068a 0x411c836b006e) (w 0x3d421a88a107ae 0x14640028225006a 0x6943ec87b90016 0x4a003c0030012)) (q (w 0x5d40b48801149a 0x972006c7b90fb2 0x114c21c846b01e6 0x3a008c5e10dee) (w 0x45c01e818900ee 0x441a2853901e2 0x242c22184c90996 0x1c2427e816f0a12))))) (q (q (q (w 0x1f642f083a302e6 0x89421a813b0f72 0x227400a88a30bce 0x228400386e1001a) (w 0x694209813b0016 0x1ee43ec80030012 0x49421a8016800f 0x89401a803301ea)) (q (w 0x2e00180070012 0x104c7548195008d 0x349405b8e48801b 0x7c403280fb01ae) (w 0x5440ba81f31002 0x3e0be850300ea 0x25cc4f08173024d 0x22840be800f113a))) (q (q (w 0xe41b589ad001a 0x1ee400380a70016 0x89400080050fb2 0x1600181a50012) (w 0x28b421a83951639 0x3f40aa84c70702 0x140108927022a 0x89400081a50826)) (w 0x90006 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h15 h16 h31 h32 h45 h55 h57 h59 h61 h79 h92 h95 h96 h97 h109 h119 h123 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u14 := (R u32 (R u16 (R u15 Z780 15) 16) 32)
  have u12 := (R u32 (R u16 (R u15 Z783 15) 16) 32)
  have u8 := (R u32 (R u16 (R u15 Z785 15) 16) 32)
  have u48 := (R u32 (R u16 (R u15 Z787 15) 16) 32)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have good : Claims4 f s2500204 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4000 u48 48),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1074,(R (R Z2037 u8 8) u48 48),(R Z3013 u121 121)⟩,⟨⟨(R u15 Z314 15),Z4110,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1256,Z2218,Z3465⟩,⟨Z547,(R u32 Z1513 32),Z2511,Z3733⟩,⟨(R u82 Z906 82),(R u98 Z1827 98),Z2746,Z3886⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4023,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1121 82),Z2057,(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨⟨Z385,(R Z4139 u48 48),Z385,Z385⟩,(R u82 Z1334 82),Z2258,Z3543⟩,⟨(R (R Z616 u80 80) u92 92),(R u32 (R u16 Z1622 16) 32),(R (R Z2615 u55 55) u59 59),Z3786⟩,⟨Z950,(R u45 Z1872 45),Z2781,(R Z3914 u8 8)⟩⟩,⟨⟨⟨Z184,Z4044,Z184,Z184⟩,(R (R Z1179 u95 95) u119 119),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3211⟩,⟨⟨(R u1 Z426 1),Z4160,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1393 u95 95) u123 123),(R (R (R u45 Z2299 45) u47 47) u61 61),Z3613⟩,⟨Z702,(R u98 Z1742 98),Z2655,Z3813⟩,⟨(R u18 Z983 18),(R u98 Z1932 98),(R Z2881 u55 55),(R Z3935 u12 12)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4079,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1224,(R u98 Z2163 98),(R u63 (R u32 Z3271 32) 63)⟩,⟨Z498,Z1479,(R Z2380 u109 109),Z3670⟩,⟨(R u16 (R u15 Z726 15) 16),Z1780,Z2696,Z3854⟩,⟨Z1043,(R (R Z1984 u47 47) u55 55),(R (R (R u57 Z2935 57) u59 59) u61 61),(R Z3956 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4007,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1087 18),Z2042,Z3086⟩,⟨⟨(R u15 Z320 15),Z4116,(R u15 Z320 15),(R u15 Z320 15)⟩,Z1273,Z2223,Z3493⟩,⟨(R Z560 u79 79),Z1533,(R u34 (R u18 Z2551 18) 34),Z3739⟩,⟨(R u82 Z912 82),(R u98 Z1837 98),(R Z2750 u119 119),(R Z3899 u8 8)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4028,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1135,Z2063,(R u127 Z3165 127)⟩,⟨⟨Z392,Z4144,Z392,Z392⟩,Z1344,Z2265,Z3574⟩,⟨(R u45 (R u15 Z631 15) 45),(R u32 (R Z1628 u31 31) 32),Z2624,Z3793⟩,⟨Z960,Z1888,Z2788,(R Z3920 u12 12)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4049,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u32 Z1184 32),(R u34 Z2128 34),(R Z3224 u128 128)⟩,⟨⟨(R u65 Z443 65),Z4167,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1403,(R u45 Z2335 45),Z3632⟩,⟨Z706,Z1752,Z2670,Z3826⟩,⟨(R u82 Z1000 82),(R u98 Z1942 98),Z2898,(R Z3941 u14 14)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4088,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1232 u96 96),Z2185,Z3319⟩,⟨Z512,Z1492,(R (R Z2430 u79 79) u109 109),Z3684⟩,⟨(R u18 (R u1 Z833 1) 18),Z1792,Z2706,Z3866⟩,⟨Z1051,Z1991,(R u57 Z2968 57),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4013,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1107 82),Z2046,(R Z3093 u59 59)⟩,⟨⟨Z333,Z4120,Z333,Z333⟩,(R u18 Z1293 18),(R (R Z2249 u12 12) u48 48),Z3505⟩,⟨Z593,Z1545,(R u98 (R u82 Z2577 82) 98),Z3746⟩,⟨Z922,(R u98 Z1841 98),Z2756,(R Z3904 u8 8)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4033,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1154 u31 31) u55 55),(R u57 (R u45 Z2070 45) 57),Z3195⟩,⟨⟨(R Z401 u80 80),Z4150,(R Z401 u80 80),(R Z401 u80 80)⟩,(R (R Z1364 u31 31) u59 59),Z2269,Z3579⟩,⟨(R u45 Z637 45),(R u34 (R u1 Z1669 1) 34),(R (R Z2642 u119 119) u123 123),Z3800⟩,⟨Z964,(R (R Z1904 u97 97) u109 109),Z2799,(R Z3924 u12 12)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4056 u48 48),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u32 Z1191 32),(R u98 Z2148 98),(R Z3229 u128 128)⟩,⟨(R u65 Z450 65),Z1452,Z2368,Z3639⟩,⟨Z717,Z1765,Z2679,Z3833⟩,⟨(R Z1021 u92 92),(R u98 Z1949 98),(R (R Z2909 u119 119) u128 128),(R Z3945 u14 14)⟩⟩,⟨⟨⟨Z281,Z4099,Z281,Z281⟩,Z1236,(R (R Z2196 u47 47) u59 59),Z3331⟩,⟨(R u15 Z529 15),(R Z1496 u95 95),Z2472,Z3718⟩,⟨(R u82 (R u65 Z859 65) 82),Z1799,(R (R Z2721 u55 55) u61 61),Z3875⟩,⟨Z1058,(R Z2007 u119 119),Z2977,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4017,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1114 82),Z2053,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R Z348 u79 79),(R Z4134 u48 48),(R Z348 u79 79),(R Z348 u79 79)⟩,(R u82 Z1322 82),Z2254,Z3525⟩,⟨(R (R Z612 u80 80) u92 92),(R Z1552 u96 96),Z2594,Z3769⟩,⟨Z935,(R u45 Z1860 45),Z2767,(R Z3910 u8 8)⟩⟩,⟨⟨⟨Z139,Z4039,Z139,Z139⟩,Z1161,(R u57 Z2080 57),(R Z3200 u61 61)⟩,⟨⟨(R Z405 u80 80),Z4154,(R Z405 u80 80),(R Z405 u80 80)⟩,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2275,Z3594⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 Z1736 98),(R (R Z2646 u119 119) u123 123),Z3806⟩,⟨(R u18 Z971 18),(R u34 Z1911 34),Z2859,(R (R Z3931 u12 12) u48 48)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4060,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1212,(R u98 Z2157 98),(R u63 Z3265 63)⟩,⟨Z488,(R (R Z1470 u31 31) u61 61),Z2374,Z3649⟩,⟨(R Z721 u80 80),Z1770,Z2690,Z3840⟩,⟨Z1032,Z1971,(R u57 Z2921 57),(R (R Z3952 u14 14) u48 48)⟩⟩,⟨⟨⟨Z293,Z4106,Z293,Z293⟩,Z1247,Z2205,Z3339⟩,⟨(R Z536 u12 12),Z1500,(R (R Z2486 u80 80) u128 128),Z3725⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1810 34),Z2732,Z3882⟩,⟨Z1069,Z2011,Z3004,Z3994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4002,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1076,Z2039,(R Z3015 u121 121)⟩,⟨⟨(R u15 Z315 15),Z4112,(R u15 Z315 15),(R u15 Z315 15)⟩,Z1262,(R Z2219 u123 123),Z3467⟩,⟨Z548,(R u32 Z1515 32),(R (R Z2538 u97 97) u121 121),Z3735⟩,⟨(R u82 Z907 82),(R u98 Z1828 98),(R Z2747 u119 119),(R (R Z3895 u8 8) u12 12)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4025 u48 48),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1126,Z2058,(R (R Z3123 u92 92) u128 128)⟩,⟨⟨Z386,(R Z4140 u48 48),Z386,Z386⟩,(R Z1337 u92 92),Z2259,Z3559⟩,⟨(R (R Z617 u80 80) u92 92),(R u32 (R u16 Z1623 16) 32),(R (R Z2616 u55 55) u59 59),Z3787⟩,⟨Z951,Z1875,Z2782,(R Z3916 u8 8)⟩⟩,⟨⟨⟨Z185,Z4045,Z185,Z185⟩,(R (R Z1180 u95 95) u119 119),(R (R (R Z2116 u97 97) u109 109) u121 121),Z3220⟩,⟨⟨(R u65 Z434 65),Z4161,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u32 Z1395 32),(R (R (R u45 Z2300 45) u47 47) u61 61),Z3614⟩,⟨Z703,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2656,Z3816⟩,⟨(R u18 Z985 18),(R u98 Z1936 98),(R Z2883 u55 55),(R Z3936 u12 12)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4081,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1227,Z2166,(R u63 (R u32 Z3273 32) 63)⟩,⟨Z504,Z1480,(R u127 Z2414 127),Z3680⟩,⟨(R u16 (R u15 Z729 15) 16),Z1789,Z2697,Z3858⟩,⟨Z1044,Z1985,(R (R (R u57 Z2938 57) u59 59) u61 61),(R Z3957 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4008,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1089 18),Z2043,Z3087⟩,⟨⟨Z329,Z4117,Z329,Z329⟩,(R Z1285 u121 121),Z2226,Z3495⟩,⟨(R Z561 u79 79),Z1534,(R u34 (R u18 Z2557 18) 34),Z3741⟩,⟨(R u82 Z914 82),(R u98 Z1838 98),(R Z2752 u119 119),(R Z3900 u8 8)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4029,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1141,Z2064,(R (R Z3175 u109 109) u121 121)⟩,⟨⟨Z395,Z4145,Z395,Z395⟩,Z1349,Z2266,Z3575⟩,⟨(R u15 Z632 15),(R u34 (R u1 Z1663 1) 34),Z2630,Z3795⟩,⟨Z961,Z1894,Z2793,(R Z3921 u12 12)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4051,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1186,(R u34 Z2131 34),(R Z3225 u128 128)⟩,⟨(R u65 Z446 65),(R u32 Z1407 32),(R u45 Z2337 45),Z3633⟩,⟨Z707,Z1754,Z2671,Z3827⟩,⟨(R u82 Z1008 82),(R u98 Z1943 98),Z2904,(R Z3942 u14 14)⟩⟩,⟨⟨⟨Z244,Z4091,Z244,Z244⟩,(R Z1233 u96 96),(R (R Z2191 u47 47) u59 59),Z3325⟩,⟨(R u15 Z524 15),Z1493,Z2462,Z3686⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1794 u97 97),Z2707,Z3868⟩,⟨Z1052,Z1999,(R u57 Z2969 57),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4014,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1108 82),Z2047,(R Z3094 u59 59)⟩,⟨⟨Z336,Z4122,Z336,Z336⟩,(R u18 Z1297 18),Z2250,Z3517⟩,⟨Z595,Z1546,(R u98 (R u82 Z2583 82) 98),Z3756⟩,⟨Z924,Z1850,Z2757,(R Z3906 u8 8)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4034,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1155 u31 31) u55 55),(R u57 Z2074 57),Z3197⟩,⟨⟨Z402,Z4151,Z402,Z402⟩,(R (R Z1366 u31 31) u59 59),Z2270,Z3589⟩,⟨(R u45 Z638 45),(R u34 Z1716 34),(R Z2643 u119 119),Z3801⟩,⟨Z966,Z1905,Z2802,(R Z3926 u12 12)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4057,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u32 Z1197 32),(R u98 Z2151 98),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨(R u65 Z452 65),Z1453,Z2369,Z3641⟩,⟨(R Z718 u80 80),Z1766,Z2680,Z3835⟩,⟨Z1023,(R u98 Z1950 98),(R (R Z2910 u119 119) u128 128),(R Z3947 u14 14)⟩⟩,⟨⟨⟨Z282,Z4101,Z282,Z282⟩,(R u57 Z1239 57),Z2198,Z3333⟩,⟨(R u15 Z530 15),(R Z1497 u95 95),(R Z2482 u128 128),Z3719⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1800 34),(R (R Z2722 u55 55) u61 61),Z3876⟩,⟨Z1063,(R Z2008 u119 119),Z2978,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4018,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1115 82),Z2054,(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨⟨(R Z352 u79 79),(R Z4135 u48 48),(R Z352 u79 79),(R Z352 u79 79)⟩,(R u82 Z1323 82),Z2255,Z3538⟩,⟨(R Z613 u80 80),(R u32 Z1617 32),Z2597,Z3771⟩,⟨Z938,(R u45 Z1866 45),Z2768,(R Z3911 u8 8)⟩⟩,⟨⟨⟨Z172,(R Z4041 u48 48),Z172,Z172⟩,Z1167,(R u57 (R u45 Z2083 45) 57),(R Z3201 u61 61)⟩,⟨⟨Z406,Z4156,Z406,Z406⟩,(R (R (R Z1390 u92 92) u95 95) u123 123),(R u45 Z2283 45),Z3595⟩,⟨(R (R Z667 u79 79) u109 109),(R u98 Z1737 98),Z2647,Z3808⟩,⟨(R u18 Z972 18),(R u34 Z1916 34),Z2871,(R Z3932 u12 12)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4061,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1214,(R u98 Z2158 98),(R u63 Z3266 63)⟩,⟨Z489,(R (R Z1471 u31 31) u61 61),Z2375,Z3651⟩,⟨Z722,Z1777,Z2691,Z3841⟩,⟨Z1037,(R (R Z1979 u47 47) u55 55),(R u57 Z2932 57),(R Z3953 u14 14)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4107,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u57 Z1248 57),Z2211,Z3341⟩,⟨Z541,(R u32 Z1501 32),(R (R Z2487 u80 80) u128 128),Z3726⟩,⟨(R u82 Z901 82),(R u34 Z1811 34),Z2733,Z3883⟩,⟨Z1070,Z2014,Z3007,Z3995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4005,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u18 Z1081 18),Z2040,(R Z3016 u121 121)⟩,⟨⟨(R u15 Z317 15),Z4113,(R u15 Z317 15),(R u15 Z317 15)⟩,Z1264,(R Z2221 u123 123),Z3488⟩,⟨Z554,(R Z1525 u14 14),(R (R Z2539 u97 97) u121 121),Z3737⟩,⟨(R u82 Z909 82),(R u98 Z1829 98),(R Z2748 u119 119),(R (R Z3896 u8 8) u14 14)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4026,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1129,Z2059,(R u127 Z3152 127)⟩,⟨⟨Z389,Z4141,Z389,Z389⟩,Z1341,Z2261,Z3560⟩,⟨Z618,(R u32 (R u16 Z1625 16) 32),(R (R Z2619 u55 55) u59 59),Z3789⟩,⟨Z952,Z1881,Z2783,(R Z3917 u8 8)⟩⟩,⟨⟨⟨Z186,Z4046,Z186,Z186⟩,(R (R Z1181 u95 95) u119 119),Z2117,Z3221⟩,⟨⟨(R u65 Z437 65),Z4163,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u32 Z1399 32),(R (R (R u45 Z2302 45) u47 47) u61 61),Z3619⟩,⟨Z704,Z1746,Z2664,Z3817⟩,⟨(R u82 Z997 82),(R u98 Z1937 98),(R Z2884 u55 55),(R Z3938 u12 12)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4085 u48 48),(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1229 u96 96),Z2170,Z3317⟩,⟨(R Z509 u66 66),Z1490,(R u127 Z2416 127),Z3682⟩,⟨(R u15 Z735 15),Z1790,Z2699,Z3860⟩,⟨Z1046,Z1986,Z2965,(R Z3959 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4009,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1094 18),Z2044,Z3091⟩,⟨⟨Z330,Z4118,Z330,Z330⟩,(R Z1286 u121 121),Z2231,Z3496⟩,⟨(R Z563 u79 79),Z1535,(R u34 (R u18 Z2560 18) 34),Z3742⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1839 98),Z2753,(R Z3901 u8 8)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4030,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1151 u31 31) u55 55),(R u45 Z2065 45),Z3177⟩,⟨⟨Z398,Z4146,Z398,Z398⟩,Z1355,Z2267,Z3577⟩,⟨(R u45 (R u15 Z633 15) 45),(R u34 (R u1 Z1666 1) 34),Z2636,Z3797⟩,⟨Z962,(R (R Z1900 u97 97) u109 109),Z2794,(R Z3922 u12 12)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4053,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u32 Z1187 32),(R u34 Z2134 34),(R Z3226 u128 128)⟩,⟨(R u65 Z447 65),(R u32 Z1412 32),(R (R Z2355 u14 14) u48 48),Z3635⟩,⟨Z715,Z1763,Z2673,Z3829⟩,⟨(R u82 Z1009 82),(R u98 Z1944 98),(R (R Z2906 u119 119) u128 128),(R Z3943 u14 14)⟩⟩,⟨⟨⟨Z275,Z4093,Z275,Z275⟩,(R Z1234 u96 96),(R (R Z2193 u47 47) u59 59),Z3327⟩,⟨(R u15 Z525 15),(R Z1494 u95 95),Z2463,Z3689⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1795 u97 97),Z2710,Z3873⟩,⟨Z1053,(R Z2005 u119 119),(R u57 Z2971 57),Z3983⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4015,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1109 82),Z2051,(R Z3096 u59 59)⟩,⟨⟨Z342,Z4123,Z342,Z342⟩,(R u18 Z1299 18),Z2252,Z3521⟩,⟨Z600,(R Z1547 u96 96),(R u98 (R u82 Z2586 82) 98),Z3763⟩,⟨Z926,Z1852,Z2761,(R Z3907 u8 8)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4036,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1156,(R u57 (R u45 Z2076 45) 57),(R Z3198 u61 61)⟩,⟨⟨(R Z403 u80 80),Z4152,(R Z403 u80 80),(R Z403 u80 80)⟩,(R (R Z1367 u31 31) u59 59),Z2271,Z3591⟩,⟨Z650,(R u34 (R Z1729 u2 2) 34),(R Z2644 u123 123),Z3803⟩,⟨Z967,(R u34 Z1906 34),Z2804,(R Z3928 u12 12)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4058,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u32 Z1200 32),(R u98 Z2152 98),(R u127 Z3255 127)⟩,⟨Z455,Z1464,Z2370,Z3642⟩,⟨(R Z719 u80 80),Z1768,Z2681,Z3837⟩,⟨Z1025,Z1955,(R Z2911 u128 128),(R Z3949 u14 14)⟩⟩,⟨⟨⟨Z287,Z4103,Z287,Z287⟩,(R u57 Z1242 57),Z2200,Z3335⟩,⟨(R u15 Z531 15),Z1498,(R (R Z2484 u80 80) u128 128),Z3721⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1801 34),(R (R Z2724 u55 55) u61 61),Z3880⟩,⟨Z1064,(R Z2009 u119 119),Z2991,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4020,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1119 82),Z2055,(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨⟨Z380,(R Z4136 u48 48),Z380,Z380⟩,(R u82 Z1331 82),Z2256,Z3539⟩,⟨(R (R Z614 u80 80) u92 92),(R u32 (R u16 Z1618 16) 32),Z2604,Z3773⟩,⟨Z948,(R u45 Z1867 45),Z2776,(R Z3912 u8 8)⟩⟩,⟨⟨⟨Z175,Z4042,Z175,Z175⟩,(R Z1176 u95 95),Z2094,Z3208⟩,⟨⟨(R u1 Z417 1),Z4157,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1391 u92 92) u123 123),(R u45 Z2294 45),Z3596⟩,⟨(R (R Z668 u79 79) u109 109),(R u98 Z1739 98),Z2652,Z3809⟩,⟨(R u18 Z974 18),(R u34 Z1917 34),Z2872,(R Z3933 u12 12)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4063,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1215,(R u98 Z2160 98),(R u63 (R u32 Z3268 32) 63)⟩,⟨Z491,(R (R Z1473 u31 31) u61 61),(R Z2376 u109 109),Z3661⟩,⟨(R Z723 u80 80),Z1778,Z2692,Z3847⟩,⟨Z1038,(R (R Z1982 u47 47) u55 55),(R (R (R u57 Z2933 57) u59 59) u61 61),(R Z3954 u14 14)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4108,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u57 Z1251 57),Z2214,Z3424⟩,⟨Z542,(R u32 Z1502 32),Z2488,Z3730⟩,⟨(R u82 Z902 82),(R u34 Z1813 34),Z2736,Z3884⟩,⟨Z1071,Z2017,Z3010,Z3996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4006,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1083 18),Z2041,Z3071⟩,⟨⟨(R u15 Z318 15),(R Z4115 u48 48),(R u15 Z318 15),(R u15 Z318 15)⟩,Z1267,(R Z2222 u123 123),Z3491⟩,⟨Z558,Z1532,Z2541,Z3738⟩,⟨(R u82 Z910 82),(R u98 Z1836 98),(R Z2749 u119 119),(R Z3898 u8 8)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4027,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1130,Z2060,(R u127 Z3154 127)⟩,⟨⟨Z391,Z4142,Z391,Z391⟩,Z1343,Z2262,Z3572⟩,⟨(R u15 Z630 15),(R u32 (R u16 Z1626 16) 32),(R (R Z2620 u55 55) u59 59),Z3791⟩,⟨Z953,Z1882,Z2787,(R (R Z3918 u12 12) u14 14)⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4048,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1182,(R u34 Z2125 34),Z3222⟩,⟨⟨(R u65 Z440 65),Z4164,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u32 Z1401 32),Z2329,Z3620⟩,⟨Z705,Z1751,Z2665,Z3823⟩,⟨(R u82 Z999 82),(R u98 Z1938 98),Z2897,(R Z3939 u12 12)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4087,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1230 u96 96),Z2174,Z3318⟩,⟨(R Z510 u66 66),Z1491,(R u127 Z2425 127),Z3683⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z1791,Z2700,Z3861⟩,⟨Z1048,Z1988,(R u57 Z2966 57),(R Z3960 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4010,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1103 82),Z2045,(R Z3092 u59 59)⟩,⟨⟨Z332,Z4119,Z332,Z332⟩,Z1288,(R (R Z2245 u12 12) u48 48),Z3503⟩,⟨(R Z564 u79 79),Z1536,(R u34 (R u18 Z2561 18) 34),Z3745⟩,⟨Z917,(R u98 Z1840 98),Z2755,(R Z3902 u8 8)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4032,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1153 u31 31) u55 55),(R u57 Z2067 57),Z3194⟩,⟨⟨(R Z400 u80 80),Z4149,(R Z400 u80 80),(R Z400 u80 80)⟩,(R (R Z1363 u31 31) u59 59),Z2268,Z3578⟩,⟨(R u45 (R u15 Z634 15) 45),(R u34 (R u1 Z1668 1) 34),(R (R Z2641 u119 119) u123 123),Z3799⟩,⟨Z963,(R (R Z1903 u97 97) u109 109),Z2795,(R Z3923 u12 12)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4054,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1189,(R u98 Z2145 98),(R Z3227 u128 128)⟩,⟨(R u65 Z449 65),Z1447,Z2367,Z3637⟩,⟨Z716,Z1764,Z2678,Z3830⟩,⟨(R u82 Z1012 82),(R u98 Z1948 98),(R (R Z2907 u119 119) u128 128),(R Z3944 u14 14)⟩⟩,⟨⟨⟨Z277,Z4095,Z277,Z277⟩,Z1235,(R (R Z2195 u47 47) u59 59),Z3328⟩,⟨Z528,(R Z1495 u95 95),Z2466,Z3691⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1796 u97 97),Z2719,Z3874⟩,⟨Z1057,Z2006,(R u57 Z2972 57),Z3984⟩⟩⟩,⟨⟨⟨⟨Z88,Z4016,Z88,Z88⟩,(R u82 Z1113 82),Z2052,Z3111⟩,⟨⟨Z345,(R Z4133 u48 48),Z345,Z345⟩,(R u82 Z1319 82),Z2253,Z3524⟩,⟨Z606,(R Z1548 u96 96),(R u98 (R u82 Z2587 82) 98),Z3765⟩,⟨Z934,(R u45 Z1854 45),Z2762,(R (R Z3909 u8 8) u48 48)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4038,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1158,(R u45 Z2077 45),(R Z3199 u61 61)⟩,⟨⟨(R Z404 u80 80),Z4153,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1381,Z2273,Z3593⟩,⟨Z652,(R u98 Z1735 98),(R (R Z2645 u119 119) u123 123),Z3805⟩,⟨Z969,(R u34 Z1910 34),Z2805,(R Z3929 u12 12)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4059,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1211,(R u98 Z2154 98),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128)⟩,⟨Z486,(R (R Z1469 u31 31) u61 61),Z2371,Z3644⟩,⟨(R Z720 u80 80),Z1769,Z2682,Z3839⟩,⟨Z1027,Z1958,(R u57 Z2920 57),(R Z3950 u14 14)⟩⟩,⟨⟨⟨Z288,(R Z4105 u48 48),Z288,Z288⟩,(R u57 Z1245 57),Z2203,Z3337⟩,⟨Z532,(R Z1499 u95 95),(R (R Z2485 u80 80) u128 128),Z3722⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1802 34),(R (R Z2726 u55 55) u61 61),Z3881⟩,⟨Z1065,(R Z2010 u119 119),Z3003,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4022,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1120 82),Z2056,(R (R Z3121 u92 92) u123 123)⟩,⟨⟨Z382,(R Z4137 u48 48),Z382,Z382⟩,(R u82 Z1332 82),Z2257,Z3540⟩,⟨(R Z615 u92 92),(R u32 (R u16 Z1620 16) 32),Z2610,Z3774⟩,⟨Z949,Z1868,Z2779,(R Z3913 u8 8)⟩⟩,⟨⟨⟨Z176,Z4043,Z176,Z176⟩,(R (R Z1177 u95 95) u119 119),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3209⟩,⟨⟨(R u1 Z420 1),Z4158,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R (R u45 Z2297 45) u47 47) u61 61),Z3602⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 Z1740 98),Z2654,Z3810⟩,⟨(R u18 Z981 18),(R u34 Z1922 34),(R Z2880 u55 55),(R Z3934 u12 12)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4064,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1218,(R u98 Z2161 98),(R u63 Z3269 63)⟩,⟨Z497,Z1478,(R Z2377 u109 109),Z3668⟩,⟨(R u16 (R u15 Z725 15) 16),Z1779,Z2693,Z3849⟩,⟨Z1039,(R (R Z1983 u47 47) u55 55),(R (R (R u57 Z2934 57) u59 59) u61 61),(R Z3955 u14 14)⟩⟩,⟨⟨⟨Z300,Z4109,Z300,Z300⟩,(R u57 Z1254 57),(R Z2217 u123 123),Z3463⟩,⟨Z546,(R u32 Z1504 32),(R u57 Z2499 57),Z3732⟩,⟨(R u82 Z903 82),(R u98 Z1826 98),Z2745,Z3885⟩,⟨Z1072,(R (R Z2033 u8 8) u48 48),(R Z3012 u121 121),(R Z3999 u48 48)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
