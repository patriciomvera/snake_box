import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s1640691 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1396146674501828646) (lf 1666395641519816754) (lf 16241279072)) (node (lf 14161436819) (lf 139100905906333) (lf 3482023) (lf 14161436819)) (node (lf 1026919682631073954) (lf 1663119) (lf 3506547) (lf 1026919682631073954)) (node (lf 97318524510375) (lf 2007269) (lf 15369355310) (lf 97318524510375))) (node (node (lf 11208351879) (lf 31339772715033) (lf 139104664576213) (lf 133057014022256)) (node (lf 10330573028832560988168) (lf 1728707) (lf 3309861) (lf 10330573028832560988168)) (node (lf 1384489) (lf 116562394103954) (lf 15369109520) (lf 1384489)) (node (lf 132503030849709) (lf 132506789404873) (lf 12483035194) (lf 132503030849709))) (node (node (lf 11476885643) (lf 136901614182553) (lf 136905641107641) (lf 11476885643)) (node (lf 14832345243) (lf 15503777927) (lf 3522875) (lf 14832345243)) (node (lf 32438747488267) (lf 66526426882073) (lf 10940022812) (lf 32438747488267)) (node (lf 63225610018867) (lf 130307900137643) (lf 136352327729216) (lf 63225610018867))) (node (node (lf 783705509597364358) (lf 35738222026781) (lf 1139544861982818492) (lf 783705509597364358)) (node (lf 12886179984) (lf 15772246155) (lf 3408231) (lf 12886179984)) (node (lf 8633913991695749628042) (lf 121510263619740) (lf 1335363) (lf 8633913991695749628042)) (node (lf 8929061901273685835922) (lf 139104127393965) (lf 16913031292) (lf 8929061901273685835922)))) (node (node (node (lf 1597575) (lf 101717107957927) (lf 134706483716275) (lf 15705350250)) (node (lf 954862087519248530) (lf 106115557171377) (lf 3457291) (lf 954862087519248530)) (node (lf 56628540203047) (lf 14027432081) (lf 3424633) (lf 56628540203047)) (node (lf 792729753094504590) (lf 1612345848116068390) (lf 105565330604086) (lf 792729753094504590))) (node (node (lf 40133852274697) (lf 106115288719529) (lf 136905641074869) (lf 138554706460786)) (node (lf 7969822186296669536392) (lf 1679555) (lf 3457327) (lf 7969822186296669536392)) (node (lf 11879653543) (lf 14832804051) (lf 138548129792016) (lf 11879653543)) (node (lf 106114751783057) (lf 136905372803273) (lf 138550948364346) (lf 106114751783057))) (node (node (lf 24740957921293) (lf 1414163272303001642) (lf 136905573990584) (lf 24740957921293)) (node (lf 8117414155484147122316) (lf 5436416009) (lf 3293509) (lf 8117414155484147122316)) (node (lf 102816082665643) (lf 136354006204616) (lf 10469720092) (lf 102816082665643)) (node (lf 102816619602099) (lf 129758144315562) (lf 786499) (lf 102816619602099))) (node (node (lf 7674638247921714299016) (lf 106115557187757) (lf 1024065) (lf 7674638247921714299016)) (node (lf 1368227) (lf 14832738507) (lf 3539303) (lf 1368227)) (node (lf 11611234445) (lf 63229100089443) (lf 1335392) (lf 11611234445)) (node (lf 7852204085) (lf 1974385) (lf 16107044950) (lf 7852204085)))) (node (node (node (lf 1335443) (lf 101167352135846) (lf 134156727763122) (lf 16912449637)) (node (lf 47832447000599) (lf 106115490054320) (lf 3359007) (lf 47832447000599)) (node (lf 127005338443943) (lf 132505178579089) (lf 3416479) (lf 127005338443943)) (node (lf 96218677297294) (lf 127008828350631) (lf 12214599734) (lf 96218677297294))) (node (node (lf 900812294652502150) (lf 136901614297257) (lf 9150688575524852891828) (lf 900812294652502150)) (node (lf 50031738724379) (lf 1745101) (lf 3424567) (lf 50031738724379)) (node (lf 15637815465) (lf 16443482325) (lf 13087473688) (lf 15637815465)) (node (lf 132503030833297) (lf 8855486620552901755048) (lf 12885639232) (lf 132503030833297))) (node (node (lf 918828892453707914) (lf 103916399648939) (lf 139104664527069) (lf 918828892453707914)) (node (lf 19193315342) (lf 14564335817) (lf 3539287) (lf 19193315342)) (node (lf 129205167038635) (lf 1558296054712582170) (lf 131951865233436) (lf 129205167038635)) (node (lf 102816619585683) (lf 139104396091627) (lf 1876163) (lf 102816619585683))) (node (node (lf 5570453523) (lf 139100906021037) (lf 925793) (lf 5570453523)) (node (lf 10773348927599370633250) (lf 15906513101) (lf 3441003) (lf 10773348927599370633250)) (node (lf 15906349229) (lf 8929278099347788546210) (lf 15704809578) (lf 15906349229)) (node (lf 16443154611) (lf 132507057856689) (lf 16107044954) (lf 16443154611)))) (node (node (node (lf 4764917767) (lf 1515577) (lf 112434676557187076642734132) (lf 138553901154406)) (node (lf 83573018345606) (lf 680003) (lf 3490079) (lf 83573018345606)) (node (lf 127005875364007) (lf 50033618231379) (lf 100065222246416) (lf 127005875364007)) (node (lf 35737416622097) (lf 127008761233574) (lf 138550679928886) (lf 35737416622097))) (node (node (lf 13624254603) (lf 136901614280857) (lf 8121032761) (lf 13624254603)) (node (lf 102265051635858) (lf 1630279) (lf 3391803) (lf 102265051635858)) (node (lf 1400875) (lf 1540279456911376406) (lf 126454038577176) (lf 1400875)) (node (lf 132504104607889) (lf 1630362445917274154) (lf 126456722931776) (lf 132504104607889))) (node (node (lf 3154239495) (lf 103366643826842) (lf 139104597410012) (lf 3154239495)) (node (lf 12953297041) (lf 1663051) (lf 3539291) (lf 12953297041)) (node (lf 129205167022219) (lf 68725718605853) (lf 12215148598) (lf 129205167022219)) (node (lf 6863008549520194945170) (lf 139104127639725) (lf 16107724912) (lf 6863008549520194945170))) (node (node (lf 10403111059) (lf 106115557073053) (lf 3195139) (lf 10403111059)) (node (lf 1876137) (lf 1712331) (lf 3482023) (lf 1876137)) (node (lf 1360113478899417126) (lf 958565) (lf 16912769148) (lf 1360113478899417126)) (node (lf 16443220149) (lf 132506990543024) (lf 1876064) (lf 16443220149))))) (node (node (node (node (lf 1138823) (lf 1396146674501828630) (lf 1666395641519685682) (lf 16643981408)) (node (lf 10182981059645553156114) (lf 9298023808194401697964) (lf 3514795) (lf 10182981059645553156114)) (node (lf 1368103) (lf 114362766901390) (lf 3539315) (lf 1368103)) (node (lf 97318524510351) (lf 1892455) (lf 131953073193006) (lf 97318524510351))) (node (node (lf 11208417415) (lf 66524279136281) (lf 139104664576181) (lf 136355548954736)) (node (lf 14563877015) (lf 1859779) (lf 3326245) (lf 14563877015)) (node (lf 3288670217) (lf 7852433491) (lf 126453501706256) (lf 3288670217)) (node (lf 106114751783081) (lf 132506789404841) (lf 15369453626) (lf 106114751783081))) (node (node (lf 13624369291) (lf 7084382990303170461848) (lf 136904835801273) (lf 13624369291)) (node (lf 14832345229) (lf 1035937878814244998) (lf 3522881) (lf 14832345229)) (node (lf 58827831894059) (lf 66526963769369) (lf 102265050841116) (lf 58827831894059)) (node (lf 32439284424723) (lf 129207851638955) (lf 138551351017536) (lf 32439284424723))) (node (node (lf 1187857) (lf 33539064504349) (lf 1024121) (lf 1187857)) (node (lf 12886147216) (lf 1679437) (lf 3424615) (lf 12886147216)) (node (lf 1417261) (lf 6510321753) (lf 1597603) (lf 1417261)) (node (lf 1482805) (lf 8855504637150434525356) (lf 737366) (lf 1482805)))) (node (node (node (lf 1204363) (lf 101717107957911) (lf 134706483585203) (lf 16108003440)) (node (lf 1237015) (lf 12953559225) (lf 3178773) (lf 1237015)) (node (lf 56628003266567) (lf 16174948553) (lf 3449251) (lf 56628003266567)) (node (lf 96768768688294) (lf 1612345298024710182) (lf 13087719478) (lf 96768768688294))) (node (node (lf 9740205152083120300038) (lf 106115288719513) (lf 139104664330421) (lf 138555109113976)) (node (lf 1269787) (lf 1679561) (lf 3506479) (lf 1269787)) (node (lf 12416524455) (lf 14832836821) (lf 10939990040) (lf 12416524455)) (node (lf 132504104607919) (lf 136905372803241) (lf 12885450816) (lf 132504104607919))) (node (node (lf 95118293082253) (lf 1414163272303001626) (lf 136904768684216) (lf 95118293082253)) (node (lf 157231907782670) (lf 14027399367) (lf 3162439) (lf 157231907782670)) (node (lf 96218878664843) (lf 119311240331416) (lf 10469769244) (lf 96218878664843)) (node (lf 100617462112403) (lf 129207784521898) (lf 1597536) (lf 100617462112403))) (node (node (lf 1204243) (lf 106115557187741) (lf 991345) (lf 1204243)) (node (lf 1400995) (lf 15906480331) (lf 3211625) (lf 1400995)) (node (lf 15906218155) (lf 133606435250403) (lf 1335397) (lf 15906218155)) (node (lf 12416622771) (lf 7584194665) (lf 16643981398) (lf 12416622771)))) (node (node (node (lf 1597587) (lf 101167352135830) (lf 133605831098546) (lf 16913309820)) (node (lf 5838921751) (lf 1597507) (lf 3408159) (lf 5838921751)) (node (lf 100616656707719) (lf 132505178546321) (lf 3383707) (lf 100616656707719)) (node (lf 1450033) (lf 127558852821190) (lf 15369420854) (lf 1450033))) (node (node (lf 1138699) (lf 136901614297241) (lf 9298262528114529304756) (lf 1138699)) (node (lf 6107389979) (lf 1876173) (lf 3473719) (lf 6107389979)) (node (lf 15637881001) (lf 14832803989) (lf 10201251864) (lf 15637881001)) (node (lf 106114751733905) (lf 9150666052578913616040) (lf 12885688384) (lf 106114751733905))) (node (node (lf 1171471) (lf 103916399648923) (lf 139104664527037) (lf 1171471)) (node (lf 157231907782670) (lf 15638077641) (lf 3391835) (lf 157231907782670)) (node (lf 102816082649227) (lf 1810525) (lf 136349911810076) (lf 102816082649227)) (node (lf 133603213631667) (lf 132507057873101) (lf 15436636262) (lf 133603213631667))) (node (node (lf 10134659219) (lf 139100906021021) (lf 925761) (lf 10134659219)) (node (lf 1482915) (lf 15906611405) (lf 3457387) (lf 1482915)) (node (lf 15906218125) (lf 1876069) (lf 16107462768) (lf 15906218125)) (node (lf 12685090997) (lf 132507057660081) (lf 16643981402) (lf 12685090997)))) (node (node (node (lf 4765048839) (lf 35737953558581) (lf 139104933028083) (lf 131957099724906)) (node (lf 100065692762246) (lf 811075) (lf 3522847) (lf 100065692762246)) (node (lf 6715398561535624495238) (lf 63228026216531) (lf 105562780467216) (lf 6715398561535624495238)) (node (lf 62126769446959) (lf 1908841) (lf 105565599039546) (lf 62126769446959))) (node (node (lf 10403045515) (lf 106115288604825) (lf 13872496542763149099064) (lf 10403045515)) (node (lf 102265051635850) (lf 56630687899719) (lf 3440955) (lf 102265051635850)) (node (lf 32438747504683) (lf 1777753) (lf 131951596797976) (lf 32438747504683)) (node (lf 8855234388183685070992) (lf 1630361895557480490) (lf 128655746220096) (lf 8855234388183685070992))) (node (node (lf 11745239183) (lf 103366643761306) (lf 139104597409980) (lf 11745239183)) (node (lf 12953264273) (lf 58829979623499) (lf 3318163) (lf 12953264273)) (node (lf 6862972516324592599178) (lf 68725987057693) (lf 12483584058) (lf 6862972516324592599178)) (node (lf 8929061901273753084066) (lf 139104396091597) (lf 16241942642) (lf 8929061901273753084066))) (node (node (lf 12013723795) (lf 139101174472877) (lf 3293443) (lf 12013723795)) (node (lf 1482925) (lf 14027415695) (lf 3391859) (lf 1482925)) (node (lf 1360113478899417102) (lf 1876195) (lf 105564793733166) (lf 1360113478899417102)) (node (lf 9002857885867424759956) (lf 132506722107568) (lf 15435874400) (lf 9002857885867424759956))))) (node (node (node (node (lf 1204359) (lf 1396146674501730326) (lf 1666395090623021106) (lf 16912449632)) (node (lf 99516339626131) (lf 9298010295745849426076) (lf 3547567) (lf 99516339626131)) (node (lf 30239724216359) (lf 1712209) (lf 3309941) (lf 30239724216359)) (node (lf 97318524477583) (lf 57731273252903) (lf 136351119769646) (lf 97318524477583))) (node (node (lf 13355901063) (lf 106115288719541) (lf 139104933028053) (lf 138554572243056)) (node (lf 14563877013) (lf 11953940565911115726914) (lf 3408175) (lf 14563877013)) (node (lf 7046832169) (lf 5704933397) (lf 131951059927056) (lf 7046832169)) (node (lf 97318524493969) (lf 136904835915977) (lf 131953878499386) (lf 97318524493969))) (node (node (lf 7453250302387237781643) (lf 9150418326558640242840) (lf 136905574121688) (lf 7453250302387237781643)) (node (lf 14832607389) (lf 7047028807) (lf 3547567) (lf 14832607389)) (node (lf 58827026554891) (lf 136903762026649) (lf 105563585773596) (lf 58827026554891)) (node (lf 63225878470707) (lf 129758144512202) (lf 1597526) (lf 63225878470707))) (node (node (lf 9731956877) (lf 68723570860061) (lf 1024113) (lf 9731956877)) (node (lf 352291) (lf 7315497035) (lf 3457383) (lf 352291)) (node (lf 11879686315) (lf 1585320401323098192) (lf 1335386) (lf 11879686315)) (node (lf 3825639475) (lf 9298226494919463764140) (lf 786518) (lf 3825639475)))) (node (node (node (lf 1335435) (lf 101717107859607) (lf 134156727894226) (lf 16242221170)) (node (lf 3691192343) (lf 12953559217) (lf 3424537) (lf 3691192343)) (node (lf 56628540137479) (lf 14027399313) (lf 3187075) (lf 56628540137479)) (node (lf 96768768688270) (lf 128108608643271) (lf 12214517814) (lf 96768768688270))) (node (node (lf 92919001391241) (lf 136902151184567) (lf 9298276040563618513108) (lf 92919001391241)) (node (lf 3959660571) (lf 1745097) (lf 3522863) (lf 3959660571)) (node (lf 15637749927) (lf 16443449557) (lf 100065759117336) (lf 15637749927)) (node (lf 106114751766673) (lf 132506789159081) (lf 13087801408) (lf 106114751766673))) (node (node (lf 918820095555379338) (lf 1414163272302936090) (lf 1121530463204868280) (lf 918820095555379338)) (node (lf 19193348118) (lf 14564270279) (lf 3424599) (lf 19193348118)) (node (lf 129204361732267) (lf 50033349713947) (lf 15369207836) (lf 129204361732267)) (node (lf 133602945179827) (lf 1941613) (lf 1876035) (lf 133602945179827))) (node (node (lf 5570207763) (lf 139101174472891) (lf 991329) (lf 5570207763)) (node (lf 1466531) (lf 13758980237) (lf 3309929) (lf 1466531)) (node (lf 12685025453) (lf 8634112179769926238370) (lf 1876131) (lf 12685025453)) (node (lf 12685058227) (lf 7584194609) (lf 16912449622) (lf 12685058227)))) (node (node (node (lf 873787397950750854) (lf 101167352037526) (lf 2007157) (lf 131956831289446)) (node (lf 100615582834835) (lf 581699) (lf 3440927) (lf 100615582834835)) (node (lf 127005875314855) (lf 1080978823225868432) (lf 83572547584016) (lf 127005875314855)) (node (lf 26941189365777) (lf 127558852821158) (lf 131953610063926) (lf 26941189365777))) (node (node (lf 1812062219) (lf 106115288703129) (lf 2039929) (lf 1812062219)) (node (lf 102814874558611) (lf 1876181) (lf 3506487) (lf 102814874558611)) (node (lf 15637749897) (lf 1540279456911474758) (lf 10201284632) (lf 15637749897)) (node (lf 132504104607913) (lf 1630362445917470794) (lf 12885729344) (lf 132504104607913))) (node (node (lf 3154255887) (lf 102816351084699) (lf 139104664395965) (lf 3154255887)) (node (lf 10537345169) (lf 15638143177) (lf 3440987) (lf 10537345169)) (node (lf 129205167055019) (lf 68725987057755) (lf 138548935098396) (lf 129205167055019)) (node (lf 133602945163411) (lf 132507057873069) (lf 15704342595) (lf 133602945163411))) (node (node (lf 10403094675) (lf 106115557138589) (lf 794689) (lf 10403094675)) (node (lf 1417385) (lf 14832738445) (lf 3539307) (lf 1417385)) (node (lf 8707709976289488486540) (lf 860261) (lf 16241680498) (lf 8707709976289488486540)) (node (lf 16443187381) (lf 132506990739664) (lf 16912449626) (lf 16443187381)))) (node (node (node (lf 10134560903) (lf 31339772813337) (lf 136905641320661) (lf 136355146301546)) (node (lf 1253401) (lf 1630403) (lf 3178789) (lf 1253401)) (node (lf 8486285992611741450374) (lf 50033618214931) (lf 9664413712) (lf 8486285992611741450374)) (node (lf 62125695688721) (lf 108807751488355205353373736) (lf 13087752250) (lf 62125695688721))) (node (node (lf 11476787339) (lf 136902151184553) (lf 136905641238745) (lf 11476787339)) (node (lf 1286173) (lf 12027736542807803314182) (lf 3473723) (lf 1286173)) (node (lf 58827026571307) (lf 66526963769431) (lf 136349643374616) (lf 58827026571307)) (node (lf 1466419) (lf 130307900334283) (lf 131954281152576) (lf 1466419))) (node (node (lf 11745222795) (lf 102816283967642) (lf 139104597278908) (lf 11745222795)) (node (lf 10470228112) (lf 58829979607051) (lf 3375457) (lf 10470228112)) (node (lf 8633859947400709554314) (lf 139103053717661) (lf 12885426211) (lf 8633859947400709554314)) (node (lf 8929043885775664726162) (lf 139104396091565) (lf 16644595832) (lf 8929043885775664726162))) (node (node (lf 12013756563) (lf 139101174472861) (lf 3350935) (lf 12013756563)) (node (lf 1876141) (lf 1712327) (lf 3424627) (lf 1876141)) (node (lf 1360113478899384334) (lf 1908965) (lf 13087653934) (lf 1360113478899384334)) (node (lf 1499191) (lf 1990771) (lf 15704342624) (lf 1499191))))) (node (node (node (node (lf 1335431) (lf 1396146124410372118) (lf 134706483716307) (lf 15436914790)) (node (lf 954848893111279762) (lf 1441187618913452080) (lf 3211529) (lf 954848893111279762)) (node (lf 30239724199943) (lf 16174948557) (lf 3342709) (lf 30239724199943)) (node (lf 96218744414351) (lf 1612345848116297766) (lf 138550143057966) (lf 96218744414351))) (node (node (lf 13356032135) (lf 136901614297269) (lf 139104933028021) (lf 136355683172466)) (node (lf 14564139161) (lf 1646787) (lf 3440943) (lf 14564139161)) (node (lf 7046897705) (lf 14564368595) (lf 136349106503696) (lf 7046897705)) (node (lf 132503030849705) (lf 136904835915945) (lf 136351925076026) (lf 132503030849705))) (node (node (lf 15944059559947) (lf 1531963) (lf 136905574121656) (lf 15944059559947)) (node (lf 121508719730837) (lf 4899528713) (lf 3178821) (lf 121508719730837)) (node (lf 58827831861259) (lf 136903761928345) (lf 13087506460) (lf 58827831861259)) (node (lf 63225610002451) (lf 129758144512170) (lf 1597530) (lf 63225610002451))) (node (node (lf 11879456905) (lf 106115557187765) (lf 1024097) (lf 11879456905)) (node (lf 811043) (lf 14027432139) (lf 3506535) (lf 811043)) (node (lf 12684992683) (lf 1859683) (lf 786467) (lf 12684992683)) (node (lf 3557187605) (lf 9298240007367613317292) (lf 15435874390) (lf 3557187605)))) (node (node (node (lf 1597579) (lf 100617327796375) (lf 134156727894194) (lf 16644874360)) (node (lf 5838675991) (lf 12953526449) (lf 3490073) (lf 5838675991)) (node (lf 100617059377319) (lf 16174948497) (lf 3219847) (lf 100617059377319)) (node (lf 96768768655502) (lf 128108608643239) (lf 12214550582) (lf 96768768655502))) (node (node (lf 110512261177481) (lf 101717107875993) (lf 9298276040563618513076) (lf 110512261177481)) (node (lf 6107144219) (lf 1876169) (lf 3408183) (lf 6107144219)) (node (lf 12416589993) (lf 14564368533) (lf 105563317338136) (lf 12416589993)) (node (lf 132504104607917) (lf 136904835670185) (lf 12885606464) (lf 132504104607917))) (node (node (lf 918828891648401546) (lf 1414162721943142426) (lf 2072701) (lf 918828891648401546)) (node (lf 19193348110) (lf 15638012103) (lf 3490135) (lf 19193348110)) (node (lf 102815948431499) (lf 1558296054712647706) (lf 128653330300956) (lf 102815948431499)) (node (lf 133603213615283) (lf 110016824881924623227781164) (lf 1597541) (lf 133603213615283))) (node (node (lf 5570224147) (lf 139100906021045) (lf 991297) (lf 5570224147)) (node (lf 1859747) (lf 14832771277) (lf 3391851) (lf 1859747)) (node (lf 15906250925) (lf 8929260084949279064226) (lf 15436374118) (lf 15906250925)) (node (lf 12148170901) (lf 132507057856721) (lf 786522) (lf 12148170901)))) (node (node (node (lf 4764803079) (lf 100617260679318) (lf 68727597867123) (lf 136354877866086)) (node (lf 100615582834823) (lf 614467) (lf 3473695) (lf 100615582834823)) (node (lf 100617059360903) (lf 1728595) (lf 85771570872336) (lf 100617059360903)) (node (lf 26941189333009) (lf 127558852591782) (lf 136351656640566) (lf 26941189333009))) (node (node (lf 80396297311661228071944203) (lf 136902151184565) (lf 8121131065) (lf 80396297311661228071944203)) (node (lf 85772310036618) (lf 1026937276964864194) (lf 3522871) (lf 85772310036618)) (node (lf 8560118009301034123400) (lf 1540279456911474710) (lf 10201333784) (lf 8560118009301034123400)) (node (lf 132503030800529) (lf 1630362445917470762) (lf 15369502784) (lf 132503030800529))) (node (node (lf 3154239499) (lf 103366643826858) (lf 139104127525053) (lf 3154239499)) (node (lf 12953297049) (lf 14564270217) (lf 3490139) (lf 12953297049)) (node (lf 129204361715851) (lf 53332555816989) (lf 11678277678) (lf 129204361715851)) (node (lf 133603213598867) (lf 139104127639757) (lf 15705071722) (lf 133603213598867))) (node (node (lf 12013707411) (lf 139101174472885) (lf 3162371) (lf 12013707411)) (node (lf 1482921) (lf 15906480269) (lf 3342701) (lf 1482921)) (node (lf 1433647) (lf 893029) (lf 16644333688) (lf 1433647)) (node (lf 12685058197) (lf 132506990739632) (lf 827488) (lf 12685058197)))) (node (node (node (lf 10134610055) (lf 35737953558569) (lf 136905641320629) (lf 138554169589866)) (node (lf 10330573028832560988180) (lf 1663171) (lf 3195173) (lf 10330573028832560988180)) (node (lf 8486322021408760414342) (lf 63228026183699) (lf 9664462864) (lf 8486322021408760414342)) (node (lf 106114751783085) (lf 136905372803303) (lf 12482986042) (lf 106114751783085))) (node (node (lf 13624270987) (lf 136902151184537) (lf 136905641238713) (lf 13624270987)) (node (lf 10537361557) (lf 13490512007) (lf 3506491) (lf 10537361557)) (node (lf 58827831877675) (lf 53332287348761) (lf 138548666662936) (lf 58827831877675)) (node (lf 32439284441139) (lf 130307900334251) (lf 133053792796736) (lf 32439284441139))) (node (node (lf 11745222791) (lf 1548349) (lf 139104060407996) (lf 11745222791)) (node (lf 12886179992) (lf 15772262603) (lf 3514795) (lf 12886179992)) (node (lf 8633913990596238000266) (lf 139103053652125) (lf 12886237248) (lf 8633913990596238000266)) (node (lf 8929061900174174208146) (lf 132507057627309) (lf 16912449603) (lf 8929061900174174208146))) (node (node (lf 14161240211) (lf 139100905971869) (lf 3449251) (lf 14161240211)) (node (lf 1876149) (lf 1712271) (lf 3473779) (lf 1876149)) (node (lf 1360112928808026126) (lf 1941733) (lf 11677728814) (lf 1360112928808026126)) (node (lf 31339772796951) (lf 1666395641519816786) (lf 16107044960) (lf 31339772796951))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18b628f819d0afd 0x1242317c2d1056d 0x142c25344918a26 0x332318c4e30a27) (w 0xf403046338166 0x18de03c82588c6b 0x1422261c4850985 0xdac1c945098a16)) (q (w 0x18ee24884dc8c73 0xf1231ec48109c9 0xada31fc29f0546 0x126a184c309061a) (w 0x4240bc430d890a 0x25c08b82148937 0x17c41ab85508c83 0x12a427c84968c87))) (q (q (w 0x191e04986328c8b 0x5ea324c0b3019d 0x75c00a464b8286 0xfc1e4464d81da) (w 0x1914067403f831a 0x19460f581d88c9f 0x194e0b3816b08b5 0x5f232ac3d107e9)) (q (w 0x34424b84810952 0x196620d84108caf 0x40232dc3d10789 0xea4222465d846a) (w 0xd7c1ae841b056e 0x16dc2de85c10b7e 0x12c232fc5c30b5a 0x120c25f447f88fe)))) (q (q (q (w 0x198e28884b88cc3 0x198426b46658926 0x166c23a85a08cc3 0x19a623486048ccf) (w 0x19ae2f784750b61 0x15962e385650029 0x157e2d6855f0029 0x15a62b485cb0029)) (q (w 0x156e2ce855b0029 0x12a22cec23b0cb9 0x2c05c45c78902 0x15b400a40b98176) (w 0x15b60de824a8177 0x81432ec4830969 0xe0422c466d8932 0x142c266466f86fe))) (q (q (w 0xce4338c495099b 0x19d623f84948ce7 0x5233bc0790135 0x12b22acc58b0ab2) (w 0x120c24c44ad890a 0x126609884468907 0x167233cc2330425 0x9a413686130af2)) (q (w 0x3ac07682568cf7 0xdfc1c0845a8cfb 0x167633e859d0cff 0x15e630985790201) (w 0x167611a823b0b3a 0x11f6078847d0945 0x1122251c03b0321 0x59412b467d8836))))) (q (q (q (q (w 0x962340c2690522 0x10412b468384da 0xa42343c2590d0b 0x198c25746898356) (w 0x1a36103824b0d17 0xf1a347c41b081d 0x1444269469186d6 0x18641cf86248d27)) (q (w 0x161c0d586248d2b 0x17a41cf85e68d2f 0x119c23186028bcf 0x11ac238860288c7) (w 0x16cc23685c08d33 0x11d423786028b83 0x11b42cb45c18b82 0x144c25845978b22))) (q (q (w 0xccc06380888963 0x125c06840c783ee 0x3420fbc4a90902 0x2e402244a98ce6) (w 0x2e608c8396808b 0xe62289c1190321 0x96a34dc29d0546 0x52251c1530946)) (q (w 0x17f22abc5570afa 0x7bc044469d86d2 0x152c05785ee8113 0x17ec236861683df) (w 0x476074811c8d3f 0x1a8608781a3031d 0x1a642ff846d0c45 0x99c0e482568c47)))) (q (q (q (w 0xdf41c084468d47 0x2540e882128d4b 0xb4416a83fa8d4f 0x18141ac85ee8d53) (w 0x5c41e446ab8a96 0xac418a46ad82ce 0x50c12646af855a 0x912359c2650d63)) (q (w 0x168235ac0f501f6 0x142c27e46b784b2 0x1aee20084bb0d73 0xf9235ec1bd04ad) (w 0x7cc12c46bf86fe 0x12c40bf46c183d6 0x11de28684768963 0x12760788001093a))) (q (q (w 0x13ea0a2c13d028a 0x198c27046c38a22 0x92434582068d8b 0x5940af46c7838a) (w 0x1b2e28884a48d93 0xa1414844b98972 0x1b3607a80f7036a 0x1b3e2d381430b09)) (q (w 0x1302368c30b056d 0xdec1b74485890a 0x1204259436f81de 0x13061e883c68903) (w 0x1172369c33106c1 0x80236ac41504be 0xf4422c468b8d16 0x1b660f8845c8daf)))))) (q (q (q (q (q (w 0x117227dc6cb09f5 0x13ca365c353082a 0x1b6e25e84f389f2 0x1b7622f81f908b1) (w 0x1b7e0b3816d0319 0x1392370c1290319 0x71412544818902 0x13be28884ee89cb)) (q (w 0x8a414846e3895e 0x1b9e1f983e28dcb 0x13f627e850b09e1 0x1172374c33108bd) (w 0x142c27146eb84da 0x1bb619582b689c7 0x10ca377c2cd056d 0x1bc6222844b03ea))) (q (q (w 0x812379c2590b35 0xec21c4c3890902 0x120622284490266 0x5237ac1570321) (w 0x131a295c5310a56 0x11de152800108ee 0x6fe0df81c30939 0x111a263c1d3042d)) (q (w 0x9a412d46f78736 0x1bee19684588df3 0xada1b6c37b06d9 0x170a017c0f9005e) (w 0x10322e1c46708ea 0x4cc22446fd8662 0xbd403446ff888a 0x23c066470185de)))) (q (q (q (w 0x1c160e582128e07 0xe5a288c5110925 0x932165c2d30596 0x2b438187078cca) (w 0x80c33a80d08e13 0xf9617983e48e17 0xfea386c1b507ed 0x1444269470f873e)) (q (w 0xc7418c847689a7 0x7c40fc82568633 0x11de05680cc863b 0x1c0c047833f0ce5) (w 0x1b8637081908a23 0x80c32ec65d099d 0x1c4e33a82028e23 0xcdc38ac67101a1))) (q (q (w 0x24c33980cc8e2f 0x44c11782148ce7 0x1c661f78444845f 0x12da267c4df099d) (w 0x6d414844b7898a 0x1c6e25b8206898b 0xc0a38ec33b0895 0x8c08e42c38586)) (q (w 0x33238fc2110426 0x4ac22547218126 0x103a391c3a7072a 0x1112392c41f039a) (w 0x106c22c4727873e 0x4e416c83c88e53 0x1cb6059824e8e57 0x112c397c12d0761))))) (q (q (q (q (w 0x107c0e684108e63 0x1cd605983508e67 0x135a152c4c90549 0x97c14844c989be) (w 0x1cde16f82b689af 0x84239cc39f07e9 0x112239dc2130046 0xa8c1b7473d845a)) (q (w 0x22603b808886df 0x77a1b6c0ef06d9 0x3a408d41df81da 0x10b61c0842c8237) (w 0x10c2190c2a10641 0xe0421944318702 0xdc607783708867 0x56a0eec0ed03b9))) (q (q (w 0x3ac0af415b81d6 0x576075815c82bf 0x78208fc0e9023d 0xe0421741e181da) (w 0x76e07681da885f 0x5820ecc0ed03b1 0xdfc1f1416181d6 0xec61be83b087c7)) (q (w 0xf9a1d9c37d0765 0x3b432843e786fe 0x1b2607586c88ca3 0x10621cec3750739) (w 0xddc1e7441986f2 0xa5614a82bc879f 0x8ba15ec37f0dcd 0x19ec2ce422f812e)))) (q (q (q (w 0x51607281448b3b 0x214cc2990631 0x11e4000431988f6 0xde24480368003) (w 0x3c223cc49f01e1 0x142c24640f18942 0xde27c803688f7 0x132a244c4df091d)) (q (w 0x143c000448d8a1a 0x11e628784788003 0xa9218cc4db0631 0x3a400a42a589b6) (w 0x3ce079801481d3 0x52077c0ef0029 0x3b400a40eb81d6 0x123e2b0801481db))) (q (q (w 0x5224fc56b0029 0x15d400a44a18ade 0x136e2b980148997 0x5226fc5410029) (w 0x15c400a44f98aee 0x1e0038100802b 0x402006c00d0201 0x158c08040118022)) (q (w 0x2ee2e880ba8203 0xdc21b6c2a306d9 0xa8c077437186f6 0xa4e149848e81df) (w 0x402247c5cf093d 0xbc415e41018ba2 0x127e2e984a0857b 0x136a250c5db0995))))))) (q (q (q (q (q (q (w 0x151c26f44cb8bb2 0x137e2ee84f889b7 0x92a00ac5d70029 0x1c07644f98cc6) (w 0x204207450b801a 0xbcc1fc450d8642 0x1506020815c8a1f 0x1bf22a3c0af0e41)) (q (w 0x107439345618652 0x4400385568ac7 0x2bc3814557801a 0x15be136845e8ad7) (w 0x155a26bc21909ad 0x15c62c08237047a 0xa422b9c4d3069d 0x3a22bac1930432))) (q (q (w 0xa9427645778042 0xd040478716854b 0x173e1ea83f689db 0xd660578359069d) (w 0xada2abc5810aad 0x13da2e8c35d06be 0xcac37d44f788fa 0x176e18b834e8baf)) (q (w 0x19ee1fc82d307ed 0xb3e1cc82cf0729 0x1952373c26d04b5 0x80a37dc2d105aa) (w 0x5942a046fd837a 0x5441f3472784b2 0x96a39fc3cb078a 0x1054223474182a2)))) (q (q (q (w 0x1d1611682908e87 0xe541c980270235 0x46e1e983c4804f 0xada3a3c3a9056d) (w 0x18ba3a4c347068a 0x1bc2317c32b05de 0x112a378c2ad0752 0x9c422f474b847e)) (q (w 0x9bc22e474d87b2 0x1f40ee474f884e 0x1d4e12b875184b6 0x112a3aac27301bd) (w 0x109c2ab47578462 0x1d6e39180268eb3 0x10423aec08d0199 0x116a3afc41f039e))) (q (q (w 0x1434206476187ba 0x1d8e13482908a1b 0xada3b2c1310761 0x5ac0ad476787a6) (w 0x10a621484488ed3 0x1dae1d5839f0239 0x116a3b6c425056d 0x6c41fc476f87b2)) (q (w 0x1bec2eb83488ee3 0xb7c08d434987a2 0x9ec13b85568237 0x1bee15683608baf) (w 0x3423b9c26d04ad 0x175c22e47758126 0x1bb617486ec8eef 0x762183c3070da1))))) (q (q (q (q (w 0xe8c38646d183da 0x1dee09483968ef3 0xf141e382e102b5 0x1df6267850085c3) (w 0x1dfe1d382410895 0xcda3c0c2b107c5 0xc6c19a47838636 0x23c18d8716866b)) (q (w 0x1986330824c8e2f 0x8423c2c0910409 0x109c2244787837a 0xeac21e87768f13) (w 0x175c213845c8eef 0xfec1ee81b50aae 0x116a3bbc77707ea 0x10f415b85d705e6))) (q (q (w 0x16042be82d50756 0x15c4223478b8656 0x1e2c1fa845107ba 0x161423a857b0eee) (w 0x161c238858308da 0xf6c3b6477788ce 0xeac2eb845f08ba 0x1e2e2c0857d0752)) (q (w 0x15c42ab84270899 0xfd41fd83dd036a 0x116c0d787588f1b 0xa423acc5d707f2) (w 0x1d641ee83f10ae2 0x1d663c683ab0bae 0x161423a857b0eee 0x161c238858308da)))) (q (q (q (w 0x1c342eb477788ce 0xcb4223478d88be 0xf7415b85710f1f 0x18bc3c5878d07b6) (w 0x15ec2c0857d05a2 0x160c236858508ea 0x1ddc233858708e2 0x116c19882b68f1b)) (q (w 0xeac3c585d705de 0x16042be82d307de 0x155c213845a8afb 0xfdc38681af0bae) (w 0x113422982908b03 0x16041f983dd0ae2 0x15ec3bb878d0afa 0x160c236858508ea))) (q (q (w 0x15fc233858708e2 0x155c213844687e7 0x16060d781b50ae2 0x160e22c862f0889) (w 0x116a2c2c08d0e15 0x8f42eb47778846 0x11362be845d089a 0xf6c1fa843d08b1)) (q (w 0x175e11e844a8afb 0x116a282c3190a09 0x64c148478b82de 0x1e4619684328f1b) (w 0x7e42234793888e 0x1e5e058834e8f2b 0x16623ccc15304b5 0x6323cdc59108ce)))))) (q (q (q (q (q (w 0x342ac479d80b6 0x62a2acc5930022 0x1c2ac479f8356 0xcb4193840c8ab3) (w 0x1e8e0aa825a8f43 0x6423d2c1a10319 0x12a2364c18f0d92 0x73c12b44a9811e)) (q (w 0x15662c985588f4f 0x47a2c9c1d704b1 0x107c20747a9825a 0x1f412b47ab839e) (w 0x5b41fc47ad84b6 0x1ec605780ce8f5f 0x3b23d9c1f103b9 0x7c40ec47b580f6))) (q (q (w 0x8523dbc413081a 0x3a40c847b98232 0x50c2fe47bb81d6 0x1efe0e286008f7b) (w 0x6642ff830f0a3d 0x1ef42d0419b8336 0x1a2e345824a8f7b 0xf1225cc4b90491)) (q (w 0xd823b4c3cb0ed2 0x71420147c185e6 0x1f16352860e8f87 0x8023e3c6c30805) (w 0x6bc3b147c9838a 0x138627784e08f97 0x103225cc4b902fd 0x40c3c347cd8836)))) (q (q (q (w 0x12140bc82490f9f 0x4242fd47d1895a 0x1f5620886008fa7 0x9c3ad812b0f1d) (w 0xf8422f478f872a 0x1d9e354876687c3 0x11e02380490939 0x1432024c3a907e9)) (q (w 0x116a3ebc7a10836 0xdf428583d904e2 0x1bfc222865103d6 0xa8404087d70892) (w 0x1f5e20d840f081a 0xbae1e382eb0795 0x14320fbc1f702fd 0x1f4c2c847d98f42))) (q (q (w 0x1f7604983368fb7 0xf1a3efc12f088d 0x1c842f347e187aa 0x11c430245e78b2a) (w 0x19d410047e388ca 0x40c3f185950bce 0x10c07682c10732 0x6f43eb825b0156)) (q (w 0xf1c0b883cb0432 0x5443f084810706 0x194437f81eb0a16 0xa8420780810892) (w 0x10343ec844506fa 0xe0e049870a8583 0xb0616082ad0a19 0x183400680070941))))) (q (q (q (q (w 0x68c0cf80068903 0x68c0cf850a8bcf 0x34003855a8c1b 0x3a40c546758b46) (w 0x404006800701d6 0x62c01d85768fb3 0x4433a4577831a 0x15de3d685768ceb)) (q (w 0x96a3ecc0110fb1 0xcc421845778aee 0x157a3f1c45f08b6 0x16dc003800d0022) (w 0xfec17886be8abf 0x7cc12b46bf87ee 0x1fe03f84108fcb 0x1f9e097812b0315))) (q (q (w 0xc823f4c2710ea5 0x1ba421843218652 0x1fae329816b0dd3 0x1fb60c8814d0d91) (w 0x96a3f7c3d9078d 0x1f923f8c1490dbe 0x1ba421747e583d6 0xd541ab8554885f)) (q (w 0x1ba61e883f686ab 0x1fce11b823d000d 0x1fd636081dd04b1 0xd542a4835b0be9) (w 0xd6e20d845a86ab 0x5541f1c2f307c5 0xf2a3fbc45d08b6 0xd5435547f982aa)))) (q (q (q (w 0x1fe03f859286ab 0xf8e22d83e308b9 0x1ed400f8023031d 0x1aae10a82110b27) (w 0x17443fdc2ef06c1 0xb5439747fd8662 0x1cc2397c4470892 0x1cbc219832d055a)) (q (w 0xc7402082588e63 0x57a020c1f103f2 0x1f9c3ffc18f007a 0x2006097812b01ea) (w 0x117a401c26d0521 0xfda3fec45b0ffa 0x8f44014805873e 0x20261e8845a900f))) (q (q (w 0xada405c23d088d 0x50c1db43138626 0x203e1168762901b 0x118c302846d0c55) (w 0x170c33485b28c57 0x15ac31d83648b87 0xeca31dc33f06ae 0xd0426f466985a6)) (q (w 0x8b4225452b8a56 0xcf41a085369023 0x14f419f8602867b 0xd0c299433d867a) (w 0x2040ef43438bca 0x17aa205c1f10816 0x84219ec33d0686 0x9ec148434383e2)))))))) (q (q (q (q (q (q (q (w 0xf40c54813833e 0x84403d81de902b 0x55c01f4817842a 0x55e40a818e807f) (w 0x1d9a027c2f7009d 0x112c35f8447065a 0x1e0c3be84048ecf 0x4b40c7477d8636)) (q (w 0xeac35f48158262 0x3400880149033 0x8f411b86090fe6 0xcec225833c8fe7) (w 0xdb408887d89037 0xd2c222481d86f6 0xe0440fc2b506fa 0x54c3da4821855e))) (q (q (w 0x15623dac25904b6 0x142411c1b5035e 0xa8c1b840398072 0xaf60b782bc86e3) (w 0x1bb21f2c37f07c9 0x4428546ed853e 0x209618580488a17 0x1cba378c2af0de1)) (q (w 0x3d440c472f8d4a 0x142e080850a904f 0x160203fc1d700fd 0x11343ac45818356) (w 0x19d62d18674889b 0xe1a3acc44307ed 0x1ad4148482986d2 0x5c43ec85568d6b)))) (q (q (q (w 0x20ae1fd83f906fa 0x20b611282770521 0x62c0ab816b02bd 0x20c61128290905f) (w 0x40c0c748338fb2 0x1408e483580a6 0xdfc1fb41df83be 0x7c10a483786fa)) (q (w 0x85408c872e9073 0xe5416783b29077 0x20f6144845a859f 0x84215dc2bb0531) (w 0x734108483f8396 0x1eee00887ba9083 0x68c08085e7001a 0x4426f45e7833e))) (q (q (w 0x183c421c007001a 0x17bc3c185e4908b 0x1e405b48478c02 0x212e06080dc9093) (w 0x142426c30f01b9 0x16c034484f85ee 0x214601d825a80b7 0x1f62429c20904ad)) (q (w 0x203a42ac26904ce 0x150412c4857835e 0x99c07d86a310b3 0x1b960da86e490b7) (w 0x1fee1fc84210ff5 0x10be1ee842f0ec1 0x5d242ec16b04ad 0x44077485f809a))))) (q (q (q (q (w 0x3be1bd8007001a 0x1d8a430c1c90a15 0x6041484863833e 0x219e0d1829090cb) (w 0x10c05b4869847a 0x1cfa021c7ad04b6 0xaa6151829f0552 0x218239fc11506dd)) (q (w 0x972435c1ad0366 0x21be109886d80f2 0x8c08988610425 0x1f8c3c084308047) (w 0x1122089c1f507c6 0x20e2218c4250656 0xb4422547818042 0xafc18142d385a6))) (q (q (w 0x74c0e48432857f 0x20e608b81908867 0x95a437c1d110dd 0x464108487183a2) (w 0x85408a886090e7 0x94414848758426 0x1e4e3c9881090ef 0xbec1e548798756)) (q (w 0x111c3c8844a85f7 0x21ee0e282028f23 0x111c405823701dd 0x21f613782589017) (w 0xe7c3ad878f0ddd 0x3400380148eb7 0x3aa00ac6090022 0xfe23c7c011000e)))) (q (q (q (w 0x1384406487f8ffa 0x111a270c109070e 0x1522440c45b07e2 0x33c3248549815a) (w 0x220644082909107 0xda440684fd0801 0x208e108882289fb 0x9a442c1c509f9)) (q (w 0x13ec0bc4887873e 0xda408484fb8802 0x7f40e28887093e 0x3a407781931046) (w 0x6bc2ab81430202 0x130400a82570ab6 0x34003848101d6 0x3bc28581010022))) (q (q (w 0x10541c0841b084e 0x6bc26286891102 0xe6c3a144c58522 0x18f435c83870802) (w 0x12f425d83690212 0x50c4438249093e 0x156e0e281fd02ee 0x542ad879f0aad)) (q (w 0x9b433a825f0982 0x142c347848101d6 0x3400380e901de 0x40421a87c50022) (w 0x156e262827704f6 0x3a42ad82110ab1 0x342858011000e 0x9ec08084350f8a)))))) (q (q (q (q (q (w 0x153a2adc4c504ee 0x9241258143015a 0x153e44184930cc6 0x111a3cfc41b088d) (w 0x6d426283f708a6 0x1522262c55b0756 0x138433a45498166 0xa2c3ec8257089a)) (q (w 0x156408080eb079a 0x10fc1f8839b045a 0xe7c24f83690886 0x3400880070942) (w 0x3bc1bf850b0d1e 0x8dc1e883dd002a 0x802221c4c5047a 0x1136084880d0dc6))) (q (q (w 0x9b433a882b038a 0x8b42ac83cd0432 0x127c1b483ef07e2 0x4400384a1073e) (w 0xdfc285868f001a 0xf441ee801501de 0x1386262823d046e 0x50c40686db049d)) (q (w 0x136c05887d90ae2 0x71422185d10aca 0xda427082570cea 0xfc41d4839f093e) (w 0x3ac1168559079a 0x12841e880150202 0x1a3c0068011000e 0xf74077837f0a16)))) (q (q (q (w 0x110e2628237047a 0x3a42ab85810315 0x404006800701d6 0x8dc1bf83dd0022) (w 0x138622184c5047a 0x11360e283690899 0x127c22687730ce9 0x110c2708177004e)) (q (w 0x5434784a101d6 0x342858011000e 0xf742ac80ef0202 0x8641bf83cd07a2) (w 0x131411e822d046e 0xb9419182a4802b 0x10041628125073a 0xe1c1c583bb080a))) (q (q (w 0xda40a1844d02f2 0x12cc279863d0b8e 0x71410084af0d86 0x13043f941258212) (w 0x1dcc33a8201824a 0xa4c24f868f0902 0xfa407680eb091e 0x8b42ac8219086a)) (q (w 0x8dc11e810101de 0x8042404293898a 0x91c328815b0d1e 0x156410c843507d2) (w 0x8dc11e80ef045a 0x116a100c177098a 0x8042d182a584da 0xe041b985cd0c0e))))) (q (q (q (q (w 0x8f411b8293000e 0x1ba2100c015098a 0x120409287f3107a 0xa9433a86510d1e) (w 0xdcc1be85cd0c0e 0xfa4100800d0702 0x156400a8219086a 0x8dc11e80ef045a)) (q (w 0xabc40f4201898a 0x8040088381047e 0x221c2628237047a 0x8f4077822d02ee) (w 0x1f62100c4c5046e 0x8042ab81ab106e 0x806262823d046e 0x1644296833f0e2d))) (q (q (w 0xfda149c3830b1e 0x131413d845b087e 0x5600a8201035e 0x14ca0b0c16110bd) (w 0xe22100c093011a 0x1c2b442af8212 0x632172c00d0022 0xdce001802102be)) (q (w 0x47a1c4c0af0a85 0x23c2c6437386e6 0x1922221c2010a5a 0xb92226c17b0c8a) (w 0x42432b42e58bf2 0x154226448180aa 0x123e02a8648889b 0xfea24fc1430899)))) (q (q (q (w 0x24c10244a1861e 0x1386056875c898b 0xf9a296c1510fdd 0x8b410842f785ee) (w 0x170c21385c08a67 0x119421386048aaf 0x6e42acc5ff0c46 0x64c32b80550a3e)) (q (w 0x7e42ab82910ab7 0x22c10881030afe 0x15960fa81f10426 0x17f22b8c6330bdd) (w 0x192c1b381390982 0x1b0c2e3840102f6 0x34424984970c46 0x7142ab82910326))) (q (q (w 0x105421184270c02 0x16442bf81f503f2 0x134c1ac45818aca 0x35c2a581ef019a) (w 0x2cc35b458d8bde 0x17922e6c5ef0156 0x1c7442346498126 0x1604315841f073e)) (q (w 0x5ec09c82570b42 0x42426685c70bf6 0x1c842ad8495092e 0x16440f885cd0bca) (w 0x147c02a81930aca 0x7d414885590372 0x1644324857f03f2 0x15c18c45598aca))))))) (q (q (q (q (q (q (w 0x156e2ac855680af 0x19522b2c31b0f85 0x1112216c42d060e 0x62a222c38106fa) (w 0xd422c0c2570412 0xe7c22345cd8cc2 0x198618383f88c93 0xf4c35bc2df0791)) (q (w 0x1b8e23385e48db7 0x62a2b1c33b0ac5 0x1994069471d8206 0x8dc22440d3849a) (w 0x7ac344475d883e 0xe8c37447c383da 0x117c33d85d08fdf 0xc1c1fd47f387ba))) (q (q (w 0x16bc23a85e4901b 0x1a4c2ed8410903f 0x1ea601087a88bb7 0x2cc31985db0925) (w 0x1c7609c871c8bb7 0x1062411c3570f2d 0x1d24225482b8646 0x20f612083db0756)) (q (w 0x13a36cc1ed0db1 0x7c4064846101aa 0x2c03e807701f6 0x13a0f0c1e103b6) (w 0x1dc06480d502e6 0x102c3db800b00fa 0x78422e845f0812 0x1f620d845c80ef)))) (q (q (q (w 0x20020f0c1f508b9 0xa42205c1330dd2 0x19ec43f41e183c2 0x1792400c3dd08c3) (w 0x179242fc5eb08da 0x217c00a85e908e2 0x1b8e40f86e30bda 0x1d6a42fc4710bd1)) (q (w 0x46e1b586390236 0xe1c1c582c50739 0xe760dc84a0858b 0x5040838105037d) (w 0x1094183413b8276 0x100441584048283 0x18e61b587d6837f 0x202a3adc46d0bd5))) (q (q (w 0x16402b480b874e 0x16604081d880af 0x56c01e838d0605 0x766210845c807b) (w 0x5ea1c6c3d107f1 0x5bc1e446458c8a 0xf7c3a3482b82ca 0xc4a1efc3f907f6)) (q (w 0x164a188c3df0622 0x4643dc821102ae 0x1cbc0f887308627 0x1cc617f818e8b27) (w 0x102a3a3c1f308b5 0x7d43a3440b834e 0x1aae0ab86aa8e8f 0x1d923dcc67b0ff9))))) (q (q (q (q (w 0x1d9633e879f05aa 0x1e7c03e82d50ba1 0x1cac1a8487f8cfa 0x13dc1e7472b849a) (w 0x13de1d184a0879f 0xf8a440c2d90605 0xd1c2254889884e 0x19f2445c233074a)) (q (w 0x7cc108488d8676 0x43c40b488f83da 0x1d9e3b383f69123 0x1aaa027c04f0191) (w 0x642449c009022e 0x5ac12d489580be 0x226602f818e912f 0x147244dc0550cad))) (q (q (w 0x19143ba451d80aa 0x227e0aa8826913b 0x1c4e04987130e41 0x22760cc80551139) (w 0x1c82370c05d0dc1 0xeac3b348a1861a 0x22963f883f29147 0x2012453c7490891)) (q (w 0x15ea454c17102da 0x157c02980550fe2 0x86411c82410706 0x1ce42fd457b8b12) (w 0x163e049858e8fe3 0x102632484090729 0x1a5631286190d2a 0x22ae34482510315)))) (q (q (q (w 0x1a5408485870d2e 0x81c18d81030c52 0x1254349847f069e 0x17d405785470926) (w 0x18942aa81bd06aa 0x119c23885990126 0x145a2c3c23f01ae 0x145e2a3877500aa)) (q (w 0x228a2c3c5870c55 0xa8c0778695836a 0xc6c31484130ebe 0x17d4057834f062e) (w 0x1a0421a87c506aa 0x1dd424986930aaa 0x104e312852900aa 0xfec0c682a305f5))) (q (q (w 0x209c1d581550ece 0xfcc34b868910aa 0x11c42cc86250826 0x1f1406d80d708ce) (w 0x161c11f8681086a 0xeac43042fb8c56 0x59437c441390ae 0x10400645878ec6)) (q (w 0x96413381008083 0x4b402080b701d2 0x28c04b874b0e7a 0x35c10982110d02) (w 0x1a5e11586a50d4e 0x1ae420987430805 0xd3c23884d50c4a 0x15542fa831b015e)))))) (q (q (q (q (q (w 0x6f40e984670c52 0x1a9406b83550d2e 0x170c17dc2fb0456 0x1a842f387d88827) (w 0x14c02a83f310c6 0x104e209862a8d2f 0x22aa204c39f0811 0x17ec08483f30c1a)) (q (w 0x75c23285ff0812 0xc6c0818601039e 0x1a4c23f8359040e 0x17bc2a38493092a) (w 0x152c30285cb0bf2 0x18ac0de85910126 0x14c28e88a483af 0xe0c17280ab015e))) (q (q (w 0x86411d82350e26 0x16442a581bd03ae 0x112405281fa83af 0xb9413386890ab2) (w 0x119423185ff0d2a 0x18142e585f90d02 0x35c06d841303ae 0x8fc31540a58b86)) (q (w 0x2962e180a503af 0x17fc42b869510c1 0x18142e585f908ca 0xc6c3e384928707) (w 0x105c2f784638f62 0x17e434b83830c06 0x18140e481bd0456 0x1021c1c1d30c02)))) (q (q (q (w 0x18ac3a5873d025a 0x1a0405180970ad2 0x1a9c1c182130422 0x152c28f80a50456) (w 0x35c06d84130bf2 0x30412c40418b86 0x11942ff40a5818a 0xcac16a834a818b)) (q (w 0x112a195c449088e 0x6dc1fd43838696 0x1f82209c30f0756 0x43c0c7441782a2) (w 0xe7c08d41a5834a 0x404006878e8237 0x1d3c03e81dc8a3b 0x1a5e13980b50182))) (q (q (w 0x1a9e21382390891 0x774044807b0151 0x90437f867d084a 0x1c4a016c6a7005a) (w 0xb428540898432 0x1f041ad402d8d4e 0x1114016474380fa 0x1d241eb86b6805b)) (q (w 0x14341d382a306da 0x1a941a2841b0f3e 0x3c402b8462888b 0x58c20a860100d6) (w 0xb4224867d03ba 0x159c2fb81bd0d4e 0x19da016c54b0b92 0x4d415b80a90012))))) (q (q (q (q (w 0x15e120844b075e 0x2414e86350605 0x15c1a38749062a 0x14741e883d70782) (w 0x2fc0b5842502ba 0x19fc3a7845f08ba 0x29412c82570d0e 0x3ba02bc27301aa)) (q (w 0x1ae20d868f0dfe 0x2fe1e2829f0e6d 0x14921e0c6710f05 0x10c1e4450d80aa) (w 0xfe233bc15107b2 0x50235bc1b107ba 0x16e4324870f0d36 0x5ec08181090326))) (q (q (w 0x125c23f85c7040e 0x1542bd8775092a 0x162428d85bd0126 0x147a2bdc47508e2) (w 0x15ec2d98591113a 0x6f434b825b0272 0x104139867f01aa 0xadc1ed845e8af7)) (q (w 0x112c21283a90ba2 0xc1c2be46978892 0xd1c1a287490ba2 0x16f42d683478d2e) (w 0x15f6119847508e2 0x16cc23983470bfd 0x15ec119857d0b96 0xd1e02082730cfe)))) (q (q (q (w 0x4242df84090b71 0xd3c103831b0206 0x125410c869308fe 0x24c2a387130926) (w 0x21822bdc0af037a 0x15ec2c486978d6e 0x16f41ab830f0826 0x11d423885b70a8a)) (q (w 0x211c20485fa8d6f 0x81c19d81030212 0x86c23f84cd005a 0x1c4c24a8219043e) (w 0x6f42c880930a8e 0x104c34b81ef0a96 0x16cc23985ff061e 0xd1c07086b70bf2))) (q (q (w 0x15a2016c66b0082 0x8cc2be80b50e76 0x15c33f82590d0e 0x19642df405784e6) (w 0x19e205ac3170636 0x151c06685890116 0x2d41a784d9061a 0x11d42a28357015e)) (q (w 0x109403383108437 0x1a9c22480a905ca 0x211a033c5cb0bf2 0x19c19d83450e86) (w 0x1a1c05b807900ea 0xb92033c41304b2 0x1fc210fc27104de 0x1314172810907ba))))))))) (q (q (q (q (q (q (q (q (w 0x133403382190472 0x24c2a3849508fe 0x104c10f830f0a96 0x1e433c859080cf) (w 0x96434380b700ce 0x11cc2ff8413043e 0x15c070821b0b66 0xfcc020866b005a)) (q (w 0x9c442e402d903e 0x19e096821080af 0x1d42016c02d0b81 0x1eb2139c0fb02d6) (w 0xc460ee800b02ba 0xfda1a3c85904ad 0xf1a204c3ab036e 0x1d0233cc0ef0a3a))) (q (q (w 0x9c444b469784e2 0x10943dc83de8d6f 0x1adc12d876102ca 0x20f420446b784e2) (w 0x6f405587128813 0x1d0607482108e6f 0x19ba3a8c007001a 0xad615982b506c2)) (q (w 0x1e3e2a880af0be1 0xb92327c64f02f5 0x172c2fc883d07ba 0x17ec17c87388f73) (w 0x4e408483d10792 0x127c22686570bfa 0x17fc049819900aa 0x11d423985910a3e)))) (q (q (q (w 0xfcc2e1866b0cce 0x1f723e0c02d103e 0x131418b8219111a 0x6f409d841b0822) (w 0x1394125824d0c02 0x1254331847f099a 0x168432382610926 0x16442a585ef03de)) (q (w 0x11d42fb85670b92 0x35440f83f30b86 0x4ee2e0802d0f82 0xc6c05a865f00ed) (w 0x11b419d8363069e 0x197a03bc47108ce 0x16fc03e887f014e 0x16b42db80770f06))) (q (q (w 0x1de238846708da 0x16fc120844500d5 0x13942af8139037a 0xa0413f80d30496) (w 0x1a4c266807704be 0x15424984950cc6 0x38405986470126 0x166c2c485b30cd6)) (q (w 0xfcc2e085c30a36 0x1ae016813b103e 0x151410d83570af5 0x17042d884710b7a) (w 0x162403580d50b86 0x207c1f9813b0b66 0x19f4353881680d7 0x1b6c0be87490206))))) (q (q (q (q (w 0x125c09c85fd0b8e 0x154247844d093e 0xb9203bc5cb0466 0x116a053c7b90ee2) (w 0x1d2438f83db03da 0x29c21386a70c92 0x172c1198409061e 0x147c0cc8076814f)) (q (w 0x170c1f9866b014e 0x11bc3e2802d0cce 0x11cc2ff85c10466 0x1dac225407788ea) (w 0x84c108873b0146 0x1dc03540a78466 0x124c12f84f880ef 0x146c070848f0afa))) (q (q (w 0x17042e185b30b6e 0xdba05ac66b0166 0x6c42af82e1039a 0x3861e8838d0e72) (w 0x106c206864906d9 0x208c18b831b0b7e 0x50c12784bf0992 0xc3c2a280e10b76)) (q (w 0x2cc05a80d50826 0x166c40f83f30cd6 0x6f411985c3005a 0x16cc23885bd014e) (w 0xb603585c100ee 0x112a035c73f102d 0x163c2f14077873e 0x95c02b851c814f)))) (q (q (q (w 0x15c139850a80af 0xa741c940578cfe 0x73c1a340b58546 0x19f41a2874281ab) (w 0x4ee430871e81c3 0x6660018005016d 0x21f20d8c2f907f1 0x142a10dc00d10c2)) (q (w 0xea4225426183e2 0x112a139c749056e 0x142c38f43638756 0x8cc352888b075e) (w 0xa041af83e08813 0x1124204876c86bf 0x1a943a486a70896 0x4b440b43e18466))) (q (q (w 0x1d42204c44b0cfa 0x3b43a0446f8a16 0x146e367861c89f3 0x81a0dbc1b709ed) (w 0x1b2c1a744b18962 0x5fa27bc31b0806 0x11222bdc2490f9e 0x9041b1457d8866)) (q (w 0x1c00884da8483 0xf4c39c4363801a 0x1c00884ca89b7 0x1594314458f801a) (w 0x9cc2248415083a 0x59c17042738e92 0x20432845e3878e 0x103a32fc40d081e)))))) (q (q (q (q (q (w 0x1da202cc40d00b2 0x19ae151800f053e 0x2fe15b83d7017d 0x81a365c3af056d) (w 0x107c22346cf837a 0x1b3e3678256883f 0xce2296c52d0abd 0x1cb215dc3370576)) (q (w 0xc1c26d472d8286 0xe7c22583450e92 0x6c435643458466 0x136e0b2851c8363) (w 0x1d4a39fc1091051 0x15c3f1474182ca 0x9ec217405784da 0x974134851c885f))) (q (q (w 0x1042f2425d84b2 0x186c00a861c8e87 0x6bc07747518c3e 0x9ec13b80ee8ed3) (w 0x9ec13b88448ed7 0x6bc28583468edb 0x6bc06a8771836a 0x7b40fc840e81ab)) (q (w 0x11c423386248f73 0x16940a1861a8f83 0x3fc13380d48f8f 0x1f3e13382350522) (w 0x406080801108dd 0x1f7607b80fb0375 0x124c33181430af5 0x12e22bdc4970b8e)))) (q (q (q (w 0x1e3432544b98286 0x125c2bd85c704be 0x17162e286948c97 0x3a23c6c0d70059) (w 0x84c108873b012a 0xb94236876c8fc3 0x1fc613d8277002a 0x24c056805501a5)) (q (w 0x14a42aa881f8286 0x119c2d485990c3e 0x1b8c01683f301ae 0xb43f880db04be) (w 0x15405980d28fe3 0x147c2f780930286 0x1fc42fe85910b42 0xfcc12f86e301b6))) (q (q (w 0x11c426547f1805a 0xad400680070022 0x9ec13b827d05ca 0x181242cc7c1107b) (w 0x216442ec5ff08ca 0x1fc601687f1107a 0x20dc42185dd1001 0x54148823508da)) (q (w 0x17cc24f85269003 0x6e423685a70c3a 0x1fc41f988010326 0xda421c02d002a) (w 0x41c18c804705ba 0x5fc13180f10386 0x34c0ca81970e5a 0x15424f86630b8e))))) (q (q (q (q (w 0x152c28f8493092e 0x2cc06b80db0c66 0x16842f781430126 0x159c2e485fd0b22) (w 0xb41f988430bee 0x75c14840378dc6 0x17d424f8528808f 0x11b423387510b52)) (q (w 0xfa402381930372 0x15406d851e81e3 0x35c2a5826501a6 0x18140a180930166) (w 0x17f42c885a10bde 0xb41f9803701e2 0x149201bc7f10dc6 0xa4406d8193089a))) (q (q (w 0x16943e385f1047e 0xb41f984710c46 0x1cb2078c0370fe2 0x198c11f80e10f7e) (w 0x35c32384930d32 0x16442d085ff0bde 0xb41f980f10bfa 0x3c601b87f10dc6)) (q (w 0x3c40cac7c110b9 0x1dac2f14037806e 0xb7c01e86da81e3 0x35c211836106de) (w 0x19540d782e10cf2 0xcc41c08307071a 0xf44078845f08b6 0x1b6c139403d8cd6)))) (q (q (q (w 0x34c078c6c30272 0x2b428b80550926 0x17d4294823f0126 0x16a430985990aaa) (w 0xfcc06b84670c56 0x36c12f866b0dc6 0x65e0168037007a 0x6c60d783d50361)) (q (w 0x4e436d88a70c55 0x7e404980b301a6 0x16842f78055046a 0x147c17285f90b22) (w 0x97c06d81b1032e 0xf433586e307e6 0x124a0cbc02d006e 0x8fc2a3844d01e2))) (q (q (w 0x16642aa85f50a52 0x119c31585a90c26 0x1b8c02381930372 0xdc01e866b07e6) (w 0x11e3c68197005a 0x180432b811b0fa5 0x147c0c9831b00aa 0x8fc06d82910b1a)) (q (w 0x17e401683f30c56 0x164404986050bde 0x19ac01e8197008e 0xf601b86e3005a) (w 0x11e01e883d0059 0x117c22d82df0da5 0x36c0dd816f1056 0x8fc31140f18522))))))) (q (q (q (q (q (q (w 0xdc023878d01e2 0xf40ca803d005a 0x19fc06a8800806f 0xf601b802d04da) (w 0x19dc22d84230cf1 0xc6c313803d07a2 0x151c2498693069e 0x154c2f980af06ae)) (q (w 0x9b433f846d0b2e 0xb401b80d7002a 0xf601680150eb6 0xd1c30081bd09ed) (w 0x179413680fb0f9e 0xb406b81ef0bde 0xf742108660808f 0x1dc417280570ec2))) (q (q (w 0x1a4c2e5867f008e 0x7bc39084930d86 0x35c01e85e50b22 0xb401b826d002a) (w 0x116c2ac82e4808f 0xf402383d10cee 0xb401b80d704da 0x6ec3ee8740807b)) (q (w 0x8fc070829101b6 0xdc06b862304da 0x17b201ec03d005a 0xb4233862b05f6) (w 0xf43a1803d006e 0x97c2b64037806e 0xc6c31080e10cb2 0x198c3498823062e)))) (q (q (q (w 0x1e3c2a886470926 0x11c42d285950be2 0xdc11d80d7002a 0x2a201ec6e3005a) (w 0xc00580c70136 0xf24210815b0dae 0x4d417c830706de 0x1fbc374838d0bc6)) (q (w 0x3d433583d10692 0x207c293404781f2 0x165c2d385530c3a 0xa4412f804708da) (w 0x35c06d83f3036a 0x1b8c01680370476 0xf601e8623007a 0x188404983c10a2d))) (q (q (w 0x217c23885950be2 0x35c070874b0676 0x6d4098862304da 0x8ec1f9803d1006) (w 0xf6016803701b6 0x6d440180470521 0x97c35840478476 0x200c14885fd0b42)) (q (w 0x198c0da8015008e 0x16440f787210926 0x11e2f2823b01ae 0x1dfc19d8445108d) (w 0x4e42fd862300af 0x24c32b817b0212 0x125c2e38495099a 0x17fc31685e50e42))))) (q (q (q (q (w 0x147c0f78055008e 0xfcc06b803d0b22 0xb401b80db0476 0x10423385ec807b) (w 0x6d414880d7050a 0x1f0411d80f501ee 0x11e01e802d006e 0xa4406b80410509)) (q (w 0x26c0da80c48137 0xf402385e50c0a 0xdc07b80f50476 0x9dc0804037805a) (w 0x2104313403d84f6 0xd3c0be831b0206 0x124c24b86930b8e 0x2bc1ab8055019e))) (q (q (w 0x11b42a985f30a4e 0x36c1f980150326 0xf414881af0202 0xb411580d7056a) (w 0xb400a875b006e 0x16940de8772808f 0x15424f862108c6 0x14942a8861b01c2)) (q (w 0x64c23886230be2 0x116c20a80db0522 0x8ac06b82b5007a 0x5bc078816507e6) (w 0x36c02382910376 0x8ac06b82b5007a 0x11c42f802d006e 0x92c0968786808f)))) (q (q (q (w 0x124c30e86630dd2 0x2bc02a848f0af6 0x154c2f985270b4e 0x200c148825f08da) (w 0x35c0da801507e6 0x11c06d80370456 0x28c10a40a9805a 0x31e09881291022)) (q (w 0x4e40de82490b49 0x111432c825f04da 0xc6c31080e10cfa 0x198c349834f062e) (w 0x1e3c02a87b10926 0x190c2f885250aa2 0x11c06d84710c46 0xb401b822b01ae))) (q (q (w 0x2a442f83f30152 0x4040d78622808f 0x13dc30081cd01c2 0x5f40818211037a) (w 0x125c34986c30b8e 0x147c02a87b10926 0xf414880db0326 0x152c0f785ef056a)) (q (w 0x1ba201ec22b01ae 0x92c2fe81bd00ce 0xa442d0825f0c96 0x124c33181b51006) (w 0x1024098880280cf 0x42c15d833b0e96 0x3b402b80330bf6 0x854108808b012a)))))) (q (q (q (q (q (w 0x5ec17181030272 0x188c31683e102fa 0x13342e380670bfe 0x1543d88495092e) (w 0x3d411780db0a3e 0x7bc2a5803d01ee 0x172c2bf85e50bde 0x35c02385f70ace)) (q (w 0xce01680370456 0x1f0201ec22b018d 0x8ac01e809b0b8a 0xf607c80f501ee) (w 0x97c023c1af0521 0x7540e6824b08de 0xc6c38f8629037a 0x1a4c30f834f068a))) (q (q (w 0x16a4249864b0cc6 0x155402080af0f62 0x15406b8355007a 0x17d42f680db0a52) (w 0x18ac3e087c50bc2 0xdc115846d08ce 0x17f201ec033005a 0x6bc32587450d5a)) (q (w 0xb6402082e50b42 0x1804399835506a2 0x1a4c1ac83170636 0x1540f780cf0926) (w 0x152c11580db0a3e 0x1062f7860501ae 0x17fc02080f50d29 0x1794302862b08ca)))) (q (q (q (w 0xfcc01e85f90b96 0xb401b822b0066 0xce195845c805b 0x1e7c40b4037884e) (w 0x1de201ec115074e 0x182c2c7404187a2 0x19e060845e80af 0x117a04dc2270f11)) (q (w 0x14743b940a98ff6 0x7341b5871e818f 0x21341fc40cf8e4a 0x386285868e81ab) (w 0x10ba078c0550e2d 0xf44170410b81f6 0x1ae07b806a8237 0x56e2d480b30be9))) (q (q (w 0x65e2d481430c3d 0x8b435288570275 0x6c60e4885a8277 0x70e11480f710f1) (w 0x149a023c27b008d 0x1e2c1f141d5889a 0x7be13d876e83af 0xa42117c41b0e5d)) (q (w 0x98e108871f0252 0x84c10a812910c1 0x996136867f1006 0x3d40da83a30d7d) (w 0xad6059824a84e7 0x167a0ddc16f0375 0x1c12057c543015e 0xe7c40842bb812a))))) (q (q (q (q (w 0x1c7c0ef881685bf 0xbee2a6836283bf 0xbda18cc173109d 0x54085417382e6) (w 0xbde03d86368217 0x1ada0e1c0150385 0x8c4204434581fa 0xf6118803c8693)) (q (w 0x10b21aac377079d 0x3f41ef43578702 0xdae116879286c7 0x1fca1bbc6a50b25) (w 0x5434a43cf81fa 0xf8641b876687bf 0xf21a4c0f70691 0xa041e7403d81ee))) (q (q (w 0xf7e07c83de879f 0x572063c50b018d 0xa84206440982ca 0xb3e08c82ce881b) (w 0x2242216c0ad0e05 0x1ffc0c5442f81ee 0x1136241848e888b 0x26400980790f69)) (q (w 0x8440c0825688c7 0x123e0a4851c88df 0x1042237c86108dd 0x9c410d44978662) (w 0x53c10d44f784b6 0x744075421b89ee 0x62a075c25b04b2 0x46a27bc1a7021e)))) (q (q (q (w 0x3aa28bc4c102ce 0x4bc24740eb8f32 0x209a2a1c18f0322 0x221c1cf83950252) (w 0xa8400987b68a8f 0xdfc1e2454d8546 0x2cc1a7455986f6 0x134e31984d30adb)) (q (w 0x20ac287c2ef0a1d 0x1324411457b85d2 0x15fe1268317097e 0xdec07c837d004d) (w 0x163e33680cc8b1b 0x1bea2c9c3d10cf5 0x11d42de459f8556 0x11b442245c588e2))) (q (q (w 0x6d40d7861385ca 0x146c23685fc8c3b 0x187e12383f30286 0x18de2f9846d0bdd) (w 0x163a2b6c4c90ad9 0x202c1b64643811a 0x148c08485188cc3 0x73c0a4850a8a33)) (q (w 0x125e19484968a47 0x148e12d852304b1 0x19b630a81090b29 0x38233bc12f0ec9) (w 0xeac1fa40e181de 0x3b400f81908cf3 0x20e233ec1d1041e 0x543144695803e)))))))) (q (q (q (q (q (q (q (w 0x188623884670c42 0x10a22ebc3ab0bad 0xa8c2064429846e 0x1ac63888336881b) (w 0xd8a35bc1090961 0x2c42e64363835e 0x1c7c0f681de8b9b 0x8408f413b8276)) (q (w 0x1c7c0f881de8043 0x47e11682df0e7a 0xb7e11e82370fb1 0x1afe0c587a90319) (w 0xe2606686330711 0x264008826705ed 0x218410985330046 0x8b442b81c30d4a))) (q (q (w 0x9b411b87528047 0x19fc24746d39006 0x9b440386d3046e 0xd0c224448f9006) (w 0x12c06f4343844e 0x1914068404b80d2 0xdc2369c0550c8b 0x1b6e18183990786)) (q (w 0x1bee001800b0131 0xc2382c3dd0f5d 0x60436d42d785ae 0x188431341838306) (w 0x174076462788da 0x74443640ed912a 0x1c4634a80988db7 0x84c08b81d101d1)))) (q (q (q (w 0x8c410940e9842a 0x171432485c08e4b 0x157c0d081de8e5b 0x1ce41fa83ab087e) (w 0xb20efc42707f2 0x4bc2af82430342 0x16dc3fe867b05a6 0x1cce22d84270b5a)) (q (w 0x14bc10e822106a9 0x16dc18381de843b 0xd6c2d985c50b5a 0x17042e1845b084a) (w 0x16b42db830683bf 0x14b2110c45b084a 0x88439c867906de 0x88622d842706b6))) (q (q (w 0x13241a7831b0b5d 0x2ac0de84010a02 0x16c40b2834504ae 0x16e41d583690abe) (w 0x16b41fc873907ea 0x109c20a835b0b7e 0x16ec22f835308b6 0x16cc2e281df0442)) (q (w 0x16dc18385c10b86 0x10942d985c50b5a 0x77e2e085c308b6 0x166c092821d1109) (w 0x1d4c1f9802d0b76 0x58c0b281a10af6 0xeac15b855f05c6 0x1ce41fa80490b72))))) (q (q (q (q (w 0x77c2c4873307f2 0x16fc20a8427084a 0x10d41ad845b08be 0x16dc2e1844f0b82) (w 0x16ac2ae85b50b5a 0x58e2d985c508e2 0x43418f82dd0a09 0xe1c4118351037e)) (q (w 0x12ec31e84c90d72 0x13941b484bd097e 0xdb43dc85bf038a 0x113c2e084350b76) (w 0x97c2d985ab0aba 0x151405881e30b72 0x1042086c5c304fe 0xf241b781390afe))) (q (q (w 0x16c4058810d078a 0x11242a283530dda 0x7cc13f81ed0dba 0xe6c1d5855f03f2) (w 0x1ce41fa80490e0a 0x17142db85c30b82 0x4360b1825f0b66 0x7cc36e862f0891)) (q (w 0x5042c141bf83f2 0x16dc2e185c10756 0x77e2d985c50b5a 0x16dc2e181410b81) (w 0x78e2d985c50b5a 0xb43d287a90315 0x116431784490486 0x16b40df81fd03c6)))) (q (q (q (w 0xfdc0b380f50b6e 0x16cc2e288a902da 0x78e2e181630b82 0x8cc297863b0b5d) (w 0x116431785b10892 0x16cc18285ad0b6e 0x58c14085450b82 0x5040f185890b86)) (q (w 0x16dc2d685b30b8a 0x157a0f1c5c10b86 0x17040df81e303be 0x58c2d685b70b86) (w 0x1c7c0c282c283bf 0x1bb42c4888f0e76 0x1b742cd8449021a 0x9bc0fc81f303da))) (q (q (w 0x12438283ab0abe 0x77c1fc873907ea 0x16b42d985c502c6 0x4362e185c10b6e) (w 0x1f840c281810089 0x1160f681f3111e 0x58e18b831b0fa9 0xa1c12581ff066d)) (q (w 0x13542618485099a 0x16440b1879709b2 0x1794195802d008a 0xd4c12f81930b96) (w 0x152c2f780b103da 0x7cc224833b08ea 0x10c437682b705ea 0x199c17281f30892)))))) (q (q (q (q (q (w 0x116410f87050ba2 0xfe42e585f908b6 0xfd41d580490b86 0x43423a84730bfe) (w 0xc342b540458b82 0x179418d83ff0a06 0x17f429b83690bde 0xd7c175802d0a96)) (q (w 0xdbc30081650342 0x109420d82e5056e 0xeac0228415084e 0x1ce41fa80490bf6) (w 0x17e42e185c107f2 0x11d423985ff0b96 0x66c24f4045821a 0x147c3d285fd07e6))) (q (q (w 0xbe418782ff0d5a 0xb9410f86530cce 0x1ff421281bf0dfe 0x170c2e0859f06c2) (w 0xbbc2f784730bfe 0x11d42fc85cb0c5e 0x1162024c045021a 0x1ff414080490282)) (q (w 0x170423985ff104a 0x11d42e585f90b86 0xe0a024c045021a 0x69c0978425005a) (w 0xb941d583f70b06 0x20943fe81bf0092 0x172c2fc85c30b82 0x11d402284730bfe)))) (q (q (q (w 0x66c2404045821a 0x63c1cb83f30bf6 0x128417f82fd0a3e 0x4ac11885910122) (w 0x179429b81f305ca 0x111c317874908ba 0x172c1bf85c10e32 0xf4415e83db07ba)) (q (w 0x17fc02283ef0b86 0x17040a085b308e6 0x11cc2ff85cb06fe 0x1262e180450b66) (w 0x4361d587df07f5 0x1d2412086a705c9 0x206c07841418b96 0x69c097860107e6))) (q (q (w 0x104c1fd841b0a3e 0x179429b83ab021a 0x19c4423410d8bde 0x1d3c3dc827f0712) (w 0xcac19d836d08ba 0x23c2f784490c92 0x1c0a0cdc5370bca 0x168443e80ab0ae6)) (q (w 0x11740b1835309a6 0x155c0cd81f303d6 0x17bc047810d05ca 0x1240a085370bca) (w 0x17fc1ee83db07a2 0x170c2e085b308e6 0xa62024c04506fe 0xd9416d82dd0592))))) (q (q (q (q (w 0x13741a8834f0142 0x124400d869308f6 0x163c2888493092a 0x6e19f808d0e06) (w 0x6c05580b30de5 0xf442dd855d0b6a 0x11d42e180450b8a 0x12423a85b10092)) (q (w 0x16bc2e1845d06a6 0x8e429781eb0432 0x11d42e082270b12 0x6e2ab81f30092) (w 0x208c26c830d0859 0x16fc2a285b10636 0x1d3c3d0827f0b36 0x14bc19582b708ba))) (q (q (w 0x1d241d4836d0b5e 0x6c22484470e5a 0xf6c1bf85c10aae 0x1142e283d10b5a) (w 0x6e02484750b86 0xae4101865d0671 0x38a086c397037a 0x6c2af85c10826)) (q (w 0x1142e185c507ba 0x5060248475013a 0x14ba0cdc7490481 0x6c2af819b0282) (w 0x11d41ee83db0b5a 0x1141bf80490b8a 0x117200dc5c10b86 0xf04381404583e6)))) (q (q (q (w 0x1c3dd4049811e 0x127c2fe400d801a 0xc6c2f841418a3e 0x1f943a9419b8bd2) (w 0x6fe0de824e834f 0x13ea0efc0f10a6d 0x2d20f1c109038a 0x71435840b5873e)) (q (w 0xf4431f87fc83fb 0x8762f3818e83ff 0x87e0fc81ed0821 0xa42110c22910cd) (w 0x89e431822108de 0xfe207fc0ff04ce 0xe8c1fd4239861e 0x90e0f987948483))) (q (q (w 0x524134819f0aed 0xa0611b841e84ff 0x6a143c02d0695 0x8bc0c5429984d2) (w 0x634010818a857b 0xb263f581a68043 0x1f8a16dc0fb1111 0xc7432442dd8e8e)) (q (w 0x1b041e8854085c7 0xc82175c7470fca 0x1fe375841100fe 0x166211ac2350d11) (w 0x204c00d42ef802a 0x182c12b820910c2 0x20b400d4209821e 0x8240a481810a3a))))))) (q (q (q (q (q (q (w 0x15a0c0c10f0c16 0x43c0c0826f04e2 0x15c0f982128303 0xa64087860b10c2) (w 0x45c2ec80ea8413 0x524429426f8412 0xbd623485bc8533 0x82414c860b044e)) (q (w 0xbd2113c1810c4a 0x1a140748625044a 0x1764113886100ae 0x8240c0810f0c16) (w 0x219443840e984de 0x82607482148303 0x62c3f3816d00ad 0x54c074816d83e6))) (q (q (w 0xec07541f38412 0x7cc00185d90322 0x150a075c0e902a6 0x8240e480e900be) (w 0x3ac0e884cb0c16 0x6a02fc0e9042e 0x6a074c0570452 0x95a074c0e9044a)) (q (w 0x82c074814902da 0x844074c05f041a 0x99c340805681d7 0x3a4075810f0036) (w 0x5b6306801a81d7 0x3ac0e4820f0316 0x17c36d860b0bb2 0x64401d867c81d7)))) (q (q (q (w 0x3ac12b825b041e 0x32075c05f0bb2 0x176400d82670d42 0x3607581490c16) (w 0x94400681870421 0x118a006c0eb01d2 0x54c00f84cb012a 0x7240b6405f80be)) (q (w 0x182c0c7821103a2 0x3402f80e90bb2 0x60400d405f81d6 0x3402f81170996) (w 0x3607580e902a6 0x17e19a80a70671 0x2560b8845707c9 0x6c315810b0c45))) (q (q (w 0xae091802a814f 0x3fa074c8551065 0x9a42c040eb844a 0x3fe431819f0292) (w 0xa5c14d83b50ba9 0xbc16880688247 0x203c0ee402f856e 0x96c12c840902ba)) (q (w 0xe34098865482db 0x77602a864e8303 0x1ec141860d0315 0x1a94285810f042a) (w 0x4c40c541f38bc2 0x43c0f981d30f22 0x320f9c6a50a16 0x363c883ab08ca))))) (q (q (q (q (w 0x594435885100c1 0x142c3b1886304d2 0x82c352801f0392 0x18401d86e68413) (w 0x654403886b0c6a 0x8240e1820b0d4a 0x7ca00fc1d3003e 0x21a44018251001a)) (q (w 0x82407a801f0346 0x3610581c903a6 0xb542be401f8036 0x74c3c883b1055a) (w 0x684285403b8392 0x1860e484f70316 0x7440d0c02d0131 0x70c10e801a8387))) (q (q (w 0x74405d820f0392 0x69407140bb803e 0x224c10e869509b6 0x25c3c0820f0392) (w 0x69610586a50176 0x147c0f9c4710a49 0x66c201420980aa 0x1334423862108e2)) (q (w 0x34424984950d86 0x66e1f980150412 0x83620a833b0036 0x4dc10681b30035) (w 0x37a09bc2d5088e 0x5bc12d845f0182 0x12e138804b09b6 0x724025886b1005)))) (q (q (q (w 0x6ec03380dc8097 0x9c400a85871006 0x1c02580e300cf 0xb543c881370097) (w 0x83c04581d3037a 0x694352801d0f02 0x2ec04b820b05a6 0xebc02540df8392)) (q (w 0x37c224844b0866 0x694352801d0f02 0x25c156820b05a6 0x17ea00ec1c90176) (w 0x4c40dd404b8d3a 0x3040cd856f1036 0x21ac0eb80b7082a 0x654136880302da))) (q (q (w 0x7440de801b0046 0x2ec04b808b0392 0x74c0d2820b0d4a 0x1bac3aa845c81bf) (w 0x1a9405f8431084a 0x8c00d40bf86de 0x2fc30284710c4a 0x82c04b801d0012)) (q (w 0x8e05d81d301be 0x6541d58417000d 0x37c011844f0f22 0xdbc10586a50392) (w 0x2da003c1d30176 0x8e3a686970ba2 0x18042f2877d0bdd 0xe7c0118194812f)))))) (q (q (w 0xe5c1d3837101de 0x1a9400e80070732 0x82c0e481d103a6 0x2ec0128009041e) (w 0x183443b8188800f 0x8e1768038803b 0xe6034816902b9 0xa1a030c15300c1)) (q (w 0xc0e140b78562 0x1c10586a500c2 0x12c04b4061841e 0x4c401d40978c02) (w 0x1e4400f85130312 0x83c10581c903a6 0x7e003815300c2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(3,9187320822455002652810),(6,75262753556496865658331279),(8,1026919682631073939),(10,139104932995265),(13,192),(14,310369756325761761585210019723645360947342),(15,76171513956544093009338519),(16,8486322025807343861928),(17,111611974221965),(19,8560329705972183711912),(21,9740205157030922625030),(22,1425561),(23,37887399687702333822171507468845301900),(25,9335174031757284933784),(27,9335174000970690896024),(28,4746598883509989897574609851596936),(30,9335174024610325127337),(31,1062978716488294539),(32,9335137998015349399721),(33,914334090999971996),(34,1139544860908789941),(35,1139543209829400749),(36,4243161012903637893145),(37,1053968764360220768),(39,4807475826508591366795195292188810),(43,1080962878159519856),(44,9003105606937009897652),(45,7674638264414590042248),(47,12618392664777339625542),(51,42041886164590652981927771751224377488),(53,8929246551057766998185),(59,1121528813870317752),(62,1139547611231649980),(63,76473561196214090502463666),(68,833213763510747162),(74,130307833176253),(75,73148646198792257899216918),(77,1139547609419407541),(82,121508585685149),(83,16644980909),(84,626471715551056932223935971484),(87,102265050841115),(90,136905372786883),(91,119310770569390),(92,1044962120432017583),(98,16107151456),(99,76472970675220451356410024),(103,616567590478459443214514765992),(105,2213875024314650247182),(106,1085497264380805272),(112,76473745663674068514472104),(116,564558995484836350279630028968),(117,869297544702107823),(118,58639506973911307412193423),(119,124806650757288),(120,34759975017706603029930001),(121,873797843311214726),(127,869297544702058669),(128,8412544060560386654376),(133,1139543762806513837),(134,4706091010450892527194492555943958),(137,5132063722038993922395282962063532),(141,76473450479738993033724076),(142,1035923583082487942),(143,5050919227134030554134161994924200),(145,199027308986435),(146,163354646046384696539016463816118745096239),(157,41377130308686209539849217613772472488),(160,70727473542144631037624367),(162,2170465435547780508135207559380998),(171,96768768655499),(173,138550948364315),(175,1053944578930204810),(176,321265438430319699119964784956359499186314),(177,9002812801486598889555),(185,138554573168781),(192,1139543212648169641),(193,73148535419304704906485931),(202,2064624),(203,9298212957725321977899),(204,10470252679),(208,95667646251142),(211,8929070911222122463402),(216,8633945524040772264110),(219,132506654679185),(221,8855504605810728960144),(223,1414228693244788762),(234,614061785242683180695452770346),(235,9335151511563211866289),(236,1139544311153205436),(237,1089973376620331187),(238,216198623455821841),(239,376368532102254262260781670417),(240,9335043399330544656560),(241,2353044271366085089298874074783786),(247,1139544861915488429),(249,131951059804176),(251,211692274780913678),(254,284752808613771781502900035606),(255,76473450479740094089068732),(256,10200997911),(260,131951059394575),(269,76472970648196653763477643),(271,133604757184693),(272,869298094457872553),(279,76473745663680668939780263),(282,8892199941622327533721),(284,132506990280849),(288,1085494517749383337),(289,136904768463029),(302,68915893003518413156712602),(304,1103507265045233832),(305,69520355917831526730317998),(306,76471679376112044857458838),(313,9298244509318174482601),(319,873804443132747949),(320,1121529913448865973),(323,119311240331438),(329,55011733120625824814743566),(330,1468229558448218118),(338,1139544861982597307),(340,1135039063264878779),(343,31435871654542306642878486),(346,1414180314800414770),(349,828762948898070675),(350,5132066197314535751308738464964778),(351,936859786657513607),(352,9187577560622870315190),(353,69520909383212929630978182),(354,891425031574052344718489354278),(356,5132063721130307070606631761248429),(357,127007620407462),(359,74962256293718160435437736),(363,977373488317800582),(365,9335174029561348718773),(366,9335169527061367193785),(367,75264044855604722401665196),(368,8707921672960638042284),(369,75264524642088524738633898),(370,98967590600800),(373,76473450263543670596026540),(375,9187564022332639903798),(379,103366643605651),(381,810742502202245148),(387,1085492868750647490),(388,1026937277300359313),(390,3547423),(392,4908922536848503224489126426689708),(393,8523269561548874842287),(396,130302598029450),(405,1121530462466408600),(410,12618090910408166268998),(414,16644243545),(417,1121515066753458342),(419,8633923006042299809964),(420,9335174016363987919017),(427,614092315121309640780722897090),(428,1558314196654506013),(429,1139547611231781052),(433,75264524556531677361873069),(437,76171514204269011489185972),(438,15705358563),(439,16242229475),(440,16242262243),(441,4746653355894328173782950527434919),(443,623997044361407791257462661287),(454,1139543212648169648),(462,132506721984657),(473,1117024664621220008),(487,9335137975471669878941),(495,75264524475458637060735145),(496,623997044324478254521815269548),(497,9335151511563211866284),(499,1135039063399170220),(505,1425454),(516,1053939631262097546),(517,9335137971074227364009),(518,16376553667),(521,136905372278929),(523,1085496717980688557),(524,13724936103172250435636),(532,1121515068766822581),(534,1288077326143430681),(535,8929061902373466005673),(536,1139547609755197624),(545,12215058455),(546,8633913992795529773222),(550,1932094271880814609),(560,76473450484243692709707952),(571,157234122432534),(572,14499591230488700059682),(573,3449113),(574,15089887040847405711394),(575,3449143),(576,3800277003555106373649),(577,3514655),(578,3547451),(580,3514649),(582,3187015),(583,626472924439766858985140256943),(587,133605495578802),(588,1121530459983323305),(589,11142297321521979711530),(590,2028404384168011861222355525255174),(593,846779546028261515),(596,396364600662237198),(598,3547439),(600,16624574905800796888285198),(603,3547447),(604,32340979549720044529565710),(608,1139543212648317098),(610,1396163716999208998),(611,1094477526070509718),(612,3514715),(613,1080944184179867760),(614,3449175),(615,3514711),(617,414381199000559638),(619,106114683740217),(623,1116972981198831736),(624,1288061932712206361),(625,3449191),(626,11585073225236054728730),(630,544983389170769934),(631,3416427),(633,3481963),(636,7158165463545855164550),(638,287236849716500806075570077743),(644,3449209),(645,1026919683100868776),(646,1080943082922696719),(647,132505983885488),(651,76473450479738993235148974),(652,8486322008206566809616),(653,9150639005139001606187),(654,1026919682631098536),(657,73450656103665879947215002),(661,74959009283906837427200087),(665,1121502422369714342),(675,623997044324487282064853745838),(676,10469466139),(678,133603750527158),(679,70727916101855220691492878),(684,15772459210),(685,134702322532448),(688,133605831188693),(689,9187573055923462774873),(690,111829918476942290041921591),(692,80273610948704),(694,1932094823784398907),(695,1139540462862344379),(696,157236605706262),(698,106115489013809),(699,7158183480145401471146),(700,1135006073687965820),(706,252231819058159630),(710,127008962429102),(711,252231818252861462),(713,1139543212648112304),(715,16644489270),(718,7121285487298574753916),(719,14832705692),(739,3481903),(742,27808651491857247890653213),(743,1085496718383251629),(744,9335079443521531822237),(747,1121528812863496361),(749,73753440915803519813378070),(753,8707921672960839467182),(777,136351522848936),(782,1117025211692515505),(783,1117021362125758507),(784,1121529361075159137),(785,2031856),(787,133053859905633),(789,2064632),(790,783705507583754289),(792,2941231),(793,157236270161942),(795,2031706),(796,9335174031210683621558),(797,3579078225699868483609),(798,3481959),(799,15839617219),(800,828762948495417479),(801,252231818252861465),(802,216198623455789070),(803,1288079527045980215),(804,1121530463808970936),(805,710635920009830720334532567054),(806,8965991420966902775942),(808,837771247731761298),(809,139104596893867),(811,216198623187353614),(812,1139547611231568050),(813,1139543212648317130),(815,9003105606937009922230),(816,75264635336085756714516649),(817,3416379),(818,2580767),(820,1117024664621293736),(821,129205704016046),(822,8855473083357954695207),(823,16980418780),(825,396364600662482970),(826,837768498281513018),(827,76473745663680668939722921),(829,132506990485680),(831,16980418748),(832,869297544769192109),(833,1139516821147631770),(835,103366643826827),(836,1085473625686343855),(837,18136064262251954405949466),(838,18136064257745605194104854),(839,1139547611231699122),(840,1094504467595583658),(841,3416411),(844,2031729),(845,15503745190),(847,16644882534),(849,869297544702107818),(850,16711983288),(852,132505715417264),(853,7158165463547868733606),(854,129206173802669),(855,131955691233424),(857,94905289007684416478355482),(858,74960522106096258035064984),(859,31131869222130632009891854),(860,3449203),(861,1418697662014439474),(862,103366643761203),(863,8597218666330316988586),(864,102816753819802),(865,3416435),(866,2941243),(867,34758831188952051322503190),(868,8633913992245169733770),(869,75264229480686291741327529),(870,76171218835662161023672476),(871,93698687838172068329078806),(872,851282596369686674),(873,216198623455789073),(874,139102985822269),(875,1139544862318485724),(876,139102986346675),(878,139104060407989),(879,103915594293390),(880,96218677321867),(881,86),(882,1085473625686335657),(883,1139516821147566234),(884,1139543212648366256),(885,1139544860908855483),(887,8412692695292619317442),(888,9298280542513911234761),(890,1058442130840731787),(891,136905573728361),(892,869297544030929050),(893,10201784459),(894,1396214294534086678),(896,8154384215269987958920),(897,157236001456153),(899,1292566082363932698),(900,3210003717241516040217),(901,252231819058135054),(902,1085497268139204777),(903,1121528813870252208),(904,6752296554381175873682),(905,391843957598208026),(906,23018520590),(907,4243161012903637884942),(909,1950088878576943126),(910,96768767647783),(911,8486331036855090659496),(912,157236001693722),(913,1121523315976634537),(914,1121496924475957398),(915,70729097265498520244568235),(916,1139547611231781084),(917,7018491220543442926857347916062746),(919,9187577558973266985127),(920,114910777696422),(922,1558296054712582203),(923,806229551289401399),(925,101167352135815),(926,1121530462130938039),(927,108203104088588605979025455),(930,1121502422705299632),(932,9187505488733100589209),(933,1121523865061171353),(935,1139547609687875765),(936,8633945489401927565418),(937,8929070911221921120426),(939,1121523865061089449),(940,9187564045974489211056),(942,1121529912375124149),(943,1121529911972421813),(944,1139544862318100653),(945,869297544769175725),(946,76473745663680668939780273),(948,8892353066758370107560),(949,1139535513248047272),(950,9335169500120178032760),(953,1139516821147631786),(954,157236001693710),(955,1139544312226742453),(956,1085497268072095913),(957,1044962120431968425),(960,101167351849095),(961,12618090910408166268950),(962,11437373169657520111641),(968,9298280542513306992820),(973,16912924726),(974,96768768688273),(975,1139547611231748280),(977,1058449279075868826),(979,1094478076094881962),(981,1121529913046163637),(982,103366643761299),(985,1103514961828012178),(990,1053944573828915243),(992,16913399905),(993,1085473625216540847),(994,15369437304),(995,8855491099955487432747),(996,11437499272096421175334),(997,1085473625619234989),(998,1139547611231699154),(1000,1072111691360620170398830813226),(1003,9335174031210683580598),(1004,8412526042313250930856),(1005,1035927976296177703),(1009,9335169527061367193780),(1011,101716571013289),(1012,76473487157030168680571050),(1014,6862977020473640075402),(1015,9335137998015349260457),(1018,73146948904731627220058258),(1019,626471413208682846405227020459),(1020,1058470170803527855),(1022,76473265980763713637466300),(1025,1139516821147680944),(1026,1121528814205984944),(1027,9335174003719671251113),(1028,1139544862318485692),(1029,75264635322574957832405161),(1030,8892375604000108069040),(1033,1139516820946280621),(1034,128104850071694),(1035,8929061902373466046630),(1036,76171514199766510232502441),(1038,70730536080009972552138919),(1040,16711983256),(1044,13208386729564038815782),(1045,129206173704365),(1046,1139516820879220912),(1047,8744810635517526139046),(1048,869298094457921712),(1050,96768767614991),(1051,16175112368),(1053,75264635363083714307678358),(1055,828762948898177171),(1058,1116991675178483832),(1060,85772310077578),(1061,121506437988496),(1062,132505178177688),(1067,9187564022332975931565),(1076,1121502422705234089),(1077,68915893003520062491336849),(1079,842274297670353043),(1081,1040432681274720431),(1082,69823878640316744065187990),(1085,11437499272096421175318),(1088,114362498007115),(1089,157240632238094),(1095,103916131229862),(1097,828762948562706567),(1098,96218677297287),(1100,96768768655495),(1101,216198623187353617),(1103,623997044324275582642374926505),(1104,238050106335258),(1108,1121528813870096557)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1640691,get4 s1640691 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1640691 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3400e80030341 0x83c003800f0d4a 0x360e881c90416 0x83c00184a30341) (w 0x68200ec1d1000e 0x944129821b0dc2 0x1c3528003003a 0x68200ec1d10416)) (q (w 0x1c001801d003e 0xeac3c8400783a2 0x21d41bb401d8462 0xee1c78790803f) (w 0x8c400e801f0429 0x1c0e481d30a16 0x1a941198820800f 0x18ac42b8194803b))) (q (q (w 0x74c11680a6803f 0x21ac03387e280c3 0x74c030876302de 0x9a407e80f50392) (w 0x7e00f80ff005a 0x1b94132800d0c45 0x9b433f850b0452 0x1792006c01f0392)) (q (w 0x343154061811e 0x8b43e2800680cf 0x7c0068067086a 0x3ac0878100800f) (w 0x3cc05a82a8801b 0x99c0d8815905ee 0x34080811d0d46 0x7e11684350f8a)))) (q (q (q (w 0x4e4017805303ed 0xa9c155886f00a2 0xd2c04c86fb01ba 0x111c131841d04d6) (w 0x45409487910eae 0xfcc00f80f7025a 0x84c04581030e76 0x1f14340800d005a)) (q (w 0x8b40038533086a 0x132c2388568801b 0x9b400a868705ee 0x8b4109873b001a) (w 0x11b426f400d800e 0x3434382f70ad2 0x7e003873b0426 0x3400f826d0c55))) (q (q (w 0x183c23685f8803f 0xa2412b4067801a 0x89407f80e90a3a 0x89430940bb8452) (w 0x1840fb40bf8452 0x131c380810300a6 0x212406e81990062 0x1084052859f06c2)) (q (w 0x1a1c22d87e308be 0x14dc0b2816b0272 0x8a4112825d0456 0x19c05f826904ae) (w 0x18ac006801f000e 0x18aa052c00d08da 0x2942ee862308c2 0x9a412b816502d6))))) (q (q (q (q (w 0x7c0038067017e 0x19c05d83f3001a 0x1aaa003c007003e 0x360d1810f0452) (w 0x62c355863f02bd 0x68c087822902ae 0x1f641448100803f 0x10bc20686aa80cf)) (q (w 0x19c0d1810f0452 0xdfc13d845304ee 0x7ec228804e80cf 0x84c06e807900e6) (w 0x13e27c81cb0576 0xd82039c3dd0c45 0xcc431183cf0a1e 0x9ec039845b08be))) (q (q (w 0x1ce23685dd033e 0x2963b68067003d 0x211411286890c45 0x1c03980a50442) (w 0x1f02039c62b08da 0x1b7c0b882ff07f2 0x67c3a2822d1026 0xfe406240a580e6)) (q (w 0x5c436f860505fe 0x67c11687451026 0x31631180bb814a 0xf3c1ee80a90ec1) (w 0x29e31580a704f6 0x2942e580bb018a 0x28c42640a5833e 0x1cbc39e81ab07f2)))) (q (q (q (w 0x21cc109862b0153 0x9d40f6888f03f2 0x7c172822504ee 0x1a6205dc0a5000e) (w 0x17fc0ca845b084e 0xb9411280bb0d12 0x2ee00380a5003e 0xb3a062c82d0329)) (q (w 0xd0c37a81cd06e2 0x37e112811910e6 0x11ac301809b0329 0x172c00682e50146) (w 0x322071c5ff014a 0x1e41f3817305e6 0x37404c804f010a 0x4e40df404f8df6))) (q (q (w 0x1e608b88950e76 0x31414680e3009d 0x17bc05980790176 0x22c2b884930cc6) (w 0x172c00682e5044a 0x13e00385a1014a 0x18142a5816306b1 0x1a24416827503f2)) (q (w 0x179402781ab0f86 0x3417282250bde 0x124c34980a50b96 0x1c2d0808b0ae2) (w 0x93409c879c809f 0x2b423b84930cc6 0x364148854b04be 0x1c2d0804f0352)))))) (q (q (q (q (q (w 0x172c00682e5044a 0x1a62027c08b014a 0x1f0c0f885ff1076 0xb94112804f0426) (w 0x13e05285cb001a 0x1f0c0f8883b00e5 0x1e6112804f0426 0x652027c073009d)) (q (w 0x28c01940738356 0x13c039809b084e 0xce03c8225051a 0x1cbc05483ef00b5) (w 0x37437d82b100a2 0xea405182d70696 0x13c121872f0e7a 0x224c03c80f7014a))) (q (q (w 0xa440fc888f04ea 0x37a019c2250066 0x190405180f300ba 0x6ac41f807901ee) (w 0xcc08c869b0626 0x19a415f405d844a 0x1abc0c140858766 0x21439e83a50696)) (q (w 0x1b2405c83990786 0x1bec3888781004a 0x20fc07b80070132 0x21cc0e681f10356) (w 0xc4c0d4807900ba 0x89401981190d36 0x8b400e8100804b 0x26200ec025014a)))) (q (q (q (w 0x224c10a801301ae 0x7c0068067050a 0x7411081a3021e 0x294012804f045a) (w 0xa1c3ab400d800e 0xf9c09682ab0562 0x4c03d83df0422 0x8b4006802d0132)) (q (w 0xaac35483e6803b 0x111c1b5841d0696 0x7410a812d0eae 0x1f14080800d005a) (w 0x65200ec22d086a 0x8b410a812d0e1a 0x961ef8194803f 0x7400f80990026))) (q (q (w 0x10d43e28101005a 0x9200ec22d001a 0x1f14080801d0012 0x65200ec22d086a) (w 0x1f14080801d036a 0x205a00ec22d086a 0x7e01e81290cee 0x17bc21686650569)) (q (w 0x168429b85e50a96 0x154431d853a804b 0x9423885e90be2 0x1ca418c8069060a) (w 0x37419581350f02 0x106c3cf86fb0132 0x85440b81bd00f6 0x97c006802d0a66))))) (q (q (q (q (w 0x5400f829104fa 0x1c21a87c50202 0x14ea012c01d045a 0x18842f485f10e2e) (w 0x1c5c300403388e2 0xcc29b85e50bde 0x374028802f00a6 0x5421a87c50df6)) (q (w 0x8b4148827d0676 0xd241a582ab054e 0xbe006802d000e 0x50c1f687d10a05) (w 0x17f427e804b0802 0x16842ff85fb0c02 0xce003800d07e6 0x186c12483690d75))) (q (q (w 0x18842d286150f8e 0x1c940de803308e2 0x5400683f3005e 0x8b4148825f007a) (w 0x114c03585e3000e 0x1cbc1178415084a 0xf400f8291004a 0x34080801d002a)) (q (w 0x8b421a87c5000e 0x7e0308632803b 0x2cc12584bf0906 0x168401685ef0a6e) (w 0x652012c007001a 0x1a4c39a835308be 0x7c415849305b2 0x64c01685370282)))) (q (q (q (w 0x341f985a102de 0x97c3a281ad000e 0x226a017c5ef003a 0xea019c51f0c5a) (w 0x1acc2fe85e30d22 0x11dc30284930cc6 0x9ec0b38171015a 0x6b406c82910a96)) (q (w 0x1c2d083f30066 0x3407a871f0bfe 0x84c04582110206 0x740178025037a) (w 0x5c406a4025845a 0xbe0d7829104f2 0x8b4006802d004a 0xb40174025803a))) (q (q (w 0xbe00e822d001a 0x5f42f8844d0955 0x149440b80550206 0x64c0b781ad06b6) (w 0x6542d2827b0e8a 0xfcc0128471005e 0x741168007001a 0x29a012c623003b)) (q (w 0x1ba2017c1b90b96 0x50c10885fd025a 0x97c125824d037a 0xb9406c82910d9a) (w 0x940dc802f017e 0x7c24986630166 0xb429b801d0bde 0x1c00683f30b42))))))) (q (q (q (q (q (q (w 0x37413e862a803f 0xb401282e50dca 0x7e006801d003e 0x7c017c1af014d) (w 0x7e2e58025003a 0x3740da830f0719 0xb431586e504fa 0x183c01780bf0202)) (q (w 0x3400f846d0bba 0x17aa01dc025003a 0x154c01d861f0e12 0x404372825f04fa) (w 0x169c29e802f017e 0x11b431585dd0c1e 0x1c00e8025003e 0x75200ec00d005a))) (q (q (w 0x11b42d385f30a36 0x5042f7401f87e6 0x64c0dc801f0b42 0x7e1f9882d002a) (w 0xcec0de81cd012d 0x18ac324873d0e3e 0x14dc2ad85e5011e 0x7c11280f7005a)) (q (w 0x96003800d003a 0x14a412f81b91061 0x192c3318055049a 0x56c0cb87030926) (w 0x1d442d4853f0bda 0x7c012846d08ce 0x894006802d07e6 0x7e00383e9003a)))) (q (q (q (w 0xdbc108838f06ad 0x202421181f10856 0x3ec13b80150236 0x34335801d044a) (w 0x3dc0674025800e 0xcec02485ec8077 0x56c01d811f0c52 0x119c315853f0bea)) (q (w 0x7411280f7005a 0x1c006801f004a 0xb841f88830807b 0x1924223836f0276) (w 0x89407d80f70076 0x7401e855b0c56 0x7c0128007001a 0x187c23685a0800f))) (q (q (w 0x9dc01b401f8a36 0x340168623032a 0x1e003801d044a 0x3609586c10a39) (w 0x1dc19686a90695 0x304021401d8c92 0x9b43b986e70db2 0xde20d81d6804b)) (q (w 0xee28f846d0a4d 0x1fa201ec0ad03b9 0x189c00d404381f6 0x12e33f87fc8093) (w 0xb22027c0fb05d5 0xbc00d405184e2 0x14607d8050805f 0x1fa02ec39f07c1))))) (q (q (q (q (w 0x19fc063406184da 0x22a402e406784da 0xbe41e4405d816a 0x1e636c850a80d7) (w 0x1ee2a487071105 0x1d2a03fc0ed0321 0x24c37140858e92 0x23e2a480ae8117)) (q (w 0x198c43d84d709c9 0x25e24a847f0926 0x198c27286d50ac9 0x4ac14840998d86) (w 0xa54246848a8137 0xc940f380290106 0x1c423d809f0142 0xd0406884ed092a))) (q (q (w 0x5c23d80a08053 0x16140688029092a 0xa61118341011a 0xf2a022c1f50089) (w 0x1c60aa82a3053e 0x20e40282f10e1d 0x1da2051c35d03b1 0x197c22440a584e6)) (q (w 0x2a613387a6814f 0x2a42858677100d 0x1062057c41b00c2 0x102401c40b98a0e) (w 0x18040ef85e48073 0x1d4205dc51f0bde 0x2fe00d846d08ce 0x7f2062c4670a95)))) (q (q (q (w 0x23431940c78636 0x39407383b68193 0x35604686d2819f 0x1d4a024c0490c01) (w 0x1c0aa87f9004a 0x37e2c981fe804b 0xfe2071c42b08b9 0x3a633d80e78096)) (q (w 0x3ae07a812d0889 0x1dea06fc0df0719 0x9b401240ed8262 0x1f2438e8248804b) (w 0x3ce0e284b7090a 0x11c429e80150a75 0x119c29f80f788da 0x3fe08983e281fb))) (q (q (w 0x203202dc03100b5 0x7d421082450266 0x9fc16f800700c2 0x15dc12a82910cfe) (w 0x9fc16f862304da 0x40613682910cfe 0x40434188990c99 0x9b42bb8153030e)) (q (w 0x19c21180608203 0x19fc006812b04aa 0x4040c7400d84da 0xa4413f8577001a) (w 0x113c13f859d04da 0x10ea080c26d0522 0x163c24a83850a12 0x174c20a80cb0ce6)))))) (q (q (q (q (q (w 0x63c1cc806100a6 0xa7410c800d04aa 0x24007852b0bba 0x4c15182a10f9a) (w 0x113c2ce85310122 0x162c371826d0522 0x2605580070202 0x95c3f380a90a15)) (q (w 0x14c0de85848197 0x34004818f0d06 0x113c2ce85310196 0x9b414882190cfe) (w 0x2608080070b16 0x524291873704ad 0x1c2c5821901ea 0x1b8c14881010012))) (q (q (w 0x1fda004c26d0cfe 0x67c03380a90846 0x9b400481ab0346 0xc0c2cf83148013) (w 0x55403f81850722 0x941de836f00e2 0x55406082570f5a 0x1bac1f183d70f46)) (q (w 0x6a4004826d054a 0x109c311400d8356 0x6ac0d18067001a 0x4ac39883fa801b) (w 0x213402d40258266 0x167c18c80dd0332 0x19c36080450182 0x9b4148859d004a)))) (q (q (q (w 0x3fc0a982dd089e 0x1c24781a702aa 0x9b4004800d0522 0x340a48042801b) (w 0xca004c0070012 0x361f984710fb6 0x14342ca866d0961 0xa4a006c3f3001a)) (q (w 0x167c018803900a6 0x12400680d90612 0x1c22181390dc6 0x16542388590804b) (w 0x42c01380248063 0x19fc0a88371029e 0x194c21f856f0662 0x3ec0b587e3047e))) (q (q (w 0x4c34181bd0432 0x59414887f5000a 0x24003826d0086 0x3f429b400581ea) (w 0x9e3898030804b 0xae408183970cd9 0x11c419f86730b1e 0x1f6a019c00701ee)) (q (w 0xcc2c78103072a 0x1c37184430062 0x42c00280ab07e6 0x10fc0a883710012) (w 0x5ac3f1823f0ca6 0x594148821901f6 0x1613680070086 0x194c0b2841b0d69))))) (q (q (q (q (w 0x1ad2019c26d000e 0x1c2b7807d0376 0xb201cc0f504da 0x212c01c40438012) (w 0x244018047035a 0x1402180330df2 0x91400a80268073 0x1be405580f501f6)) (q (w 0x95c0de80390432 0x9b400280430066 0x2ba002c0070dc6 0xf8c31c87d7077e) (w 0x19fc003841b06b6 0x9e00a800504da 0x3b434181bd0019 0xd2c06e82cd0182))) (q (q (w 0x2422180150896 0x4e4098812f0662 0x1403388070366 0x9b401380070ea6) (w 0x4bc24c400d884e 0x140068067100e 0xcc0f5832a8067 0x1d40434033801a)) (q (w 0x8dc0fd40398666 0x201c0d980dc8087 0x30401c804300ce 0x9b4006803304b2) (w 0x11c42f7400d800a 0x1b4c28f40338be2 0xe436981f28073 0x9b43a787530272)))) (q (q (q (w 0x110c00a800707e6 0x64c01380070012 0x1d3c03388070366 0x1b3a006c005001a) (w 0x7dc24a813908fe 0x182013c10901a2 0x188a01cc423039e 0x1c2214045801a)) (q (w 0x121c015849a808f 0x15437380010272 0x163c01380ab006a 0xcdc03682c7002e) (w 0x133c04f80a10672 0x12cc25a85c70912 0x164429b8223040a 0x1f6c2fd85670b92))) (q (q (w 0xcf41f9826d0c06 0x2400386e3001a 0x19a000c46d008e 0xe741488133009e) (w 0x149a00bc26d0372 0x1400480170002 0x9a000c045001a 0xa4254402b80aa)) (q (w 0x2f4015861700aa 0x9b4000806301ba 0x1b8c006833d07e6 0x1452000c0470012) (w 0x14e40138055002e 0xfcc002826d0002 0x60238009008a 0x5e003800d0b2d)))))))) (q (q (q (q (q (q (q (w 0x4341a340018002 0x4cc31180278fde 0x6cc14882190256 0x13c148402984da) (w 0xa403380450372 0x9b4371833d0886 0x1c00680050012 0x17ca014c0170002)) (q (w 0x1c52015c52701e2 0x14d428a878300aa 0xd4236802a806b 0x2437183f30176) (w 0x124006833d0052 0x4ac01340298072 0x6d41d182910432 0x9b4371802900ce))) (q (q (w 0x400b80050012 0x1c221800d067a 0x24016800d0c46 0x1f1c23887bc8003) (w 0x161f9801f002a 0x11c429380150a49 0x14369851f08da 0x11c405f400987e6)) (q (w 0x119c0cb400d8bfa 0x5dc00d80050b42 0x512002c00d0286 0x41408381c70382) (w 0x15e200bc2050406 0x65200fc2e508ce 0x14013c01b0002 0x95c13580dc8053)))) (q (q (q (w 0x1409c8585037a 0x27402a80630036 0x6d442580788057 0x18ac3b986e71006) (w 0x27403181390c1e 0x1410c87cb0446 0xd6015801b0052 0xe62fd84670c31)) (q (w 0x195c00f810905c6 0x9ac1488193036a 0x1f2c01a801501ba 0xa409c802b0432) (w 0x154031801b000a 0x119c2e4402b813a 0xd600d80150bbe 0x11630884670bed))) (q (q (w 0x11e2023c1770059 0x14da027c4eb03ca 0x13c1624047808e 0x1cfc1b48207024e) (w 0x5c2a386190212 0x5dc003804906e2 0xfa4006813d01ca 0xa400a8045086a)) (q (w 0xb407e40178036 0xac00d8177008e 0x200c0dc803a8057 0x125423f82030432) (w 0x540de80ab019a 0x11600d87730dce 0x7c1b884070ebd 0x1c13986490a8e))))) (q (q (q (q (w 0x11e00d87cb0c56 0x6e4027c4670a3d 0x99c3d58291002e 0x11fc01480350036) (w 0x6d440c401789c6 0x11c1b68017003e 0x18ac0bb801b0f96 0xa4002802b008a)) (q (w 0x1af410140178272 0x11fc00b82190516 0x5e09c80050036 0x6c09c828b04b5) (w 0x11e0278528806b 0xa44027c267003d 0x1f2c02381b90826 0x125406680ab006a))) (q (q (w 0x11400d862b002e 0x4e401480050056 0x165c23382ee800b 0x5e00d80070b22) (w 0xa400b808b0009 0x6c134804e800b 0x96012801a802f 0xa624d86310e7d)) (q (w 0xae00d80070f35 0xaa01ac6f70051 0x81c37180458126 0x126c08484a708fe) (w 0x7c432480390056 0x6f4315801f046e 0x6c0d781b50326 0x16e0168024809f)))) (q (q (q (w 0x542cb8177011a 0x14027801b000e 0x6c0bb800880c3 0x13c0dc81930002) (w 0x26030801b000a 0x652027c38104c1 0x2c20440618012 0x75c16d87530f66)) (q (w 0x18e01b801b000e 0xdc03182db03b5 0x5dc00d80070c46 0x39a004c0610012) (w 0x1b8a030c2ab07b6 0xd9c1db84f51142 0xadc2e88561011e 0x18e00d80070a9a))) (q (q (w 0x1c0ed80510621 0xc1a028c1eb0036 0x8ec1fd884d0146 0x19e33f801b0266) (w 0xf741e780db02c1 0x184033850b048a 0x432880130016 0x1c00a80510cfe)) (q (w 0x6c14881eb02ee 0x244371400b8012 0xedc27a84b70406 0x194404087cd06ce) (w 0x6f41ad83cd004e 0x1c018800d0432 0x6c311823f004a 0x4c00081da8027)))))) (q (q (q (q (q (w 0x7ac00280070016 0x2e004801b0522 0x2202009c0ad049d 0xe415783b90572) (w 0x13cc387839b079a 0x12cc187839d0472 0x14c02a8203008e 0x65400d8585011a)) (q (w 0x8fc012802b0c56 0xa4410c800d0c56 0x240de80050036 0x23c04440098016) (w 0xbec01e85208017 0x6d40dc80110cea 0x162008c01b0326 0x9041b683f908a6))) (q (q (w 0x1b440ed86130022 0x9b413e827b002a 0x7b4002801b000e 0x5c400f40118012) (w 0x11c0dc84130472 0xf600d862b00aa 0x4402a830f0075 0x7b400d803d002a)) (q (w 0x11b42d340118012 0x97c2a740518b42 0x5402881bd0012 0x2400d826d04fa) (w 0x22a401c40618022 0x91c25c82850212 0x19e015862b04be 0x1b62d084670b51)))) (q (q (q (w 0x9cc01c808b0d6d 0x6f4002801b002e 0x7a038c02b0012 0x42413c803904e6) (w 0x1c403684b900ce 0x6c00880610056 0x240f6825f037a 0x202c0774011801a)) (q (w 0x20420d87cd06da 0x9b413d86d103b6 0x6c0038623032a 0x24008806183da) (w 0x151c14083708013 0xce2008c007073e 0xb2c15c82b70ac6 0x1552033c103072e))) (q (q (w 0x11c06c8071818a 0x7dc2c78055015a 0x86411f8025011a 0xac315801b0522) (w 0xac084800500da 0x94055864280eb 0xa4410c823f04b2 0x18ac004801b00ea)) (q (w 0x1b8a03ac02b0212 0x15401580798eea 0x126c2558483008e 0x6c03a81930372) (w 0x131203ac02b000a 0x86425b84cd00ce 0x110c00e84f509e2 0xf3404283b70dc6))))) (q (q (q (q (w 0xfec1b383710106 0x44052858d07ee 0x1c1cf8547016a 0xf40fb40118036) (w 0x4401c80750212 0x5dc002800d0c56 0x760158025011a 0x1c4056870709c1)) (q (w 0x6c133827500da 0x9400e825f0056 0xac008803900ea 0x5dc002800d0c56) (w 0x15406d8046803b 0x1b8c056809301a6 0x99c13a806d00e2 0x1d400d801d04be))) (q (q (w 0x18ac01580110072 0x760028177001a 0x5fc255848300f1 0x42403a801d007a) (w 0x18ac01580110072 0x460028177001a 0x184c15b827701c5 0x6c00a83dd07b6)) (q (w 0x1b74309401d8cde 0x7400d80150ef2 0x1a6c1d183a1005e 0x42415c869f072e) (w 0xcf40fb84a90206 0xb401286e30886 0x140bb803b00aa 0x4400a80070b2e)))) (q (q (q (w 0x6e40f0401d8036 0x7400d801104ee 0xc00782c2807b 0x14c03483190046) (w 0x364012808d03ee 0x1a7c084801b01b6 0x184c0db83ad026a 0x8e418783dd007a)) (q (w 0x1400e81b9073a 0x1c00880150b2e 0x1b1412440038036 0x1772007c1c51052) (w 0x184a00ec5cb08da 0x8e00d827b04ee 0x6e414880d90015 0x6c00a80070b2e))) (q (q (w 0x1b4c2ba85848017 0x1b8c005803b00aa 0x5dc1a38051038a 0x2340118009000a) (w 0xff408580070b2e 0x9400d8011002a 0x6a005c177005a 0x108c2ed403d8002)) (q (w 0xbc22186370c26 0x14400e8007005a 0x12400d8015007a 0x4400481770016) (w 0xfe2005c00306a6 0x125c207830708a2 0xf341858062805b 0xb41b687790482))))))) (q (q (q (q (q (q (w 0x3e40038597001a 0x7401e81b50a1e 0x142016c01b002a 0x200c084825f001e) (w 0xe6c099869f0096 0x1c343bc83f90cf6 0x5400e80070b2e 0xe52007c01b036a)) (q (w 0x6c0da83a30136 0xe7402a803a805f 0x138c0bf873f0736 0xedc27a84f1095a) (w 0xbc34f810906d2 0x165c00683cd012a 0x12400d8007002a 0xc005802d06e2))) (q (q (w 0x3c00280090022 0xc005802d0092 0x440048005001a 0x2e39387728007) (w 0x3e2d284710b41 0x462a884710a95 0xb602b847105c9 0x5ec28c819d0cd9)) (q (w 0x1400d800702fe 0x6cc016402f8006 0xd2025c01b035a 0x4940f18219082a) (w 0xeec1db829707d6 0xa4252837509de 0xa621a849b06d2 0xd62fd84710c29)))) (q (q (q (w 0x824012808d0c89 0x6c213804b01ae 0x75c0c98003000a 0x2c00780ad0022) (w 0xc00d81770012 0x15e147801a80ab 0x112419d83350dc5 0xdc024803300ae)) (q (w 0x12c10440578006 0xe6415c8057084e 0x133c0bd81790206 0x93c25e84bf0b8e) (w 0x714014803500aa 0x1240c98005001e 0x2c001803706e2 0x2e00d81770012))) (q (q (w 0x23405980970191 0x198c00940378036 0x2440e2887b095e 0xd4c26980328027) (w 0x12e32c807d062e 0x1c2c00880d90411 0x12c02481c50026 0xf400786e30122)) (q (w 0xa4410c823f004a 0x24002801b0016 0xc2005c00d0006 0x4e00d80070006) (w 0x1634303400b8016 0x1a3c0ce80490052 0x182430585a30a42 0x140bb800706f6))))) (q (q (q (q (w 0x2c13680030012 0x382014c0130036 0x12e347841b0cc2 0xbe0018209005d) (w 0xe4c37182b900bd 0xbc39183a70676 0x12f425f85c7099e 0x3c01681c50492)) (q (w 0xa4025804906e2 0xc0048005000e 0x9b413b827b04be 0xa6009801b0016) (w 0x120c27080db0049 0x1240e28249097e 0xb400880f90096 0xc0048005001e))) (q (q (w 0x9b413b827b04be 0x4c00d800b04fa 0xc31140058052 0xe0018195000a) (w 0x1604c835309a5 0x1d7421486f1056d 0x8dc0164009802a 0x1dc37783968017)) (q (w 0x40c0848039016a 0x4e00d80150056 0xa62fa84670bdd 0xbe2e584670bc1) (w 0x1f2c1b785e30521 0x7c20e81af07aa 0x10fc1d58009056e 0xc0bb83a9073e)))) (q (q (q (w 0x6c1c08015005e 0x6c0d785ce8013 0x8f411b801e80ab 0x15422580578036) (w 0x6c00a80030012 0x11c009889a8013 0x940c981b90122 0x10f43a4805507c2)) (q (w 0x1b8c0048441065a 0x54017802b0006 0xa1a004c3810036 0x2415882ab02ee) (w 0x1dc24080388027 0x64c0dc80470056 0x15c37180450522 0x7e4009801b002a))) (q (q (w 0x4e00d8015003e 0x10fc17386ad0521 0x6c0d7805506c6 0xeac38640458562) (w 0x241e980450026 0x6c00a802f0006 0x2402b84468013 0xa1a009c01b002a)) (q (w 0x1b400b8043065e 0x12dc10381bd038a 0x4240bb878309a2 0x2402b86490072) (w 0xeac00f83a90056 0x4c19d801b002a 0x13a40de871a8087 0xd9c19383870822)))))) (q (q (q (q (q (w 0x5dc00382c1050e 0x192401c81090006 0x54015800900ae 0x4c1d4839b0036) (w 0x1240218028808b 0x1b8c00d8015008a 0x4c1d480b68087 0x1d24100404582ee)) (q (w 0xbc0158043008a 0x4c1be801b002a 0x6c00a80570892 0x59c03540138012) (w 0xf540d783f90522 0x10e00d80030026 0x13a425b87850dc5 0xa2022c367070e))) (q (q (w 0x12d424180910c66 0x1c16080490f92 0x11420b806d0012 0xe4084823f004a) (w 0x6bc40280550736 0x4c001802b07aa 0x10c10c801b002a 0x8f400540098dc6)) (q (w 0x15b4280400b8036 0xd4c019831b0aca 0x105420d845f0092 0xc413d81ef07b2) (w 0x3c00386e30006 0x2400d81950002 0x24c18d80048027 0x1632384930166)))) (q (q (q (w 0x1b8a014c6390ec9 0xa60148049000a 0x1c37180050061 0x6c0ca8001001e) (w 0x191a002c0090066 0x4241c384e9061a 0x1e7c01a83670736 0x1402486390fae)) (q (w 0x1b8c00180310066 0x654000800f000e 0x24009800b0036 0x5dc06a805a800b) (w 0xec0c980070b2e 0xf2409c80df0372 0x202419882b705d2 0x8c22f801d0cfe))) (q (q (w 0x188c1e8801b0082 0x2600180050c56 0x1ddc00483a106ad 0x20240d783310c26) (w 0x8c33f845f01be 0xf4400e801b0082 0x1431180030c56 0x2ac1a886368013)) (q (w 0xb8425286830d26 0x6bc0da849b009e 0x37c40483530326 0x165c0bb867f08be) (w 0x1a7c1e8801b000e 0xb6426081390012 0x1431586230cb6 0x9b428b400b8006))))) (q (q (q (q (w 0xc0bb801b0016 0x2e002862b0c46 0x142a5846d0aa5 0x18dc058872a8027) (w 0x97c01e805106a6 0x139c26484e9090a 0x1dac386839b070e 0x424311800307a2)) (q (w 0x2c1b380070b2e 0x9f400980090d3e 0x4e00d80050c56 0x4c36b8421060d) (w 0x18ac00e876b0302 0x6c00286230006 0x24005836f06f6 0x37c3bb861c8027))) (q (q (w 0x2c1bd836f0026 0x188c31583d10012 0xe00d8003000a 0x188c0d5801d01d1) (w 0x1600d800307e6 0x24402880c70091 0x1b8c000833d0822 0x9400d80070b2e)) (q (w 0x7415b83290c6e 0xf6c0d58219106e 0x8d434481f50f86 0xfcc00d83dd0c26) (w 0x2600286230006 0x241d0830b07f5 0xc1f9801b0356 0x1a240fa845d0c46)))) (q (q (q (w 0x6c00283dd0c26 0x26311800307e6 0xfcc0038373105d 0x2401e801b0006) (w 0x6c0d5883701be 0x141ee800307e6 0xf420540058c46 0xfcc3118689000a)) (q (w 0xb2002c01b0006 0xfcc0cf886905b6 0x6c00280150006 0xdc247800e8013) (w 0xc400183f307fa 0x2e00d8007002a 0xc5c23f86fd0cb1 0x3c06484d3092a))) (q (q (w 0x12403e8353004e 0xc4012808d0016 0x8fc10c8015000e 0x6c00480050522) (w 0x6c00280150066 0x1414782de8013 0x19fc00183f30036 0x2401482908017)) (q (w 0x5401980070062 0x4007801b000a 0x2c00d8005002a 0x194174804c8003) (w 0xfc1e4845f0186 0x5341ec818d02ea 0xfcc0048001033e 0x1ea000c01b0006))))))))) (q (q (q (q (q (q (w 0x4e4223881500a6 0x1f6400786230792 0x97c159850f05d2 0x9b413b827d04f6) (w 0x115c22a800307e6 0x16000801b0516 0x2622384310d95 0x9f412f807b00a1)) (q (w 0x14c00d800104da 0x9ec3ec80090017 0xa2c002855904ee 0xfcc22b863f0036) (w 0xc0400084550006 0x173400840138272 0x97c16c8033001e 0x41a9826d04fa))) (q (q (w 0x7600d80150272 0x9ec2ac80090fb1 0x115c31f845504ee 0x6c145800307e6) (w 0x7600e80050002 0x184c31188150dd1 0x6c000827704f6 0x74013c00307e6)) (q (w 0xfdc31140138026 0xdec0778009025a 0x9dc13d818b078e 0xfcc22b863f08aa) (w 0x400d828b0006 0x2a002c013000a 0x1ba402086bf0272 0x1f6400380270c46)))) (q (q (q (w 0xfcc13d80050cde 0x6c00082770006 0x120c39086e28013 0x2b400380310017) (w 0x9b4007827d0022 0x4e00d80150002 0x12409c86390579 0x4c25f84e5049a)) (q (w 0xc40078011015a 0x19bc004801505be 0x9ec12f8007000a 0x6c000826d04fa) (w 0x4146800307e6 0xa3400040058036 0x7a424e40098036 0x640a3813f00de))) (q (q (w 0x48c202840106ea 0x20a41c583b7019e 0x12ec31e84f30d72 0x1394345868d097a) (w 0x40c1e6812104be 0x1a7c0068369038a 0x3ac1fb882f0222 0x1400d826d0c46)) (q (w 0x8c00183f30012 0x2b42a940138002 0x9f431e88290872 0x2e200cc01b0002) (w 0xde421b81e908fa 0x1004072813f0646 0x12f427f8249080a 0x412f844f0032))))) (q (q (q (q (w 0xd3431b401986d2 0x13d428183b5080a 0xda4009801901e6 0x484006825f038a) (w 0x44434f8103079a 0x188c07583f7105e 0x24002801b04da 0x4011800307e6)) (q (w 0x4c02c80488027 0xfdc417881d08a6 0x24311802301d6 0x1400183f304f6) (w 0x4003827704da 0x2c25f40098036 0x12c024825f09ca 0x18413d802d01f2))) (q (q (w 0x413b8009002a 0x44056801b000a 0x413e8009002a 0x5401840058036) (w 0x1400d80070b2e 0x1400a800e800b 0x14400d800104da 0x6c000826d000a)) (q (w 0xf82002c62b0003 0x1afc01080f5047a 0x6ac0028001000e 0x2600d800307e6) (w 0x81410c805d0521 0x234068849508fe 0xe7c0418085004a 0x40c41b80050012)))) (q (q (q (w 0x6ac0c680530316 0xac00d800307e6 0x40ca8001005e 0x2e00081948013) (w 0x10fc0a48007014d 0xdb40b3868907ee 0x6c0d5816b100a 0xfcc0a680050016)) (q (w 0x1fb2003c0090006 0x18f402988290206 0x21ec0e284b30b0a 0x340a4806d0296) (w 0xfdc1cd8219029a 0x6ac0b588050072 0x1a2411f8025011a 0xc1f9800902ce))) (q (q (w 0x4002802b0036 0x340038048801b 0x7e400f40078016 0x15c14884490bae) (w 0x2c0d580050002 0x3600d800307e6 0x120c3ba88350d8d 0x4e40e28249097e)) (q (w 0xfcc00d81ab0012 0x401580930006 0x4644f8016801f 0x42003c0070019) (w 0x6c0d580090002 0x36002800307e6 0x59c0b587590d11 0x1400183f30036)))))) (q (q (q (w 0x7a008c0070012 0xf8414883ab043e 0xd2c193801100ae 0x400d86a9005e) (w 0x11da003c005000e 0x3403680ad0e0e 0x24c148807104be 0x1c015805701ae)) (q (w 0x14000800b0022 0x6c37180090272 0xc03983f2800f 0x1e00380010036) (w 0x34036800f0dc5 0x4402b829104be 0x12400280010036 0x4039800b000e))) (w 0xd800307e6 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h31 h39 h55 h59 h61 h64 h79 h80 h95 h103 h119 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u64 (R u63 Z3235 63) 64)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u103 Z2416 103) 111) 127)
  have u109 := (R u127 (R u111 (R u103 Z2422 103) 111) 127)
  have u107 := (R u127 (R u111 (R u103 Z2425 103) 111) 127)
  have good : Claims4 f s1640691 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1363 u31 31) u59 59),(R (R Z2934 u59 59) u61 61),(R Z4138 u112 112)⟩,⟨(R u65 Z452 65),Z1546,Z3335,(R u65 Z452 65)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u111 (R u103 Z1999 103) 111),Z3840,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1156,(R u98 (R u82 Z2587 82) 98),Z4027,Z1156⟩⟩,⟨⟨(R u65 Z126 65),Z1402,Z2997,Z4162⟩,⟨(R Z590 u16 16),(R u98 (R u65 Z1694 65) 98),Z3495,(R Z590 u16 16)⟩,⟨Z970,(R (R Z2112 u107 107) u109 109),Z3911,Z970⟩,⟨Z1212,Z2679,(R Z4056 u112 112),Z1212⟩⟩,⟨⟨(R u65 Z237 65),Z1440,Z3113,(R u65 Z237 65)⟩,⟨(R u80 Z701 80),(R u103 Z1791 103),Z3596,(R u80 Z701 80)⟩,⟨Z1037,Z2233,Z3942,Z1037⟩,⟨Z1239,Z2736,Z4077,Z1239⟩⟩,⟨⟨(R Z347 u79 79),Z1503,(R Z3229 u128 128),(R Z347 u79 79)⟩,⟨(R (R u80 (R Z827 u79 79) 80) u112 112),(R u103 Z1894 103),Z3786,(R (R u80 (R Z827 u79 79) 80) u112 112)⟩,⟨Z1075,(R (R Z2377 u109 109) u112 112),Z3991,Z1075⟩,⟨Z1287,Z2799,Z4102,Z1287⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1369,Z2947,Z4144⟩,⟨(R Z510 u66 66),Z1643,Z3366,(R Z510 u66 66)⟩,⟨Z935,(R u103 Z2041 103),Z3860,Z935⟩,⟨(R Z1176 u95 95),(R (R Z2619 u55 55) u59 59),Z4035,(R Z1176 u95 95)⟩⟩,⟨⟨Z159,Z1425,Z3007,Z4166⟩,⟨Z615,(R u98 Z1731 98),Z3540,Z615⟩,⟨(R u82 Z997 82),(R u98 Z2148 98),Z3917,(R u82 Z997 82)⟩,⟨Z1216,Z2690,Z4064,Z1216⟩⟩,⟨⟨Z261,(R (R Z1469 u31 31) u61 61),(R (R Z3120 u123 123) u128 128),Z261⟩,⟨Z722,(R u34 Z1812 34),Z3639,Z722⟩,⟨Z1051,(R (R Z2270 u107 107) u112 112),(R Z3951 u109 109),Z1051⟩,⟨Z1262,(R (R Z2750 u119 119) u125 125),(R Z4085 u112 112),Z1262⟩⟩,⟨⟨Z402,Z1528,(R u64 (R u63 Z3268 63) 64),Z402⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1936 98),Z3792,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1108 82),Z2499,(R Z4000 u112 112),(R u82 Z1108 82)⟩,⟨(R u18 Z1303 18),Z2859,(R Z4120 u107 107),(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1389 u95 95) u123 123),(R (R Z2961 u123 123) u125 125),Z4151⟩,⟨Z522,(R (R Z1654 u95 95) u128 128),Z3460,Z522⟩,⟨Z950,Z2053,Z3875,Z950⟩,⟨(R (R Z1181 u95 95) u119 119),Z2636,(R Z4041 u112 112),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R Z191 u66 66),Z1429,Z3015,(R Z191 u66 66)⟩,⟨Z628,(R u98 Z1739 98),Z3575,Z628⟩,⟨(R u82 Z1009 82),(R u98 Z2160 98),Z3927,(R u82 Z1009 82)⟩,⟨Z1224,Z2696,(R Z4069 u109 109),Z1224⟩⟩,⟨⟨(R Z298 u66 66),Z1478,Z3220,(R Z298 u66 66)⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u98 Z1836 98),Z3724,(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47)⟩,⟨Z1058,(R (R Z2300 u47 47) u61 61),Z3957,Z1058⟩,⟨Z1273,Z2781,Z4090,Z1273⟩⟩,⟨⟨(R u1 Z426 1),Z1535,(R u64 (R u63 Z3272 63) 64),(R u1 Z426 1)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1943 98),Z3805,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1120 82),Z2539,Z4008,(R u82 Z1120 82)⟩,⟨(R u82 Z1323 82),Z2898,(R Z4129 u109 109),(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1394,Z2991,Z4157⟩,⟨(R (R Z560 u79 79) u107 107),(R u34 (R u1 Z1668 1) 34),Z3465,(R (R Z560 u79 79) u107 107)⟩,⟨Z961,Z2065,Z3901,Z961⟩,⟨Z1190,(R (R Z2646 u119 119) u123 123),Z4049,Z1190⟩⟩,⟨⟨(R u65 Z227 65),Z1436,(R u64 Z3089 64),(R u65 Z227 65)⟩,⟨(R (R Z667 u79 79) u109 109),Z1746,Z3591,(R (R Z667 u79 79) u109 109)⟩,⟨Z1023,(R (R Z2195 u47 47) u59 59),Z3934,Z1023⟩,⟨Z1228,(R (R Z2724 u55 55) u61 61),Z4073,Z1228⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z1496 u95 95) u125 125),(R (R Z3224 u125 125) u128 128),(R u15 Z317 15)⟩,⟨(R u80 Z817 80),Z1852,Z3741,(R u80 Z817 80)⟩,⟨Z1069,Z2339,Z3984,Z1069⟩,⟨Z1282,Z2788,Z4096,Z1282⟩⟩,⟨⟨(R u65 Z443 65),Z1540,Z3319,(R u65 Z443 65)⟩,⟨(R u82 Z909 82),(R u111 (R u103 Z1986 103) 111),Z3830,(R u82 Z909 82)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u34 (R u18 Z2561 18) 34),Z4016,(R (R Z1151 u31 31) u55 55)⟩,⟨(R u82 Z1332 82),(R (R Z2909 u119 119) u128 128),(R Z4134 u112 112),(R u82 Z1332 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1364 u31 31) u59 59),(R (R Z2935 u59 59) u61 61),(R Z4139 u112 112)⟩,⟨(R Z484 u2 2),Z1548,Z3337,(R Z484 u2 2)⟩,⟨Z917,(R (R u103 Z2007 103) u119 119),Z3841,Z917⟩,⟨Z1158,Z2594,Z4030,Z1158⟩⟩,⟨⟨(R u65 Z128 65),Z1404,Z2998,Z4163⟩,⟨(R u80 Z598 80),(R u98 (R u65 Z1695 65) 98),Z3496,(R u80 Z598 80)⟩,⟨(R u18 Z982 18),(R u34 Z2125 34),Z3912,(R u18 Z982 18)⟩,⟨Z1213,Z2680,Z4058,Z1213⟩⟩,⟨⟨(R u65 Z238 65),Z1441,Z3117,(R u65 Z238 65)⟩,⟨(R u80 Z712 80),(R Z1796 u107 107),Z3619,(R u80 Z712 80)⟩,⟨Z1038,Z2242,Z3945,Z1038⟩,⟨Z1247,Z2745,Z4078,Z1247⟩⟩,⟨⟨Z353,Z1506,(R u64 (R u63 Z3265 63) 64),Z353⟩,⟨(R (R u80 (R Z828 u79 79) 80) u112 112),Z1905,Z3787,(R (R u80 (R Z828 u79 79) 80) u112 112)⟩,⟨Z1076,(R u64 Z2447 64),Z3992,Z1076⟩,⟨Z1288,Z2802,(R (R Z4114 u107 107) u109 109),Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1370,Z2948,Z4146⟩,⟨Z512,(R u80 Z1644 80),Z3412,Z512⟩,⟨Z936,(R u103 Z2043 103),Z3861,Z936⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2620 u55 55) u59 59),Z4037,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R Z164 u2 2),Z1426,Z3010,Z4167⟩,⟨Z618,(R u98 Z1735 98),Z3542,Z618⟩,⟨(R u82 Z998 82),(R u98 Z2154 98),Z3921,(R u82 Z998 82)⟩,⟨Z1217,Z2691,Z4065,Z1217⟩⟩,⟨⟨Z287,(R (R Z1470 u31 31) u61 61),(R (R Z3122 u123 123) u128 128),Z287⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),(R u98 Z1826 98),Z3642,(R (R (R u15 Z746 15) u16 16) u47 47)⟩,⟨Z1052,(R (R Z2271 u107 107) u112 112),(R Z3952 u112 112),Z1052⟩,⟨Z1264,(R (R Z2752 u119 119) u125 125),(R Z4086 u112 112),Z1264⟩⟩,⟨⟨Z406,Z1529,(R u64 (R u63 Z3269 63) 64),Z406⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1937 98),Z3794,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u82 Z1109 82),Z2525,Z4003,(R u82 Z1109 82)⟩,⟨(R u82 Z1316 82),(R u64 Z2870 64),(R Z4122 u107 107),(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1390 u95 95) u123 123),(R (R Z2964 u123 123) u125 125),Z4152⟩,⟨(R u15 Z531 15),Z1659,Z3462,(R u15 Z531 15)⟩,⟨Z951,Z2056,Z3881,Z951⟩,⟨Z1182,(R (R Z2641 u119 119) u123 123),Z4043,Z1182⟩⟩,⟨⟨Z194,Z1430,Z3016,Z194⟩,⟨(R u15 Z634 15),(R u98 Z1740 98),Z3577,(R u15 Z634 15)⟩,⟨(R u82 Z1011 82),(R u98 Z2161 98),(R Z3929 u107 107),(R u82 Z1011 82)⟩,⟨Z1225,Z2699,(R Z4070 u112 112),Z1225⟩⟩,⟨⟨Z300,Z1479,Z3221,Z300⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u98 Z1837 98),Z3735,(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨Z1063,Z2329,Z3959,Z1063⟩,⟨Z1274,Z2782,Z4092,Z1274⟩⟩,⟨⟨(R u65 Z434 65),Z1536,(R u64 (R u63 Z3273 63) 64),(R u65 Z434 65)⟩,⟨(R u82 Z903 82),(R u98 Z1948 98),Z3806,(R u82 Z903 82)⟩,⟨(R u82 Z1121 82),Z2541,Z4010,(R u82 Z1121 82)⟩,⟨(R u82 Z1325 82),Z2901,(R Z4131 u109 109),(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1395,Z2992,Z4158⟩,⟨(R (R Z564 u79 79) u107 107),(R u34 (R u1 Z1669 1) 34),Z3467,(R (R Z564 u79 79) u107 107)⟩,⟨Z964,Z2076,Z3903,Z964⟩,⟨Z1191,Z2647,Z4050,Z1191⟩⟩,⟨⟨(R u65 Z231 65),Z1437,(R Z3095 u59 59),(R u65 Z231 65)⟩,⟨(R (R Z668 u79 79) u109 109),Z1754,Z3593,(R (R Z668 u79 79) u109 109)⟩,⟨Z1025,Z2223,Z3936,Z1025⟩,⟨Z1231,(R (R Z2726 u55 55) u61 61),Z4074,Z1231⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z1497 u95 95) u125 125),(R (R Z3225 u125 125) u128 128),(R u103 Z336 103)⟩,⟨(R u80 Z820 80),Z1860,Z3756,(R u80 Z820 80)⟩,⟨Z1070,Z2345,Z3986,Z1070⟩,⟨Z1283,Z2793,Z4098,Z1283⟩⟩,⟨⟨(R u65 Z446 65),Z1541,Z3325,(R u65 Z446 65)⟩,⟨(R u82 Z910 82),(R u103 Z1988 103),Z3835,(R u82 Z910 82)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u98 (R u82 Z2577 82) 98),Z4019,(R (R Z1153 u31 31) u55 55)⟩,⟨Z1337,(R (R Z2910 u119 119) u128 128),(R Z4135 u112 112),Z1337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1366 u31 31) u59 59),(R (R Z2938 u59 59) u61 61),(R Z4140 u112 112)⟩,⟨Z491,Z1551,Z3339,Z491⟩,⟨Z922,Z2011,Z3848,Z922⟩,⟨Z1161,Z2604,Z4032,Z1161⟩⟩,⟨⟨(R u65 Z129 65),Z1421,Z3003,Z4164⟩,⟨(R u80 Z604 80),(R u34 (R Z1729 u2 2) 34),Z3538,(R u80 Z604 80)⟩,⟨(R u18 Z983 18),(R u34 Z2126 34),Z3914,(R u18 Z983 18)⟩,⟨Z1214,Z2681,Z4061,Z1214⟩⟩,⟨⟨Z244,Z1444,(R (R Z3118 u123 123) u128 128),Z244⟩,⟨(R u80 Z713 80),(R u34 Z1802 34),Z3620,(R u80 Z713 80)⟩,⟨Z1039,Z2265,Z3946,Z1039⟩,⟨Z1248,(R (R Z2747 u119 119) u125 125),(R Z4082 u107 107),Z1248⟩⟩,⟨⟨(R u80 Z381 80),Z1510,(R u64 (R u63 Z3266 63) 64),(R u80 Z381 80)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1911 34),Z3789,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1103 82),(R (R Z2457 u16 16) u47 47),(R Z3998 u109 109),(R u82 Z1103 82)⟩,⟨(R u18 Z1290 18),Z2804,(R (R Z4115 u107 107) u112 112),(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1375,(R (R Z2959 u123 123) u125 125),Z4148⟩,⟨(R u15 Z518 15),(R u80 Z1646 80),Z3434,(R u15 Z518 15)⟩,⟨Z937,(R u103 Z2044 103),Z3866,Z937⟩,⟨(R (R Z1179 u95 95) u119 119),Z2623,(R Z4039 u107 107),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z184,Z1427,Z3012,Z184⟩,⟨(R u15 Z621 15),(R u98 Z1736 98),Z3543,(R u15 Z621 15)⟩,⟨(R u82 Z1000 82),(R u98 Z2157 98),Z3923,(R u82 Z1000 82)⟩,⟨Z1222,Z2692,Z4066,Z1222⟩⟩,⟨⟨(R Z295 u66 66),(R (R Z1471 u31 31) u61 61),(R Z3123 u128 128),(R Z295 u66 66)⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u98 Z1827 98),Z3719,(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨Z1053,Z2294,Z3954,Z1053⟩,⟨Z1265,Z2753,Z4088,Z1265⟩⟩,⟨⟨(R u1 Z415 1),Z1530,(R u64 (R u63 Z3270 63) 64),(R u1 Z415 1)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1938 98),Z3799,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u82 Z1113 82),Z2537,Z4004,(R u82 Z1113 82)⟩,⟨(R u82 Z1319 82),(R u64 Z2874 64),(R Z4123 u107 107),(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z1392 u95 95) u123 123),Z2965,Z4154⟩,⟨Z541,(R u34 (R u1 Z1663 1) 34),Z3463,Z541⟩,⟨Z952,(R Z2063 u112 112),Z3895,Z952⟩,⟨Z1185,(R (R Z2642 u119 119) u123 123),Z4046,Z1185⟩⟩,⟨⟨(R u1 Z205 1),Z1432,Z3071,(R u1 Z205 1)⟩,⟨Z650,(R u98 Z1742 98),Z3578,Z650⟩,⟨(R u82 Z1012 82),(R (R Z2191 u47 47) u59 59),(R Z3930 u109 109),(R u82 Z1012 82)⟩,⟨Z1226,(R (R Z2721 u55 55) u61 61),Z4071,Z1226⟩⟩,⟨⟨(R u15 Z308 15),Z1490,Z3222,(R u15 Z308 15)⟩,⟨(R u80 Z814 80),(R u98 Z1839 98),Z3737,(R u80 Z814 80)⟩,⟨Z1064,Z2332,Z3960,Z1064⟩,⟨Z1277,Z2783,Z4093,Z1277⟩⟩,⟨⟨(R u65 Z437 65),Z1538,(R u64 (R u63 Z3274 63) 64),(R u65 Z437 65)⟩,⟨(R u82 Z906 82),(R u98 Z1949 98),Z3809,(R u82 Z906 82)⟩,⟨Z1126,(R u34 (R u18 Z2557 18) 34),Z4012,Z1126⟩,⟨(R u82 Z1329 82),(R (R Z2906 u119 119) u128 128),(R Z4132 u109 109),(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1397,Z2994,Z4160⟩,⟨Z565,(R u98 (R u65 Z1689 65) 98),Z3488,Z565⟩,⟨Z966,Z2077,(R Z3908 u109 109),Z966⟩,⟨Z1192,Z2673,Z4052,Z1192⟩⟩,⟨⟨(R u65 Z232 65),Z1438,Z3111,(R u65 Z232 65)⟩,⟨Z671,(R Z1769 u39 39),Z3594,Z671⟩,⟨Z1027,Z2229,Z3938,Z1027⟩,⟨Z1235,Z2732,Z4075,Z1235⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z1499 u95 95) u125 125),(R (R Z3226 u125 125) u128 128),(R u103 Z342 103)⟩,⟨(R (R u80 (R Z825 u79 79) 80) u112 112),Z1872,Z3758,(R (R u80 (R Z825 u79 79) 80) u112 112)⟩,⟨Z1072,Z2374,Z3987,Z1072⟩,⟨Z1285,Z2794,Z4100,Z1285⟩⟩,⟨⟨(R u65 Z449 65),Z1542,Z3328,(R u65 Z449 65)⟩,⟨(R u82 Z912 82),(R u111 (R u103 Z1989 103) 111),Z3837,(R u82 Z912 82)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u98 (R u82 Z2583 82) 98),Z4021,(R (R Z1154 u31 31) u55 55)⟩,⟨Z1341,Z2912,(R Z4136 u112 112),Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z1367 u31 31) u59 59),Z2946,Z4142⟩,⟨(R Z507 u66 66),(R (R Z1627 u16 16) u31 31),Z3352,(R Z507 u66 66)⟩,⟨Z934,(R u103 Z2040 103),Z3849,Z934⟩,⟨Z1167,(R (R Z2616 u55 55) u59 59),Z4033,Z1167⟩⟩,⟨⟨(R u65 Z130 65),Z1424,Z3004,Z4165⟩,⟨(R u80 Z610 80),(R u98 Z1730 98),Z3539,(R u80 Z610 80)⟩,⟨(R u18 Z985 18),(R u98 Z2145 98),Z3916,(R u18 Z985 18)⟩,⟨Z1215,Z2682,Z4063,Z1215⟩⟩,⟨⟨Z249,Z1447,(R (R Z3119 u123 123) u128 128),Z249⟩,⟨Z716,(R u34 Z1803 34),Z3632,Z716⟩,⟨Z1043,Z2269,Z3948,Z1043⟩,⟨Z1251,(R (R Z2748 u119 119) u125 125),(R Z4084 u109 109),Z1251⟩⟩,⟨⟨(R u80 Z396 80),Z1527,(R u64 (R u63 Z3267 63) 64),(R u80 Z396 80)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1932 98),Z3791,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1107 82),Z2488,(R Z3999 u112 112),(R u82 Z1107 82)⟩,⟨(R u18 Z1296 18),Z2805,(R Z4118 u107 107),(R u18 Z1296 18)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1381,(R (R Z2960 u123 123) u125 125),Z4150⟩,⟨(R u15 Z519 15),(R u80 Z1649 80),Z3437,(R u15 Z519 15)⟩,⟨Z948,(R u103 Z2047 103),Z3868,Z948⟩,⟨(R (R Z1180 u95 95) u119 119),Z2624,(R Z4040 u109 109),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z186,Z1428,Z3013,Z186⟩,⟨(R u15 Z622 15),(R u98 Z1737 98),Z3574,(R u15 Z622 15)⟩,⟨(R u82 Z1007 82),(R u98 Z2158 98),Z3925,(R u82 Z1007 82)⟩,⟨Z1223,Z2693,(R Z4068 u107 107),Z1223⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1473 u31 31) u61 61),Z3177,(R Z296 u66 66)⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u98 Z1828 98),Z3722,(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47)⟩,⟨Z1057,(R (R Z2299 u47 47) u61 61),Z3956,Z1057⟩,⟨Z1268,Z2779,Z4089,Z1268⟩⟩,⟨⟨(R u1 Z421 1),Z1533,(R u64 (R u63 Z3271 63) 64),(R u1 Z421 1)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1942 98),Z3803,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u82 Z1115 82),Z2538,Z4006,(R u82 Z1115 82)⟩,⟨(R u82 Z1322 82),Z2897,(R (R Z4124 u109 109) u112 112),(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z1393 u95 95) u123 123),Z2966,Z4156⟩,⟨Z546,(R u34 (R u1 Z1666 1) 34),Z3464,Z546⟩,⟨Z960,Z2064,Z3896,Z960⟩,⟨Z1188,(R (R Z2645 u119 119) u123 123),Z4048,Z1188⟩⟩,⟨⟨Z218,Z1433,(R u64 Z3084 64),Z218⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 (R Z1745 u66 66) 98),Z3579,(R (R Z666 u79 79) u109 109)⟩,⟨Z1021,(R (R Z2193 u47 47) u59 59),(R Z3931 u112 112),Z1021⟩,⟨Z1227,(R (R Z2722 u55 55) u61 61),Z4072,Z1227⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z1495 u95 95) u125 125),Z3223,(R u15 Z314 15)⟩,⟨(R u80 Z815 80),(R u98 Z1840 98),Z3739,(R u80 Z815 80)⟩,⟨Z1065,Z2333,Z3982,Z1065⟩,⟨Z1280,Z2787,Z4094,Z1280⟩⟩,⟨⟨(R u65 Z440 65),Z1539,Z3317,(R u65 Z440 65)⟩,⟨(R u82 Z907 82),(R u98 Z1950 98),Z3817,(R u82 Z907 82)⟩,⟨Z1129,(R u34 (R u18 Z2560 18) 34),Z4014,Z1129⟩,⟨(R u82 Z1331 82),(R (R Z2907 u119 119) u128 128),(R Z4133 u112 112),(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1399,Z2995,Z4161⟩,⟨(R Z588 u16 16),(R u98 (R u65 Z1692 65) 98),Z3489,(R Z588 u16 16)⟩,⟨Z967,Z2083,(R Z3909 u112 112),Z967⟩,⟨Z1210,Z2678,(R Z4055 u109 109),Z1210⟩⟩,⟨⟨(R u65 Z233 65),Z1439,Z3112,(R u65 Z233 65)⟩,⟨(R u80 Z698 80),(R u103 Z1779 103),Z3595,(R u80 Z698 80)⟩,⟨Z1032,Z2230,Z3939,Z1032⟩,⟨Z1236,Z2733,Z4076,Z1236⟩⟩,⟨⟨(R u103 Z345 103),Z1500,(R (R Z3227 u125 125) u128 128),(R u103 Z345 103)⟩,⟨(R (R u80 (R Z826 u79 79) 80) u112 112),(R u103 Z1881 103),Z3763,(R (R u80 (R Z826 u79 79) 80) u112 112)⟩,⟨Z1074,Z2375,Z3988,Z1074⟩,⟨Z1286,Z2795,Z4101,Z1286⟩⟩,⟨⟨(R u65 Z450 65),Z1545,Z3333,(R u65 Z450 65)⟩,⟨(R u82 Z914 82),(R u111 (R u103 Z1993 103) 111),Z3839,(R u82 Z914 82)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u98 (R u82 Z2586 82) 98),(R Z4025 u112 112),(R (R Z1155 u31 31) u55 55)⟩,⟨Z1344,(R (R Z2933 u59 59) u61 61),(R Z4137 u112 112),Z1344⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
