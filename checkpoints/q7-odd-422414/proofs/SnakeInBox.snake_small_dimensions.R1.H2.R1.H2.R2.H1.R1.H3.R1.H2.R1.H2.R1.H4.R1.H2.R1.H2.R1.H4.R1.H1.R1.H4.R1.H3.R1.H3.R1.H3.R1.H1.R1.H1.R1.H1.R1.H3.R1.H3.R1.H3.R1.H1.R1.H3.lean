import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s2394478 : Store4 := (node (node (node (node (node (lf 155659) (lf 106114751783081) (lf 972895731106496662) (lf 3350935)) (node (lf 3422773267) (lf 66524279136281) (lf 1876195) (lf 3424627)) (node (lf 18144022421519) (lf 581699) (lf 13577380161131920359472) (lf 15369207836)) (node (lf 7046832169) (lf 44535523139655) (lf 3293443) (lf 14362001475))) (node (node (lf 13490135177) (lf 1466419) (lf 103972048106303450790821912) (lf 3424585)) (node (lf 10256632915856673923090) (lf 136902151184567) (lf 1908841) (lf 3408255)) (node (lf 53328528793629) (lf 56630687899719) (lf 8121131093) (lf 10604068894)) (node (lf 1409195) (lf 62127843434573) (lf 3424537) (lf 14362124374))) (node (node (lf 43432789811215) (lf 16443154611) (lf 1810525) (lf 3244381)) (node (lf 119307280507017) (lf 172626681348122) (lf 136905372803273) (lf 9664503824)) (node (lf 87045020344130017658339344) (lf 7047028807) (lf 136904835801273) (lf 11677491246)) (node (lf 26941189349391) (lf 132505178546321) (lf 3309861) (lf 16107044965))) (node (node (lf 13892968591) (lf 101717107859607) (lf 53332555800657) (lf 3211625)) (node (lf 10671595675) (lf 1581121) (lf 7315742797) (lf 10201374744)) (node (lf 56628540153895) (lf 13893214411) (lf 25636634718) (lf 15369420854)) (node (lf 62125695688749) (lf 14832836821) (lf 3359031) (lf 62125695688749)))) (node (node (node (lf 1630345) (lf 132504104607919) (lf 1777753) (lf 3473729)) (node (lf 99516339658901) (lf 35737953443865) (lf 1892455) (lf 3424633)) (node (lf 10551960966121102950414) (lf 630857) (lf 132506990543024) (lf 136349911810076)) (node (lf 15637749927) (lf 12322848423588720623630) (lf 3449251) (lf 868419))) (node (node (lf 2885804043) (lf 450611) (lf 119311441666201) (lf 3359055)) (node (lf 100615985504407) (lf 136902151184565) (lf 66527500755017) (lf 3539327)) (node (lf 35736342749201) (lf 12027736550504451858498) (lf 8121131061) (lf 12214255651)) (node (lf 7315234859) (lf 53331750412305) (lf 3490077) (lf 131955757547606))) (node (node (lf 43433863536651) (lf 12685058197) (lf 53332555702301) (lf 3408225)) (node (lf 972861642219094152) (lf 4362575901) (lf 9150666052578913616040) (lf 131951059927056)) (node (lf 811043) (lf 99135754527527676485877768) (lf 1121530463204868280) (lf 11677769774)) (node (lf 1360113478899417102) (lf 5839167571) (lf 3309863) (lf 15435907174))) (node (node (lf 114910844559503) (lf 101167352135830) (lf 106390194929471084095537184) (lf 3391851)) (node (lf 85837127663781805736280076) (lf 35737953509409) (lf 7315497005) (lf 131951596797976)) (node (lf 10847144912192706764834) (lf 7315497035) (lf 1056833) (lf 136351656640566)) (node (lf 62126769446959) (lf 1761367) (lf 3506487) (lf 62126769446959)))) (node (node (node (lf 1368215) (lf 132503030833297) (lf 53332287348761) (lf 3195205)) (node (lf 30238247673875) (lf 94298575369917379513745432) (lf 1612345848116297766) (lf 3219847)) (node (lf 87421510402190) (lf 1745097) (lf 7852548147) (lf 105563719991326)) (node (lf 8560118009301034123400) (lf 113813078204559) (lf 3383707) (lf 13825212494))) (node (node (lf 5033517067) (lf 3825639475) (lf 1117012018962530504) (lf 3277139)) (node (lf 118209782161559) (lf 9150418326558640242840) (lf 108807456308923179341512744) (lf 9663963152)) (node (lf 53328528777241) (lf 127008023060679) (lf 66528306077785) (lf 786467)) (node (lf 11879686315) (lf 53331750363153) (lf 3473695) (lf 15435874400))) (node (node (lf 10671497359) (lf 31339772796951) (lf 14832803997) (lf 3539297)) (node (lf 972878684850651272) (lf 499741) (lf 1630362445917470794) (lf 10200834072)) (node (lf 1876137) (lf 15638077641) (lf 7852630077) (lf 131953073193006)) (node (lf 792729753094504590) (lf 1744981) (lf 3359023) (lf 16643981418))) (node (node (lf 7674638247921714299016) (lf 1515577) (lf 7181492323) (lf 3375473)) (node (lf 990878240020267148) (lf 11806492703664302850080) (lf 1974385) (lf 95667980976156)) (node (lf 12282355879) (lf 7315628109) (lf 8657969249) (lf 12885688384)) (node (lf 35737416572945) (lf 12617996333166656897094) (lf 3277113) (lf 35737416572945)))) (node (node (node (lf 22541666230281) (lf 132504104607889) (lf 53332287332377) (lf 3342661)) (node (lf 30238650327059) (lf 101717107974297) (lf 127558852821190) (lf 3441021)) (node (lf 87421510402190) (lf 125358554317000) (lf 203417436438578) (lf 10603986974)) (node (lf 3154468875) (lf 114363102445710) (lf 3162391) (lf 13825294414))) (node (node (lf 1171471) (lf 7852236853) (lf 14161633435) (lf 3408215)) (node (lf 14429905047) (lf 3422904347) (lf 132506789404873) (lf 9664225296)) (node (lf 35736342700049) (lf 15503843527) (lf 13872528070710125199448) (lf 16107044899)) (node (lf 15906250925) (lf 132505178595529) (lf 3178789) (lf 15435874405))) (node (node (lf 113810124972175) (lf 1396146674501828630) (lf 6510338079) (lf 3359079)) (node (lf 1946378251) (lf 106115557138589) (lf 1941613) (lf 10201096216)) (node (lf 125356406571176) (lf 58829174317131) (lf 1711438234930479164) (lf 113261912113206)) (node (lf 96768768655502) (lf 7852499029) (lf 3522863) (lf 96768768655502))) (node (node (lf 1543675923) (lf 35737953558553) (lf 827491) (lf 3506545)) (node (lf 1302559) (lf 12953551032) (lf 62129454063665) (lf 113260167282716)) (node (lf 3288670247) (lf 14832771277) (lf 3187075) (lf 12885770304)) (node (lf 91882494649641645356941328) (lf 119311441748167) (lf 3440955) (lf 91882494649641645356941328))))) (node (node (node (node (lf 1161964990027153418) (lf 97318524493969) (lf 118761685926038) (lf 3375425)) (node (lf 5570256915) (lf 35737953542169) (lf 1908965) (lf 3252619)) (node (lf 17044242358287) (lf 614467) (lf 132506789224625) (lf 126454307012636)) (node (lf 7046897705) (lf 44535523106831) (lf 3326211) (lf 786499))) (node (node (lf 92919001391241) (lf 3691421747) (lf 136903762043093) (lf 3162443)) (node (lf 10256777031044749778962) (lf 101717107875993) (lf 66528037642343) (lf 3441023)) (node (lf 18144022437905) (lf 56630687948871) (lf 8121131061) (lf 131951999451166)) (node (lf 1417261) (lf 53331750412361) (lf 3244315) (lf 15369683030))) (node (node (lf 43433863553039) (lf 12685090997) (lf 6510321749) (lf 3342685)) (node (lf 119309428007063) (lf 1548349) (lf 136905372803241) (lf 15369109520)) (node (lf 319523) (lf 5973352521) (lf 136905574121688) (lf 113261375242286)) (node (lf 26941189316623) (lf 941365585509941392) (lf 3326245) (lf 16108003440))) (node (node (lf 113811198828687) (lf 100617327796375) (lf 53332555800609) (lf 3309929)) (node (lf 1286173) (lf 35738222010417) (lf 7315742765) (lf 15369175064)) (node (lf 56628540203047) (lf 1679437) (lf 1056889) (lf 126456051843126)) (node (lf 35737416622121) (lf 16443449557) (lf 3408183) (lf 35737416622121)))) (node (node (node (lf 1237135) (lf 132503030849681) (lf 53332287348821) (lf 3522881)) (node (lf 117108525703317) (lf 66524816023593) (lf 57731273482311) (lf 3449251)) (node (lf 10551960965571011592206) (lf 827477) (lf 132506722107568) (lf 10603487262)) (node (lf 12416589993) (lf 12322848423588720590862) (lf 3482023) (lf 16107044931))) (node (node (lf 5033287691) (lf 417811) (lf 136903762043033) (lf 3457359)) (node (lf 118208171548823) (lf 106115288604825) (lf 66527500754985) (lf 83572547584016)) (node (lf 53328528793617) (lf 118211393167559) (lf 136905641074869) (lf 12885426211)) (node (lf 4094042157) (lf 62127843434513) (lf 3359007) (lf 136353804124246))) (node (node (lf 43433863667727) (lf 16443220149) (lf 6510321693) (lf 3440993)) (node (lf 972878684850667668) (lf 532541) (lf 59930565173323) (lf 136349106503696)) (node (lf 10773348927599370633250) (lf 14027399367) (lf 136904768684216) (lf 15369355310)) (node (lf 1360113478899384334) (lf 5839151123) (lf 3326247) (lf 131956831289446))) (node (node (lf 114910844559501) (lf 828762948696850582) (lf 106390194929471084095471648) (lf 3457387)) (node (lf 86322065875085) (lf 11806492703664571351088) (lf 110016382146554406048989228) (lf 136349643374616)) (node (lf 100617059377319) (lf 6241787981) (lf 8658034801) (lf 12885450816)) (node (lf 62125695688721) (lf 48934106587207) (lf 3522871) (lf 62125695688721)))) (node (node (node (lf 1630359) (lf 106114751733905) (lf 66526426882121) (lf 3227973)) (node (lf 30238650343447) (lf 94300641405253634983526424) (lf 1612345848116068390) (lf 3375485)) (node (lf 10671571094) (lf 1876169) (lf 7852417075) (lf 10603749406)) (node (lf 1400875) (lf 114363102478534) (lf 3178761) (lf 13825253454))) (node (node (lf 95118293082253) (lf 4094074931) (lf 977398781112287384) (lf 3293523)) (node (lf 12282224791) (lf 4094058539) (lf 108807751456828358694338600) (lf 95667175669776)) (node (lf 35736342732817) (lf 14430052551) (lf 66528306077753) (lf 1876003)) (node (lf 12684992683) (lf 62128917192721) (lf 3490079) (lf 868448))) (node (node (lf 11745239183) (lf 31339772698647) (lf 14832738461) (lf 3162467)) (node (lf 1269787) (lf 4362575925) (lf 1630362445917470762) (lf 95667712540696)) (node (lf 1482925) (lf 15638143177) (lf 7852499005) (lf 136351119769646)) (node (lf 96768768688294) (lf 6241820755) (lf 3408175) (lf 136355548954736))) (node (node (lf 936845489248256140) (lf 35737953558581) (lf 106993846205060452603936802) (lf 3441009)) (node (lf 990895282651873428) (lf 106115557171377) (lf 62129722695761) (lf 100066027552796)) (node (lf 127005875364007) (lf 14027432139) (lf 8657969217) (lf 12885729344)) (node (lf 62126769446953) (lf 12617996333166656897046) (lf 3309881) (lf 62126769446953)))) (node (node (node (lf 1188972293469110281) (lf 7084346957107568115856) (lf 66526963769417) (lf 3162439)) (node (lf 47830836371475) (lf 136901614297269) (lf 127558852821158) (lf 3539325)) (node (lf 18144022470681) (lf 1630279) (lf 203416228479026) (lf 10604027934)) (node (lf 7181033515) (lf 113813011087502) (lf 3211543) (lf 131955220676686))) (node (node (lf 17043571204107) (lf 93091568025198314593337364) (lf 1728667) (lf 3424599)) (node (lf 1253401) (lf 172627352502314) (lf 132506789404841) (lf 113259361976336)) (node (lf 53328528744465) (lf 15503909063) (lf 13872528070710125199416) (lf 16643981347)) (node (lf 15906349229) (lf 114912858284177) (lf 3195173) (lf 15436914790))) (node (node (lf 113811198713999) (lf 1396146674501730326) (lf 6376054863) (lf 3424615)) (node (lf 2080595987) (lf 106115557073053) (lf 7584194667) (lf 113259898847256)) (node (lf 1368103) (lf 58829174300683) (lf 1711438234930348092) (lf 117659958689846)) (node (lf 96218677297294) (lf 7852433429) (lf 3178801) (lf 96218677297294))) (node (node (lf 1812127763) (lf 66524816023607) (lf 860261) (lf 3539313)) (node (lf 18144022454295) (lf 12953551024) (lf 13577380161132188991568) (lf 117658213859356)) (node (lf 3825541159) (lf 15906513101) (lf 3195139) (lf 131954281152576)) (node (lf 106114751783085) (lf 119311441748119) (lf 3473723) (lf 106114751783085))))) (node (node (node (node (lf 1171593) (lf 132503030849705) (lf 118761685827734) (lf 3408193)) (node (lf 5570453523) (lf 66524816023605) (lf 1941733) (lf 3375481)) (node (lf 10551960966121102983190) (lf 680003) (lf 132506990739664) (lf 10469851164)) (node (lf 11879653543) (lf 43435743043599) (lf 3350935) (lf 1876035))) (node (node (lf 1006739467) (lf 434227) (lf 119311441764505) (lf 3244363)) (node (lf 10256777044238889312274) (lf 136901614297241) (lf 62129454243913) (lf 3473791)) (node (lf 35736342749209) (lf 12027664488512367419458) (lf 958549) (lf 136350046027806)) (node (lf 3288703019) (lf 62127843434569) (lf 3277083) (lf 126458199326806))) (node (node (lf 25840603750411) (lf 12416622741) (lf 53332555767837) (lf 3318163)) (node (lf 119309428007061) (lf 4362575925) (lf 8855486620552901755048) (lf 126453501706256)) (node (lf 352291) (lf 7047094345) (lf 136905574121656) (lf 117659421818926)) (node (lf 25841409253391) (lf 1080978823225868432) (lf 3162407) (lf 16643981413))) (node (node (lf 1187857) (lf 828762948696850582) (lf 53332555735073) (lf 3342697)) (node (lf 33537319477275) (lf 35738222010401) (lf 7584194637) (lf 126454038577176)) (node (lf 10846928735012546469922) (lf 5436448843) (lf 1056881) (lf 12214681654)) (node (lf 62125695688745) (lf 14564368533) (lf 3424567) (lf 62125695688745)))) (node (node (node (lf 1368207) (lf 106114751766673) (lf 53332287348809) (lf 3547567)) (node (lf 1237015) (lf 66524816023577) (lf 57731273482279) (lf 3539321)) (node (lf 87421577519247) (lf 11953940565911115726914) (lf 1085497268139327664) (lf 95668115193886)) (node (lf 15637815465) (lf 12322848423038629232654) (lf 3514795) (lf 16643981379))) (node (node (lf 2885902347) (lf 1474739) (lf 136903762026649) (lf 3490127)) (node (lf 12282175639) (lf 136902151184553) (lf 66528037642313) (lf 85771570872336)) (node (lf 53330676293663) (lf 127007486189767) (lf 134705476960436) (lf 13825064995)) (node (lf 7315267629) (lf 62128917192781) (lf 3408159) (lf 827488))) (node (node (lf 9961593097067841052682) (lf 16443154581) (lf 6241820701) (lf 3490145)) (node (lf 7969822186296669536392) (lf 499765) (lf 59930564976683) (lf 85772107743256)) (node (lf 1417385) (lf 15638012103) (lf 1121530463204868280) (lf 126455514972206)) (node (lf 1360112928808026126) (lf 12470386349580669698066) (lf 3244331) (lf 136354877866086))) (node (node (lf 792713258540826760) (lf 101167352037526) (lf 106390194929471083827036192) (lf 3244397)) (node (lf 103914386186389) (lf 11806492703664571351072) (lf 132507057627309) (lf 86871887822876)) (node (lf 12282306727) (lf 7315529805) (lf 8658034785) (lf 113262583201856)) (node (lf 35737416605713) (lf 48934106488855) (lf 3178809) (lf 35737416605713)))) (node (node (node (lf 1630375) (lf 132504104607913) (lf 66526426882073) (lf 3260741)) (node (lf 47830836387863) (lf 94300641436780481642561560) (lf 1612345298024710182) (lf 3391869)) (node (lf 10671571086) (lf 1745101) (lf 203417436569682) (lf 113260301500446)) (node (lf 3154485291) (lf 936862535504150670) (lf 3211535) (lf 15369617486))) (node (node (lf 112710479126669) (lf 4094107701) (lf 1117012018828214424) (lf 3342675)) (node (lf 14429708439) (lf 4094058523) (lf 108807751488355205353373736) (lf 100065222246416)) (node (lf 53328528777233) (lf 127008023109831) (lf 66528305946681) (lf 15435874339)) (node (lf 15906218155) (lf 132505178595533) (lf 3522847) (lf 16107044960))) (node (node (lf 13892722831) (lf 30239992635415) (lf 6510338135) (lf 3309923)) (node (lf 2080612379) (lf 4362575917) (lf 1630362445917274154) (lf 100065759117336)) (node (lf 1876141) (lf 8560262142083443769480) (lf 7315628093) (lf 105565330604086)) (node (lf 792729753094504590) (lf 7852433491) (lf 3440943) (lf 792729753094504590))) (node (node (lf 936845489248256136) (lf 66524279136309) (lf 1868003) (lf 3457393)) (node (lf 990895282651873420) (lf 106115490054320) (lf 62129722695729) (lf 105563585773596)) (node (lf 15503581351) (lf 15906480331) (lf 8657838145) (lf 15369502784)) (node (lf 62126769446929) (lf 12617996333166656798742) (lf 3359035) (lf 62126769446929)))) (node (node (node (lf 10268844169) (lf 8855301943827497320616) (lf 53332287234073) (lf 3211591)) (node (lf 47832446984211) (lf 106115288719529) (lf 127558852591782) (lf 3359103)) (node (lf 18144022470673) (lf 47834058006599) (lf 2007157) (lf 15369224222)) (node (lf 7181000715) (lf 1712209) (lf 3277079) (lf 136353267253326))) (node (node (lf 25839664226315) (lf 12416622771) (lf 1663131) (lf 3490135)) (node (lf 48932092846103) (lf 172627352502298) (lf 136904835915977) (lf 117657408552976)) (node (lf 53330676293657) (lf 5436416071) (lf 13872528070710125068344) (lf 100067235512366)) (node (lf 1433647) (lf 132505178595473) (lf 3227941) (lf 868453))) (node (node (lf 11745353871) (lf 1396146124410372118) (lf 6376054815) (lf 3457383)) (node (lf 2080595979) (lf 105565801316524) (lf 62129722712141) (lf 117657945423896)) (node (lf 30239724216359) (lf 12175202411205714526218) (lf 1711438234393477180) (lf 12214599734)) (node (lf 1450033) (lf 14564368595) (lf 3211569) (lf 1450033))) (node (node (lf 3422740499) (lf 31339772715033) (lf 893029) (lf 3359091)) (node (lf 18144022454287) (lf 12953518256) (lf 13577380161132188991536) (lf 10469769244)) (node (lf 7046766631) (lf 14027432077) (lf 3227907) (lf 136352327729216)) (node (lf 97318524526737) (lf 118211661586583) (lf 3506491) (lf 97318524526737))))) (node (node (node (node (lf 1368201) (lf 106114751783057) (lf 118211594469526) (lf 3440961)) (node (lf 1220629) (lf 66524279119897) (lf 2007269) (lf 3408249)) (node (lf 10551960966121102983182) (lf 811075) (lf 132506990739632) (lf 131951865233436)) (node (lf 12416524455) (lf 12322848423588720623686) (lf 3416479) (lf 15435874371))) (node (node (lf 1812062219) (lf 3691405331) (lf 136903762043081) (lf 3342667)) (node (lf 10671562903) (lf 106115288703129) (lf 62129454243881) (lf 3506559)) (node (lf 53328528793625) (lf 12027736546106405347394) (lf 958517) (lf 11677319203)) (node (lf 4094009387) (lf 62128917192783) (lf 3293467) (lf 14362165334))) (node (node (lf 43432789794827) (lf 16443187381) (lf 6510321741) (lf 3375457)) (node (lf 828746454143238280) (lf 4362575917) (lf 9150634525732254580904) (lf 9664544784)) (node (lf 417827) (lf 7047159881) (lf 136905573990584) (lf 11677728814)) (node (lf 1360113478899417126) (lf 1728595) (lf 3211559) (lf 16644874360))) (node (node (lf 44533509529617) (lf 101167352135846) (lf 106390194929471084095537232) (lf 3359083)) (node (lf 85837127663781805736280084) (lf 35738221944865) (lf 7584194605) (lf 10201415704)) (node (lf 10847144907794660253730) (lf 6241755211) (lf 1056865) (lf 131953610063926)) (node (lf 35737416622097) (lf 16443416725) (lf 3473719) (lf 35737416622097)))) (node (node (node (lf 1630351) (lf 132504104607917) (lf 66526963769431) (lf 3178821)) (node (lf 17044108140563) (lf 66524279021593) (lf 1612345848116297798) (lf 3187075)) (node (lf 87421510402190) (lf 1679561) (lf 7852548179) (lf 100066161770526)) (node (lf 15637881001) (lf 114912858300615) (lf 3547567) (lf 117661569302606))) (node (node (lf 5033385995) (lf 1482805) (lf 136903761928345) (lf 3162451)) (node (lf 14429659287) (lf 136902151184537) (lf 66528037642281) (lf 86871082516496)) (node (lf 18143888220177) (lf 13893181639) (lf 2039929) (lf 14362001443)) (node (lf 7315365933) (lf 62128917192777) (lf 3440927) (lf 1876064))) (node (node (lf 9961593105863934074890) (lf 1499191) (lf 12839366271999003951132) (lf 3514795)) (node (lf 972878684850667656) (lf 499757) (lf 58830516477995) (lf 86871619387416)) (node (lf 1482921) (lf 14564335817) (lf 7852630109) (lf 11677810734)) (node (lf 96218744414351) (lf 14430150867) (lf 3326251) (lf 16107044970))) (node (node (lf 936828446616682632) (lf 100617260679318) (lf 1859683) (lf 3285391)) (node (lf 103914386137229) (lf 11806492703664571285536) (lf 130307430383788) (lf 10469269532)) (node (lf 127005875314855) (lf 5436448781) (lf 8658034753) (lf 117660629778496)) (node (lf 62126769446957) (lf 47834326425623) (lf 3211577) (lf 62126769446957)))) (node (node (node (lf 891803995751956616) (lf 132503030800529) (lf 66526963769429) (lf 3293509)) (node (lf 47832447000599) (lf 106115288719541) (lf 128108608413863) (lf 3416479)) (node (lf 10671538318) (lf 1876181) (lf 203417436569650) (lf 117658348077086)) (node (lf 7181017131) (lf 114363102478478) (lf 3244303) (lf 126457662455886))) (node (node (lf 112711552966797) (lf 7852204085) (lf 1728715) (lf 3359063)) (node (lf 118209782210711) (lf 4093992987) (lf 136905372803303) (lf 105562780467216)) (node (lf 53330676293661) (lf 14430101703) (lf 66527500640313) (lf 868387)) (node (lf 12685025453) (lf 114912858316945) (lf 3293473) (lf 16643981408))) (node (node (lf 96217938927759) (lf 1396146674501828646) (lf 6510338127) (lf 3342691)) (node (lf 1946378259) (lf 4362575901) (lf 1630361895557480490) (lf 105563317338136)) (node (lf 1876149) (lf 1663051) (lf 1711438234930479196) (lf 12214362166)) (node (lf 96768768688270) (lf 6241853525) (lf 3457327) (lf 96768768688270))) (node (node (lf 936845489248239752) (lf 35737953558569) (lf 1876069) (lf 3482023)) (node (lf 990895282651824268) (lf 106115490054320) (lf 62129722499121) (lf 10469531676)) (node (lf 15503646887) (lf 13758980237) (lf 3162371) (lf 126456722931776)) (node (lf 91882494582086001678942224) (lf 12617996332616565440534) (lf 3391803) (lf 91882494582086001678942224)))) (node (node (node (lf 11342651529) (lf 8855234388183685070992) (lf 66526963769369) (lf 3342663)) (node (lf 47832447049751) (lf 106115288719513) (lf 127008761233574) (lf 3383707)) (node (lf 35736342749213) (lf 56630151028807) (lf 991349) (lf 126454441230366)) (node (lf 90068884478223274941366282) (lf 53331750412365) (lf 3293463) (lf 14362083414))) (node (node (lf 25840603766799) (lf 12685058227) (lf 120960373571738) (lf 3211609)) (node (lf 84628054252200188107210760) (lf 172627352436762) (lf 136904835915945) (lf 9664462864)) (node (lf 53330676293649) (lf 5973286983) (lf 13872528070709319761976) (lf 105564793733166)) (node (lf 26941189349415) (lf 132505178579089) (lf 3260709) (lf 1876074))) (node (node (lf 13892837519) (lf 101717107957911) (lf 6375989279) (lf 3178857)) (node (lf 10404098780955983101962) (lf 103915929829532) (lf 62129722712109) (lf 10201333784)) (node (lf 56628003282983) (lf 12175328511995280900106) (lf 1056863) (lf 12214640694)) (node (lf 35737416622125) (lf 16443416787) (lf 3424565) (lf 35737416622125))) (node (node (lf 5570224147) (lf 66524279136297) (lf 958565) (lf 3391859)) (node (lf 52229017165851) (lf 106115490054320) (lf 13577380161132188794928) (lf 10469810204)) (node (lf 3825606697) (lf 1695823) (lf 3260675) (lf 13825065027)) (node (lf 132503030849709) (lf 118761685926086) (lf 3522875) (lf 132503030849709))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f5635f81eb0e8d 0x1f5e0f581f50e7d 0x1f5c35981e90d6d 0xe9c22b83868faf) (w 0x1f6e1a783188fb3 0xd2e1cd834b072d 0x16aa32cc69f0cb1 0x1a2c2ea45ab8d3e)) (q (w 0x1eda3eec65b0bab 0x1b923efc7b10946 0x1a7c30147e1883e 0x1ed420f86e88fc7) (w 0xedc1cb47e58fa6 0x163c30547e780b6 0x1ec23f4c2f10c17 0x1a223f0c7cd0fc2))) (q (q (w 0x181e30387eb8d16 0x19ce344868b0ce5 0x17423f6c4290631 0x1a2c32545d18d3e) (w 0x116423646898d12 0x128c29c47ef825a 0x1fce2d586468fe3 0x16462c8869d0ac1)) (q (w 0x191a3fac69f0d09 0x1a7c34e47f78d3e 0x1fee2b086470ff3 0x1a7c2fa47fd88da) (w 0x1f2c1d986c48beb 0x1c8c1d986ae8fff 0x19762c5865c9003 0x1fe43424803892a)))) (q (q (q (w 0x1782402c5610ff3 0x9c413447f58fea 0x20260c484c8900f 0x1f6a405c00b0731) (w 0x203e1cc880d86e6 0x204634e869f0ce1 0xc62409c5610a02 0x16d240ac3b70776)) (q (w 0x58c0e348178b1e 0x206e2e886709033 0x1aa240ec6a70ac1 0x16d62da85610b1e) (w 0x9ba40fc31b0731 0x45a410c49502b6 0x2bc2024823814e 0x203e407839a904b))) (q (q (w 0x1c34413c19b0391 0x4b409486be9053 0x20b629b85009057 0x191c33882f108da) (w 0x2dc08c482f8c06 0x20ce16582ea9063 0x158c29482cd0ab1 0x142c1bd8506906b)) (q (w 0x20e61da8318906f 0x20ee09380930211 0x203241ec4b70a0d 0x1a0c309480d87ba) (w 0x1906227830d0c82 0x152a41fc1730935 0xa9c0ac48418856 0x1a5434b86489087))))) (q (q (q (q (w 0x211e0558112908b 0x1d6a424c0ab022d 0x212e08980a90156 0x1932426c2a3018d) (w 0x19dc315484f8c9e 0x214610a82fc8c57 0x1792316c64f0c59 0x1a5c2fb45898b12)) (q (w 0xb7a429c5ad0bef 0x215617c82fd036e 0x170c18685850c31 0x216619a839290af) (w 0x210a351c6a30ac1 0x10943f648438556 0x216e2c585d68fdb 0x1e7a42ec6090396))) (q (q (w 0x178242fc45708b6 0x181c29e45e18d3e 0x218e2f0860290c3 0x18da31dc68b0c75) (w 0x16242d746378d3e 0x175c33b86a490cb 0x219e0e585d78ac2 0x21a614f80a9018d)) (q (w 0xbea2ecc58f0bb1 0x5cc137486b83f6 0x21be114825c90db 0x1d743ad840f0ed1) (w 0x21ce34b869490e3 0x151a2c6c58d0b65 0x9ec3db45b38856 0x16ea43ac75d0ee2)))) (q (q (q (w 0x21de0a585ef0d22 0x75a43cc1fb02b1 0x1e8c0ac487b80c6 0x21f6307830c8f47) (w 0x16160a585850b85 0x170e2c3867f0a31 0x115438c46398c72 0x80443c487f88ba)) (q (w 0x220610482f690f3 0xaf2441c5f70bc5 0x217417748858452 0x18a634f862890bb) (w 0x12dc3d248878c8e 0x158c3db48898f52 0x17542f2488b8ace 0x179610782fa8bab))) (q (q (w 0x5cc43c823f04cd 0xbbc3f1869c911b 0xb5e16b87e38ac2 0xa4a447c4a30925) (w 0x1c5a149c7c510ee 0x21fe43f879f08b2 0x22463d884590e3d 0x1eca449c4710e41)) (q (w 0x224c22c889588e2 0x1c7422c87ae912f 0x3c622980f09133 0x14242838351098d) (w 0x2276120822c9137 0x227e38f80d50e05 0x422353c64f0d4d 0x121c2a248a18b6a)))))) (q (q (q (q (q (w 0xd4c28548a38906 0xdcc1e248a5869e 0xf161cc839b069e 0x1d4a453c58b0ce9) (w 0x14f2454c745081e 0x1a7c33348ab8a3e 0xe62456c6850ccf 0x66c15f48af8672)) (q (w 0x79c17848b185a2 0xc6c1e384009167 0x1a063458680916b 0x141a33ec69f0cf9) (w 0xdec277469f89b2 0x5440c7850b0a0e 0x22e61e78400916f 0x1a5445dc51f0ab5))) (q (q (w 0x19f433845878b0e 0x19fc34b85e2917b 0xd560c78354917f 0x14fa460c24305bd) (w 0xe741cc48c38d0a 0x13be24284ee918b 0x15da2eac5d50399 0xc2dc88c78d1e)) (q (w 0x107c29e48c98296 0x233628f87249197 0x962467c6970cfd 0x73245fc517117e) (w 0xd5c26848d18336 0x15e42bb800291a7 0x15e607081148aef 0x146246ac0130731)))) (q (q (q (w 0x6c40d048d78a3e 0x174e34b85d291b3 0x1baa46dc22904b1 0xbda46ec27904f6) (w 0x5340a7821505be 0x23860cd875291bf 0xe6a45fc229117d 0xee418c48e386c2)) (q (w 0x163e2c785fe91cb 0x1a4a2ffc2811195 0x13642ac48cb8bea 0x1e4422a878e91cf) (w 0xecc0f5850091d3 0x162e2c5860891d7 0x182622b84590e29 0x18243c8845f0e31))) (q (q (w 0x162e2c586748c13 0x1b7a33ac88304ad 0x1c42441c6cf08b2 0x116438748ed84f6) (w 0x8a428d48ef8eba 0x217e42f88e891e3 0x1c322e9c5d30cfd 0x1c8233fc74708b2)) (q (w 0x19aa474c7b308b2 0x6dc0eb466b8cee 0x1a5c33446778366 0xe62479c5e30cd3) (w 0x163c15d48f58772 0x206e40d81c891ef 0x18ba47cc4d90a09 0x23ee307862f8d1e))))) (q (q (q (q (w 0x183c311c68f0c45 0x208a47ec30d06ba 0x128429f482380be 0x77427f48ff8a16) (w 0x1d440f386c89203 0x24160de81e91207 0x1572481c7d71205 0xa043be490789b6)) (q (w 0x242e26d84fe9213 0xe6a32dc68b0cb5 0xb4437a490d866a 0x4400a8406921f) (w 0x244e19583929223 0x101248ac43707fd 0x634263480d901a 0x101a48bc5050a12))) (q (q (w 0x8841374919866e 0x152c123852c9237 0x11c43bc491d8a86 0xd841ca491f8eee) (w 0x248e1c783fe9243 0x249613884a10a95 0x150c2a3818f0989 0x24a60c6854a924f)) (q (w 0xbea495c1dd05f9 0x183a496c2fd0486 0x183e1868003118e 0x2322463c23f05f1) (w 0x2472497c223044e 0x52a498c543090e 0x6dc17c485790ae 0xecc236493385fa)))) (q (q (q (w 0x19e63278678926b 0x1ad2412c7ed1049 0x41249bc73d007e 0x14f249cc45d012a) (w 0x147c3fcc5610ff2 0x24f63fd84689277 0x6600c828f017d 0x2fe2b7886105d9)) (q (w 0x218626b82b90a35 0x142a49fc4db09a1 0x12842854941896e 0x14fc4a2c1dd1287) (w 0xc624a3c28d05e2 0x2526452850709da 0xea408387f308d9 0x35408247f38082))) (q (q (w 0x253619a84069297 0x19324a7c00d0731 0xebc27d464d8cf2 0x219412c4679894a) (w 0x25461d384fa90cb 0x254e0b784bb0935 0xbf24aac3a308d9 0x49c36949578426)) (q (w 0x1584353863c92b3 0x1a842b046a787ea 0x2576225893c92b7 0x1a5634a86970d41) (w 0x1a862ab86978ac2 0x31a30cc6190619 0x1a4c2ac495f803a 0x258e01c810892c3))))))) (q (q (q (q (q (q (w 0x1a7634e87f708cd 0x157231ec64f0c79 0x1a9a34ac5610d2a 0x163c35446a7813e) (w 0x25962b082c10fef 0x1aa42f5c60d0bd5 0x100a306c56104b2 0xe4a4b3c3ff0026)) (q (w 0xe6a4b4c397001e 0x246419b896b8016 0x25be165873e92db 0xbf24b8c0130735) (w 0x17ac12e497384e2 0x1acc02c870c92eb 0x25e640287f092ef 0x25ee133801104d1))) (q (q (w 0x4124bec12b0e19 0x20442b0497f813e 0x26060b7849a9023 0x126a309c6130619) (w 0x127a4c1c499002a 0x202424f49858672 0x12dc2a148098932 0x25664ac870c930f)) (q (w 0x156a4c4c1890989 0x185c186498b8a3a 0x1a2634485388c2f 0x123c24a817d0969) (w 0x4b409f8976931b 0x1a7634e856092ef 0x2d44c7c051022d 0x4fc38686b31323)))) (q (q (q (w 0x23ec1864993825a 0x1cfc10c86b291f7 0x151a4cac12d0256 0x1fdc2b04997885a) (w 0x266604f82588fef 0x266e3a689790ea1 0x1f623fbc7f70579 0x104083499d8646)) (q (w 0x268618d838a933f 0x14b24d1c2a10a8d 0x120c262452d890e 0x132624184c8898b) (w 0x240a263c483098d 0x5140cf490385c2 0x1fc62b587f0833f 0x1fba258c47b0961))) (q (q (w 0xc0419447ef8aea 0xd7e181835e8653 0x12ca1aec30306b9 0x11ec25a44b388f6) (w 0x5960a18164896b 0xf32275c47d09d5 0x50c0b443cd860a 0x59e0a1816682d3)) (q (w 0xc92193c301064d 0x52423943258602 0x20ee22c883a88e7 0x24d22ffc56d0bfd) (w 0xbcc44649358ae2 0xa4e39d829285e7 0xb5a3f9c45f0fe5 0x15bc41742d78ad2))))) (q (q (q (q (w 0x16062c08002905f 0xa2c1c5830005 0x15f4001457b8af6 0xe2bf80028afb) (w 0x52a2bfc5b90295 0x16f40a545b98b76 0x16f62df814a8b77 0x8ea0a5c5c10295)) (q (w 0x1844186423b8bbe 0xc3630a830c8b7f 0x15821a4c6210691 0x1a942b045c18d52) (w 0x168634585a08ac3 0xd2211dc68b0475 0x193c2d443498d16 0x177e34786528b53))) (q (q (w 0x1662308c68f0c35 0x1a3c2e245998d1e 0x15ee348857a8b8b 0x16fa2dcc6910b71) (w 0x1a0c2be45bf8d22 0x16ee34185ba8afb 0xa309c6830c25 0x19bc2de40038cde)) (q (w 0xc36337830c8b7b 0x169a2cfc6450b3d 0x19142db45a78c8a 0x185632286328b6f) (w 0x185a2c0c6450b01 0x18042e546178c8a 0x173e30085ce8b97 0x11ca2c1c6010b05)))) (q (q (q (w 0x11d2239c479060e 0x15a441944758902 0x186e22e897e8c03 0x1a9a310c12b0fe5) (w 0x131c285463388ba 0x191627781b9029a 0x215a327c2c905d9 0x12ac42b46538686)) (q (w 0x1644301466f8952 0x1a2e40884fe8d07 0x25a2347c58b09fd 0x6e4277469186c2) (w 0x15820dcc5050a16 0x1d3c3a8893f0cd6 0x1a9e04d85828d4b 0xb542c246a98212))) (q (q (w 0x20ce16d82fa8fe7 0x162e165858b05dd 0xbba446c68305e1 0x6042c2468f8d1e) (w 0xa9c107815892ff 0x1d2c17c82fb0556 0x269e0cb8856934b 0x1d3c3a884db0d29)) (q (w 0x201e11088068d2b 0x1a2a4d4c4db0ea1 0x384386468b89b6 0x20742c681049357) (w 0x26be16182fa935b 0x9c417c49b183ba 0xaa415681589367 0xbb24dbc74b136b)))))) (q (q (q (q (q (w 0x136428449b98d06 0xb5c43981dd0aba 0x7744b942d792b6 0x26f649584fe9377) (w 0x10124dfc05f0229 0x6ac42b49c1811a 0x156441a84ad095e 0x19c434984fb09fe)) (q (w 0x271630b86629387 0x271e2dc86610961 0x11c43f888ad127d 0xe440f48ad8a3e) (w 0x2cc08b481f87ea 0x272e16c81589393 0xbf417c8213036e 0x8544e549cd8e96))) (q (q (w 0x1d2c17e82f9041e 0x139c27288569397 0xbe40db821e939f 0xb0c17c49d185fa) (w 0x275640884fa93a7 0xc9a4ebc4db09f5 0x260a4ecc5830c3e 0x14742a349db896e)) (q (w 0x1f8a4eec55b04e2 0xa7c17c49df8596 0x278e007840693c3 0x5624f2c61d0651) (w 0xe9c34e49e78e96 0x27ae0c184b093d3 0x100a4f6c7f90a72 0x8444f349ef8156)))) (q (q (q (w 0x16fc4f2838693e3 0xbb24f9c41b08c2 0x5fc29d49f5827a 0x155a4fbc4af0a02) (w 0x269439f49f989b6 0x13ae33684ea93f7 0x19b619884b90931 0x14e42ab84a111f1)) (q (w 0x27f610c82fa91f3 0xe1a198c3310931 0x86428549ff8652 0x280e4c9873e9403) (w 0x52c16a82f90e7d 0x12a416182350c2e 0x14e42ac82710306 0x1364223851f1276))) (q (q (w 0x1fac39387410e92 0xfc41e9895b10e6 0x281619186a30c76 0x281e1b58367070d) (w 0xe2c1c3802b0b05 0x1d04282839d1413 0xfd41f8807f0e4e 0x18643a283231152)) (q (w 0x147c29c84a10952 0xfc41e98a05140e 0x207431d87eb0c5a 0x1d043a483230d46) (w 0x281645487450ea6 0x40438680e10221 0x1a8c3f589ec9417 0x23401c8a0a93db))))) (q (q (q (q (w 0x16fc33089ec9417 0xfd4505838a93db 0x27b41d1831d08da 0x112c223851f0de2) (w 0x1d143a987410e92 0x18ec50284f11152 0x2074427862d0d46 0x27ac29e4a058886)) (q (w 0x16fc33089eb8a72 0x13fc0d585588cc3 0x145c118814b09ce 0x12b430b865508e6) (w 0x147c49d89f70a72 0x21cc35187eb0d02 0x282e2b088a712b6 0x283626d851f1385))) (q (q (w 0x1c9c3a087490e9e 0x111c22187510b22 0x1d4c5028751074e 0x145404283cc940b) (w 0x272c39f40858a2e 0x27b41d1846d1326 0x1d2449d851f04e2 0x13c440e884f0e82)) (q (w 0x111c50287530912 0x264e22586f10886 0xb542ac81ad05dd 0xbf216ac2850296) (w 0xb5439f8a0f8432 0x1d241d484650d66 0xd7a16ac2710e4e 0x28461c583870056)))) (q (q (q (w 0xb54042848b08e2 0x185c43e86250c5e 0x14e425584a90c26 0x1d043a4893b0a3e) (w 0x1fac34085c10c16 0x18b44ad88730d46 0xb562218447103a 0x1d421bbc37700dd)) (q (w 0xe8c1d389ed05aa 0x110c22387410e92 0xb543a6448b8a3e 0x28141f487531326) (w 0x1fc45068a0a85ab 0x147c24582d50ea2 0x1d043a484470886 0x28141f487530e4e))) (q (q (w 0xb5635187eb0b22 0x122e05a80af12b1 0x184e16182cb13f5 0x11c44f984cb0ab2) (w 0xfa43a087490e9e 0x1b4c28f8447082e 0x132c4e14959883e 0xfa439389f308e6)) (q (w 0x111c30b865508c2 0x106c20b87410e92 0x264c238874e9327 0x18b404289590ea2) (w 0x20742c8868110e6 0x21f431786a312b6 0x1d043a484470a3e 0x256620b841b07d2)))))))) (q (q (q (q (q (q (q (w 0x13424c9c31b0809 0x28124e1c37106ce 0xb563a982d512b2 0xb0c39f821905fd) (w 0x25662c2866485ff 0x156c13882e505fd 0x147c4ad88730ff2 0x119c1d486b3127a)) (q (w 0x27a43a8881d109e 0x25ba17fc2d50ea6 0xea435985090432 0x21426589ff073a) (w 0x16fc43e861d0c5e 0x155c2ad84d909c2 0x207434088730c5a 0x12243a786a312b6))) (q (q (w 0x103c20d87410e92 0x212265c51f082e 0x1d3c23884e111f6 0x256c34088730aae) (w 0x147c265874d0d46 0x103c20d87410e92 0x1d4c17f82d5082e 0x132e28f89f885ff)) (q (w 0x256c43987530e9e 0xb5617f875105aa 0x126a17fc0230321 0x101247dc49f069a) (w 0x180c178496f8676 0xb5616a874693db 0x156a286c4d90a19 0x128428649f38a6a)))) (q (q (q (w 0x27e61e385188a1b 0x23e643987eb11f1 0xc624fdc0e10de1 0x283a4ffc45308a2) (w 0x1cfc35986d3055e 0x281609b81350262 0x282e2dd85cd033d 0x11aa506c0b512dd)) (q (w 0x122c0894a138ff6 0x21f250ac7450e1a 0x146250bca110c46 0x27142594a198456) (w 0xd1c22184471437 0x13fc235846d0302 0x2074453884f09f6 0x153c2684a1d8ac2))) (q (q (w 0x288623a89da943f 0x288e23a89db05a9 0xb4423588450ab9 0x2c08a48458896) (w 0x8642844a258226 0x157416b84d90e7e 0x384378844b05a2 0xea43a886b3144a)) (q (w 0x256c439839d074e 0x28960708a2485af 0x112c3788a278e1a 0x207442782d708d6) (w 0x1a5216bc70d0e8e 0x1bc42258a0505a2 0x1d1c16a82d7144e 0x9b411e822c85af))))) (q (q (q (q (w 0x2cc0bb8a0584de 0x28a62048546944f 0x28ae176893d04e2 0x46420280391341) (w 0x62c4f883c29343 0x1cfa4f8c5070a0a 0x26c1fb4a2d855e 0x130418c4a2f8796)) (q (w 0x109c21183189463 0x28d61f585149467 0xcc251bc4bd0931 0x102c2334331897a) (w 0x10b418c44bd8886 0x9042964a39885e 0x1cf4152854504d2 0x23404a809f0da6))) (q (q (w 0x28f615782fc9477 0x1f6a51fc6d30e7e 0x24721bcc3e106f2 0x152a3edc3110982) (w 0xb2c1764a41855e 0x291616582ee9487 0xabc2c886711379 0x49c09686d30e7e)) (q (w 0x136c50e83a705aa 0x12245118751074e 0xb5429787410e92 0xacc2ac49bd8e9e) (w 0x27c428b84d909a6 0x152c18a852b0a3a 0x1d2c3ed891d0a86 0x26b41c2886093e3)))) (q (q (q (w 0x1a8c34084711142 0x234245895b0cd2 0x1d141ff8405078e 0x1284247831b0646) (w 0x11c416a837f13e2 0x1a0432d85910d26 0x1d344ad86690d46 0xe163a78747137a)) (q (w 0x161429382250a2d 0x155a430c7270e92 0x218430c84430a4a 0x13ec27f81a5094e) (w 0x136c1ac867909a6 0x1d243a886a5074e 0x1a4c33884710e82 0x19a435186810b22))) (q (q (w 0x212430c74f12b6 0x26341918381143e 0x21f4331862f0703 0xe8c1cf84430c2e) (w 0x191c238846d127a 0x1a8c340865b0b22 0x28fa4f8c95b0cd2 0x27c4093812d132a)) (q (w 0x218427883850812 0x1d043a489bd0e9a 0xb5c3a382d50a5e 0xd4448e42d58e9e) (w 0x160c31342d78622 0x28bc1c58a11008e 0x1a0428a43858646 0x128424948618d46)))))) (q (q (q (q (q (w 0x27c6125852c937b 0x1402011c023019d 0x53c296458b8b16 0x1a043514a11898a) (w 0x288e0498104943f 0x1cfc208813d08d9 0x28fe15282a10da6 0x1b2523c3a713ad)) (q (w 0x16408a4a498066 0x1c344fd8a149497 0x1aca4fdc1270262 0x4ec39f86f1139a) (w 0x1d1c369813d0262 0x10b43488318939b 0xb543a1874b139a 0xe7449e83530a82))) (q (q (w 0x1d1c2c8864708ce 0xe7434e49cd8812 0x285619a84988d3b 0x1bc435980e11495) (w 0x49c098813b0e1a 0x15144f882f8949b 0xe5c4bb873f055e 0x10bc216831906c2)) (q (w 0x1d0c3a58a4d0da6 0x119c1ce893d05aa 0x10b620485910c8e 0x10b2217c03111f9) (w 0x151a216c747139a 0x83c4db89e70a56 0x7dc2dc85dc91fb 0xcdc405840483ef)))) (q (q (q (w 0x26de5208a029017 0xcd42028011093d 0x26de25089b6939b 0x128425b89d70ea1) (w 0x2042bb49d79306 0x1cf24f8c4710a36 0x151c51f8a038452 0x293e28a851b0a3a)) (q (w 0x2732528ca2d0a8d 0x1d0c3a289cd88ea 0x7cc5164a5385aa 0x147429385850a8e) (w 0x13f42ab86190356 0x1d4434a84db075a 0x1b4c4c184a1096e 0x1d24206840b0822))) (q (q (w 0x275c34987270e82 0x28b63a785910ce2 0x155c173851d14a1 0x1d4434a84db09fa) (w 0x1b4c4c184a1096e 0x1d0c516893d149a 0x1644349867105aa 0x1d1c52984750e9e)) (q (w 0x6e44d44695885a 0x247428e83150aae 0x26a63a7874b0a86 0xc6c245c48b0809) (w 0x26dc516c745091e 0x1d1423589fb0da6 0x26dc1ce880a936f 0x164435186470cb6))))) (q (q (q (q (w 0x1d0c3a2874f08e2 0x154451a49b785aa 0x1cfc4bb82ef127a 0xc6428481dd11fa) (w 0x13443ed84c309b2 0xe641ab83610d4a 0x1284247831b0726 0xb543a1874b1352)) (q (w 0x1644349860308e2 0x19a435186810cb6 0x1d344db874f12b6 0x28fc501851691fb) (w 0x12842a1854b0a3a 0x119c52783eb091e 0x196c34088fd073a 0x11c42c886a30c8e))) (q (q (w 0x1a543a689b70e9e 0x1522216c42d0e8e 0x153234ac51d04e2 0xc9c1f848fd8a3a) (w 0x192447c864a9353 0x101405786d291f3 0x253a4dbc409083e 0x147c29c4a03866a)) (q (w 0xe74233864b0fd6 0x127c25089b71406 0x1d4c3a38335142a 0xb543a18475085a) (w 0x164434984ca8c97 0x198251ac74f0ea2 0x12841a281b906c6 0x1fac1f885390792)))) (q (q (q (w 0x156c34986990c6e 0x1b4c39f89a50586 0x11a42338a4d12ee 0x1d043a4851f11f2) (w 0xc6c51a84f10912 0xb543a18393072e 0x184c2ad46378e8a 0x1a1c52688730da6)) (q (w 0x128447c853908d2 0x28d4309c1b90a3e 0xb543a1863706c2 0x1d1c32588a90d3a) (w 0xc9231bc42d0ea6 0x122a192c5bf0c3a 0x1d2c1c983610fda 0x122e1f489fb0da6))) (q (q (w 0xb543a1893d066e 0x192c204880a8c97 0x25f2325c2d50e86 0xef41e386b313de) (w 0x128c29887510a2a 0x102420f86d3145a 0x192c1ce846708d6 0x11c416a874307d2)) (q (w 0x1a0432d85910c8e 0x14c63a9874d0d46 0x137c27e81a509a5 0x124430b817b0296) (w 0xeb429085230a7e 0x1d444cd84a3075e 0x11c439387410e92 0x196c2c886850ce2))))))) (q (q (q (q (q (q (w 0x1d344ad86690d46 0xe4c1b086128c97 0x183a309c467073a 0x134426983650062) (w 0x1284254850509b2 0xfc424783c90796 0xe7432586130636 0x14c43a288a908ce)) (q (w 0x1d0c39387410e92 0x1644323847105aa 0x1a8c32d881d0c7a 0x1d4c3a6895b0cd2) (w 0x10b43a386370e9e 0x7bc0f985848063 0x12ac0b08490885b 0x14c604f81088957))) (q (q (w 0x1412309c2a105f1 0xed4472463786ea 0xee426081b88c97 0xee448944c18632) (w 0xc3c18a84308773 0x1a761a984308d0f 0xbea322c3750c89 0x18dc0dc48e58376)) (q (w 0x191632289168c6f 0xe7427d864d08d9 0x285424f84a11406 0x19e421748f9866a) (w 0x1a9433488a709a6 0x1d24238895b0ac2 0x1d4426d82d50e82 0x205c4b1442f8e9e)))) (q (q (q (w 0x10dc046867b0736 0x11841ff840509f6 0x285447c84a10812 0x1d0c0188747066a) (w 0xc9c1fa46a585aa 0x41a193c6a30c76 0x67406e84d50056 0x1844353832691f3)) (q (w 0x11841d7861910fa 0x11b2193c4470886 0x23e41938a1d081e 0x164433488170c8e) (w 0x1a943a2895b0b82 0x1d4426d842f0e9a 0xb5439387410e92 0xc43a784470886))) (q (q (w 0x12dc50a43278e8e 0x123c25081b88c23 0xe641cb831b06c2 0x101c1c8843e8d4b) (w 0x153c15c84d28723 0xe441e385150a36 0x2284083808d01a6 0x1d3423886a50072)) (q (w 0x191c236839d0c22 0x19a4467865b102e 0x256c35185c10b22 0x11d4193874f0882) (w 0xb543a187470062 0x23e41ae84d08723 0x198426c862308e2 0xd141ce850510fa))))) (q (q (q (q (w 0x191c29c846d0942 0x164433487eb102e 0x13c44ad86a30b82 0xe4447cc7530a3e) (w 0x111c22187410e92 0xc423a83270e9e 0x10fa1c8c2d50e8e 0xed426083cf1246)) (q (w 0x26b401c80d30d4a 0x1306351865b1142 0x234489c3370809 0x18443a684710982) (w 0x1d0c23a874f0e96 0xcd44db44c185aa 0x11c450f80848c23 0x21f431786110e9a))) (q (q (w 0x13043a9851f0836 0x1d243a283910812 0x111c22184410e82 0xc9c3a782d50e86) (w 0xe463a3803108ea 0xc5418d8a3b07e9 0x11d425b81b90932 0xcf41a2848e8983)) (q (w 0x26c06e85830c32 0x1a9401c88a1020e 0xe74260874d08e2 0x196c40b864708da) (w 0x1a8c2e085910c76 0x1d0c39387410e92 0x1d2447c874f05aa 0xb5422384430e82)))) (q (q (q (w 0xc423a83270e9e 0x27c2260c3910e8e 0xfac1f689ad01ba 0x275c3a68471131a) (w 0x1584467865b114e 0x1d043a4895b0d46 0xfa4454840f0e4e 0x21f430b8663081a)) (q (w 0xe442608461081a 0x1d3c23a832709e2 0x111c22187410e92 0x26fa193c7470062) (w 0xc9c1c8c70d01c2 0xb543a1844b0de2 0x135a193c7470062 0xd4c40443eb833a))) (q (q (w 0x1a1429c44c18932 0x1a26344846c8c23 0x1ff2393c32d146d 0xdec18c474b873a) (w 0x59625381649153 0x11b429f84f905e1 0x164442787eb0c06 0x260a47cc81d0d46)) (q (w 0x13ec491c4a108ea 0xc9c23285910ce2 0xc43a7875109b6 0xcd424547518e8e) (w 0x26544d5843e8917 0x6e441b83c706c2 0x14e41a084a107e2 0x1a8c31e87eb0cc2)))))) (q (q (q (q (q (w 0x11043a08749103a 0x111c221832708c6 0xb543a1844b0de2 0x1d1427887470062) (w 0x28843a9851f0916 0x1d0c3a383270912 0xe42245c75105aa 0x122c1de86b30256)) (q (w 0x112c37883270ea2 0xb543a187470062 0x279c15589ca8723 0x1cfc4d282d905b6) (w 0x15e4386448b92ee 0x1a941de86b30256 0x11c4351865b0916 0x1d3c1c8874d085e))) (q (q (w 0x112c37884470886 0xc41938a4d0da6 0xc616a87430e8e 0x99a05fc51f017d) (w 0x163c15f42d58442 0xe462f5825a864f 0xc601885670e8d 0x1922217c2ad0a95)) (q (w 0x14b2245c4690b0e 0x92c2a2458787c6 0x1ace05481168cc3 0x1b52378c28d0ed1) (w 0x1da4438841f0156 0x1a0e34186008e1b 0x15723a1c20703b1 0x64c0eb474785a2)))) (q (q (q (w 0x10e621c839a8e93 0xcdc20283dd101d 0x12bc4e7474d9232 0x147c3b4474f895a) (w 0x36c06e85828ea3 0xa1416982ec92c7 0xbb411b855a92ef 0x78c2bf497d85a6)) (q (w 0xa0c176499583be 0x78c0a5499b858a 0x14c0ec49a583be 0x26de10581d69357) (w 0x76a4dfc01503b5 0x76246cc1d911b2 0x18c1cc49cb8416 0x279e443838893af))) (q (q (w 0xbf24f7c76102b1 0x27ee10989f18556 0x280e16c82a705f1 0xbe250ec20d1065) (w 0xb644f74a1f85b2 0xaac4f74a2d85b6 0xcb418c4a35854e 0x21d421586de865b)) (q (w 0x11d424f4a3784f2 0x246e48d88ee9477 0x23ba51fc1350dd9 0x58c48d4a4d84de) (w 0x176433e81cb0a36 0x224233dc67b0ce2 0x28cc3928809115a 0xd5c1c783ff0812))))) (q (q (q (q (w 0xc641e787230c12 0x11d4474887f1132 0xef418c83cf12da 0x21fc44c83b70776) (w 0x232c483438f8c12 0xe521dbc2d11162 0xe621ddc33700aa 0x21fc1c7833700aa)) (q (w 0x2e443f438f8c12 0x18244b6887e9013 0x225c46688be915b 0x23440488ef0502) (w 0x220c5198725080e 0x226443f83ff0fda 0x22c41b088ac9163 0x8a428b48b18c12))) (q (q (w 0x21fc19b88b0917f 0x284449348b18c12 0x22f427d48cb923a 0x1c9446684a30a2a) (w 0x8a452648bd8abe 0x124428d815b0442 0x13ec33886590cfa 0x149442b46598abe)) (q (w 0x134c28a81970a4e 0x19fa333c6670cfa 0x19c448581eb00c2 0x196425384a50cce) (w 0x232c1fc83fb101e 0x22642af831906c6 0x1c6c389870b0c12 0x136c45e83cf0912)))) (q (q (q (w 0xe3c35783b311d2 0x21fc44b87230e32 0xe4a333c8b1078e 0x199c195842705ae) (w 0x1c8c1d984db117a 0x1abc38c86091132 0x225c1e388e9071e 0xb5e458843710fe)) (q (w 0xee418c83b512d1 0x182444c843705ae 0xb5e43f88b1079e 0x13021c7c5bb0c49) (w 0x11d451983190cda 0x1c7c19a889906c2 0x21fc1e7860905ae 0x19f600884048ccf))) (q (q (w 0x23bc34682810721 0x220c04688090a72 0x1fb44a68725119a 0x19f420486671466) (w 0x126424f84a102b6 0xcd444c855f08ea 0xd8443f82d70e3e 0x341cd43918c12)) (q (w 0xe44304887f066a 0xcd451d82d70e3e 0x21fc16b871f0c12 0xe4619a8a3a85af) (w 0xa0424cc08d11b5 0x20244778a330f6e 0xd843f68883080e 0x116444c8609115a))))))))) (q (q (q (q (q (q (q (q (w 0x199e43f83ff05ae 0x157c2f086851155 0x1edc14086670812 0x101c40488ef1466) (w 0x22b41b087ed1106 0x182416b845907fe 0x226a2f0c89910fe 0x1782333c14d03fe)) (q (w 0x1786304887f066e 0x2264407800d093d 0x21fc1fc83cf0c12 0x184407468d8bc2) (w 0xfe41e786091132 0x242a404c5e110fe 0xfec1e3855f0cf6 0x224444b88e90cfe))) (q (q (w 0x21fc2f084750d1a 0xb5c22c88090faa 0xe7421b839287f7 0x1824006805507f6) (w 0xe443f85e107f2 0xf3c3048899101e 0xfee2f0887f07f2 0x20e22afc4370bc1)) (q (w 0x1ed42af83930772 0x182444c83f907f6 0x17841e782d708b2 0x66c40d439390fe) (w 0x25ac20243f99216 0x18241c9887f07f7 0x1f7c26d86588cf7 0xf3c1e388991196)))) (q (q (q (w 0x11643da887f0bc2 0x23a444b889105ae 0x19ec19a83fd1122 0xe4c304839d076a) (w 0x21fc2f083cf0632 0x21fc304880b1132 0xcac1fd42d78726 0xe4c43f860905ae)) (q (w 0x20341cc42d78abe 0xfee27185588727 0xb5c1fec0b5022d 0x69c464455f90be) (w 0x18260b9826c8bc3 0x1eca32cc22904ad 0x28dc3ae467b8336 0x24641ee84048cff))) (q (q (w 0xef435f468d866e 0x20260f481e70f6a 0x2722405c3391475 0x11bc26b480d80be) (w 0x20e602f88ae9037 0x127a33ac6750579 0x2d4089487f8676 0x224616b885f1107)) (q (w 0x434007843b080d 0xb5c42f855f1122 0x45c009839b021b 0xb5c08a843d05ae) (w 0x43616b810d00be 0x25c216bc335093d 0x10f608a8117087a 0x1f1a2afc15f1191))))) (q (q (q (q (w 0xc04192485f9146 0x22462ec81c6864b 0x12042418a150f75 0x24341c9894c912f) (w 0x11e44644393866a 0xd342024899860e 0x3450248ab86a6 0x22c62048992915b)) (q (w 0x22f6006800f093d 0x66c3d348cb88ea 0xaec0ad82d491d3 0xb562ec858f038e) (w 0x23d2477c1630f61 0x2cc13448f5865e 0x24661ce8942921b 0x246e11182cd0575))) (q (q (w 0x145a48ec23f0459 0x12c357492788e2 0xfc35d49438086 0xe2a4a1c9430e2a) (w 0xeac280496b8646 0x25c602588a092db 0x11b2477c8ef0eb9 0x27262b883a713ce)) (q (w 0x1ada4f3c09f07e5 0x28463b887110256 0x28de38a80d50df1 0x1db2526c3a70711) (w 0x13ec27e83a703d2 0x25462b88950949f 0xb2c47bc8f70b81 0x1db4025871094a3)))) (q (q (q (w 0x29c02e811694a7 0x295e38e815894ab 0x13ba52cc77502b1 0xdee283850b06f6) (w 0x1dba19cc339002d 0x74a52dc7770646 0x127a52ec18b030e 0x840644a5f8636)) (q (w 0x62c0c381d094c3 0xea41d9879a94c7 0x299e0b88a0494cb 0x29a6384841f0d99) (w 0x75a535c8ab098d 0x6845314a6d80ba 0x1e741d486ca94c7 0x29c6238876294df))) (q (q (w 0xbf2539c0430d69 0x136c3904a75855a 0x29e602981d094ef 0x29ee005801103b1) (w 0x15142a383531311 0xc444c4854a94fb 0xc4653e852d07c6 0x5fc11a836b0ca5)) (q (w 0x15642ab84fb0356 0x11aa329c56509fa 0x68452e4a7f874e 0x128c27e4a5d829a) (w 0x84410b8a569503 0x2a161e083189507 0x27523f4c1dd0fd1 0x134a4eac56509b6)))))) (q (q (q (q (q (w 0x15a43b84a878336 0x200c2b04a898ace 0x5433e480388e2 0x103c20a86de9517) (w 0x1bac20887b6951b 0x107c36e4a8d951a 0x107c3674a8f8f3e 0x80414e82fc9523)) (q (w 0x2a3454787aa9527 0x1b6c208878e951f 0x2a5e1208266952b 0x13ea54cc89d04d1) (w 0x104437344fb8ce2 0x8b41334a9b8f66 0xb6c16c8a56953b 0xab41548a56953f))) (q (q (w 0x288e08d8a229543 0xc5c24184330a85 0x286a18bc313090e 0x150e23d8301063a) (w 0x12cc32f85c502d1 0x4fc38c4a1b82fa 0x27ba415c82b0d5e 0x1d62551c215041e)) (q (w 0x27ba552c767074e 0x1d62553c20d0426 0x120c4c44aa98096 0x28d614f8a349313) (w 0x2912415c82b1421 0x15944854a118ad2 0x22ee2b188ba9217 0x279a522c565120d)))) (q (q (q (w 0x29c4c749e788ba 0x267e22f899e9557 0x1f6a25ec4550979 0x117451747db8626) (w 0x2ab60868030945f 0x14c24bbc56312ed 0xb8433f453188ba 0x22660a488988cff)) (q (w 0x27d253fc57114fd 0x15c452349f58aea 0xede2b283b6948f 0x150a53ec8a314f9) (w 0x15ac4bc45438646 0x24ee2b1893a92f3 0x27a24a4c1551291 0x15ac4fb49e98ae2))) (q (q (w 0x162e2b2858a93ef 0x1d3a4e7c47d139d 0x15a44be474f88f6 0x293e2b88a4e92fb) (w 0x19ba2afc1430abd 0x15b4344466f88f6 0x117622e86a88d13 0xe12354c56f128d)) (q (w 0x15c433c438588be 0x12f62b384bc8cf3 0x29fa4a3c4571499 0x15ac2654a4d88ae) (w 0x272622b89c88997 0x27a2333c1550ccd 0x159c42249e988ae 0x277e2b489de908b))))) (q (q (q (q (w 0xfe2528c56914a1 0x10c1c543f98aca 0x29fe22a83230752 0x13e2be8597009d) (w 0x5622cbc00b13c5 0x150428349e394ba 0xaa433082f88a83 0x2ac60ba88d8955f)) (q (w 0x1be2559c4710921 0x68255ac6ad0752 0xbda55bc1d3036a 0x12142834ab9852e) (w 0x6cc17d4abb8906 0x2afe472889a957b 0x5ae0b9816b1135 0x2912560c1a103a5))) (q (q (w 0x99a324c64910e6 0x23ec264491d923a 0x23ee23a84c98936 0xa42561c23f05e9) (w 0x44a2f7c5b90bde 0x5bc54e4ac58152 0x25664ac84b2958f 0x1512564c1851539)) (q (w 0x17c47a4acb896e 0x1afc1d5879091eb 0x2b3e1168264959b 0xbe2568c057022d) (w 0x2c46c4ad3953e 0x23ee0b988fa95ab 0xa8456bc7c702b1 0x2b660c581fb052e)))) (q (q (q (w 0x142256dc0b31409 0x2c41344add956e 0x56428f87c695bf 0x2b8e240815895c3) (w 0x15321efc3df0a59 0x80417b452d8942 0x2b96251853a8a9b 0x2932573c0150731)) (q (w 0x149c2c246498c92 0x4c1364ae98c32 0x1936326890a95d7 0x9b2576c42d0c31) (w 0x152a577c00d0016 0x14221a7c351069e 0x233c28b435189da 0x2bce0f586ae95e3))) (q (q (w 0x2bd62b186971175 0x152a57bc3230e29 0xab425f85450b0e 0x2be637181588b0f) (w 0x56257dc7bf02b1 0x58c3ac47958f2a 0x174c0e34afd8f2e 0x23cc12b45d38a2e)) (q (w 0x8a42388163150e 0xda41ea89c491e7 0x145c1a08181096a 0x124424a84d70a36) (w 0x11c40cd88f3038e 0x179c335865d10b6 0x8a412b85e3119e 0x2aec0ac45e782c6))))))) (q (q (q (q (q (q (w 0x56c0c981d291e7 0x27c04986dc938b 0x2c060cd876495ff 0x1aaa581c56d1425) (w 0x1ff2582c1350262 0x6840eb4b078ada 0x1b5404a875a9613 0x49c35f4aff95fe)) (q (w 0x1ebc0ac4b0b8246 0x2c3e3dd8158961b 0x2c4626c835709a9 0x1702589c22112f5) (w 0x20c28d48919122 0x2c5e1de850a962b 0x178258cc5650ac1 0x2c6e0e581c70052))) (q (q (w 0xbba511c0d51445 0x89c12e4b1d83d2 0x5ec11b814a844f 0x12fc2174b1f88fe) (w 0x12fe0258790885f 0x1962590c22914a1 0x1a142f5853b091a 0x52a246c5910b82)) (q (w 0x14745144b238a4e 0x24143eb877a9453 0x24160b187c88faf 0x2c960e588270eca) (w 0x872341c5690d05 0x136c543421d8316 0x223613d888c964f 0xbea594c20705f5)))) (q (q (q (w 0xeac3454b2b841a 0x201429d4b2d8aca 0x2cbe2218616900b 0x1fca4fac28d13e9) (w 0x119452242d385a6 0x1a4c30182cb1422 0x18623f9c6711216 0x2552598c4470886)) (q (w 0x111c59749558836 0x2cce056826c965f 0x5d44c24b3582ee 0x2cde1a28538930b) (w 0x161259cc169038d 0x155a59dc27f04ea 0x14cc2ac4557965e 0x154428b4b3d89fa))) (q (q (w 0x15fc2e28b38967f 0x22fe28f88be9673 0x22ba5a0c0390731 0x15542354b4380aa) (w 0x15c08a4b4589fe 0x2d2633584d2968f 0xca25a5c5831661 0x273a194c5830c3e)) (q (w 0x76230fc4170836 0x15da5a6c06102e2 0x16ec2754b4f81ba 0x2d46250849a89d7) (w 0x2c625a9c0d50df5 0x17025aac4db1692 0x4b44dc4327864e 0x128434f4b5788b2))))) (q (q (q (q (w 0x15a45ab879e8d3f 0x18c41e64b598596 0x145c28d85bd0a4a 0x1fdc467819701b6) (w 0xb2c2b4895b14a2 0x1c5c5ac876e8b7b 0x65c06d889896b3 0x29443fb85bd033a)) (q (w 0x15a439787a1021a 0x9cc3d382290596 0x1d6c38b8b5904ee 0x7d44b64b598ede) (w 0x2d7652a86dc96b7 0x44a5afc15b04b9 0x2d725b0c08d01a6 0x17e42c488db04f2))) (q (q (w 0x45404680d3057a 0x2d64114805d022e 0x2d663ad876f0596 0x1d225aec2db0f45) (w 0x1d2608382bf0072 0xbf416d82ab0f45 0x74a5b1ca0305f6 0x163c3a44b6582b6)) (q (w 0x29d45ae4749902e 0x23025b3c2fb125a 0xbec5b182fd0cee 0x8040fd87a296d3) (w 0x67a5b5cb631406 0xd1c27386190b9e 0x13fc15d83d7088e 0x1ff4509890b0a02)))) (q (q (q (w 0xecc06e88a70b1e 0x1e7c3fb8b190b82 0x15943d08781021a 0x229c4278b448b9f) (w 0x1e7c58c881d0766 0x2d725a2c565021a 0x173c35e4b5d85b2 0x77410482070f52)) (q (w 0x173e3ad8229037a 0xbec17e8a5d16b9 0x95c0d98b6496db 0xbec17e82711182) (w 0x35415e85f90b12 0x173c5b68b6f8df6 0x1af22e7c75b0452 0x82410387a9168a))) (q (q (w 0xb4437d8b6d03ba 0x173e38b8b590b9e 0x47436e8a030df5 0x7ec35e87a30246) (w 0x2dba5b6c201040e 0x1c5c5b182fb0586 0x158c07f860c96c7 0x2d9c2fb87ab057a)) (q (w 0x46c46d86fb0bc6 0x8a45b186dd15fe 0xbec17e82c304e2 0x1d6c38b85cf16da) (w 0x17408a40ff96b2 0x1eac5478b068b9f 0x2c622f1c79f021a 0x112c5094b63914e)))))) (q (q (q (q (q (w 0x1594086879f0766 0x2dbe1548a1e96db 0x2db41d986fb0bc6 0x1742bc4b718f3e) (w 0x10f6031843c96e7 0x1af43d18a5516e1 0x80410381fb0f52 0x2dc607f8b590412)) (q (w 0x1e3c3cf83a90bc5 0x76402b80630d7a 0xbf45ae8187055a 0x1745b445e385f6) (w 0xb7c0d98a6c96d3 0xbec4968b690bc6 0x178e07f8b5916e2 0x1b740978b730df5))) (q (q (w 0x2d641038a550d7a 0x1e7a5b8c5e301fe 0x76402b86bd0276 0xbec17e8b5d030e) (w 0x15c35e41878dba 0x1bec16f812f0cee 0x3fc5b486dd030e 0x178c5b8892d05f6)) (q (w 0xd0c30740ff96b2 0xdbc01283db00f2 0x414234846b0ab6 0x1a4c07480e7020e) (w 0x17d42d4858d109e 0x35422582bd0bfa 0x962b3845905a2 0x31a03cc3ad15d9)))) (q (q (q (w 0x39e1218249000e 0x15fa074c7490b81 0x14744fc41878b8a 0xdbe0ee87e28687) (w 0x1fe21edc0570af1 0x164222cc10d151e 0x178e30185a9821a 0x2b923a4c2290fed)) (q (w 0xf8c4a449f98ad6 0x2bb6565837b0a96 0x22263d287a91112 0x2c825acc1e913bd) (w 0x15e2590c7a70336 0x182c5154b698072 0xd0425a4a2b8b82 0x2c8225ac491092a))) (q (q (w 0x3fc3a2875b021a 0x86458b4b218ede 0x9fc0ae8256962f 0x734081825c96e3) (w 0x2d3e06d8b4e96e7 0xb3c0ae8b758afe 0x259415d891b16e6 0x17042c785eb0bb2)) (q (w 0x159c11488e916ef 0x1e043d0872f0e2e 0x1d143ad810d0f3e 0x2642bb4b7981fe) (w 0x1664051860c96f7 0xb3c17c857f04e2 0x17dc48d82bb0586 0x1e8404188e912b6))))) (q (q (q (q (w 0x17ac5b880f90e5e 0x1e7c2b3810d0b82 0x123423945998452 0xbe42bf82710bbe) (w 0x66c0ca82c3059a 0x17fc2cc8965110a 0x1a1445f851916e2 0x16442fb88cf0bd6)) (q (w 0x147c114895b0b82 0x1d6c39787a10f56 0x2c845bc80ff0e8a 0x12363cf8567021a) (w 0x1e8c2ccc2a905f1 0x177e10a820f16ba 0x2d9a45fc19b11ed 0x22fc3d345df8bbe))) (q (q (w 0x4343cf85670452 0x1af409d8b4491d3 0xab43d186dd041a 0x1ea40ee82a9055e) (w 0x1bec2ef82fb05f2 0x123447482c305a2 0x3fc3a2875b0f3e 0x38408940ff9642)) (q (w 0x177e0698114891b 0x145a3adc07f0799 0x19540a584730a46 0x23de022858091d3) (w 0x1c5a590c195038d 0x2aac36e4b4595fe 0x180c0f389f50d7a 0x15d408685910d06)))) (q (q (q (w 0x2d5a341c2cb0f3e 0x4f405f49f58aea 0x1eac3cf86dd151e 0x27d452a8716817f) (w 0x1d125b3c79f0596 0x1c5c05f8b670d06 0x1eac165879f13ea 0x1bec070884a817f)) (q (w 0x2cdc3fe46838896 0x6b42c28b310836 0x277c34286930ab2 0xb2c2ba8af50b22) (w 0x1cbc3d08781025a 0x2cde3d5879f021a 0x2cdc38b868315e9 0xa2c14286dd0a3e))) (q (q (w 0x93c3d580bf051a 0xb2c3cf810d01fe 0x16fc31f8420817f 0x142c2768a308843) (w 0xefc54244ed8a12 0xaea276c4ed077f 0x4341b7463f8336 0xdbe165879f0aea)) (q (w 0x1a0e3cf85750bc5 0x262e2ba898b1455 0xd7c18f83a3070d 0x198a515c6270c32) (w 0x12d41a08a31965e 0x2a1623888030922 0x2a140ad8aef03b1 0x1a8c349865b1316)))))))) (q (q (q (q (q (q (q (w 0x9c40bf88890b22 0xdbc34182ed1422 0x4343d087810f4e 0x14bc165879f0aea) (w 0x13c407f8745017e 0x43413889b886df 0x1a0e165879f0aea 0x2d5a444c03300e5)) (q (w 0x262e165857504e2 0x15d408685910fe5 0xdbc3d487a70f3e 0x29ee53d86088fe7) (w 0xae42ac85270b79 0x16445aa80e90d26 0x262c53d87a508e2 0x15d4086872f0f42))) (q (q (w 0x3fc3a282cb0f3e 0x7cc0ee87a709b6 0x3a61b787a90fe6 0x1e942dec47116a9) (w 0x7640eb81730326 0x1af4074871700ae 0x1e9c3f981dd03ea 0x3fc3a2836f0f52)) (q (w 0x4344ef40e9821a 0x1a0c58988be86df 0xb2c3cf8575021a 0x1dbc07487a701fe) (w 0x1fdc069884a81d3 0x1e7c1658575021a 0x2a41348221049e 0x1c5c36e80ff054a)))) (q (q (q (w 0x2fc074812d027a 0x74a05fc79f0ede 0x63c4c040e982d6 0x12e41e0850a82d7) (w 0xf062518812831f 0x17644138039022d 0x256c33484d68973 0x90c133468388e2)) (q (w 0x23dc4d2472f847e 0x306060806e8e8b 0x39e11f80e704c9 0xa745ae8b2b0f45) (w 0x1fce07f80bf052e 0xbe417e821316b9 0x25ea3f9c0bf0fe6 0x9c449d48138542))) (q (q (w 0x27bc26187669097 0x70c0ec80308987 0x26060ee803902b6 0x186a4c5c1f105e1) (w 0x15fa432c09f10ca 0x6dc41e49df84e6 0x10445049ef8376 0xc452988a0950b)) (q (w 0xfc4504b138e22 0x1d8c25b8766966f 0x1aec1d386c896af 0x103c3e94a6594ca) (w 0x2d7623584690766 0x22ce2c886031165 0x1c3a5b3c5650f69 0x1bc436a4aa99552))))) (q (q (q (q (w 0x242436b46f191ba 0x25c367490991ba 0x4225bcc3e915fe 0x2dfe04a8b7d8096) (w 0x219a5c0c1e90fc5 0xe9c3fe4b8382c6 0x26e25c3c723170b 0x111430c49b984f6)) (q (w 0x26e439244458892 0x28dc4d644498e1e 0x11ec29c49b992e2 0x9c41364b8988fe) (w 0x2e2e0e582f102b6 0x22225c6c4b70a95 0x5dc19c48898422 0xce600e80ad00aa))) (q (q (w 0x31a5c7c2d31661 0x62454e4b918112 0x238647087d09727 0x292011c2a30045) (w 0x175c0e640a58b36 0x15bc0f4888c8b37 0x17562ea825c8baf 0x1ab25c0c5731701)) (q (w 0x12525cac137027e 0x1440874b978646 0x136c3cd410f814e 0x9ec3ce4b998f32) (w 0x1e2c42b4b9b8eb2 0x22ea42bc7390f82 0x23fa2fac5f50d26 0x8a433a48ff873a)))) (q (q (q (w 0x21de43b82948ceb 0x1bd25cec3c90c1d 0x6ec2834b9f8242 0x6c60d881589743) (w 0x21025d1c1631565 0x66c3e84841855e 0x48409586ac974b 0x2bce5798722974f)) (q (w 0x87e0a78153043d 0x28fe5d38a3f0d5d 0x1aea5d4c3f90e45 0x1af25d5c79b03d6) (w 0x2db63d486fb16da 0x1b5a5d6c11d0df9 0x1b3a5d7c12d024e 0x1b325d8c12d027a))) (q (q (w 0x1bb25d9c1270242 0x2ece5d986cf0262 0x1f2a5dac7c302b1 0x2544b84bb78646) (w 0x1b6c20f879c9773 0x1b2c20f86aa9777 0x11a42358bbb0752 0x1b7409d86bc977b)) (q (w 0x2efe36181588dbb 0x2c14366813b0d59 0x2f064a188a0960b 0x1be25e1c44b0e11) (w 0x112c3834bc58896 0x2f2649d8724978f 0x2f2e54a8bc508d1 0x1b3a5e6c21314e9)))))) (q (q (q (q (q (w 0x1aaa5e7c12b0276 0x2f465e786af024e 0x1b925e9c29d10a1 0x24ec56b4bd58822) (w 0x2f660bc816897af 0x29925edc2d90f29 0x295a5eec20d041e 0x8645e04bdf9772)) (q (w 0x2d2a5e0c71505ee 0x26b41d7804501b6 0x1cb43c9879b1142 0xb6c5ed4b4b8efe) (w 0x2f2c04a8b4b1782 0x2f0605d83e90e2a 0x1bb25edcbb90d5d 0x2ee43914be19772))) (q (q (w 0xea41d38bdb141e 0x20ca5dcc46d1782 0x2f2c3ca8bc197ba 0x2f7a5e5c0bb07d2) (w 0xa5c5e58be11782 0x1fec225846d1772 0x2f0610682f49773 0x1a8c450863b103d)) (q (w 0x141416788e6903f 0x239e29c84a10cde 0x1bb25e5c095103d 0x112c1ce8bcb15a6) (w 0x2f2a5edc7fd1772 0x2f245dc87fd073a 0x2ee65ed82710542 0x2b4c13882a11791)))) (q (q (q (w 0x2ec5dc8bb3024e 0x14e25e4c93d1773 0x1a8c3f586a109e6 0x191c23388cd1797) (w 0x1c944fe87230b22 0x49c54f86af0c26 0x2ee45e48bb3179e 0xe7440f4bb98176)) (q (w 0x28c4258481f8ffa 0x14e400c846d068a 0x16ac3f585a10c8e 0x49c01f81090b5e) (w 0x16862088bb88033 0x24f43fe837b1695 0x25c454e8189030a 0x53c04a8411024e))) (q (q (w 0x49c40f829d029a 0x6162d080950822 0xfc1d981eb07f1 0x168616d8bc087f3) (w 0x207e1078ba105ed 0xc642028497106d 0x554336820f086a 0x1f441fc86ca906f)) (q (w 0x1012518c41f0fca 0xc5421a44c18982 0x8b411f8612886b 0x2eea409c8131697) (w 0x2eee09380bb12e2 0x24f23c7c9710f1d 0x2a3c35e851f0032 0x2ec3c087a10f56))))) (q (q (q (q (w 0x2d4c4d64019824e 0x2e43c747a18fe6 0x1e3e0468185024e 0x11d424482d70031) (w 0xfc49d86ca8033 0x83c55f4b538212 0x1b2a55fcbd702aa 0x6455f841f166e)) (q (w 0x2340c281270f1e 0x98414b82711026 0x26e200cc4f112f6 0x49c5dd8bd7143a) (w 0x229448a478f811a 0xb5c26383b90656 0x8643c78b170f42 0x2340c281270032))) (q (q (w 0xa5c13884751026 0x28c200cc97b04c2 0x16d45a942618176 0xcae046812704c2) (w 0x6419580b90f41 0x614093897b04e2 0xbe200cc813011a 0x97c131822d0e5e)) (q (w 0x2d2c13440198032 0x774433425f8542 0x56c134823f1572 0x9a4116894304da) (w 0x66c44842638032 0x1d321dcc7a70657 0x2ae40ee83b9115a 0x8b40ad8157047e)))) (q (q (q (w 0x98a1dcc26904da 0x61400c83b9141e 0x10141ee864a84c7 0x253419a8897129e) (w 0x2a3c49d43b98912 0x107c5eb44c78f56 0x125c28545b595ae 0xc541e783c3080e)) (q (w 0xee42da820f106e 0xee623a866d0176 0x125c204874b1401 0x20dc1e784070806) (w 0xee423a80bb0b6a 0xee614b8a0504e2 0x83c20283dd1291 0x29ac2da80151222))) (q (q (w 0xa5c2638a050772 0x6412f826304e2 0x61605d8127030a 0x98e234893b1785) (w 0x13021dcc04b1391 0x1f4a1e1c335112e 0x24ec36587d107f2 0x97c13089d104e2)) (q (w 0x9860de81850032 0x9a41eec8c70459 0x2f0c1db87d087f3 0x107c3f28a6901aa) (w 0x16d450e87fb04c6 0x9841fc8271052e 0x2ec00c825f030a 0x442644019824e))))))) (q (q (q (q (q (q (w 0x23842de87d2830b 0xf0a12fc7cd0fa2 0x22b457342618912 0x53c5634263940a) (w 0x53c0b68a9c876f 0x1f4a00cc019053a 0x147c3f843c39276 0xfe636587ff0d92)) (q (w 0x1012260c29d076d 0x164446144c7866a 0x203a2dec4a30b6b 0x283c357466d866a) (w 0xa843fe872f8752 0x1cba3a5c0190e2a 0x1c9449d87fd04e2 0x2e1c00c87150e96))) (q (q (w 0x2a7a397c0190e2a 0x1d2e50789fd053a 0x1e3e3098bcd153d 0x27a42c8854f09f5) (w 0x13ee1d384a312f2 0x2a7c3a7890105e9 0x19c434283b70a72 0x164413882870886)) (q (w 0x1c7c466893b13d2 0xe9c3c7872509f6 0x2f3c357874b0e46 0x1c4c05d872f1766) (w 0x1cbe00c87150e16 0x1e3e2a3889d12f5 0x102420f87250542 0x25ea397c0190e5e)))) (q (q (q (w 0x12ec1bd43dd87ba 0xb5a3d0c14d042a 0x1c5c1ce8335129e 0x130423a8bb9160e) (w 0x644098725083e 0x2334473472f8e5e 0x1a14349893b050e 0x16441ce84470886)) (q (w 0x1cbc38f8b07127a 0x1c9420f870b0e26 0x1aba397c0191026 0x1cbc5d98bcf0e96) (w 0x52a397c0190176 0x2cbc4e78559059e 0xa1c1d784430d26 0x2c1c49e8591051e))) (q (q (w 0x1c2c38988cd1276 0x1c8c392841f0e36 0x213c5e584668e97 0x273c27f47fb903a) (w 0x7743fd844308ca 0x14e454f84ad05ea 0xa1c3388685076e 0x24ec2c88271051e)) (q (w 0x107c3858713119a 0x1d2c5d987230e4a 0x2ec00c88130e5e 0x1c7c4668978851f) (w 0x107c3978723051e 0x6600c88130e4a 0xa3e50182db1769 0x2e9c3618a0302b1))))) (q (q (q (q (w 0x56c19544658256 0x23a2195cafb03ba 0x20444b6472f844a 0xc4454e41eb83d6) (w 0x128c47543119146 0x1fee116897a8e97 0x1f3c3ffc51f124d 0x179616d85e4901f)) (q (w 0xa7c14e829715f2 0x273a41bc3dd0032 0x2bd42ac8b2f0e5e 0x233c2c886930a3e) (w 0x273c2ab472f92b6 0x136c39745578296 0x12bc2ab82cd106a 0x1a14349853b0946))) (q (q (w 0x24ec2c884170836 0x9c428f88370dd2 0x1bac36c86d10dc2 0xa5c57c81a30542) (w 0x641ee829f053a 0x112c1688af48aaf 0xa8437585570d9a 0x6600c83dd053e)) (q (w 0x20122abc4db0d41 0x1c040ac472f8a3e 0xfe41d98bc6900b 0x1644342893d0ffa) (w 0xfe42078b6c87f3 0x289c00c48378a5e 0x229650f87fa90cf 0x98a461c44b1569)))) (q (q (q (w 0x230c3fe42638166 0x140c13188c3927a 0x9044d185450812 0x24343fd823f05ee) (w 0x29a211fc019114a 0x230c5de82418896 0x140e2c88647160a 0xe7450982410ff9)) (q (w 0x8fc582850304c6 0x8fe00c88a5160a 0x90637484110f51 0x98e35683b30e0d) (w 0x140e1ce839914c9 0x27423d4ca9b0f4d 0x6f450f82fd1592 0x87c56148a5847e))) (q (q (w 0x1aaa10fc311121a 0x1f94453841f0e96 0x112c13143118fc2 0x1582131c93d0ffa) (w 0x87c1fc825f0622 0x8fc4528b0510ce 0x263a10fc019037a 0x6410f823f8166)) (q (w 0x14405b8116843f 0x2a457781168623 0x87e00c821f07f3 0x98e5828a8f04c5) (w 0x1d2e1078ba105f5 0x1ff434288ff1785 0x2f5c1078591127a 0x2c1414e8297151e)))))) (q (q (q (q (q (w 0x87c138829f0542 0x2b8420f87f890cf 0x9c42f28af915ae 0xa8414e829f052e) (w 0x45a433c867043e 0x1232452c0b7115a 0x229443382630166 0x87c150829f0032)) (q (w 0x1e7200cc019047e 0x1f5a10fc6cb0086 0x50c58f4263837a 0x219e1278b788faf) (w 0x25aa3ddc7bb10f1 0x15cc5ad487988b6 0x161e0a785869187 0x2a02463c45712a9))) (q (q (w 0x2aec44d48e78ad6 0x23ae23d89589137 0x39a275c47d09d5 0x116c5bf40e78486) (w 0x96090802488b7 0x13b247fc147125d 0x117c4b844ed82aa 0x115622a8b5c88bf)) (q (w 0x231a480c14d14c5 0x15bc44648c78ada 0x1a2e2b2868a911b 0x28aa276c21109d9) (w 0x203c3e5445788ae 0x29fc3cd480f8fa6 0xa745c9490d8f96 0x1eca0a7ca6b029e)))) (q (q (q (w 0x1d3c2ac491189b6 0x1fac439844d0a72 0x1a8c4ad8af5050e 0xa1e28f82d11276) (w 0x12840ee881f06f5 0x1a14138853905aa 0x66c2c8893b0b82 0xdee00c851f0f66)) (q (w 0xfd402283cb13b1 0x116c256810907e6 0x1b7c4bc8539012a 0x1cc43db8783151a) (w 0x170440b85910d0a 0x1afa226c6a30c76 0x12c01f8791162e 0x207e57b871e88b7))) (q (q (w 0x204626d881111cd 0x2a3c1fcc29f07f1 0x1ed43db851f12f2 0x9c41db89d0922b) (w 0x1ec43db851f08b2 0xfe400c81bd122a 0xbe4161837a88b3 0x11641fc8a8f1096)) (q (w 0xdee00c87b7047e 0x2b5c3d184150ff1 0xa741fccaf915c2 0xb64586445984e2) (w 0x287417c83b71097 0x1bf413887b11616 0xa1c49d8979089a 0x1ed454786df0a3e))))) (q (q (q (q (w 0x1edc398879f0e32 0x11361bd80190f06 0x156248ac11b1295 0x249e3da851f1222) (w 0xb0c2c886930032 0x1edc226829f05f2 0x212c37e444d8032 0xbe417e8915036e)) (q (w 0x25440e82710b1a 0x1c6454786df1276 0x645e987b70f3e 0x252a497c44d06f6) (w 0x1bf4046858d023a 0x2c3416c80e7103a 0x283c5e987190d7e 0xa7c17c82fd036e))) (q (q (w 0x11344978019023b 0x19ec16a437b86f6 0x77416180190b82 0xdec30982a105fa) (w 0xb5626d88e68543 0x1e741bdc3ab10f1 0xeae36587cd043e 0x113647386730fe1)) (q (w 0x1b2c22a83b30c99 0x1edc3d587d30fa2 0x136c28f844c88ab 0x11363da87b30f62) (w 0x1bf2309c1730991 0x1cc43da86df050e 0xa1e54788370f06 0x804138829707f1)))) (q (q (q (w 0x2c1422643f983f6 0x1152143ca8f050e 0x2f0c38486eb0262 0x81c0ee82870f6e) (w 0xbcc14b82f8850f 0x804309848115c6 0x16344a542f383f6 0x20dc40e87190dfa)) (q (w 0x1afc5d68718889b 0x2f0c22a464d947e 0x2a4326844d0f6e 0xbe416f80e7011a) (w 0x7ec1798287053e 0x241a073c1dd040e 0x24ec3db87d11786 0xb0c2c883c30d26))) (w 0xbf4138829f151e 0x73c0e705f6 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979736741134346),(12,7121267441558950232111),(17,7969817691493336531089),(18,30226724455981094499770397),(24,11677712430),(39,193138595101796551330933891082),(60,153824247165813226898073070772647151149090),(66,13652112894997371207764),(82,14462634693044667080722),(95,14362869846),(96,65591900248762061748813964),(115,5030631857609123864520932178526302),(116,614091105974070521880817033386),(120,923324245609709708),(127,14362787926),(134,95),(135,87421510426769),(142,596745436358569682199108124766),(165,14905419600110310195234),(167,74961998034791482231546006),(178,88860217178770492046557223),(179,1324114368627277863),(180,1324114369164148775),(181,1040455771153162409),(194,9150666051479267508375),(195,10884029392041627942946),(199,1085494517279621265),(207,10994736874783114616842),(216,1026919682966642856),(220,132506722107596),(245,38689795660254835544285201),(251,2271877479334687806636249575604240),(270,8855301948225745174700),(271,9150512881256066572303),(275,1396146123604934675),(285,127243722429311588778786836),(287,12282224785),(288,8855401009271242760281),(303,9150666050926021640286),(304,74962256293718162583183510),(305,1080969473349263407),(327,72542670471362901456396400),(329,614054529363309102598229131288),(336,7896075758889675243567),(361,15089887047995372142626),(362,13577348635934730281008),(363,1040455773166624934),(377,74962256293700018493595823),(383,70124486732194071539032209),(390,14794739153262386675778),(392,118209782210705),(395,136904567341208),(402,30226318708691662164000839),(403,576512433376804890),(404,252565762575990229080561827850),(405,445711915456691504215961092143),(406,8523422699330979070151),(408,1121523315976626377),(412,1040445325658235025),(417,203426094538802),(420,127243279833567804797796360),(421,113813011112078),(423,136903225057464),(424,1085481873164337325),(426,65289669010057027776749704),(430,1486230763086635018),(431,1486246156249423882),(439,4362469408),(443,7674768884196946591880),(444,125359158403281),(445,100949475365900790123339790),(448,18582440459704435528977437114447777298044776602632050820374600),(450,465561775366858298187848461682597985271839),(455,12212194965348715659298),(456,127008023109798),(457,8523422700980246069390),(469,6774938895399978805198602399047727),(475,127005942538409),(476,279803768576604378913216659487),(477,968388282987135121),(479,1085492868750647441),(480,38690090848697360352673840),(482,8855414550312466382990),(486,1522263958689046546),(493,96217939026065),(494,12953518263),(495,16443400372),(501,1630361895557480459),(508,41210408782888348253108270620067496030),(509,14020102020550418202669),(510,14429708430),(528,2434136767347830231678982132613144),(534,123616834470152191827386402),(535,1121523315305357481),(538,1117012018358452376),(540,950373334117474446),(542,13892968607),(546,123314123386407213708361757),(548,5030488239637206808193806773780510),(555,555396320233986056471815483610283811291146),(556,41210408782888348253121779769682165854),(557,72846340790279116803006479),(558,8296213655892576140887563882840074),(559,4722722293080878473238),(562,477896845173195353846318374943),(569,194620672491619),(570,227),(581,316949223642192432154777452576),(582,10671595670),(588,170434436202551),(597,13208413748962376736809),(600,13282160193960348811304),(601,13282196222757367775272),(602,891425031574052344718489354278),(604,15975596522643776733231),(606,1585320400987529296),(607,927794302950825999),(608,127006546518185),(609,75264229273503114548084790),(610,1080992019110232232),(611,1040450275608486038),(612,9150666051479267508390),(613,1711434386438447196),(629,277331515939561726010775109666),(630,1121528812594897041),(631,15906472108),(637,316949224232528777659311390799),(641,8855328947281171587153),(646,1085481871217631337),(662,1121530462130864233),(664,10551929453568162258958),(672,9187564045974489211056),(673,297137346941367964621597106216),(678,869298094524981417),(683,4722888962556008579164),(687,2089335797133173826439968242941962),(688,28455207006),(699,1751936541212688394),(700,10671595662),(701,1769950939722170378),(702,1787965338231652362),(703,14315123789751604543522),(704,1823994135250616330),(705,1842008533760098314),(706,15089887040847405711394),(707,136904701386921),(708,3449143),(709,4169432579004432777248),(710,3514655),(711,3547451),(712,27717009502),(715,14430126223),(716,136902151209141),(717,4722789847075960176654),(719,3318039),(720,869295894763380881),(723,3318043),(724,3383424),(725,3383583),(729,1121530462063755417),(730,4722911475605470642232),(731,3318049),(732,14499591230488700059682),(733,14647165183078376472610),(734,38690090848697360352739384),(735,14499591248083033849922),(736,28992077918),(737,229255959691314),(738,3186983),(741,3350823),(743,11745353882),(744,3383599),(745,35062464555869065940647974),(746,16624574905800796888285198),(747,36574175430877293685628960),(748,3547439),(751,10671472667),(752,2028404386888390116774549011972106),(753,2629760),(754,132504104575133),(755,2434166483349566530422012528484399),(757,3547447),(759,2028399433919380983149711151349784),(762,173181202300988),(763,3416379),(767,13872496542762679066649),(768,175926222979120),(771,3088705),(772,1040432681274695830),(773,3547457),(774,4722789852024635015190),(775,247613398103517356855681761290),(776,15200693644017212915800),(777,74962256293718160435437736),(778,3318099),(779,14942313105852063088706),(780,15052993570294320398402),(781,10551929453568162258970),(783,2454451369437538270945343481118754),(784,38689205292378633242099729),(785,3187019),(788,3383631),(789,3481935),(790,3514703),(791,3187027),(793,4722762847470307696671),(795,132506722107595),(796,188574029463602),(797,3449175),(798,3514711),(799,1414189110893363247),(800,247617025508219547944967749660),(802,74962293182703809416749256),(804,34156102444244794721402912),(805,1085492868750647503),(806,86871888756769),(807,11806492703664302719005),(809,4237642502641024136902981601790237691821367330),(812,170428060852262),(813,3449191),(814,3481959),(816,1121523863249158325),(819,9150670557827942441133),(820,3416427),(821,3481963),(822,69823878775441777262977166),(823,2454431560583041301546289728946210),(826,270246767659106330),(827,103915594293390),(828,13577312604388663763017),(829,6442836011),(830,118761685827751),(831,8006855301971831169081),(832,3449203),(833,4722848424660931526698),(835,136354006221005),(836,299616552193190518950048956448),(837,508965588073840688),(838,118211795869846),(839,316946806196318507277968867360),(840,13960339661),(842,1121523865060548665),(843,25569525854),(846,1117020815256895700),(847,132502963200105),(848,576524531226361948),(849,28186771550),(850,108207753123015370616922210),(851,123615875086320927760375818),(852,7626978365443625745080110658355225),(857,100615985504398),(878,7895891089862395871265),(888,1116992773347090489),(902,74960116147105199498666038),(915,1121523315976560841),(919,576527279736995896),(929,869290946491195534),(930,16616688747293212372292601788047179791),(931,1711438234393477149),(932,576512433376911386),(933,132506721984685),(934,1026938926433222798),(935,299615645683329272013247643682),(936,136351656615990),(941,1522263958689046551),(967,136903694680247),(970,927840490828922958),(976,132506654875817),(977,963869287847886934),(980,117657945587801),(989,8486371567602402451558),(1002,783705507583754289),(1003,1819518574713471015),(1004,12322934001327489499206),(1005,136905372664009),(1006,2941231),(1007,1117019159009239136),(1008,1117019161626460249),(1009,4722789856972772868128),(1010,1117024659184681049),(1011,932357836364963985),(1012,15975677575339622989856),(1013,3449209),(1014,1026940026482163865),(1015,12986944725439260139551),(1016,13872496542763753201752),(1017,117658281451606),(1018,3088695),(1019,576512433376870426),(1020,4722911482202540408888),(1021,12349530292),(1022,4722803383716452892704),(1023,1666398389762056242),(1024,8855148803293056737310),(1025,4722848424660931493926),(1026,810742502202245148),(1027,100615380738099),(1028,7711671320714378879023),(1029,15503843494),(1030,13893034143),(1031,13651707639209487368242),(1032,38690090848699559980023856),(1033,16711688375),(1034,1026937277300465809),(1035,3547423),(1036,11142297321521979711530),(1037,1630427866859126826),(1038,28723642462),(1039,8486430102296889712670),(1040,108205613165563492789141574),(1041,13892837529),(1042,1026938926232289433),(1043,1360145914559586318),(1044,91280319559469721832374286),(1045,105563720646689),(1046,911162559004888571988586995760),(1047,8356652372349728772538716756770848),(1048,968374535870169230),(1049,106114684657821),(1050,208915330334773),(1052,127007553347743),(1053,10551974489564368805902),(1054,1121528814205984944),(1055,1044962122311065775),(1056,1121523864994062489),(1057,1026926830329102489),(1058,3984933620767533563933),(1059,118208171557017),(1060,118208171548814),(1061,7121294487350735511648),(1062,6752269523437428572296),(1063,3514721),(1064,132504104665257),(1065,2580767),(1066,106115221586076),(1067,594245071879327059109264850984),(1068,1040449725382910154),(1069,3481903),(1070,316932297315451575566598406158),(1071,15369437304),(1072,576524530555273298),(1073,2629943),(1074,26296202859679909463449626),(1075,711652309847171095),(1076,7121267458605139001480),(1077,106115489980589),(1078,1040432131183337622),(1079,170427993604118),(1080,1117010367546597430),(1081,3416445),(1082,1116998272918749241),(1083,2434136759790973803798492227059736),(1084,12322888959833724805134),(1085,932341891634380959),(1086,14315123807345938333762),(1087,127008761372838),(1088,1085473625686343855),(1089,14429708442),(1090,172627352543258),(1091,2892111),(1092,8892267487368790024334),(1093,2031745),(1094,4464535439940503601184),(1095,13208413754460270542886),(1096,4722789847626051567654),(1097,86868331618334),(1098,6913024096),(1099,125908511481958),(1100,3652689537967054798858),(1101,9150670557827942449320),(1102,2007219),(1103,1035914786183626779),(1104,4722789838828884639758),(1105,16711983288),(1106,14429905055),(1107,3481969),(1108,1067478470241165512),(1109,128107534688406),(1110,12282151055),(1111,127007553347726),(1112,118207567044679),(1113,38689094508318756245340177),(1114,972895727079022663),(1115,1085469226834428073),(1116,972895731307823254),(1117,208915330203708),(1118,15503999119),(1119,4722848419710847303727),(1120,103916265373852),(1121,13577312602188029632529),(1122,113812742193233),(1123,12987052816778052313120),(1124,247607957051759260403119570954),(1125,1892495),(1126,136350046003230),(1127,3416435),(1128,1360145914492403726),(1129,1630414672786972770),(1130,114363102060686),(1131,203417771982898),(1132,11745411214),(1133,170428060852246),(1134,1116976274834137143),(1135,1085473625417785500),(1136,136351119769643),(1137,113813212414094),(1138,130305081344173),(1140,67133518578305132504567109716080394274),(1141,297137347494716228791800496162),(1142,7084261359569871495198),(1143,1035927976296177703),(1144,203416228479031),(1145,1085466478055358632),(1146,132505044328607),(1147,122406174417886809864421391),(1148,2596448044912654372142095438118944),(1149,9150666051476381884584),(1150,1121523865061097589),(1151,30225580708309479033470986),(1152,101716571005070),(1153,1080959577744744497),(1154,1035886192102858791),(1156,1116998270905163831),(1157,1657386792460615728),(1158,6774919088359350094986369808326673),(1159,105563585773629),(1160,7584194656),(1161,118761685901462),(1162,10551960965571212943382),(1163,74962293209726508034818248),(1164,132502963167313),(1165,172627016982570),(1166,103916198355110),(1167,126456722907200),(1168,936862535705477262),(1169,1892457),(1170,136903694032953),(1171,14020606430306693283900),(1172,1121515066820534441),(1173,12953518129),(1174,12953493680),(1176,136904768684244),(1177,12953518253),(1178,106389641527148872540094481),(1179,6715398548333900587023),(1180,10551929440923711389721),(1181,66526762434616),(1182,4722803383716721393696),(1183,1630365194696540234),(1184,1121528813870252208),(1185,927828394320977935),(1186,132505110650929),(1187,12322934001327489499150),(1189,10551960966121103007766),(1191,114363102445735),(1192,13577312604388730871887),(1193,1085494518957400233),(1195,106115221495953),(1197,27918336094),(1198,4722803383716452499485),(1199,828746454143238289),(1200,1855553423006335036),(1201,1842008533760204827),(1202,576512432705716250),(1203,14497276114),(1204,13960339658),(1207,127008090284182),(1209,12953452601),(1210,1950088878576943126),(1211,1441218405574549536),(1212,4464634545523806421080),(1214,14020966698481915174944),(1215,123616539322239865447612450),(1216,51680335159311),(1217,15571149026),(1218,127008761307311),(1219,1121530463808970968),(1220,1080992019110232231),(1221,96718788228417968478093329),(1222,7302553858654636807934968194465862),(1224,14429708433),(1225,118761685434439),(1226,117269494144196338226946082),(1227,1121530461929537689),(1228,11437373169657520209951),(1229,11806492703664101392409),(1230,100949475365906288218857546),(1231,10551893412126692425745),(1232,6774859662702258768415708425093199),(1234,122105197422654854925770786),(1235,17780452892580513814275791073520713762),(1236,6937391252185562137352696987500616),(1237,96768768655505),(1238,4722789838828884672534),(1239,12953452605),(1240,12952510513),(1241,12953550905),(1242,1121521664494346412),(1243,1085463728873414798),(1245,12952477745),(1246,1612416766616059942),(1247,109413152407694),(1248,118761685827607),(1249,1630361895557636173),(1250,96768767647783),(1251,2271889873848535090615370251567138),(1253,1085463728604979342),(1254,127008090284239),(1255,279807395206457740615961870370),(1256,8855306451275415355536),(1257,12953518141),(1258,508965588745044048),(1259,936862535235526815),(1261,136905372786914),(1262,114857140314786373384503353),(1263,960671696029278924051612762146),(1264,106115490046105),(1265,1026922431947071660),(1266,1765467134794203207),(1267,12617969311018801094687),(1268,508960090381549647),(1269,7627077366491404415415201427030088),(1270,15200693613226860347424),(1271,1121528813870096557),(1272,106114684625049),(1273,114852675774858779662188601),(1274,436884902009831455),(1275,113652604392412726822567977),(1276,13872496542763753201720),(1277,106114214731921),(1279,125359158263965),(1280,1085495067505336465),(1281,106115020071065),(1282,12282282134),(1283,12322848430735546228806),(1284,8296332500252484433236495423520786),(1285,2150183021712667094620374800023562),(1286,127008090284191),(1287,132504104665233),(1288,175926222913568),(1289,4722803383716721328160),(1290,1044962122311327951),(1291,454634856505791655805331191643960242651202),(1292,203417436438547),(1293,4427691511731091587111),(1294,106114483200145),(1295,106115221594269),(1296,16712081639),(1297,10551960978765486727193),(1298,1302685),(1299,15503646879),(1300,136901546647641),(1302,7121294492848293650486),(1303,1540278906014392339),(1305,1121521666105204940),(1306,869296444452053046),(1307,927828395126538267),(1308,1121521666105114777),(1309,15503769766),(1310,136902151110809),(1312,1121523865061171353),(1313,1441222253865271328),(1314,1711429987989159996),(1315,13577312603838975057999),(1316,6494033123002691993736),(1317,113810125045905),(1318,12987016787981905813536),(1319,911186135677808726171221499951),(1320,51681408991274),(1321,7600923336362504347663),(1322,11745353881),(1323,810742502202261534),(1324,864790096045736000),(1325,8486466149785069477952),(1326,12416573609),(1327,127008760971335),(1328,972888030699503764),(1330,1080977169931051089),(1331,12282355862),(1334,96768768688287),(1335,9150512881256066981969),(1336,1035927977034801206),(1337,6715263404610951700495),(1338,136902151110825),(1339,86869002788894),(1340,792729753094504593),(1341,1040432681274704047),(1342,9187577558973266985127),(1345,8892141388778314014750),(1346,38689094571355955815170065),(1347,1630362445917470767),(1348,1572993),(1349,14497276071),(1350,136349643120727),(1351,136353804386393),(1352,5829855740962542395422),(1353,106115154436265),(1354,7896134288640320413774),(1355,1103483076057931942),(1356,134702523932822),(1358,101167352152230),(1359,7121294485151041167390),(1360,9187347845151808798750),(1361,8892199938323725557814),(1362,8855364996965891448886),(1363,7121262966551994310710),(1364,7600878300365559554063),(1365,10671562897),(1366,1425454),(1367,136904768495797),(1368,15503581326),(1369,1612347497450889254),(1371,130303940485286),(1373,16175112368),(1374,106114684657835),(1376,96768768704678),(1378,100615985512601),(1381,1121530463808970936),(1382,927820695659610193),(1383,828762948831068310),(1384,96217938968721),(1385,7121271967152904314910),(1386,11745411223),(1387,1116991675178483832),(1388,7121276479000144109688),(1389,12282282143),(1390,1085481871218172070),(1391,968375087236792473),(1392,1116991675178483829),(1394,113643749955257346237980728),(1395,114363102191758),(1396,2373289537025348956958684753494050),(1397,109413756493990),(1398,9187564043776405471408),(1399,12349530255),(1400,229255959822386),(1401,8855148803289835233310),(1402,66526762467388),(1405,98967590600810),(1406,8486430115490425069607),(1407,963870386016215063),(1408,100059182391339),(1409,4464548966684787605536),(1410,702645114417979425),(1411,4464548966684519170080),(1412,96768768704654),(1413,79167052046361),(1414,98967590600800),(1415,1035926881885814886),(1416,1630433370859986986),(1417,4178651799921432594234789991809046),(1418,1666385741552508947),(1420,28455084126),(1421,411077715929231053555777641852316439298066),(1422,96718788444595699669393440),(1424,1360113478899441702),(1425,14905496187692254560290),(1426,11142869348493644128270),(1427,1630365194696540207),(1428,106115489980561),(1429,106115489964177),(1430,4169446097500835807249),(1431,14942313113000029519938),(1432,15052993577442286829634),(1433,101167352037529),(1434,127005942538393),(1436,411078048925814595148352666896638757109794),(1437,123617129618052973334986786),(1438,7708226811946639649682388093968432),(1439,1666391792087965746),(1440,114363102445583),(1441,127007553347729),(1442,7896026205551489368087),(1443,96217939001489),(1444,1914089222441812010),(1446,113811735838895),(1447,1751936541212794907),(1448,127008760971369),(1450,508965588342390826),(1451,9187527987483609186358),(1452,508958439301832736),(1455,1396207697397170198),(1456,10670530583),(1457,24764096606),(1458,96768768688167),(1459,16107184224),(1460,10671595535),(1461,7896075754493575372886),(1463,136902151151773),(1464,11437526291494759424041),(1465,6288294709540321106910483858055195),(1466,247607957051759260403119677467),(1467,21269676406271695824545494682793426975),(1469,117570471175457090184601610),(1470,86441664446142054620454934),(1472,4169387534761486311456),(1473,38689426680315922522431502),(1474,38689795628729638756933664),(1476,1693423836756484184),(1477,53175245572228331539964286925090848782),(1478,1121528813870317752),(1479,2028481148842970340628111674376226),(1480,6789217056979600720008),(1482,702640713217089569),(1483,13208332681419566997542),(1484,131955220652110),(1485,9150512902143969075257),(1486,2028456387020017684960776139456522),(1487,7084252339176946802719),(1489,13208350699117684908079),(1490,136347495292971),(1492,594258975374820855939447635982),(1493,8855364976073895190575),(1495,864774697848676383),(1496,711652310518341665),(1497,711654513232846881),(1498,1080962878159519856),(1499,8855473044873370263623),(1503,810742502202146832),(1505,1116978477548707933),(1506,927827291655610446),(1510,136902151053457),(1512,711652313672720417),(1513,132504104657065),(1514,8486186877131357364311),(1516,1324114369164222503)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2394478,get4 s2394478 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2394478 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b5c57089790f75 0xfe417c82d9176a 0x7ec10080e7151e 0x103c4bc428785e6) (w 0x2c3456b8ae10f76 0x27845b58a03051e 0x8040fd82f3050e 0xa7c22c428781ce)) (q (w 0x24b417d82fd05b6 0xa8455680e7050e 0x82449688f281cf 0x3a2143cbd30062) (w 0xbec01881bb0366 0x39c1438155041e 0xb6c43540e78542 0x6ee0c48ac081d3))) (q (q (w 0x1ec43db88110f65 0x46c37e428f8f6a 0x2bec16a8bb48543 0x7ec10081dd0f76) (w 0xb7e18d89c085ab 0x8045da8b6305a9 0x6414742d583f6 0x77414b82d50062)) (q (w 0x2b6412f428f87ba 0x1cba147c3dd051e 0x1f941ee82710946 0xa7c138893b0fc2) (w 0xf64574429f87ba 0xb443a385591386 0xb54419870885ab 0x1e3439d84a7094a)))) (q (q (q (w 0x68c23884db0f8a 0x2c6433585910d26 0xb545b2849085ab 0x197433584d30326) (w 0x2b5c58c84db08e2 0x1f4c3e687d104be 0xa5c14e828f053e 0x273c329425f87ba)) (q (w 0x9840c48184851f 0x249a0c2ca1505ae 0x62637e82d10d2e 0x98616880d50579) (w 0x62601880190311 0xbec0e981b31181 0x6240b982f305fa 0x1f54596418984be))) (q (q (w 0x1ecc3c887b50d7e 0x11d40c280310032 0x247214fc25f01ce 0xbe417e82d90656) (w 0xb5414b8b0c85ab 0x97c26082d58032 0x62414f8a1d0062 0xa741008a7a8313)) (q (w 0x97c14fc8fb053b 0x643db41898312 0x97c14f81890ea6 0x2340a7845a8313) (w 0x35448a811b020e 0x2c3414b8a1e8237 0x1b7c08d86fd0bca 0x1c6440e811d0b1a))))) (q (q (q (q (w 0x6245e9801901ce 0x39e01880e7114a 0xb4406a867b064d 0xc400c87190dfa) (w 0xb5200cc0e7144e 0x39c26080190bca 0xa1a00cc0310312 0x6f4549889b11ca)) (q (w 0xc60c480190412 0x29ec14b8abd02b1 0xc40b981d3053a 0x62400c82091576) (w 0xc641487208033 0x39e16181930575 0x236208dc20105f9 0x2ec4388411d82b6))) (q (q (w 0x4ec35b414f975e 0x2e7c38841898dae 0x103c20180be84bf 0x4b437642878812) (w 0x1c5212fc25f026e 0x1c7a14bc76d025a 0x146a14ec777025a 0x1de214fc1470292)) (q (w 0x262a16ac7771006 0x2c44c942f38516 0xf0e52d876c8657 0x1bd21eec1dd1421) (w 0x1fa432843f98896 0x4fc09e86aa889b 0x1bd409a86b688ab 0x16c4db4459972a)))) (q (q (q (w 0x1c74096877488b7 0x13061e58b9c894f 0x202a2c8cad51409 0x5c42c8465382ee) (w 0x19ce21d84028b23 0x19ee0b8806111b1 0x18fa34bc0b914cd 0x120c31b471d8596)) (q (w 0x121428246378c8a 0x98437c46458906 0x5ac1db472f8e2a 0x23413888da82d7) (w 0x1d4e4338b44876f 0x1ba23d5c0ab15a1 0x13523eac6c90272 0x1f0c18c47e589b6))) (q (q (w 0x204602f81188fd3 0x24243aa4837816a 0x3c005840490cf 0x158c2b287d290d7) (w 0x1b7c58587189137 0xa5c3c848e597a2 0x1ecc0968778852f 0x4e435f48e78e42)) (q (w 0x29d222ac4550dbe 0x28443b648f3842a 0xf761ee850891f7 0x24f44fa887313e5) (w 0x166a483c10d12b6 0x2c322cdc10d02c6 0xabc4724909925a 0x24761528ade922b)))))) (q (q (q (q (q (w 0x29d2493ca770e45 0x1ed2494c2ad1252 0x80453a49119222 0x46e155811a925f) (w 0x1c624a4c3331049 0x97c3b886fd023e 0x63e105818e84bf 0x253638a83a70e45)) (q (w 0xbaa4aac2850afd 0x6243b8495983d2 0x2ca4472418988aa 0x1b140b186b488ab) (w 0x25b6057896e92d7 0x134a4b8c1751355 0x127a4bdc7991732 0x2d9a0bac33b02ea))) (q (q (w 0x4b4392498b8ace 0x4b4387498f8f6e 0x147c3ce49938eba 0x17d62fa82bc9347) (w 0x422082c10d0209 0x4341f84109821a 0x11b6086846c87e3 0x41a234c10d08d1)) (q (w 0x4340854107821a 0x11ae086846a8217 0xfd2233c10d08cd 0x4341fb43f5821a) (w 0xfce08683f287ef 0xe22417c10d105d 0x4341c54389821a 0xe1e08683868717)))) (q (q (q (w 0x22821c6c10d0719 0x43449e48a1821a 0x24d60868934927b 0x252a49dc10d1275) (w 0x434306494b821a 0x1fe608687f88c1b 0x1a8a2e0c10d0b81 0x4344ad46a3821a)) (q (w 0x2076086881c92b7 0x28222b0c10d0ac1 0x4344b249ab821a 0x26b608689ac92cb) (w 0x26824dcc10d140d 0x43442249a1821a 0x27060868a16908b 0x1ff24d4c10d1351))) (q (q (w 0x43452847fd821a 0x273e08689d49393 0x2182401c10d1005 0x4343444861821a) (w 0x27560868a128d13 0x1a824bcc10d12f1 0x43457a46a1821a 0x1fde08687f693b3)) (q (w 0x22324f9c10d1445 0x434583488d821a 0x281e0868b0293fb 0x2d52504c10d1631) (w 0x43445f4a13821a 0x1a2e086868a917f 0x1f8a50bc10d16b1 0x4345bb47e3821a))))) (q (q (q (q (w 0x1a0e08686829447 0x1122448c10d1121 0x4345c14449821a 0x260608689809457) (w 0xc9a518c10d1625 0x4345424327821a 0x175e08685d6947f 0x1d22528c10d1701)) (q (w 0x4342de4749821a 0x155e08685568b7b 0x7aa27dc10d09f5 0x4342da41eb821a) (w 0x2576086895c8b6b 0x122a00cc10d0031 0x434459448b821a 0xb5608682d49167))) (q (q (w 0x23e252dc10d1709 0x4341e048f9821a 0x4360868b7c8783 0x1c3a531c63d07e9) (w 0x2baa3a9caff0ea6 0x340eb4a69802a 0x15945da4a6b83a6 0x29de15682a914eb)) (q (w 0x42253fc15b0969 0xd8442c4a818082 0xb7e16f838a950b 0x106620c841d0c31) (w 0x9c40ee8a7b1559 0x10761778b1d05da 0xa6e14d8a970a8d 0x13fa549c1fd12e1)))) (q (q (q (w 0x191c338846b06e2 0x2e44894a97875a 0x2ad6025838a9537 0x41a262c8ab0989) (w 0x23c2c148ab81aa 0x16ac323846c9573 0x2afe08683a7157b 0x183e1e980830c1d)) (q (w 0x1782561c17b038d 0x72403d802d02f6 0x176408481070396 0xbfa2f0c235102e) (w 0x5be0b784bb0546 0x2ce217fc18311d5 0x178417744bb9586 0x2e2a2f0c60b05e2))) (q (q (w 0x9b2563c60b0bb2 0x10142a5834d1312 0xbaa1a6c42b054a 0x16040a58273058a) (w 0x7240ae81950332 0x262630585d90396 0x103c40e884f08cd 0xde403b4ac98ada)) (q (w 0x1ac07b4ad58192 0x2b7e40b85c095b3 0x21cc4ad4ae38216 0x2bae321844e95d3) (w 0xe2a57ac19b12c9 0x221e1d3846d110e 0x1b5a57bc1ab0b09 0x5cc24f41238246))))))) (q (q (q (q (q (q (w 0x58c11485d295f3 0x6bc0d482be8ba7 0x6be37888668353 0x41a378c5a913d9) (w 0x178c1764867807e 0x27b620887fc8bc7 0x2bfe28b86810d45 0x2c0e28085a90ce1)) (q (w 0x20b2583cb9b0ed9 0x20b62b086f1114e 0xfda585c1251271 0x7a43784b138c7a) (w 0x170e2e1895a962f 0x158258cca890fc5 0xef42844b1d8c56 0x2cb60f387e2963f))) (q (q (w 0x2cde029801d00e9 0x2ce637d81210f3d 0x1fcc59c823f0e2d 0x3b44f047f381fe) (w 0x45c00280ff10d2 0x1bec38b80a70226 0x4d436e812b0ede 0x1fcc35e879f027e)) (q (w 0x7c056884c81db 0x90e12186608d7b 0x258236ec66b0ac1 0x1bee26d85650b52) (w 0xcb2051c0010145 0x20541cb839906c2 0x1c5e2b98b16865b 0x271a3cfc3a708d9)))) (q (q (q (w 0xa043fc47f38302 0x21a602c8398909b 0x23224b0cae90ab9 0x41c15f8029032e) (w 0x256c2fb881d0b1a 0x102c2068618857f 0x180c34286a89193 0xe941d086188d53)) (q (w 0xbe40c581b08743 0x2b7c08343a585f6 0x159c22589d4938f 0x2b7e0fa87e293c3) (w 0xb8409982c91631 0x298e531881c95d3 0xb444ec4b178646 0xff602e83fc9633))) (q (q (w 0x1a824b0c2cb12c1 0x7c44aa46a18a3e 0x2ce617782ed03da 0x256a08fc11f0c9d) (w 0x1b7426b4b459512 0x2d2e5d787708dbb 0x17025a9c37109d5 0x8a44b2497592ea)) (q (w 0x71e0f481c696ab 0x8a44f9885304c1 0x236c4318a4290a7 0xb1c5ba810690c7) (w 0x1f8c40b827304ee 0xb8454485c10de2 0xaf4162857e93e7 0x277a5acc10316f6))))) (q (q (q (q (w 0x2d644d6860d169e 0x2a242e0858f11fe 0x9dc02389df85c2 0xbbc17889f3058e) (w 0xb8454485a90c06 0x95c15982ec93e7 0xb84544817902fe 0xdce1b983768567)) (q (w 0x1a2a1bbc47115fd 0x18e41f94aff874e 0x2d2e0928b4a8c73 0x53e0a786df0e32) (w 0x1c8a44ac8950f61 0x2d663908715148e 0x2d6e391892709f9 0x1ed25aeca891039))) (q (q (w 0x2bc45a242418482 0x129e25387ae95e3 0x29965328acd0f69 0x2b3638f889315e1) (w 0xc5e45182a5062d 0xbf2578c2091575 0x8843fb4b63841a 0xbf25b2c08d04d2)) (q (w 0x25c1fa4b67840e 0x625b6c41116d7 0x253a00cc8131116 0x2d944d64813802a) (w 0x2d96406882a929f 0x2a243bc83770eed 0x1fc620787f086ef 0x2dde030833711c5)))) (q (q (q (w 0x11b25bcc40f08d1 0xa8c1324b7d881e 0xbd2132c0ad02da 0x2d2a5bfc2130556) (w 0x15a45214b4b8176 0x5be10b816e9487 0x1e7a53bca771511 0xc3c4a4479f8ae2)) (q (w 0x2a5e2b88a969293 0x245a179c56f05e5 0x514505456f8c8a 0x1fce23d87f2922f) (w 0x155a431c56910c5 0x159c4ae45578aca 0x122e2b1848a8acb 0x2afa1e0c56b0781))) (q (q (w 0x15cc20e495d8ae2 0x15ce182860e883b 0x13ea260c3050981 0x15d447c44fb8ae2) (w 0x15d62ba89068c1f 0x23e61708a8905dd 0x2522483ca771135 0x15ac2de43138626)) (q (w 0xb5654482d48b7b 0x1a82443c571110d 0x15a44b045638ac6 0x15c62b88a5a8ad3) (w 0xd32350ca891461 0x23b438740b18162 0xcd4336867c869b 0xe5a336c2d7117a)))))) (q (q (q (q (q (w 0xfea1a5c34b1152 0x19dc17d43fb859e 0x136c422467783f6 0xdea422c3a70cfb) (w 0x110421f437b963a 0x2ecc15086de9153 0xa04049860c8543 0x23b638c86df0f6e)) (q (w 0x1d72079c2c301e5 0x3d412f48ed91da 0x25864c7877c9293 0x1f4a1a6c34d0e49) (w 0x282e3b3877b04f6 0x1aba518c27b1485 0x296e388872303ea 0x1c6253bcabd020d))) (q (q (w 0x12c3cd44bf897e 0xc8c1f84abd8e46 0x2c76501864c957f 0x2edc3cd4b8191ca) (w 0x2e1625284c09707 0x2fe05f801901fd 0x1bf43b881330d7d 0xe9c3b6445988b2)) (q (w 0x10ac2014b878ef6 0x29c00281169717 0xd9c18189c09727 0xe8c59849c1870e) (w 0x15fa5cac46908da 0x5fc2ae897d035a 0x245a177c2ef05da 0xaf415d802d034a)))) (q (q (q (w 0x1b3c1468724922f 0x600080a092fb 0x80e0fe820314ad 0x19025ccc51f0df5) (w 0x745244b9b86e2 0x9140644b9d80a6 0x79c5744245819e 0x2e7e0cd832695d3)) (q (w 0x15fa59ac2a51669 0x9cc13b89951642 0x664024859a9643 0x89e04e82268b37) (w 0xdb61b2836d09a1 0x12460c1817b0921 0x1b3436f81370dad 0x29c653887649743))) (q (q (w 0x20625d3c40f0ff9 0x18b41c64bad8336 0xea409d87fc975f 0x2a245a589ec976b) (w 0x1ddc238893e93db 0x19ac4f686d70672 0x1dc41ab8a890ac2 0x643bc80190ef6)) (q (w 0xe6c1cc839d077a 0x4c502433980aa 0x643b78339002a 0xce440687108673) (w 0x20340a743398032 0x88457a49ed8032 0x2cc408826f01a6 0x1dec131890a84df))))) (q (q (q (q (w 0x151c29587fa9697 0x103c36b877d054a 0x2d943fe84090822 0x1dd4544864b0ee2) (w 0x2ab2295c39d0032 0x2a2413747fb8cf6 0x48c450426f8032 0x64544808d015a)) (q (w 0x9bc388803f140a 0x98a091c0190ef2 0x56c44888130a56 0x1adc544819b0246) (w 0x48e3fd80190ef2 0x48a137c0b31021 0x48e00c876f0672 0x1a9a19cc03f0bc1))) (q (q (w 0x79c19c452b808a 0x1ecc44a893e8673 0x645b246a78f6a 0x1f345be87b08edf) (w 0x240c37847a58f4a 0xf0414e87de9023 0x263c54481e91606 0x1c8c09687b48783)) (q (w 0x17021e0c3c11207 0xa94599498f8672 0x151c1f3831896cb 0xc5c51c80cd069e) (w 0xa94056881311c6 0x2d940038015001a 0xc5e50b87b4819b 0x26543918b4f1615)))) (q (q (q (w 0x1f0439c899b047e 0x182c0f486e90f16 0x170440886f10b1a 0x2ab400c8a8916ba) (w 0xe621f3c271069f 0x2d3c49c481194d2 0x2b6c54c8a7c9617 0x15fc58587190166)) (q (w 0x266c1448a51058e 0x1eb439886df0f6a 0x29f600c8a890f06 0x34c11082cb0579) (w 0x48c059826f04d2 0x6454485c10b1e 0x26b429585e084df 0x1b4436c86cf0c32))) (q (q (w 0x9042088a970dc2 0x16a42e0840b081a 0x1ff41ce88108a57 0x2322408c0191512) (w 0x1b4436c86cf12c6 0x10442958a970dc2 0x2042295c5a90482 0x2a24171852b15de)) (q (w 0x2ab405f81230032 0x14ae13780cd0cf6 0x77c4cd8b751271 0x1f0439c872303c6) (w 0x29443f186e90f16 0x9bc29585c10c16 0x2fc091834f14fa 0x2ab45ae858d019a)))))))) (q (q (q (q (q (q (q (w 0x2a242e0860b0cf6 0x2fc09183e70032 0x290a137c67b019a 0x1704305812304e2) (w 0xfca1a7c0191512 0x2c46a43e78c7a 0x182c27783dc8a57 0x2a2411685c102a6)) (q (w 0x3344f681230032 0x204c295826b0d22 0xd3e06689ed069e 0x2a6c4b483611465) (w 0x11321a7c645069e 0x2aec4f6846d04e2 0x10ac3ba87af1146 0x2a2454d84091466))) (q (q (w 0xd3c1da839d0032 0x1aac1658b2c87bb 0x1f8a226c0bf0822 0x2a2422688090596) (w 0xdba226c3bd0032 0x27b422687fd1012 0x48c33d80cd155a 0x2a241a7839d07ba)) (q (w 0xecc361434f8032 0x25a41b083190fd2 0x109c05c868d073a 0x194c1a7826f1536) (w 0x102400c8a890ffa 0x194c1a7826f1536 0xe7449087e887bb 0x109c37887fd03d2)))) (q (q (q (w 0x2e419b868d0812 0xd3c00c8a891536 0xd3c13783dd00aa 0x1d32226c2710ca6) (w 0x14ae13780550172 0xf74295844d1145 0xeea1eec34f0ca6 0x2e4346881506c2)) (q (w 0xf743d78a9b1466 0xf12226c67b155a 0x113454d8337069e 0x6454485c0878b) (w 0xf1402f87190672 0x64544844d0d7e 0xf7439887ad0f06 0xd3c137867b155a))) (q (q (w 0xeec35b426f8ca6 0x1ff41b0839d0766 0x1dc41a7877b1512 0x1dd454d8a330812) (w 0x9be13781230032 0x27b4066842b1535 0xdcc1dd40cd84de 0x15419b8825102a)) (q (w 0x6411f84a7003a 0x2e42137c0ad0d1a 0xf8456c43398532 0x1bc40a808b0192) (w 0xd3e5248033036e 0x5c045832f0861 0x5640b686bd0046 0x97c2538339069e))))) (q (q (q (q (w 0x15400e826f101a 0x2b406680190ede 0x1adc49a877a802f 0x5c4f6426f8ee2) (w 0x29ac0d981a0802f 0x15a2197c8810412 0xd3e1b789d509ee 0xdce0f4882d13f9)) (q (w 0xa3a1ddc61711d1 0xa3e142828b0a6e 0x158a1e2c0ad14cd 0x16a4323846709e6) (w 0x8d4167858487bb 0x1bbc37f84f30ab2 0x8d457b43e18306 0x23a2226c55909fe))) (q (q (w 0x136c273874f0462 0x2cc459783e1089a 0x25e429c8183095a 0x147c37b86ef0dfe) (w 0x1a4c34286710886 0x15ac35186810b52 0x6459d86f28463 0x113437a84e707c3)) (q (w 0x1184598828f13ee 0x1a1434982310836 0x1bbc37f85a90ce2 0x110c28f856b0dee) (w 0xb3c1f086f48463 0xf8637786ff0596 0x962226c93b0e11 0x8cc37988d70eb6)))) (q (q (q (w 0x6ac37a85850032 0x11cc37d868b05a6 0x1a8c2f58681010a 0x14ec57284af0b82) (w 0x195431785a90d0a 0x11845988b2f10fa 0x8c4226840f0836 0x1bbc37f8443088e)) (q (w 0x1c2428f856b0dee 0x8cc47442318dfa 0x14ec57284af0e9e 0xf84273851f0ad6) (w 0x1a0427286190c2e 0x1bfc35189d90ac6 0x155c2b586f70dde 0x106c2d486850a3e))) (q (q (w 0x1bf4384856b082e 0xf7430842338462 0x1bf411882330b52 0x8c6384851f0ad6) (w 0x1d32119c9cf0e45 0xf7616b800d0022 0xcd444b88e30631 0x11365ea87b087c3)) (q (w 0x2722230c1b314d5 0x19ac26d84d30a22 0x119e16586fb1412 0x290c3fb80fb04b1) (w 0x17ac30582730446 0x113a272c2cb0b82 0x186411483af04c2 0x17042c7842d0c86)))))) (q (q (q (q (q (w 0x986272856906d6 0xdac2338345134d 0x180434584fd04ee 0x17043058a09114e) (w 0x15a416586fb07b2 0x61405f444f89b6 0xe1c1f8879d09e7 0x18f431684cf0a1e)) (q (w 0x146c0418580899f 0xd1c25287cd099e 0x1e3439d86190682 0x256c467881d0f8a) (w 0x1bec1ec84f11136 0x67426d85690596 0x270c23888ea899f 0x19ac27c84cf0612))) (q (q (w 0x136c21685691412 0x7cc39d81ef0296 0x21ec3ce43098f8a 0x273c13083a10e4a) (w 0x8a444284750612 0x119c2168aad0326 0x1cec22781dd03d2 0x17042c787c50f1a)) (q (w 0x1bec1ec84f11136 0x1f4426d85690596 0x1fdc5b0872484c3 0x9cc11184e504b2) (w 0x226c2e085eb04c2 0x1c92130c2cb09e2 0xc2606988e10b9e 0x134a082cb4f0209)))) (q (q (q (w 0x1a221d0c1450292 0x119e27a84f70c3e 0xe92267c99b16e9 0xb0c4d944e58b32) (w 0x143e049810c89ef 0x14460f182890de1 0x6ea20ac41516d5 0xa9413441bb829a)) (q (w 0xe9c1f6838a8a57 0x8f443645378ae2 0x15ae0c981d0847b 0x178a2cccab90831) (w 0x10b416986fb046e 0x10b657381d885a7 0xb8454485330bc5 0x5cc46588d88b9f))) (q (q (w 0x25e2308c0190e7e 0x4a41b7461f8a3e 0x2774521412983ea 0xb7c540462f8596) (w 0xf1c46b46438082 0x19644e282ba8c8b 0x195611485eb0b1e 0x8a432c81bf0575)) (q (w 0x1b7c5128bb08cf7 0x288a344c2e11742 0x1a36114868b8336 0x81c17e892d13c5) (w 0x1b9c114868b0da6 0x26443678567143a 0x1b8c37086d90da2 0x1b5c00c86d50dbe))))) (q (q (q (q (w 0x289447246898d12 0x264458246898d12 0x1a2636f86891766 0x1a4635a80410eb1) (w 0x1b4e36580410f39 0x1bd639289fd0e31 0x1c94365812b0f6d 0x15b62b6846c8e7f)) (q (w 0x66c3adc5670f65 0x1dd62b38b0c8edf 0x1e0a3f4c5670f61 0x159c3d648098ace) (w 0x12d632f84b49023 0x2e8a32fc3570735 0x1d723eec8190fba 0x159e54480190ace))) (q (q (w 0x2a243d089ef0ee9 0x26ec32c47a19116 0x17e442d85891032 0x2a2411482bb0bf6) (w 0xb0c2b3876f02c6 0x12dc12187a08bf3 0x90e44585f90fd2 0x11c42a2851d0ba5)) (q (w 0x77451087e90eb6 0x90c44582a905ee 0x15163b785671512 0x1fa42a284a10fb9) (w 0xaa417b81dd1442 0x159c445875b0ede 0x179a2a2c2431512 0x83c17b880904e2)))) (q (q (q (w 0x23cc4ed87750fd2 0x20443ad84f108ea 0x2a24445852f0ace 0x90e4c585450486) (w 0x55c0a8815514e9 0x159e10c8b1e8a8b 0x2a2415682a90ee9 0x179e104898a8ba7)) (q (w 0xbe412585471115 0x179c55645f99512 0x2ab45358a890486 0x17e40d845fb8486) (w 0x6cc48382fd0402 0x17ec5448243155a 0x151427245f98a8a 0x2a2444585f90bf6))) (q (q (w 0xbec0d989b489cb 0x2aec2fd888b05fa 0x90c5568a890412 0x150444044e589ca) (w 0x2ab454481b3036a 0x13942fd888b0486 0x139617e8a88836b 0x2ab40da85d3065d)) (q (w 0x6d64458a890486 0x241c15481b30749 0x2a240da854509ca 0x2ab42f385fb1116) (w 0x29ca0daca890486 0x90e00c8759154e 0x271a197c2070d95 0x295a1d2c1b50096))))))) (q (q (q (q (q (q (w 0x81c51e446588ca 0x1506300871089cb 0x20722a2c1b512b1 0x6d458145d3836a) (w 0x13ae0d684ea8bcf 0x5140a381430ba9 0x8a413989168bab 0x48433e45f982fe)) (q (w 0x8a40e289748bf7 0x2bd233ec1b516aa 0x22440ae88ff0bbe 0x1ae436385df8336) (w 0x77402180490d82 0x8344a181a30072 0x1d6e0da81530486 0x1dfc4a180390bbd))) (q (q (w 0x1aec01e87990f26 0x68c0ee875b036a 0x54e0a98243041a 0x45c069808d0cf9) (w 0x14b20d1c039022a 0xe9c4f48b030812 0x1bcc3ae81b50896 0x23433e87590ece)) (q (w 0x77408a811701a6 0xbe41258b6f0072 0x90e00c82190552 0x14b655482290e5d) (w 0x2aa411489d30fed 0x177e0da80190552 0x60c2f383a7097d 0x7140ca86590296)))) (q (q (q (w 0x35c2c082d10576 0x1c4c38586ed0bbe 0x12402587230e36 0x16242c78b6f0a5a) (w 0x8bc11486a30b82 0x90c0da80191552 0x152a06bc1dd0432 0x68c35a4243937a)) (q (w 0x68c3ac452d8032 0x250c00c852d0086 0x2a4439240d781ae 0xbc60da82f08347) (w 0x11b2175c1b505d5 0x6d4234446d836a 0x14b60da853c88d3 0x14e229ec1b50a7d))) (q (q (w 0x6d429d4539836a 0x13fe0da84fe8a77 0x13f229fc1b50ab9 0x6d42ac44fd836a) (w 0x11ae0da846a8ab3 0xbb22adc1b50ab5 0x6d428042ed836a 0x15760da88a08a03)) (q (w 0x18822efc1b51279 0x6d43064621836a 0x18ce0da86328c1b 0x1fe22d4c1b50b51) (w 0x6d44f5475b836a 0x17060da85c08edf 0x256a351c1b50d45 0x6d42b04775836a))))) (q (q (q (q (w 0x1e860da89648ac3 0x1ff23eec1b51359 0x6d440147e9836a 0x1ff60da88608ff3) (w 0x1fda401c1b513a9 0x6d445f47f7836a 0x1f8e0da87e29013 0x1a0a408c1b51445)) (q (w 0x6d44484683836a 0x11260da84489027 0x28aa40ec1b51711 0x6d422f4825836a) (w 0xc9e0da832688bf 0x2172416c1b5147d 0x6d43a4485d836a 0x7ae0da81ea8e93))) (q (q (w 0x1d1a2dac1b50b69 0x6d44594747836a 0x17860da85e090c3 0x2b1a378c1b50de1) (w 0x6d44c4487b836a 0x47e0da811e9103 0xafa445c1b516a9 0x6d432742bf836a)) (q (w 0x22460da8b388c9f 0x1b7244bc1b5162d 0x6d45bc46dd836a 0x22860da8ae29137) (w 0x253a459c1b514c5 0x6d45ad48bf836a 0x170e0da85c291ab 0xfea1bdc1b506f5)))) (q (q (q (w 0x6d453b43fb836a 0x23a60da8ade91c7 0x1a3a2f1c1b50bc5 0x6d457a468f836a) (w 0x21360da884c91d7 0x2e52476c1b511d9 0x6d417748ff836a 0x166e0da859a85df)) (q (w 0x263a288c1b50a21 0x6d45cf4907836a 0x1e960da87a49243 0x113a1a7c1b5069d) (w 0x6d41b9444f836a 0x133e0da84ce86e7 0xb4a49cc1b51769 0x6d45d342d3836a))) (q (q (w 0x253e0da8b3c927b 0x1a2a317c1b50c5d 0x6d4346468b836a 0xc5e18b8770836b) (w 0xa942d9889d1239 0x230e3ef88c28d1b 0x178a48ec2c90bc5 0x162435149598596)) (q (w 0x5360a688b692b7 0x152245bc2790bc5 0x256c12e45498812 0x259602e8ab092b7) (w 0x18324bac2d10e91 0x11c45a449898452 0x17642e0498b8ac2 0x1c143fc8702931f)))))) (q (q (q (q (q (w 0x1c6440084fe9337 0x224c54349a78e46 0x19c24d6c71f0e42 0x8e42e149b38b52) (w 0x17042c782250c7e 0x6360c681ba936b 0xc6c1f78407017d 0x23120ddc08d078e)) (q (w 0xebc03c43ef8072 0x1d54114837680f3 0x1de45d18754918b 0x15c43ac49bd8eee) (w 0x1c140908720938b 0x275611488ea938f 0x10d24eec1310ac9 0x15c43b34435861e))) (q (q (w 0x27a62258b1893c7 0x1b544f5caab0d69 0x48409881350e1e 0x4d44f5870e93db) (w 0x27742b286d50242 0x277637984090eba 0x15624f5c05d1559 0x27be28f88bb1736)) (q (w 0x17ba4fbc63b0d45 0x14e40c182cf059a 0x1d7c3a8893b13b2 0x49c3b484090e52) (w 0x1a143ae84090bbe 0x2a8c17e45ef8b52 0x139c11283ba9413 0x1d3c4bc8b99095a)))) (q (q (q (w 0xb642ac8a090ece 0x1ca43af82f90586 0x14e413881830eae 0x1d4449d84470886) (w 0x277420487550bde 0x1a4c34287690eba 0xeee35186810b52 0x1ff44d4846f09e5)) (q (w 0x161430e861907a6 0x1d6447c82c70b72 0x25e43cf84f90ec6 0x1d5c394875f0ece) (w 0x18f42d486470c06 0x1d742ef836b0ba6 0xa2c14283450812 0x14e2256c7690a66))) (q (q (w 0x102434287690a3e 0x25fc37844e78b52 0x173c2998619058e 0x2cc2279c5210a46) (w 0x1d5c394875f0b0a 0x77428545cf8eba 0x12b42e782c711f2 0x13cc3ad82850516)) (q (w 0xdac27384a1068a 0x4b43f785df073a 0x16a430186470776 0x1d5c394875f0ed2) (w 0xeee387875d0812 0x1d545e68a2d05f5 0x287451a44ad827a 0x13ce053811089cf))))) (q (q (q (q (w 0x142e37989ed0eb9 0xbae17585a90c05 0x264c3aa8a03154d 0x173e28580c7014e) (w 0x13cc2f7c9930ea9 0x173c04480eb154e 0x13ce285806f00ea 0xbd43aa810f1325)) (q (w 0x3be28580ef01d6 0x173e4c982fd0ea9 0x1ac07780c7014e 0x187616c8aa680d7) (w 0x1fbe3aa80a71325 0x31c1bc8ad90c3a 0x1876285876101a2 0x2a9c3aa8aab1325))) (q (q (w 0x1ac036861d0112 0x173a035c50b09e6 0x13ce035806900a2 0x173e035800b018d) (w 0x1da2f7caa70bdd 0x3be2e784f301de 0x3bc28580890bdd 0x1ae03585cf00a2)) (q (w 0x2a9c5168ad501ed 0x142c3b082a70556 0x872077c0c50186 0x876036806f077e) (w 0x8741bc81b715b1 0x2b44028806d00de 0x142c3b083151326 0x1d5403580c50186)))) (q (q (q (w 0x28e449d87688187 0x9c43b080c3043b 0x872061c06b0812 0x142c3b080c3006a) (w 0x30e035840904e2 0x30c51a803301dd 0x43a061c06b0a16 0x30c05380c901d6)) (q (w 0x28d43aa89930a16 0x30e035850b0066 0x1b2075c1b705b9 0x1fbc1538aa70016) (w 0x264a061c0c300d6 0x264a061c0c3022e 0x1aa061c0c300a2 0x142c061875509ce))) (q (q (w 0x4ac3ae406b803a 0x29c24640c38e1e 0x1ac35a80c30a16 0x29e315856080d7) (w 0x1da44c88a8f1275 0x2a9c25682fd04e2 0x49c387813b0d6a 0x1b543ae813d0eaa)) (q (w 0x1d72061c50b00d6 0x3be03586d5027a 0x1da43ae841f1275 0xb6417c82710552) (w 0x1b5428580ef0eaa 0x2564035c0c300d6 0x23426387528187 0x1814439855881df))))))))) (q (q (q (q (q (q (q (q (w 0x13bc1ba8394821f 0x7641de8b1f002a 0xc2415d421d80b6 0xc2606a874885bb) (w 0x9ec29d860705d9 0xe56274853e86eb 0x20aa256c16704ad 0xcc03b44c79702)) (q (w 0x7406842118422 0x46c52b40d19086 0x13a620785bc89cf 0x1c62277c67d1141) (w 0x7940e544f39766 0x4045bd857f02ba 0xbf455389d08a17 0x10c41578a030b0e))) (q (q (w 0x1d543b188590866 0x2c0426d8a171316 0xc54187806b0eca 0xd844ee84f10e7a) (w 0xd5c58086828863 0x173e3b2876312d2 0x185c2f7c6630edd 0x110c3f58539068a)) (q (w 0x177c35187e906d6 0x12244ed87690ea2 0x102403587570ebe 0x181623a87670eba) (w 0x173c30ec39d0fd1 0x1d74204806b0c0a 0x1024035861c8b9f 0x1ad45a1867d8eba)))) (q (q (q (w 0x10243ae87e90766 0x6741ae475380d6 0x1d8c538898b09a2 0x19a43b284db0ea6) (w 0xebc43e86230eea 0x1fa42ef836b0886 0x1d741bf840900d6 0x21f2268c7570ebe)) (q (w 0x18c190870f1616 0x2d5c53886a5091e 0x1cf40dc84a1096e 0x1d6426887670b9e) (w 0x19f43ab87290ebe 0x1a8c32d87e906d6 0x28cc07f85d30b1a 0x110c3b08a390daa))) (q (q (w 0x1ac204875d0bbe 0xc8c538898c8373 0x196c3af84d18ec6 0xe8c1d380ff0d46) (w 0x1d74204806b0fd2 0x9c437887548c47 0x250456581dd0432 0x19f418c83e30c46)) (q (w 0x1d9c3b08a330a5e 0x198c1d486b5074e 0x1d7c0dc83a30c2e 0x177c1b584430eae) (w 0x1d74204806b0fd2 0x23e42888b8e87c7 0x28040ee873d0eaa 0x1ca43af8941031e))))) (q (q (q (q (w 0x16a4301806b0eae 0x198c1f1835309a2 0xe8c3b386b50c2e 0x110c0dc83a70752) (w 0xdac33e87570ebe 0x102403587e90bbe 0x14bc351865b0eba 0x28e436a8a3301fe)) (q (w 0xf643fe418f8ec2 0x8d414841b98792 0x198c3b78b99171e 0xd140c186170be6) (w 0x110c3a8893b0a72 0x10243ab87290ebe 0xa463b4836b0eba 0x1d7c59787510bdd))) (q (q (w 0xeea1a9c7690eae 0x63e4ee8a25031e 0x10d405d84710521 0xd141868631010a) (w 0x1fa43b487eb0a72 0x1a043ab83630ebe 0x1d442ef84430d46 0xfa403584090eba)) (q (w 0xa463b2818f0d0e 0xe740c784311389 0x1d74204806b0fd2 0xf643028a7087b3) (w 0x18141c0876287c7 0x196c148852f0eca 0x1dd433486a30d02 0x18c4597866307c6)))) (q (q (q (w 0x173c3ac83a3061a 0x1d7c3f4873d07b2 0x1ac20485df0886 0x1d5c0c783630eba) (w 0x1ad41058b368523 0xe742b883a90ece 0xe06204806b0fd2 0xec408389630c31)) (q (w 0xe5c35a80390886 0xe043ac83610fce 0xd8c3ab87290ebe 0xc3c219870f0522) (w 0x16342ef818f062a 0x1ac3f4839d0ba6 0x1c21c0c75d0812 0x13b40d081d5000e))) (q (q (w 0x1d9c01a80530416 0x1d6449c85710d6a 0xe7436a831516ee 0xe04215806b0fd2) (w 0x63c3ae89dd0812 0xff4003c3bb0522 0x295421940718522 0x63c18a830f00e2)) (q (w 0x1d72003c291000e 0x1c6035875913c6 0x31a0c7c6810d45 0x91c0ac401f803e) (w 0x8140ff8b8d130e 0x7fe13d82ec83ab 0x156a102cb130ba5 0xb2c48742478d26)))))) (q (q (q (q (q (w 0xc3e43987748523 0x136c4c54315948a 0xbae13882ea8703 0x217a1cbc2710c01) (w 0x4fc1b743b184e2 0x2aec0ee820b0d86 0x5540a887af14b2 0x15e425343bb82ae)) (q (w 0x1f1c4f4836f0e02 0x5540a88a590f5e 0xbac45143d982ae 0x54452c82cb07b2) (w 0x86c034815702aa 0x120c2828abb03ba 0xeec0aa8151090a 0x1d8456286e280d3))) (q (q (w 0x8a4069813d094e 0x296440489210fc6 0x1ebc0aa815702a2 0xf6c5df421b955a) (w 0x4dc09f84a70e02 0x55c0a88a5905d7 0x2ab21ddc7af02aa 0x296450b83d98d2e)) (q (w 0x5440aa80690f86 0xc445df43db82ae 0x29641ed813f094e 0x1ebc0aa815702a2) (w 0xe40f48824827f 0x1b8c0558111155a 0x296409e84a70776 0x1ebc0aa815702a2)))) (q (q (q (w 0xec2088c0690f86 0x34c0888a4303fe 0xb2c09f87610e92 0x2c3c2d4860314b2) (w 0x4460ab815102aa 0x136c16986791661 0x1ebc3c2873308ee 0x55c0a88a5903e6)) (q (w 0x1efc03487c302aa 0x1ebc52c834f1422 0x5540a880690f86 0x180c33882eb02ae) (w 0x29643d78b0f0b52 0x4f60ab815502a2 0x228c42f8ae10fe1 0x4f4556854504e2))) (q (q (w 0x180c34281110f46 0x1f0c3d78b0f0b52 0x54452c82cb00d2 0x11b2088c15502ae) (w 0xeec03c82710a92 0x56c114844f04ae 0x120441f849b0ec2 0x1ccc2418477090e)) (q (w 0x174c42781110f0a 0x149c2218b990f8e 0xc542e085eb0df6 0x1f0c52c82cb0f7e) (w 0x5540a887af00d2 0x7a410d411182ae 0x1f0c3df8111155a 0x54452c82cb00d2))))) (q (q (q (q (w 0x2bc4034c15502ae 0x110c3a785008223 0x2e642ac89170766 0x2d9c16186c313b2) (w 0x147c13f827505f2 0x1ccc23b827110be 0x19c43b082290f0a 0x17042c785a90d26)) (q (w 0x4f60de80690032 0x65c28b8b2f1645 0x136c1c084710cf2 0x1e1439984770f7e) (w 0x1a042d486710452 0x126c58781610d46 0x554240848302b6 0x643b0815702a2))) (q (q (w 0x1fc2c0413f80d2 0xb3c0ce851b0296 0xc541c084710a4e 0x1e1439984770aae) (w 0x1a400c87610452 0x4fc3df86a30d02 0x56c24d8b0f02c2 0x236c32c84810906)) (q (w 0x17042f58761027a 0x55c0aa81510032 0x6ec46b413d80d2 0x974138885f111e) (w 0x260c58781630cb2 0x120c240813d155a 0x17042f587610452 0x55435186810cb6)))) (q (q (q (w 0x5440ab80690032 0x2c3c5d687be827b 0x4440ee8aad1306 0x176409e87c31576) (w 0x1d8424184810b82 0x5540a880690032 0x13dc46d406982ae 0x26ec41241118e92)) (q (w 0x17042f58110827b 0x1a603487ae8223 0x2c00984370735 0x1dc449e877c8027) (w 0x5462a882ba827f 0x1b1a0aacaf3134d 0x1ae436086b1036a 0xe2c57e81ca82af))) (q (q (w 0x174c2e0862d0bb2 0x23413889888377 0xbae15588508437 0xc4603480e902b1) (w 0xd4218ac51f0a75 0x1a418c4351841e 0xec603487ec8633 0x28ca0acc06902b1)) (q (w 0x1a41bc43bb80d2 0xf6e03489fe86f3 0xe4a1f1c0690e99 0x1a4325439380d2) (w 0xefe03483be8863 0x20520d8c0690361 0x1a4336443380d2 0xd2e034834a886b))))))) (q (q (q (q (q (q (w 0xcb221bc0691085 0x1a41ee432d80d2 0x34603480d087bb 0x2022034c06903a9) (w 0x1d7416881d58452 0x86c08b44778032 0x11dc37e421b943e 0x17640e480390436)) (q (w 0x2ab4586819b0b82 0x7741048215041e 0x86e00c875d0f66 0x11de16180d31241) (w 0x2ab417d82c303a9 0x75600c875d0f66 0x24b417e8a5d02b1 0x1702241c5e50903))) (q (q (w 0xb4400c875d0caa 0x120c37e827103aa 0x86c17e821b03aa 0x1d7424c811683ab) (w 0x17435185890032 0x774161894e80bb 0x1a4c13882fd05f2 0x1ed448885a90ce2)) (q (w 0x86e0ea805d0f6e 0x13f458684a10cc1 0xbe40ee820103f6 0x16a4338821b05fa) (w 0x9c40ea87b51222 0x804425405d80ba 0x75607482fd05f2 0x2c3407488530df9)))) (q (q (q (w 0xaa415782ad0dbe 0x1bf210dc0190eba 0x75416182a98612 0x643ae821b05f2) (w 0x1f820eac05d0e32 0x147c49d89f90992 0x162412d815b08ea 0x1b7c04986a30fd6)) (q (w 0x17438c875d054e 0x7543db80190f6a 0x26bc5cc421b84e2 0x1ed410d8b0d03f6) (w 0x86e0ea87b70f66 0x754184c22911d9 0x1d7402e821b0556 0x274c5cc421b8032))) (q (q (w 0x1ed40ea87b70436 0x35433a41d58f66 0x643ae83110dfa 0x9c4161805d0e32) (w 0x2c340d981d302b6 0xbec49682fd14ba 0x23e202ec1d50412 0x139a0eac71114b6)) (q (w 0x1bc210dc0e91406 0x66c36e425384a6 0x12161838303155a 0xc42240c0e90901) (w 0x2842188c11b1406 0x121e1658a430bf2 0x63c182830711e1 0x63e0c7851a8933))))) (q (q (q (q (w 0x2a424644a78442 0x1d5c05b848c89a3 0x27dc1f844e78932 0x1e041f8c3050602) (w 0x129c29544f789ce 0x10443c686d90152 0xc1418384f7081e 0x139c3c084990eae)) (q (w 0xc1c0c744a78f06 0x139e110818f860a 0x1e3436c80a90a56 0x1d5c1f8840f0822) (w 0x24743b543f18932 0x9c424c87570032 0x1e0405b84e704d2 0x129c37b813707e2))) (q (q (w 0x12643ab80190ed6 0xad43f142698f06 0x1e0c3b58713025a 0x1d5c00c8269031e) (w 0x7643a043f18932 0x56c1f881dd0386 0x1f7432d8039092a 0xc1c18086a30aba)) (q (w 0x1dac1348713025a 0x1e0c24c87570032 0x20820e1c08d0f0e 0x63c35182210cb6) (w 0xc1c18087870386 0x8120c7c4990eae 0x1e220e1c3050602 0x1ae2102c1bd090a)))) (q (q (q (w 0xea401c878b1396 0xc041c3838d0fb2 0x5cc3c180a70606 0x8143a084990eae) (w 0x139c43640a7831e 0x1d5c0c782050e82 0xe443c042698932 0x1dfc134808d0386)) (q (w 0x8143a08173014e 0x29e0c784990eae 0xefc284418f9572 0xd0401783288387) (w 0x257444388e300f6 0x29c1d3804b0772 0x9a614c8158840b 0x146a0fec1fd14f1))) (q (q (w 0x56214cc48f116a 0x18cc07f43018366 0x1c5a181c31b066a 0x1782182c79b160e) (w 0x72c0a182530ebe 0x216c2e0845f0096 0x14e2129c0a70ac2 0xc1e254848f067e)) (q (w 0xca623d8479091d 0x50c0a48b970e69 0xee6207856c8723 0x174a1f8c93d0e49) (w 0x104423644858b1a 0x112c168848a892b 0x15ec1d189e48917 0x174c3168389071a)))))) (q (q (q (q (q (w 0x64c3d04499814e 0x12a6481877a894f 0x139e4e6842b0309 0x13de55a862d16b9) (w 0x1c1c39181210f69 0x22cc1c187e889fb 0x9742c087d68707 0x1446053809f1332)) (q (w 0x204a295c98f104d 0x158442d88d10e8a 0x4944314545814e 0xaea092c2790126) (w 0x39c17a45578586 0x2d9c55640e783a6 0x15f6053857c8b9f 0x1602001c0a70005))) (q (q (w 0x29c2c14581814e 0x1176053845c8b07 0x185a186c0a70619 0x29c43e45ef814e) (w 0x181605386188bf3 0x15da2dfc0a70b7d 0x29c2bd4577814e 0x185e05389aa8af7)) (q (w 0x19021c2c0a70709 0x29c4b14619814e 0x157e053855e8c47 0x2cba320c0a70cdd) (w 0x29c58d464b814e 0x19860538b308cab 0x115a012c0a70049 0x29c4084457814e)))) (q (q (q (w 0x19be05388f68cdb 0x2d3a33ac0a716f5 0x29c222467d814e 0x178605385e0888b) (w 0x220220cc0a70831 0x29c15f4687814e 0x1ae605389de857f 0x1082361c0a713e5)) (q (w 0x29c4644421814e 0x13e053804e8db3 0x23fa03cc0a700f1 0x29c48346e3814e) (w 0x113e053844e8def 0x133a147c0a7051d 0x29c23344cf814e 0x416053810488cf))) (q (q (w 0x2e3a0dac0a70369 0x29c2cc4701814e 0x1a2e053868a8b33 0x142a389c0a713dd) (w 0x6451640a7814e 0x13cc07c82a08a17 0xa1e00c82868543 0x13ce47c82b70391)) (q (w 0x163430585d9020e 0xc2399cb5d0b82 0x2ab438886af03ce 0x1cd63a487548063) (w 0x1d9437985fb0eb9 0x1de451887d08bf7 0x55c357473d8eca 0x2bcc400890a82af))))) (q (q (q (q (w 0x1d0609587230e42 0x237a3a2c39d1005 0x2784376414d829a 0x2754363474d8e32) (w 0x16340838867126e 0xc9a3a7caad0ba6 0x2ab458086f305a2 0x8e40d587f28ea3)) (q (w 0x16d44fa86f10746 0x8e6096893d0eb6 0xf7a3a9c8b10715 0x1841f1424d849a) (w 0x79c02181c880c3 0x2acc32e85608087 0x185c4dc86d887bf 0x198a3abc09d07da))) (q (q (w 0x60c26e84b30bde 0xf9a0c1c50109fe 0x213430685d30a26 0x15ca1f3c281012e) (w 0x9c1b5c33d06d6 0x20ec30d84950bbe 0x16342d48647024e 0x174c31e809707e6)) (q (w 0x14b42898258892b 0xe0c2ae425984f6 0x12ce16187488707 0xf8a26ec0531395) (w 0xd6c1f540b98172 0xaec01682bc87c7 0x1fdc12887dc857b 0xb3c0d4853e84a3)))) (q (q (q (w 0xfae0cd87788353 0x13fe362813b0dc9 0x1192289c5770afd 0x23942f28a0305d6) (w 0x3a408d8bbe88cb 0x2ebc2e9452d9406 0x8a43b3453f8646 0xbfe1a382fe8cc7)) (q (w 0x23e4178879f046a 0x2bb23b0c6030c8e 0x8f4304476b896e 0x9c40ad8256847b) (w 0xb0c0c982f703a6 0x17a42fe88850582 0xd9c40142578452 0x174c316839f0712))) (q (q (w 0xbde04785808583 0x21fa052c57b0149 0x17842e045e982ee 0x2bc00e82448bc3) (w 0x1bac0938724848b 0x1ac140893a8bfb 0x49c2fe81a30032 0x147c20f884c8bfb)) (q (w 0x6403589910d96 0x262209dc5fd0276 0x2f3456942818502 0x26445128b048bfb) (w 0x287455085fc8dd7 0x1bac4728bb30bfb 0x29a09dc1270276 0x222c2ec82cd0332)))))))) (q (q (q (q (q (q (q (w 0x1ac27785c10e92 0xb3c3a440a78032 0x29e00c806b014e 0x1bae10982ad05e9) (w 0x220a09dc13b0d11 0x264435f468981c2 0x1b7c34486fd025e 0x11fc2bf412f8276)) (q (w 0x6540cc85170aee 0x24ea3bfc1450452 0x4ec02e47818812 0x4ec50e89088f07) (w 0xc2600c83088f0b 0x8a42c388ef12b5 0x24c3c18aad0612 0x4ec36f812f0e32))) (q (q (w 0xc263c2801900d6 0x19b433e81950afd 0x640358229014e 0x1b7c00c806b04fa) (w 0x4bc38c87ad0e62 0x8bc3c18aad0f6a 0x2c3404989890276 0x864109820d0e32)) (q (w 0x1b7c00c806b0612 0x4bc150812f0276 0x2282053c12f11ca 0x27ec053412f8cea) (w 0xabc49d8ad68277 0x2c3423182fd04e2 0x29c17d82d905b6 0x25cc46d42138276)))) (q (q (q (w 0x17d434d80fb0bd6 0x8a451e8ad71176 0xb0c16c82db153e 0x4ec00c806b014e) (w 0x257a109c2fb0426 0x5641538089015e 0x84c106813b014e 0xbe410684368427)) (q (w 0x484586427d85f6 0x29a184c80514ae 0x8a42e1427d84fa 0x17d64f487248b0f) (w 0x1bb438c80a7055e 0x1e165b187838426 0x1e0c3c2895714ad 0x84c09d83088f07))) (q (q (w 0xc264e387b28277 0x3ec2f58b5f03a5 0x1a2c3fb85c1155a 0x48437786ff0452) (w 0xc24154801900d6 0x1e0c161801900d6 0x4ec10981b3041a 0xa9c50740fb84fa)) (q (w 0x8c209dc0a701f6 0x3ec153824b0b66 0x48409d84fd014e 0x3ec15382f90426) (w 0x3544ba4121814e 0x6403581210dfa 0x16a412341218426 0x112c2fa85b30a3a))))) (q (q (q (q (w 0x1c6405382a705a2 0x84c07d81210dda 0x15fc33e812e81f7 0x72c0cc819502ba) (w 0x4862e085d90392 0x4be05380fb1639 0x2bc21b801f02b1 0x193405382db003f)) (q (w 0xc6209dc12f01f6 0x32401080091172 0x2bc00f80370762 0x1934053813b01ee) (w 0x298200fc12f01f6 0x29c1ed8429015e 0x7e00f80fb0c9a 0x193410784651619))) (q (q (w 0x27c40ac4021842a 0x4bc07d80a70042 0x193409780211066 0x24202402181f6) (w 0x10ac15780af019e 0x2bc0534037814e 0x65649981588277 0x88c29482cd0475)) (q (w 0x1c6409086a304ea 0x652090c7310f5a 0xfc0904195825e 0x55e3a081568243) (w 0x55c38c81210d7d 0x1cfc0ee85a90ce2 0x72e325814a8243 0x46c556812105f9)))) (q (q (q (w 0x84043801900d6 0x7c05380fb006e 0xe2c5d54037832a 0x250c2e981bb0c5a) (w 0x844b7833714ca 0x101418d80fb0032 0x29c00f8037018a 0x5640748aad0276)) (q (w 0x4bc05380370556 0x1eca00fc0fb0c9a 0x2e4c06340218a56 0x7c05582f90492) (w 0x21aa01bc0a7054e 0x1c22043c2710f02 0x2154069808712ea 0x211c0708855055e))) (q (q (w 0x29c00f80371092 0x116200fc01900d6 0xde00f80510d12 0x14603a837d00d9) (w 0xde05a8037022d 0xf6a036c8d91559 0x7c0a7825f0626 0x10ec2cb4087806e)) (q (w 0x97c1d8803500de 0xdc415814f003a 0x22407540a7803e 0x1dc05380f101ea) (w 0x97c04383b1006a 0xdc0a7882b003a 0xccc1aa4077803e 0xd4019831902b2)))))) (q (q (q (q (q (w 0x21c435806e810f 0x91406480cf0116 0x20ac057801d00ee 0xdc00f814f04be) (w 0x1de14e87b080df 0x21e01b801f1055 0x7c043801d029d 0x62c0d84087806e)) (q (w 0x2522053c1d903b6 0x6dc1be89670876 0x914067818b02b2 0x21ac189831900a2) (w 0x21c05780c90116 0x20ac037825f029e 0xc642298037003e 0x2bc064808b0626))) (q (q (w 0xdc12f814f010e 0x2bc2034051803e 0x21e00f8037029e 0x16f42f382e90ee1) (w 0x1aa057c4a309f6 0x21c0bb83c70b0e 0x1dc250833b093a 0x1a1428f80af0a72)) (q (w 0x10cc14b84a90b52 0x10ac2128961077e 0x53c41580510812 0x7c01b806f073a) (w 0xde1488748803f 0x12ca028c4091399 0xb944c4406f81a6 0x74455640878e92)))) (q (q (q (w 0x2d60bd8876815f 0x1812062c05b1559 0x82c55640c78b0a 0x2e1c3a985708193) (w 0x18b400f87710eda 0x7a42f040cf8ba6 0x4dc512870481d3 0x2bea075c77911ce)) (q (w 0x3ac16d82d913f6 0xcc5018afa81e3 0xce07580f116fe 0x2e4af800b0181) (w 0x2a060c5a101a1 0x22407b80c106f2 0x3c45bf85a115f6 0x236a005c03301d6))) (q (q (w 0x2cac57d4033813e 0x3c45bf800b054e 0x2894390400b81d6 0x2c37381270113) (w 0x1b1c09580888017 0x2aac373400b8016 0x271c09a86c70262 0x1e62005c00b0e0a)) (q (w 0x2c3f483a91046 0x2bea044caab0d8e 0xbe42a389290496 0xabc51e82f9036e) (w 0x1e9c43588488183 0x102406087d1081e 0xf1c4b340898112 0x16cc28e82290b86))))) (q (q (q (q (w 0x643b2842b055e 0x233c32289668183 0x643b282290eea 0x14ea068c0c10fa2) (w 0x122c38240eb84fe 0x3043e8800b0622 0xd7a078c0d10812 0x126407ac57d0c4a)) (q (w 0xe9402580db01ba 0x3c455684350f32 0x224390800b0e6e 0xd8c212847507d2) (w 0x3de24480d10762 0x864175892d15f5 0xe741d483510d8e 0x3ee00587990fd2))) (q (q (w 0xd2c3ad80390279 0x15bc31b8aad0a3e 0x3043e883b501e2 0x109421483b10812) (w 0x1d9407b87c901a2 0xec420480fb0032 0x187c3e740f181a2 0x1f4407b87c901e2)) (q (w 0x30606884090182 0x97444d82cd0169 0x162432388850352 0x16bc2d585f710e6) (w 0x27c30d88650b5a 0xe5418640b58452 0xa5443b85f1059e 0x8d411b855a81a3)))) (q (q (q (w 0x102c31c40d181a2 0x177a078c3c90a4a 0x3043d3800b081a 0x3440bd895a81ef) (w 0xb8405d830f01ee 0x1e9c04f822901e2 0x1d9404487210182 0x3de39b87bd0032)) (q (w 0x9d445d82cf0a25 0x37418780f704fe 0xb8405d80b501b6 0x22439080c10f4e) (w 0x1ef400580190eca 0x27c114860d0e6e 0x22439080190eca 0x1b6205ac0c10f4e))) (q (q (w 0x1e9c3de87370c46 0x3de04487210182 0x3ee236833d0ae5 0x1d9400580f70c35) (w 0x1e9c04487210032 0x2d422384850182 0x279c07d83f481ef 0x3742e9863d109e)) (q (w 0x2c07b84850c36 0x1c8406087a7013e 0x1d943de87370112 0x22605a84470032) (w 0x1b641fa833d08d9 0x153205ac4470cc2 0x21ac46c40c18556 0x47412e40f79516))))))) (q (q (q (q (q (w 0x17042ae85eb0072 0x102407b87a881f7 0x81c240411b8112 0xecc38286c7023b) (w 0x1f3c00587e90aca 0x120438241218236 0x2c09082090aca 0x24642da411b8236)) (q (w 0x125431941218fd2 0x108c23a8434824f 0xc6c121412b939a 0x4c12d83ff04e2) (w 0x1a8c2f5865b011a 0x25a2097c9130b82 0xeec1b087e9073a 0x58c005812f0812))) (q (q (w 0x46c556812b0f92 0xe62095c0190eca 0x1c845b6831b00be 0x1fa4093863d073a) (w 0x2c3de87370ba6 0x643d386e70eca 0x49e044812b0f52 0x15c43e48a210f9d)) (q (w 0x1e9c3d48097112e 0x1b9c00c87650016 0x25e09387990112 0x24405e85830dc5) (w 0x166c114865904ba 0x1ef439b87c902c6 0x1b9c00c87650016 0x16a432387990112)))) (q (q (q (w 0x2ab409385c10bd6 0x102450640918236 0x24451087cf0f3e 0x191c2c6850f0e42) (w 0x1d9400585a90ba6 0x1e6404486e70032 0x25c08d8aad024e 0x6414087648123)) (q (w 0x22437380910fa2 0x24c2468720812f 0x1d943828097011a 0x25e04486e70032) (w 0x1f4420f800b0ac9 0x22437380970122 0x25e55b8aac8113 0xb6016802f0db9))) (q (q (w 0x185a05ec17f1585 0x178a08dc09b07da 0xb1c25d412784e2 0x4be16388f88257) (w 0x177c3ad85530bc5 0x9641f94131851a 0x4d63f585890c76 0xdaa016c02d020d)) (q (w 0x177c3f487930e5a 0x1f742ae80270706 0x4de2e9863d07e6 0x225c31e879107ea) (w 0xe0c3d8413b8ba6 0x96a09dc13b0f2e 0x1c0445b413d82b6 0x4ec40f88b28317))))) (q (q (q (q (w 0x24604887b28277 0x11c083802f0a7d 0x26e41d18abf0982 0x1fa440b863b0c56) (w 0x170435185610bbe 0x16042e441958646 0x22820d8c1670353 0x171c2bd804701ba)) (q (w 0x236c12e827f02ce 0x6de2e085eb0452 0x15dc0a582c71121 0x194430582f30b02) (w 0x18842b680db01ba 0x1ca43af86b50752 0x5ac30941bb8eb2 0x14f43fa865882d7))) (q (q (w 0x27c43741d18942 0xc8c4dc838483a7 0x1c8a0edca4d074e 0x1c44392834d0c1e) (w 0x1ca40ca8758841b 0x4ec04f875f013e 0x15dc23d85f88277 0x28bc1ad8471091e)) (q (w 0xc8c4ce81db1372 0x1fa20edc391149a 0x1a7c1ef420f875e 0x84e0c9815b1316) (w 0x121a10ac4a50c09 0x1dd42fb85a90c06 0x732111ca170433 0x1c20e6c1450286)))) (q (q (q (w 0x29c304423190e2 0x1d944228766814f 0x1da211dc7590de6 0x6ee3aa88710376) (w 0x1b4c20781370c65 0x16340dd809f0a62 0x112209bc0bf0ba6 0x2bfc47d41bb8596)) (q (w 0x14c2121c5c10c16 0x4dc4bb87690da6 0x170430585d30b1a 0x4fa09bc1bb017e) (w 0x4dc3b686b70752 0x226c3ce4137817e 0x61c25641bb949a 0x91e08d86d8848b))) (q (q (w 0x2652124c5830cad 0xb2c490424b92ee 0x96e40e87c484b3 0xe40b9823d014d) (w 0x16343ee8107011a 0x28c43ae40a78ba6 0x8f620b860482e7 0x1484162837502d1)) (w 0x18144ca85c70962 0x160c2bb857b0cca 0xb2c442427583c6 0x13ec77d0ed2))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,10256632915856673923083),(1,220454363217930),(3,14564114486),(5,7114334241),(9,14161666199),(11,13893034017),(12,1581239),(15,1761313),(16,52779779743758),(17,7969817691493336531089),(18,3689785691395837911069),(22,86442144147048117584379915),(24,91280983714342013403119630),(25,1396163716999208991),(27,105563585699866),(33,11142189240628413808657),(39,23575750736072334194630666),(40,127008023109721),(46,12953444448),(48,118211392954518),(52,9187564043225642967215),(53,12214255649),(54,11141234734),(55,12684845111),(56,1080977172481114166),(59,1035933478015516705),(60,2292159902540046377447467346436130),(66,13652112894997371207764),(67,292764214563651606),(68,12952879201),(72,16711688298),(75,130303940411438),(81,10256777031044749778955),(82,25993897523210070901538826),(83,8523220016995036815386),(87,792727004046802990),(88,9187559539076192723097),(90,8276094731444385803449840840212502),(92,118211393020046),(94,1360118426701742121),(95,1753174),(96,869298093920952473),(97,100059920662582),(98,113809185431598),(99,247613398103517349159771635746),(100,132503030603822),(102,16711803063),(103,594276206220710150237466394638),(104,517249138168232004924917344083040216039448),(107,75263233198863280224198671),(115,94907798111719942306185266),(116,279804674422274725315143262222),(117,13872496542763148828713),(118,14362001441),(119,69823436008529866393845783),(120,436896998315409430),(121,990878240020267069),(122,3911052058432072990730),(123,14497276079),(125,6456608151267786874902),(127,14362787926),(130,14352854937533304528918),(131,1288047087694594062),(132,1288047087694561294),(133,1288046537603203086),(134,10551893420373096783894),(135,176479401771068),(136,106106563280918),(141,8296332498741585417643786171047959),(142,106114617417873),(143,1441187618644811805),(144,72844274430684240670031904),(145,117661637206080),(146,35737819144217),(147,101709188136992),(148,62126769299473),(149,3367551376800496292246586264113355109792301090),(151,1441187618108055584),(152,4464548963384440389657),(154,127243907022870158676254742),(155,5030567482309192487516285373784096),(157,38219483505852614260311160764879863839),(158,1396207697464320022),(159,9150449799522517778464),(165,14905419600110310195234),(166,1085473624880914588),(167,105563720712225),(168,1414194611739836458),(169,7600927850414807048207),(170,111230030553349177867624478),(171,911196410293036459044802781217),(172,12081004712),(178,88860217178770492046557223),(179,1324114368627277863),(180,1324114369164148775),(181,9150666051479267631279),(183,8892371075658583056529),(185,11806735928833190928416),(186,127008761372847),(193,500915584819735427168524935864474682204208),(194,9150666051479267893455),(195,10884029392041627942946),(196,105563317993505),(197,16617317571321612993486955147522474009),(198,15637799081),(199,15089589791725851959306),(202,2089335806503677274189877647507487),(207,10994736874783114616842),(209,9150296712870456139806),(212,162180246945802),(215,1116998272919207993),(216,30829305680793253087166474),(218,3948053621976305254431),(219,2454424125688180625295007715344402),(220,53882311598165),(221,871584748658291338996532043808),(225,1085497266796888209),(227,11142342363015744405542),(229,247617327739620395210714185762),(230,166029410197518),(232,8596727722285833052198),(233,1396163716931960863),(234,792354167776081625900378226718),(237,267919560966108545567803073300190202463849940630372383),(245,508963937799495697),(251,2271877479334687806636249575604240),(254,788225053955506321),(255,11806461178467179749408),(257,6641625099887354978334),(258,153825078034754829045910159355506726273055),(262,5030631850959625915637973905571870),(263,508960090112991264),(264,8892267487368790024328),(265,8892123371081873317991),(266,123314603037787426613002316),(268,3911160139326981259296),(269,7121231429258632699934),(270,8892262985419638276241),(271,9150512881256066572303),(273,4169441597198803853344),(275,1396163716931960851),(280,9150666042132076609590),(281,8855148782952561377310),(284,164715276850721171678163831122545554505759),(285,72543150055177019416035360),(286,123314898163171308555829320),(287,12282224785),(288,1080981568514555993),(289,62266763768843295240093728),(290,421967084667289578646179748031015021772834),(291,454633859523935209813773013425043617865751),(292,195165595779082),(293,7870367244415686452785660352020512),(294,16443400341),(296,2213866024262623813658),(297,55009039670789640770813983),(299,15791282218592226435098),(300,58828234547226),(301,206724829847640),(303,105563720744993),(304,1116958685869383735),(305,1080969473349263407),(306,100617260703897),(308,833266547921584281),(311,106394327428013047157358624),(314,90553181084859544609938718549155056778909295562604554),(318,11585672276562517360666),(323,7748456752161313529945),(327,4237642503471852493875556038549682849183113250),(328,12886179901),(329,614054529363309102598229131288),(331,927847086958428193),(332,7505377983709173423876106913333298),(333,1121515066753458342),(335,24830951459),(336,86871888822305),(345,792375319291987964199147216928),(350,172627352502283),(351,17780452833152137192924103201905655826),(352,436892599731879950),(361,8295785334684867015603541810364448),(362,1035933472109625382),(363,1040455773166624934),(366,94909826965273894141018139),(367,100953275899579284265820174),(373,132504104542361),(374,1441187618913452064),(375,7870515857364460345852436593000480),(376,1441187618644951072),(379,14942015839136175546378),(383,297137347494792792734781767714),(384,103915929821352),(385,69823103931107737904537631),(386,5030631855191235327246594361122848),(387,113652235457531251960594505),(392,106114617417881),(394,206716307046456),(395,1080969470128021536),(396,14228750536),(402,30226318708691662164000839),(403,4026875930),(404,196819494412358),(405,972895729294188615),(406,1040448076047851662),(407,9150454352606544199696),(408,1121523315976626377),(412,6752323568832181616776),(417,203426094538802),(420,127243279833567804797796360),(422,9150449851754554531870),(423,508960090381361184),(425,62478746290116779627144391765468446774),(430,1486230763086635018),(431,1486246156249423882),(438,1630361895557537869),(439,4362469408),(441,36574175444396339576037408),(443,1035933475196633138),(445,4169428079254035374094),(448,62129588461610),(449,29319698144468330805977110),(451,1504246261309063238),(452,1504246261309063182),(453,1504246261309030414),(454,1504245711217672206),(455,12212194965348715659298),(456,1612415116274950179),(457,1040449725315334286),(459,175934276116528),(464,199018853261347),(466,355810211233259546),(469,6774938895399978805198602399047727),(472,119311441690777),(475,170436718682167),(476,12987052816778589241376),(477,136903762043084),(479,132505379938449),(480,5030631862444790136849077864095777),(481,8486466157489234174016),(482,12282355865),(486,1522263958689046546),(492,14429904942),(494,127008761372879),(496,69823399137573463825432678),(497,1630361895557521419),(499,544983939262373913),(501,105557411618859),(503,113812741693455),(504,74959230424131299029811230),(506,1540279456911376406),(507,1540278906820018198),(508,864776896872423488),(509,208914994782253),(510,14429839519),(522,12618117929805699014681),(524,15052993577442018426905),(526,96722588789153246367678496),(528,297135835857889432578000748568),(534,936862533759131790),(535,1121523315305357481),(536,132505379938511),(537,116562259992721),(540,950373334117474446),(542,13892968607),(546,15052993577442286829597),(550,1035911484024758359),(551,279806791333812212415374688290),(554,7121289985399704453153),(555,67797402372312751034157163526645973002),(556,105563586428961),(557,1085481321395208337),(558,1012721393541430119660534218762),(559,355810211233259542),(560,103915661418669),(563,20106926475568271857422264861098000416),(564,1585320401323098144),(565,1585320401323032608),(566,1585320401054597152),(569,194620672491619),(570,227),(571,103914251575343),(576,106114684674205),(577,1085473624880963741),(582,10671595670),(584,1612345298024603689),(588,2069045965934911787579188757774346),(595,11476025370),(596,1080969474289303585),(597,13208413748962376736809),(598,767611684168065468537604784168),(602,960749673774033640112840310822),(604,15975596522643776733231),(606,1585320400987529296),(607,927828391099752463),(608,30226355597675110175358986),(609,75264229273503114548084790),(610,8855486620552029077654),(611,99516406693921),(612,9150666051479267508390),(613,1711434386438447196),(615,53171148233302504850202539672511668249),(616,100615985537177),(622,132502896558225),(626,1121502421832638609),(627,8855477611153751400601),(628,4464621029226963460152),(629,277331515939561726011110653986),(630,1121528812594897041),(631,247723820109217814),(633,792372901440317208643156271118),(635,7083910055710064762911),(639,8486186900221437157409),(640,1657386792259289136),(641,8855328947281171587153),(645,869298643206905910),(646,1085481871217631337),(648,51509958094007308731010578846201298954),(649,30225064149929771279728650),(662,7121231428708608376848),(664,10551929453568162258958),(667,826978101976098343806891646990),(668,1693419988130267224),(669,1693419988130267192),(670,1693419987324829752),(671,463918595677175822),(672,11806780985167745253406),(673,297137346941367964621597106216),(674,17780452845531537844068355078585835538),(676,1121530463204606041),(683,172636009545770),(684,208914994790460),(685,208914994659388),(686,17594266599438),(687,255045873156951779398740230154),(688,424),(689,8121057372),(690,53332219789341),(691,1085497266461483153),(692,7248511041),(693,792729752825872427),(695,9150670557827942711496),(696,508960090113040416),(697,247616118444883924500303011850),(698,36573585126059736060657695),(699,213857293451274),(700,10671595662),(701,216056316706826),(702,218255339962378),(703,14315123789751604543522),(704,222653386473482),(705,224852409729034),(706,15089887040847405711394),(708,3449143),(709,4169432579004432777248),(710,3514655),(711,3547451),(712,1499311),(716,2028481147634191950832189986496522),(719,3318039),(720,869295894763380881),(723,3318043),(724,413),(729,1121530462063755417),(730,66527433523256),(731,3318049),(732,14499591230488700059682),(733,14647165183078376472610),(735,1769969634775760968),(736,432),(737,7785300018),(738,3186983),(741,3350823),(743,106115221299246),(744,3383599),(745,428),(746,247723820377620494),(747,4464621008333423632416),(748,3547439),(751,53332488683552),(753,35738154893344),(754,132504104575133),(755,62129386946608),(756,127008761372855),(757,3547447),(759,1824012830304206920),(764,1747451636638908488),(765,6715317466499922706463),(766,9187347830307395084318),(767,13872496542762679066649),(768,175926222979120),(770,1837523629186318408),(771,3088705),(773,3547457),(774,30790016974870),(775,36574175444400737622622240),(776,127005874454574),(778,3318099),(780,30226687684108831536250908),(781,10551929453568162258970),(782,114905475383328),(785,224852409835547),(788,3383631),(789,3481935),(790,3514703),(791,114859759901112006355722272),(793,396364600662482975),(797,3449175),(798,3514711),(799,1414189110893363247),(800,299613227610234533879222730786),(801,6775032974612055878588697816588305),(804,34156102444244794721402912),(805,1824012831176761416),(807,1441187618644819997),(809,15503843511),(810,50180385232885341968731617219062284306),(812,170428060852262),(813,3449191),(814,3481959),(815,113812742193227),(816,1837523630058872904),(817,131953610063923),(819,9150670557827942441133),(820,3416427),(821,3481963),(822,30225174857419660128960543),(823,14942074387581001416719),(825,118761685475478),(826,14351814606019314769930),(827,106114617548942),(828,13577312604388663763017),(829,94912114091320857795633199),(830,213857293557787),(831,8006855301971831169081),(832,3449203),(833,58830784905258),(835,8782530966036104296408594690228238),(837,32342455271231542784180255),(838,136903627563161),(839,34156139261156903793066016),(840,7600878292668978028559),(842,1121523865060548665),(843,14429905071),(846,1117020815256895700),(848,62266764043590907841478678),(849,420),(850,108207753123015370616922210),(851,1630435021939277898),(852,1020135437826175646525613670425),(857,100615985504398),(860,16616668440122389751175401863024599050),(862,100616656593044),(865,247611886540337897858333409311),(873,9150512881256066441231),(876,15052993577442018517068),(878,58830449360938),(881,123323420558933362301591584),(885,1121502422705184913),(888,35737886392352),(890,9150296677684942733342),(891,30225543778783187941187601),(893,63779258589244),(902,74960116147105199498666038),(905,940871003552713557946327859228),(907,508942495779250208),(910,1414189111228907567),(915,1121523315976560841),(919,11585483106684724953138),(921,58030837634430405412380686),(922,864791188308721690),(926,11807033205447031865376),(929,869290946491195534),(930,114905475416096),(931,208914457788445),(932,4026982426),(933,132506721984685),(934,711654508400476190),(935,6715398548332424192026),(936,819750800162471962),(939,454633859523945113938808465196839636058135),(944,4594116865210905763658227894359473756846702624),(949,1121528813870055600),(951,931039717331005828323848421448),(954,416),(959,916105249783138022970215432210),(967,136903694680247),(970,927840490828922958),(975,12987016787981637378080),(978,106394622747093496196890656),(981,968370137823649937),(989,8486371567602402451558),(1002,8855121781696299016225),(1003,1819518574713471015),(1005,136905372664009),(1006,17594266632214),(1007,1117019159009239136),(1009,35738154827808),(1010,1630365194696343594),(1012,53332220182560),(1013,3449209),(1019,4026941466),(1020,58830784872486),(1021,13893034030),(1022,7785431122),(1023,1666398389762056242),(1024,8855148803293056737310),(1025,53332488618016),(1027,100615380738099),(1028,58827899027503),(1029,15503843494),(1030,13893034143),(1031,13651707639209487368242),(1033,26391433527334),(1035,3547423),(1036,11142297321521979711530),(1037,1630427866859126826),(1039,8486430102296889712670),(1043,1360145914559586318),(1044,91280319559469721832374286),(1045,105563720646689),(1046,355801964828868625),(1047,1020099166546597742856454406176),(1048,968374535870169230),(1050,208915330334773),(1051,118211392823450),(1052,127007553347743),(1054,1121528814205984944),(1055,1044962122311065775),(1056,1121523864994062489),(1063,3514721),(1067,594245071879327059109264850984),(1068,1040449725382910154),(1070,19647258394225192422604814),(1072,292764765259038737),(1076,936862535235395729),(1080,1117010367546597430),(1081,3416445),(1082,1116998272918749241),(1083,2434136759790973803798492227059736),(1084,12322888959833724805134),(1085,1072111387911702669827462397966),(1092,8892267487368790024334),(1093,3691331610),(1094,544971292731113504),(1097,86868331618334),(1098,15435849824),(1099,463919145969901590),(1100,3652689537967054798858),(1101,12987052816778924843040),(1102,2007219),(1103,1035914786183626779),(1106,14429905055),(1107,3481969),(1108,115462278168669),(1109,1288047087694618638),(1110,12282151055),(1111,127007553347726),(1113,48384350666774),(1117,208915330203708),(1118,15503999119),(1119,6789226010844420366362),(1120,103916265373852),(1121,911198830800867222780734087185),(1122,1035933479626244160),(1123,12987052816778052313120),(1125,1892495),(1126,136350046003230),(1127,3416435),(1128,1360145914492403726),(1129,1630414672786972770),(1130,13577884589029197217822),(1131,203417771982898),(1132,11745411214),(1133,170428060852246),(1134,1116976274834137143),(1136,136351119769643),(1139,105563720335393),(1140,508942496047562769),(1141,58827227914266),(1142,9150404802563738959922),(1143,1035927976296177703),(1145,136905372475561),(1146,132505044328607),(1150,1121523865061097589),(1152,101716571005070),(1154,1035886192102858791),(1158,6774919088359350094986369808326673),(1160,16107020384),(1162,9187347845150869159969),(1165,172627016982570),(1167,126456722907200),(1168,58827899002906),(1169,1892457),(1170,136903694032953),(1171,131951999426590),(1173,12953518129),(1174,12953493680),(1175,136902151102633),(1176,136904768684244),(1178,12987016787981636993041),(1180,436897547668365329),(1181,8120893496),(1182,544988887064903712),(1183,1630365194696540234),(1185,927828394320977935),(1186,132505110650929),(1187,12322934001327489499150),(1189,1288047087694618646),(1190,8855364983771751915550),(1191,940945655496914586780666634288),(1192,13577312604388730871887),(1193,1085494518957400233),(1194,960678044181140015910979174434),(1196,4362534944),(1200,1116998271308333089),(1202,15503581343),(1203,14497276114),(1204,13960339658),(1205,8486322008206566809616),(1206,127008090284185),(1207,127008090284182),(1208,127005405601937),(1211,1441218405574549536),(1213,13356523686532559257642),(1214,9150296712868308394014),(1216,3288653839),(1217,15571149026),(1218,127008761307311),(1219,1121530463808970968),(1220,3758546966),(1221,59380809392170),(1224,14429708433),(1226,117269494144196338226946082),(1227,1121530461929537689),(1228,11437373169657520209951),(1229,1035913680900112412),(1231,10551893412126692425745),(1232,827009236169709322316370542671),(1233,136353267228750),(1234,122105197422654854925770786),(1235,111230030553349177867632670),(1238,13356478624148677320734),(1240,12952510513),(1241,369),(1242,58829375447087),(1243,1085463728873414798),(1244,1504253408134668358),(1246,108207347222574408523055151),(1247,109413152407694),(1248,6774587281134563385326454354542662),(1249,1630361895557636173),(1252,4362485802),(1253,1085463728604979342),(1254,127008090284239),(1255,62129588469840),(1258,58827563458586),(1259,936862535235526815),(1260,8120926268),(1261,136905372786914),(1266,1765467134794203207),(1267,12617969311018801094687),(1268,8120967197),(1269,10671480878),(1274,436884902009831455),(1278,544988887132012576),(1280,1085495067505336465),(1281,106115020071065),(1282,12282282134),(1283,544988887400448032),(1285,9150666030035837517881),(1287,132504104665233),(1288,175926222913568),(1289,62129588420650),(1290,1044962122311327951),(1291,62126769430560),(1292,203417436438547),(1293,4427691511731091587111),(1296,16712081639),(1298,1302685),(1299,15503646879),(1300,136901546647641),(1303,1540278906014392339),(1304,1441218405574565920),(1307,927828395126538267),(1309,15503769766),(1310,136902151110809),(1312,1121523865061171353),(1313,175926222979104),(1314,1711429987989159996),(1315,13577312603838975057999),(1316,6494033123002691993736),(1317,113810125045905),(1318,12987016787981905813536),(1319,911186135677808726171221499951),(1320,508942496047685664),(1321,7600923336362504347663),(1322,11745353881),(1323,810742502202261534),(1324,864790096045736000),(1326,12416573609),(1327,127008760971335),(1330,131955220938833),(1332,13356171447),(1333,11812593834),(1334,96768768688287),(1335,9150512881256066981969),(1336,126456051818550),(1341,1040432681274704047),(1343,891425033308082321392344514600),(1345,8892141388778314014750),(1346,1040449725382910157),(1347,1630362445917470767),(1350,136349643120727),(1351,136353804386393),(1353,127005338476689),(1354,7896134288640320413774),(1358,101167352152230),(1360,9187347845151808798750),(1362,8855364996965891448886),(1364,7600878300365559554063),(1366,1425454),(1367,136904768495797),(1369,1612347497450889254),(1370,12322785372643577421855),(1374,8855364983772758269967),(1375,12618036865563303231567),(1376,96768768704678),(1380,544988887400505424),(1382,8486367051904052510750),(1383,828762948831068310),(1384,96217938968721),(1390,1085481871218172070),(1392,1116991675178483829),(1396,35737282256913),(1397,15052975560844150145052),(1404,1040455772025577647),(1406,8486430115490425069607),(1407,508965588275159088),(1408,100059182391339),(1411,9150512907648506642489),(1412,96768768704654),(1416,1630433370859986986),(1418,1666385741552508947),(1423,1085497266461343889),(1424,7870322672226120318008302663680034),(1426,11142869348493644128270),(1427,1630365194696540207),(1428,106115489980561),(1433,101167352037529),(1434,136904701304985),(1437,123617129618052973334986786),(1439,1666391792087965746),(1440,114363102445583),(1441,127007553347729),(1442,3408064),(1443,96217939001489),(1445,911196411547415061556288290863),(1446,113811735838895),(1448,127008760971369),(1449,277331515939638287204440408098),(1451,9187527987483609186358),(1452,111230030769529656294776862),(1454,3506368),(1460,10671595535),(1462,12618009843414642122777),(1464,11437526291494759424041),(1465,6288294709540321106910483858055195),(1467,118211393200303),(1473,8855473096552094556231),(1474,2292172283754418283514013784752138),(1475,8855365002463449587776),(1477,1121514518809354390),(1478,1121528813870317752),(1483,13208332681419566997542),(1484,66528037658684),(1486,6494042138998845153425),(1489,13208350699117684908079),(1490,136347495292971),(1492,594258975374820855939447635982),(1494,11142315362309238030383),(1505,1116978477548707933),(1506,927827291655610446),(1516,1324114369164222503)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2394478 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5bc53d8a9304d1 0x14405f416f8416 0x1e74518875880a3 0xe446842698eda) (w 0xa0624f839902b6 0x128450886070a71 0x147c284850503ba 0x28444a28538853b)) (q (w 0x1a6c34c860b0fd6 0xb2c14e84d90ab2 0x56c0e8429d8a3e 0x273416b8a150812) (w 0xa9e07c829683a3 0x966556825911cd 0x16c10588890439 0x29c556421d877a))) (q (q (w 0x19d42bf40a7874a 0x7d41d9882e8553 0x103c4e680be83eb 0x1d8428042ab8812) (w 0x161436c42d7874e 0x1d74438860e85b3 0xe7c223846a85e7 0x161420c86e28613)) (q (w 0x1b8a186c3090506 0xc34149430f8b32 0x92c1b74313844a 0x12c3c9872d0cfa) (w 0x27645a985588497 0x77c165851f12ee 0x92c0e684f303c6 0x1a4c2e085d90c16)))) (q (q (q (w 0x19d4082424b8b52 0x18b420486428667 0x17042e987e9102e 0xea407c81370677) (w 0x92e12583a4826f 0x286216bc67105ad 0x18143ee807f0a42 0x15fc2c2867d0aee)) (q (w 0xebc02282c7119e 0x2d14142828b075a 0x1c5c1b980e914a2 0x1d7c394828e867b) (w 0x2ab2147c27b0a6a 0x7cc122434b82d6 0x25521a8c2c7058a 0x96c0e682390cfa))) (q (q (w 0x78c0ef86850bb2 0xe9439985a90b82 0x1b6211cc40f0096 0x1f7432386230612) (w 0x8e21aac3830b52 0x1ae211cc40f0ae2 0xd860f781f3008e 0xb5a1b5c6c30aba)) (q (w 0x4d2097c603025e 0x27c4c44135813e 0xdd603582d790ea 0x6ee44d81bb0fa5) (w 0x5a21bcc4750bd1 0x7340d4c1790352 0x234406e80db104e 0x122412580a70096))))) (q (q (q (q (w 0x92e2e085d9049e 0xc9c1bec67d1329 0x66c165836f12ee 0x92c3c9872d0f32) (w 0x1b8a125c5a90c06 0x40c22e83858db2 0x29c1aa830901ba 0x1f1439d879d0f6e)) (q (w 0x174c2c685a90c8e 0x9c45348af8872b 0xe541258315155a 0xde405f89830942) (w 0x11d427885a90d0a 0x7dc03281368497 0x27240bf8273032e 0x1b0c1658a431012))) (q (q (w 0x1cec3b487b70452 0x1cf413484f10f8a 0x4de12585a90c06 0x7da19dc3a90675) (w 0xfec3af87290516 0x147c5188a4312ee 0x11e41858084872b 0xc13a863108fe)) (q (w 0x73416080dd01b6 0xe5402588d1074a 0x191c30188c70676 0x1a8c34085a90d26) (w 0xdbc1f485c10bb2 0x9a439e813702e6 0x16a430184f10912 0xea41ca40858496)))) (q (q (q (w 0x1a4c3018239127a 0x4dc0b9836f0b52 0x21405f82690e7a 0x13c412585a90c06) (w 0x17440e440858912 0x238402581e9025e 0x1cec3ce87b70fa6 0x9d44684137955a)) (q (w 0x36c0f487c10f9e 0x1ccc0e682c101ba 0x122402580a7118e 0x16a432385c10bb2) (w 0x1cb419e879a82e7 0x3a20b9c1730f26 0x1cc43d687b5097e 0x5ac556813702e6))) (q (q (w 0x21423a848901f2 0x1da413087d2826f 0x19f41d284ac82e7 0xb140bc857f0b8a) (w 0x22340ff8659058e 0x1f043b38a0b0cc6 0x16a4301879b0e72 0x254211cc6a30b12)) (q (w 0x290a125c47b08fa 0x29342b883d7051e 0x19c43238603118e 0x122411c85a90d26) (w 0xbc4114835084c3 0x2c1c3ac830513ea 0x180c13087930e5a 0x8e435185890b52)))))) (q (q (q (q (q (w 0xd440ff42618912 0x21d42eb888d0452 0x98439887ad0eba 0x180c2c481730472) (w 0x21409b85a90d46 0x2d4418a40858912 0x8446882e902b6 0x11d40b78aad0096)) (q (w 0x17642d48685025a 0xdd407641378b82 0x7a4010416f803e 0x1ed40b58aad0096) (w 0xa5c096816f026e 0x53c4b0882b11ce 0x21623a80f9010a 0x36c41381a911a1))) (q (q (w 0x18440538a5301ba 0x1cac24480f9049e 0x4de2e085d90eda 0x231c30284170dc5) (w 0x5f4256416b8612 0x172c59d853b0cb2 0x147c1fd868b02d6 0x4dc3aa81a98452)) (q (w 0x1a1434986a30b12 0x1de43b685a90c8e 0x122439587730efa 0x2b8211cc0850ee2) (w 0x2429c8a490672 0x127c45e84a1015a 0x23440ee815b0936 0x18444a98a53104e)))) (q (q (q (w 0x1a143bc877d08ea 0x9862e085d90b52 0x279c1e5868b036d 0x174c31e8229013e) (w 0x61a134c01f01da 0xc742608169136a 0x7940f0835906b6 0x209c4a388d109ee)) (q (w 0x984529877b170e 0x103c134806b0c22 0x3b40a7825f1056 0x18b42ec8239003e) (w 0x1dc43b685d30b82 0x1cac3b9877d0ef2 0x21624480f9010a 0x1ae416381970575))) (q (q (w 0x14c44cc80dd04ee 0x163c1ee80bf0c36 0x1704114858d0b12 0x194c3b485d30d46) (w 0x11d43e2873b0fa2 0x61e329808482d3 0x2734003827b03a1 0xd4c1a2853883c3)) (q (w 0x226c20781350a3e 0x1a8c2788489127a 0x2fc2d486850c8e 0x1d7211cc47503c2) (w 0x78405f823905ae 0x21423a8169030e 0xf4403c8a1082d3 0x103c12d8603065a))))) (q (q (q (q (w 0x78649e85a90d0a 0xe402d80e91559 0x7d414286b503c2 0x4d4394876705e6) (w 0x1a14351840f04b6 0x21d401941358b52 0x61c0b981350eba 0x61405f86a30b12)) (q (w 0xce042847502d2 0x4d641583bd1685 0xcc096801702dd 0xe745424033810a) (w 0x10240d787e90762 0x2d020b4c9cd03a2 0x103c298839d0606 0x205c0b480bf027e))) (q (q (w 0x1df404284750b82 0x194c01987550ee2 0x1a2c5564169810a 0x3e409a816882df) (w 0x6140914169810a 0x56c51d412388ea 0x48c3aa830303a6 0x2fc2e0840f0bd6)) (q (w 0x1df43b88169030a 0xce23a80850066 0x3541648251023d 0x1ce2042c5a90c06) (w 0x1f7208fc143038e 0x2642c141238c46 0x12c07441698246 0x3e450b8abc82e7)))) (q (q (q (w 0x4de09b8778830f 0x41a0e3c56b1559 0x8ac2af41d1808e 0x106c4e1832483c3) (w 0x1fa449e8a0707a2 0x8e61bf839d0866 0x15fa128c4eb0ab1 0xc4c28b42618cfa)) (q (w 0x9a639d87c507f6 0x9d60cb84e309a5 0x9a418685270525 0x2d32134c73b0f8a) (w 0x157c2a2428f83ba 0x202406e80db044a 0x1f1455688e11242 0x1e72149c7d10e76))) (q (q (w 0x1a041278269051e 0xb2c2f1817f0d46 0xccc2bf426986de 0x1da413e827301ba) (w 0x5fc13a829304d2 0x213c349858f0cd2 0x2d141b785e30b1a 0x174c2d484710b82)) (q (w 0x1f1439d87cd0fa2 0x942134c0330596 0x1a4c22382850516 0x16a41b785750bc6) (w 0x2b02128c7370596 0x144a13ec1710cce 0x202406e80db028e 0x94413e8aad1242))))))) (q (q (q (q (q (q (w 0x156426c847d035a 0x1a4c0ee82850516 0x13c42d4836f0bc6 0xc1c06341478596) (w 0x29c43b1875f0e52 0x9ec142828b07f6 0x1a4c32d84470886 0x15d42f182510d0a)) (q (w 0x147c16585a90d46 0x13c4134851f028e 0x19e433041478066 0x9a616984db04a3) (w 0x1f343e887d3148a 0x1a4c33887c50e76 0x1cdc233427d8b52 0x11c4183428f8f9e))) (q (q (w 0xa3c5cc87cb10ae 0x15642238443035a 0x9f428f89770aea 0xb2c1b78a4302fe) (w 0x180c34286930cb6 0xcc0a385a90d46 0x270c1e980c6828f 0x25dc18383fb02fe)) (q (w 0x196c33485e313b2 0x1ff430186850d26 0x1a8c5a282cb06de 0x1edc3d8851f0b52) (w 0x22543d987310f5a 0x41a0a3c033028e 0x23c26785810076 0x52c2bf81f7020a)))) (q (q (q (w 0x136408782ec811f 0x5fc141808e820b 0x1f411282be811f 0x71a03ec7dd0fee) (w 0xcac249410f83ba 0x52c59d817b0eaa 0x2fc32586610dae 0x1024207841b083e)) (q (w 0xb3c320853b0a72 0x156441a84470886 0x147c3b9872b0ac6 0x196c2d486930d0a) (w 0x8ac2c141ad8d46 0xad42b989d8838f 0x110c320427d81ba 0x23414384690a72))) (q (q (w 0x6b4270827d0fba 0x191c3bb87730e56 0x1a4c28f83fb0d0a 0x6b61e382250b52) (w 0xad44ec83d30e25 0x6b43b8427d81aa 0x1a141838779118a 0x1ff43bb86a30cb6)) (q (w 0x16a428f8377123e 0x51e01981470efa 0x22fa0d6c3610d85 0x184556428384e2) (w 0xa0e14185e280c3 0xe341b2802f01e9 0x11f42ac40f590f2 0xc1c13e428788fe))))) (q (q (q (q (w 0x147c44a87fd0a2e 0x196c2d486930d0a 0x1dc3d686a30d02 0x3e44b080f9025a) (w 0x11c20984c084fb 0xc8c085889707ee 0x14fc26688e68217 0x15641b8810b0202)) (q (w 0x7c076851f13b2 0x18f42c685a90d26 0x1cc407c80770ba6 0xb2c193812d0f5a) (w 0x96422d89108217 0x16a4349851f0ab2 0xb2c19381931056 0x258413e810b052e))) (q (q (w 0x3e40a38033025a 0xf9434e81908217 0x85c151816d0046 0x84419c8a590d7a) (w 0x21e41ce8b87003a 0x18b4046810100d6 0x1ddc2e988970c66 0x103c07c882b029e)) (q (w 0x1db4076877d0ee2 0xcc12f801f0786 0x8e0a3810b01f2 0x58c556805b11b1) (w 0x20ac3bb81d302b6 0x1d5400f80ed01f2 0x42c0198147002e 0x8e01186a30b12)))) (q (q (q (w 0xbc2080c9b30495 0x157a085c27703e6 0x1a52096c0dd01b6 0x273c37d8a430942) (w 0xb7c08441478596 0x191c3148651102e 0x774138876a8213 0x16a43018a111486)) (q (w 0x162a0c8c02302db 0x188c1c2421183d2 0x85e39c87c10612 0x85c12cc2cb0839) (w 0x29c2d486470c06 0x29e0c88379017e 0x85e221852700f1 0x1e6c2d4860304b1))) (q (q (w 0x259a053c191014e 0x1f6a13ec3cf0846 0x1ef4267428f884e 0x28140ad80a511a2) (w 0x2340f181df039a 0x180c2ec80dd01b6 0x17041d2845f0e66 0x1a5c556804b0b52)) (q (w 0x18ba149c24f07d2 0x1a4c30185df0812 0x1ee41c242a38b52 0x1fe40ad8a04856b) (w 0x188c15a832301ea 0x1574083808d0136 0x16342d486470582 0x196c1c885d30c5a)))))) (q (q (q (q (q (w 0x40c14140f58d46 0xe443dc82cb06aa 0x65215ac6a30cb6 0x160c19482bf8db2) (w 0xad419189b9145e 0x18b407a80470546 0x196c1c885d30c7a 0x8c14980bf0d46)) (q (w 0x14dc2ae40f5814e 0x23a149c5d30c5a 0xdbc521847104ea 0x6f434687990db6) (w 0x16a4301872d0f26 0xa8e27885d30b1a 0x4b646882250259 0x77c16587991012))) (q (q (w 0x174c2c68733020e 0xa8c55685c10bb2 0x1e4c3cb8b450cd2 0x8941be42b58046) (w 0xdbc0e089c9064e 0xa8c55682b50596 0x19a439687930f2e 0x9b20e0c023168a)) (q (w 0x1174046866514fe 0x196c2e9858d0aba 0x19f425a42a38d46 0x124406e82a31302) (w 0x290c238828304e2 0x1cb43cc82cb06de 0x1a8c32d85a90c06 0x14bc0e080bf09e2)))) (q (q (q (w 0x1f720e0c7970046 0xb1c267814b05ee 0x1b6c0228289058a 0x2c4074871714a2) (w 0x1e4c0118697155a 0x1e6c2d486030e5a 0xebc1a440458382 0x6c36c8321094a)) (q (w 0xd3c0f984470cc2 0x188c2c9836f0252 0x157408380950cfa 0x1a8c39687930f2e) (w 0x6e3cd85d30b1a 0xa0c06e80db009d 0x6f400d82cb0252 0x2fc0e0879b0e5a))) (q (q (w 0x6e05380f5008a 0x6c556818701d1 0x1e4c39681c10f36 0x1ed200dc0a701ea) (w 0x16a4301816d04b2 0x1b7a022c01b0046 0x1cc40de808f0d1a 0x18fa047c4f10f5a)) (q (w 0x23c55684bf025a 0x1ecc44a807d04ea 0xb2c1b78a4302fe 0x180c3d6873101f2) (w 0x17642e9858d0b52 0x1f63d885c10b1e 0x1f43da817307b1 0x19a43c887ad0e62))))) (q (q (q (q (w 0x8c00d8045168a 0x1fe44c082a280fb 0xa0c3d9889501ba 0x13c43d887310a5e) (w 0xdbc521827102fe 0xc8c2d486030596 0x23e3d88791017e 0xd640dc84a50c31)) (q (w 0x22543538a45091e 0xb2c14180d50f66 0x2fc191808f0f6a 0x2d1432d866900fa) (w 0x1ec42d486930d46 0x1e443d68023008a 0x41441e401b8036 0x1a416582710a3a))) (q (q (w 0x1160038b8d130e 0x1a64b588d10d8d 0x13b4261822f03ed 0x24c41b782750922) (w 0x1d9406186b514e2 0x1d8c3af8729000e 0x6f4351865b09e2 0x23e13981f680fb)) (q (w 0x290c238827502fe 0x1b0435886c706de 0x29e2d486030d8a 0x23a058c7bd0431) (w 0x2724143817f034a 0xe84165836f1486 0x82c0e184d90162 0x13c403e8229014e)))) (q (q (q (w 0x6f42d486930c06 0xd4007807280fb 0x3e00386f3080a 0x115c165844305dd) (w 0x272201ac7c90f7a 0x19d401a80738336 0xefc007822902d2 0x37404681cd00d2)) (q (w 0x117c02581dd01aa 0x1f45568253074a 0x16a434986030676 0x17042ec85d30c5a) (w 0xa3c13e831906c6 0x9c428e85b2801f 0x49452185170db6 0x1e5c3ac84710452))) (q (q (w 0x16a4301800f0f32 0xd52007c6a30d02 0x1a4c04f82cb050e 0x7442c140358b52) (w 0xc2436c8a2f0c46 0x1d8c3af813b0646 0x191c07c8391006a 0x174c31e858d0b52)) (q (w 0x43a034c6a30cb6 0x272401c815b15fa 0x8a429881d306de 0x3c05f80690eb2) (w 0x2d142c685890cd2 0x8c0c885d30d46 0x4bc3e0400f8036 0x41a034c5a90d86)))))))) (q (q (q (q (q (q (q (w 0x174c2c681ad0c46 0x10840c7812280fb 0x21741a38a1a811f 0x12c10881e9040a) (w 0x5d2053c2cb07d2 0x2a940538aad08ea 0x14bc3ac87290ece 0x8c00d8489001e)) (q (w 0x69406d8512814f 0x1d2415e827704e6 0x1a41658a431392 0x16a430187390f82) (w 0x1a611485c10b1e 0x180c0b981470161 0x3a608083a70b52 0x5140a48a130e6d))) (q (q (w 0x3d420480e881eb 0x14bc03480e98ae2 0x8c00780a70912 0x10ac03c814680d3) (w 0x290c22186db04e6 0x494111834f06de 0x1a43c9872d0f36 0x3c05385a90c06)) (q (w 0xc2412340698046 0x1ca40388aa506aa 0x16a432387590ebe 0xd203cc5d30c5a) (w 0x1a8c2c481d30286 0xb2c474804e806b 0x1cb43cd818701b6 0x14c430d8027006a)))) (q (q (q (w 0x2fc2e9858d00f2 0xd6007801b00d2 0x1d9c55281470ec9 0x13e2d48603000e) (w 0x1a61eb818b0841 0x9dc13981a504c1 0xb2c52189c90e92 0x180c39c87c10d86)) (q (w 0x88a03cc2290b52 0x29e2d48603028e 0x1e602780e900f1 0xd3c1b7810b04d1) (w 0x1e4c396879b0446 0x180c02780790f2e 0xd4027c5a90ce2 0x3e00d8023001e))) (q (q (w 0xd60bd81430361 0x1b5203cc05d1559 0x280435a40e989ca 0xe7455283a9096e) (w 0x1eca082c0190eb2 0x1eb4398805d02de 0x1b040d4410f8452 0x1734103819f0da6)) (q (w 0xa401c857d03ae 0x41c0a28193034e 0x191c04c888b0e92 0x16342d486930d0a) (w 0x2ab435185890ba6 0xe8c29285f88053 0x14641c5867d08fe 0x10141e3831b053e))))) (q (q (q (q (w 0x1a042e9862d0806 0xc4436841258d46 0x188c33041298dde 0x177c12d83a30252) (w 0xb0409284090fd2 0x2ab4014810301aa 0x8a4049808d0912 0xa62d486850676)) (q (w 0x6ac0fc81010369 0x2024468882702ba 0x189c2ed849906be 0xb04311867d01ba) (w 0x40602581cd074a 0x170419d85d90052 0x27c24482e10452 0x43c04f80bf0132))) (q (q (w 0x7640db832e8053 0x2ab412e815b0286 0x162401c804101b6 0x1a8c2ae87dd08be) (w 0xa601484890452 0x163c11483110e5d 0x66412440418b82 0x1a2c336851708e6)) (q (w 0x8a439687931346 0x2ab4081c6a30d02 0x26404986db0082 0x106014848901f2) (w 0x15ec2e3810302cd 0x97401380db04fe 0x1042ae87dd0c1a 0x1cb411486a30b12)))) (q (q (q (w 0xa624480290f3a 0x10ac2d983430805 0x1b7c1148041855e 0x47429686aa8207) (w 0x1b4401286cc823b 0x93406540258dc2 0xabc21585b30806 0x2ab2012c11d004a)) (q (w 0xb8411480250202 0xcec2e085d90912 0x24c05f8103017e 0x1a04046809f0132) (w 0x972012c0290d46 0x8a446d80db006a 0x1f7422f8047006b 0x162424480250aba))) (q (q (w 0x10436d40258d46 0x23404f8093017e 0x35c3ca40418452 0xaec16182f50dd6) (w 0xd44a181c50b42 0x9740138a3704e2 0x1042ae87dd11b6 0x1a042c780250452)) (q (w 0x3e435185c10b12 0x25ba012c0290912 0xa60468019000e 0x21c444d84f106a5) (w 0x122401480bf0462 0x16a432388c70d0a 0x643b487590eba 0x48c0b54029804a)))))) (q (q (q (q (q (w 0x1da42d486470052 0x1ca43af87590eba 0x1812014c019004a 0x10341f6811b1372) (w 0x200c3f4862d0816 0x2344b780bf0ba6 0x1c394875f0eb2 0x643ae8029020a)) (q (w 0x142c5944041804a 0x6400380f68197 0xd9c2df89e481af 0xf5c55a8389067e) (w 0x16c4235846d0c56 0x2ab4554810d0212 0x122407c83e901ae 0x414003875f0eb2))) (q (q (w 0x9400c875d0052 0x3a455640d78082 0x20b422f84110d6a 0x10406b80bf0706) (w 0x943ac875d0052 0x232c1c940258032 0x94046809f017e 0xe6430e805c8053)) (q (w 0x102419a855d0072 0xef40c24041939a 0xfc1cc86bf08ea 0x35e2ae83350072) (w 0x3a62ae83ef0fd1 0x10240208aad01ae 0x10601289cd066a 0x3a206bc22901f5)))) (q (q (q (w 0xa406b40f78606 0x114404580f281af 0xcb440488ed0dfa 0x1afc3d9822901aa) (w 0xfc06980f90032 0x942ae87dd0072 0xfe06b8aad0052 0x19bc11a85f30529)) (q (w 0x66c39d8809017a 0x104411488db01b6 0x22407b80bf081e 0x15743ee85890bb2) (w 0x6417086a30b82 0x2ab40148041004a 0xf8201fc03f01ae 0x10624489cd0846))) (q (q (w 0x1cc43d681b51559 0xa52045c09100ba 0x5ec11a85770bda 0x36c0e988090286) (w 0x35c556822911b6 0x24404580f70822 0x11d43938041017e 0x15743ee8039004e)) (q (w 0x14bc35185890052 0x9400c82e1007e 0xe7401c88ae8053 0x209c5ec88d0807f) (w 0x22c1888aac8117 0x374379857b0b8e 0x1d9401f81071156 0x26c077875d127a))))) (q (q (q (q (w 0x1634394848901f2 0x2fc2e085d90ba6 0x1da40128007139a 0x3a201fc0290032) (w 0x21c4045c8b30636 0x273405f803f0eba 0x640148025000e 0x24628582f8807f)) (q (w 0x26e37980d50ea1 0x23642fd84970a05 0x12245ab809b09ca 0x22ac01c80190eba) (w 0x29045c680910de6 0x163407c80ef055e 0xfc21780250ba6 0x26e00c8029000e))) (q (q (w 0x22a048c2af0121 0x1d7404886d50822 0x10bc04d894b0de6 0x2fc2e9858d007e) (w 0x640148007139a 0x6cc5604025804a 0x209c00580208053 0x7ec26381588043)) (q (w 0xfe17e8201040e 0x8a4306808b84e2 0x64035809f01f2 0x246012801f01da) (w 0x1dfa045c08b11b5 0x1a040e4882708e6 0x26e2e085d90d46 0x7740df855705e9)))) (q (q (q (w 0x11cc11b8516817b 0x195c05e88270136 0x17540e9815d0c46 0x1a042ec858f04e2) (w 0x183407e80db0b12 0x8a427786a30b82 0x64035809f0912 0x96012801f01da)) (q (w 0x2ab204dc3670ae5 0x1eca012c0250122 0x56c073400b8016 0x1624306825d04e2) (w 0x2462e0858f0d46 0x1d943b38b011425 0x2243d940d794e2 0x58c3dc868a8113))) (q (q (w 0x8a44ea8b730286 0x16240cd80d701cf 0x2242e085d90d46 0x3a65568019004a) (w 0x2914077c3c71151 0xae415b83570a36 0x1d8c5388381127e 0x1a4c3b3808901a6)) (q (w 0x19a435186810b52 0x3ce00c80250eea 0x1da207bc9bf0735 0x81c25186d5147a) (w 0x1a4452383090b32 0xd5c07b875900e2 0xe0449f8193033a 0x3a402e808914e2))))))) (q (q (q (q (q (q (w 0x1d9c394875f0ec6 0x16a433886470032 0xe401287750cd2 0x163407987dd020e) (w 0x280c3dd40f38ba6 0x227c37280f78902 0x40601280f901fb 0x146c28b83d50799)) (q (w 0x18d408084710207 0x1a0404f80930c46 0x3d411480db0d46 0x137c0cb898a8203) (w 0xd423885170fae 0x40446d825d0b02 0x1a042c481bd01ea 0x8a406d80dd0d46))) (q (q (w 0xf3400186308203 0x146c28b851107aa 0x1f2c39c847104ea 0x1a042c482290202) (w 0x943ba86690d46 0x3a404480db01ba 0x1314420410181e6 0x12bc07541058f9a)) (q (w 0x15fc06081050a3e 0x2fc3dc86e5059a 0x40c23887cb0586 0x6742bb80030c62) (w 0x8a444581a7028a 0x1a042d486850e92 0x23404c80930d46 0x224080861b0fba)))) (q (q (q (w 0x3cc2e9858d01d2 0xd5c3414099804a 0x27c07c808a8183 0x64035801f01da) (w 0x264351858901d2 0x2661b4835c8117 0x3f2074c41b041d 0x188c31a810308e2)) (q (w 0x3e404f80930252 0x36c06a8229004a 0x8a4351868101f6 0x75a079c08901d7) (w 0x16340838039094e 0x82411480f304ae 0x188c20c40f38116 0x1d6434882c11272))) (q (q (w 0x3ee35a87290ebe 0xae44c580990db9 0x63c31386350206 0x3743518681012a) (w 0x197c36e409581b6 0x75c0ec8193002a 0xdfc04a855d0072 0x1bcc18886d501f6)) (q (w 0x1ca43b1820901aa 0x56012801914e2 0xda41a083ed0649 0x1fe455987e907a2) (w 0xe74218898b0dba 0x764216819302b6 0x267c01c869103ae 0x196c00a87dd020e))))) (q (q (q (q (w 0x1ad42e986a30b1a 0x3cc3b1875f14e2 0x82404480250032 0x129c4db40158116) (w 0x95c2c681070072 0x256104822901d6 0x2665078a5d0195 0xe44e58213136d)) (q (w 0x163404c86f31156 0x6404a87630ba6 0x10b204ac209004a 0x5204cc3bd00b6) (w 0x56044808b012a 0x1a8c2c4819b01cd 0x2ab401285c10bb2 0x8941668808812b))) (q (q (w 0xafc2cc80a48197 0x189c1ae845f0dc6 0x1d7c06e80db0c46 0xda42d486470e52) (w 0x640cd87631316 0x159c3ac40a5804a 0x136405283a50e9e 0x66c538898b0dba)) (q (w 0x9404a8763155a 0x22c04480150032 0x64087875c802b 0x8240484015802a) (w 0x7c076809f0116 0x25400c801500d6 0x5403582290112 0xbc4a340158032)))) (q (q (q (w 0x1652012c047020e 0x2c22023c04d0af6 0x16e02d82070cee 0x11e013807b008d) (w 0x16040fc802f0fc9 0x246c2dc814b0bba 0x5e412a863f0356 0x1ec023882911a2)) (q (w 0x163c2ec837f05c2 0x1943ba86690b82 0x66c00a870b0e36 0x9c405e4047955a) (w 0x1ee2e0858f0c1a 0x176441488d10452 0x22e55680150b82 0x5742dc85950099))) (q (q (w 0x17ac31f825d059e 0x8a42c7819b1236 0x1c6c2e0808b004e 0x2ab400a8a4b0e16) (w 0x11c1bf806501a6 0x292c00a872100b6 0x2884493404781a6 0x22402389d4809b)) (q (w 0x2ab2023c05b155a 0x73c535405b80b6 0x2004352820915ba 0x1a8c32d8803073a) (w 0x22e00a871f155a 0x11042a788d3087d 0x145c28d83c70116 0x1a8c340871f08e2)))))) (q (q (q (q (q (w 0x22e00a87750cd2 0x17fc376821b0d9d 0x24639288cd13d2 0x1d3404ac1dd0901) (w 0x28844008927134e 0x19c4556808b0122 0x22438c85a90d0a 0x2cfa045c0150452)) (q (w 0x29638f89ad08e2 0x1ec2aa889b0145 0xbc41488d109aa 0x167c2d380df007a) (w 0x235c2ff814b0106 0x213c39288cd16e2 0x1a142f585d90ba6 0x19a435186810b52))) (q (q (w 0x6f4385871b0eea 0xb3c16880cb0336 0x17042c782290c7e 0x1340aa403d802a) (w 0x18fc052803d1442 0x17042c782290116 0x1a8c34085a90ce2 0x1abc38c87750cd2)) (q (w 0xf60698089002a 0x213c2ef889b00a1 0x11c01e40518ba6 0x7ec5508090807b) (w 0x2ab416182fb05f2 0x16a434289d50e92 0x5438c8089007a 0x44c1db82f8807b)))) (q (q (q (w 0x275431f80d30586 0x163c2f580478452 0x2ab4044807b8b82 0x44a01ec03d087a) (w 0x9c404682f900de 0x1be114865904ba 0x77408a847705f5 0x176446888130072)) (q (w 0x35a045c19b0b82 0x2ab4045815b1016 0x543878089087a 0x26c459240918032) (w 0xd74017802b1242 0x135c2dd84e10c4a 0x29c4065898b04ea 0x17042ec87290ebe))) (q (q (w 0x643b187750cd2 0x2c041bf876302be 0x1c3c21e8aad0116 0x20e2015c019002a) (w 0x273405f83b9073a 0xac51080070ed2 0x2242e98091109e 0xf400a870f0eba)) (q (w 0x92c4e0402b8032 0x102c1d38a4d0646 0x2954374403d881a 0x280c1758a568123) (w 0x17fc37686cf0bca 0x1a1439288cd13d2 0x15c3a140a38b52 0x3562fe86ec817b))))) (q (q (q (q (w 0x562073c94d07e1 0x23cc25b874b155e 0x148c26f858481d7 0x145c1eb89510c0a) (w 0x128c07484ab1386 0x8a44498571149a 0x1c5438f87230e4a 0x174c427871b0e16)) (q (w 0x1a0432d85a90ce2 0x3a63ba86690d46 0x3ce3cb87ff0f39 0xff407dc0471559) (w 0x3f62e0858f0bd6 0x40600a808901d2 0x1e9443c8b691785 0x3cc2b883a7081e))) (q (q (w 0x2fc0dd8229101e 0x174c427862d0202 0x22407486a30d02 0x1302074c02b002a) (w 0xf1c4b380bf081a 0x10241f189c30a36 0x8a42b88a4d1126 0x1c2c38a871f0e46)) (q (w 0x1a042e9884f0e36 0x3ce3ba86690d46 0xac044801501fa 0x149c0ce851281fb) (w 0x146c1e5897b04ea 0x1bc23881610a2e 0x1e5c3c9872d0452 0x1a8c34085c10bd6)))) (q (q (q (w 0x40605f87750cd2 0x77401c88790305 0x9c406982fd022a 0x10343ab88db0222) (w 0xe9c1258a4d07ae 0x174c427862d0ae2 0x16a433885c10bd6 0x2e0c5b680908207)) (q (w 0xe440238aad0206 0x3cc07e80bf0202 0x22400a80e90a5e 0x163c2f585d30c7a) (w 0xac351865b0b82 0x22545938aac81d3 0x19a404487b500ba 0x68a074c0e90eea))) (q (q (w 0x1c8c2b8840912da 0x63426440f38e2a 0x1bc556815b0936 0x163c2f58475008e) (w 0x5407980fd8b82 0x3ce015808901d2 0x2fc07380fd0111 0x3a401580f3002a)) (q (w 0x1d3404a8afe81cf 0x2ea204ac089002a 0xbe40ee8aa102a6 0x2ab431f82c305f6) (w 0x17042c78089012a 0x1c54391894d0452 0x273c3cd4095802a 0xe2c01c88d881e7))))))))) (q (q (q (q (q (q (q (q (w 0x128418d8a6501e6 0x56c24d849f017a 0x224023806f155a 0x17ac2e9862d08ea) (w 0x39c04a85c10b1e 0x3ea04ac0e90056 0x163c04a871900ba 0x22400a85c10bd6)) (q (w 0x54051871880bb 0x28e1048a6c812b 0x824051802905f5 0x11c0378aad02b6) (w 0x163c2f58089012a 0x118455040298b82 0x25610482fd05f6 0x25455680a50c7d))) (q (q (w 0xbea04ac0150452 0x824051892d0602 0x23cc04a80fb0147 0x163c34086690052) (w 0x170435187750bd6 0x3ac01440958112 0x2022014c05d012a 0x1a8c3408229014a)) (q (w 0x1c3202ec7750cd2 0x3842858113055a 0x1c40ee82fd05f6 0x1d743b3875915fe) (w 0x1c3c3ae823b0032 0xa40158089002a 0x283c35a40958032 0x24ec3f482710752)))) (q (q (q (w 0x1bcc07081130e1a 0x29600c876913d2 0x157c1158b1511d5 0x9d41f1808b0196) (w 0x28c3b18a71155a 0x643af88f301d6 0x1dd433486a30d02 0x1d643ae8095014a)) (q (w 0xa404480150e1e 0x1d1a014c0190056 0x22e26d802b8896 0xb442b28a290ab5) (w 0x2562d486930896 0x29ac0c981511315 0x8a455685170412 0x163c38f805d1126))) (q (q (w 0x29635186810b82 0x8a446d808d0531 0x196c2e085eb1126 0x1ba05ec6a30d02) (w 0x163c2f58047120a 0x105437340478b82 0x295455640e78fa2 0x2e12023c04701d3)) (q (w 0x146c247835908fe 0x203c49f83e30a2e 0x19a4340822908e2 0x1a8c32d83910eea) (w 0x174c31e832301ce 0x3ae1038aac81cf 0x3ce38180f71559 0x2ab207bc1010f31))))) (q (q (q (q (w 0x76455640fb82e2 0x4061048aac81fb 0x2ab202bc0571559 0x2404556406380c6) (w 0x4164eb8aac8207 0x2ab2083cad11559 0x6f43504109907e 0x43e2c88aac821b)) (q (w 0x2ab2088c4551559 0x25c4556411b9652 0x48e5358aac823b 0x2ab2092cb471559) (w 0x2ddc55641298f56 0x4be21e8aac825b 0x2ab2029c0531559 0x80c556413b973a))) (q (q (w 0x5461e28aac8293 0x2ab20a9c9851559 0x120c556415592ca 0x57e0fe8aac82bb) (w 0x2ab2018c1bd0061 0x264556416789ba 0x2460488aac8133 0x2ab2022c0451559)) (q (w 0x874556403f807e 0x28e0518aac82df 0x3b20b8c92f1559 0x2e8c01f40ed803e) (w 0x1c8c25184e904e2 0x196c390871f0e32 0x1c9401480ed0d46 0x2943904173802a)))) (q (q (q (w 0x1d2052c173002a 0x245401f40098012 0xa4390805d00b6 0x2eb202dc015014a) (w 0x1b3c157803f1256 0x29402d881f16da 0x170435185d90c76 0x5438c871f0e42)) (q (w 0xac202dc02901da 0x173c4968103008e 0x17600c80eb00ae 0x3dc02380e709fd) (w 0x1740978079003e 0x11e01480ed00b6 0x404051815d0299 0x57a023c05b008e))) (q (q (w 0x45c46081b30022 0x15c08d85cf01c2 0x160c10a4011824a 0xf541e5809106b2) (w 0x123c5b6838708fe 0xc8c1f185170a36 0x1a0432d863b08e2 0x18b43ba86690d46)) (q (w 0x3ca02ec2290ba6 0x1d63e584ff0116 0x196c07b839100b9 0x299403a812f0d46) (w 0x16a405186930022 0x3b400f804702e2 0x16c09780790112 0x1ec02d40118052)))))) (q (q (q (q (q (w 0x24ea008c0890022 0x442023c0ed081e 0xabc55082a105b6 0xfc13880470e4a) (w 0xfe01480150e32 0x1bc0ad88bd00d9 0xfc2e085eb08ea 0x9c413403f8022)) (q (w 0x168c17a80df03ba 0x24ec2dd83cb04e2 0x233406583fb11ae 0x16a4349871b0e16) (w 0x1a8c34085c10bb2 0x39440482c30e4a 0x8a44ea880916e2 0x103c2e085eb0112))) (q (q (w 0x16e07687190e4a 0x17647580e51011 0xa400a805b007d 0x13401580d480b7) (w 0x55c00a85a90d26 0x134543846f13b6 0x16a433880890e32 0x5401f87750cd2)) (q (w 0x1ec008805b0052 0xa2008c03f0112 0x4600c801100d6 0x206411381450ca9) (w 0x11e428b401582c6 0x50c130401988fe 0x23f2014c1d30c36 0xf1c24985c30942)))) (q (q (q (w 0x23420284030636 0x196c2e085eb04ba 0x285c391402b8d46 0xae215802a807f) (w 0x2c8411382bd0aed 0x8d413b8014809b 0x17ac2ec87e30de2 0x32404c40158b82)) (q (w 0x10340bd80d080b7 0x74c4cc80f108c6 0x1dc4388809f0c66 0x1a4c0a780bb01da) (w 0x642e085eb0b52 0x1be11486a30d02 0x27406f80030b49 0x163c30687f7057a))) (q (q (w 0x4bc38840758b82 0x1c64207820c80f3 0x83438c407b8e4a 0x5e40a182448113) (w 0x1bc432c82c7058a 0x642e085eb0bc6 0x22e11486a30d02 0x222c17381c50d0d)) (q (w 0x50c08980d30fee 0x23404e86590032 0x1a8c30685eb0d02 0x24611480ed0b82) (w 0x17ac2c7867b0c01 0x170404cc2cb0c16 0x205c0128168813b 0x28e2e9862d0b82))))) (q (q (q (q (w 0x3fc20484a30179 0xd3403d80890e46 0x4401187250e3e 0xeec1ff407b849e) (w 0x18419b812d0026 0x19e40e5401380f6 0x249c1a7852704ea 0x1c7c38c8893159a)) (q (w 0x149c0bd857e80c3 0x186c0e989990cfa 0x1de448f88c504ea 0x205c127872b00f2) (w 0x1dd433485c10bd6 0x1a8c34082290032 0x1ae4238827480f3 0x14c430d80dd006a))) (q (q (w 0x17042f58817013e 0x8a400c87750cd2 0x184044c6a30d02 0x19c430180f50216) (w 0x643ba86690b52 0x2c435186810452 0x2724159808880c3 0x18439c872306de)) (q (w 0x16a430180790162 0x3fc11485c10bd6 0x4e12780110026 0x136c05182511499) (w 0x1dec3b687110ef2 0x191c39587770ee2 0x2baa030c5a90ce2 0x1f428d835907a6)))) (q (q (q (w 0x1e4444a86a70ad2 0x21439889110f6a 0x1dd4334824f009e 0x1a8c34082290032) (w 0xc242528068809f 0x2d641a785710216 0x1c64391870b0e2a 0x180c1f4804f0e3e)) (q (w 0x14bc2d486710c8e 0x8a400c806100f6 0x13e00886a30d02 0x1cc43da836b0f21) (w 0x64008800f013e 0x1a635186810452 0x25342b88409014d 0x1a438c87230e2a))) (q (q (w 0x184058804f01fe 0x4400982290032 0x1ec3518681049e 0x21dc06e80868027) (w 0x26640a1817b0a22 0x17042f5809f03a6 0x1a04114801901da 0xba403a404f8d46)) (q (w 0x1c8c38582cb089e 0x9d4293804f0e22 0x145c3ba86690a3e 0x11c428d83cb0032) (w 0x3b411486a30d02 0x97c0a780e30176 0x4400988e700ee 0x34c07080368027))))))) (q (q (q (q (q (q (w 0x7bc17f40378022 0xdc4f5811480c3 0x752009c01300d3 0xb743a440798596) (w 0x163c2d4860303fe 0x144a03dc2290b82 0x1fe424783cb02fa 0x9d41f1851b0a4e)) (q (w 0x1de448f88c50786 0x93c39587770eda 0x643ba86690cb6 0x1f635186810452) (w 0x1e643e4837b0d8d 0x2eb427a8a86810b 0x1dec3bc891f137a 0x1962043c24f0eee))) (q (q (w 0x20240b18bad05c6 0x4404340898452 0x1a8c32d85c10bb2 0x21e00987750cd2) (w 0x21c0098a170f9d 0x29611480728147 0xb2c0b1804d01d9 0x1cdc3e480a30132)) (q (w 0x21c1148019014a 0x17ac2c786810026 0x4e2e086a30bb2 0x10420480c504dd) (w 0x37401a404d939a 0xd3201ac09f0c36 0x4401988dd01d2 0xce244808b049e)))) (q (q (q (w 0x1ba406289350d55 0x139c02084090cfe 0x1982020c331139a 0x940b48087868e) (w 0x1db44a8879f149a 0x19c43238771009a 0x18b42e088170b52 0xcc43bd872b0ba6)) (q (w 0x136c011803501fe 0x443bd87790e22 0x4c2448475049e 0x642e085eb102e) (w 0x13635186810452 0xdac0f782bd0551 0x1ed43c8844f0596 0x163c008800f0e62))) (q (q (w 0x1a0411480190b82 0x1843cf409f8d46 0x1c8c38a836f16b2 0x122404f87190e16) (w 0x16a433886470026 0x18613b827304f6 0x1564196851d132d 0x1c8c16584db018a)) (q (w 0x3fc01a80790d9e 0x93c00880610082 0x1a4c323860308ea 0x17042f588170b52) (w 0x22c13c82710162 0x4c02680330912 0xd40aa8012806b 0x56c52f806e806b))))) (q (q (q (q (w 0x1c4401181d30a5e 0x3b423a80110e56 0x1d2020c5c10bd6 0x149c22782e91332) (w 0x17042f580ed0df6 0x38c35186810032 0x27240a282cb04be 0x2c02084a90452)) (q (w 0xd601a80130022 0x11d401b88bd0229 0x1c42009c0350026 0x1cac3b98779036a) (w 0x1f3a01ac0130022 0x51408f40378d16 0x6450b80368083 0xd40208229007e))) (q (q (w 0x1a8c34085c10bb2 0xecc5a540378026 0xb6201fc77b0d6e 0x90c184879f03ca) (w 0x264407f8a4b0eda 0x191c1278771007e 0x6401b85a90ce2 0x32c39586a30d02)) (q (w 0x8a440482cf01a6 0x443bc89d50ef6 0x3bc46b40378026 0x1061ab80d30996) (w 0x8a400c82230f9d 0xdc38e86a30d02 0x4c2e0858f0452 0x2db42db8140806f)))) (q (q (q (w 0x12f40c085430296 0x2e1c5278aff06b2 0x1dcc39580ed0eda 0xfc032877b09b6) (w 0x19c4323803f1496 0x3e42e9863d0b52 0xb3c26a80410ee2 0x17406584db01a6)) (q (w 0x8a40cd89d51012 0x443bd8779006a 0x1a8c34085a90d26 0xdc00987750cd2) (w 0xdc039800a806b 0x4e1148013006a 0x45c046813d00d9 0x3a43ea403593d6))) (q (q (w 0xfe031806c806f 0x1641de800910d1 0x8a417288088013 0xb8c15e40418122) (w 0x3fc11380150aee 0x1cdc3738b210056 0x176412781630112 0x642e0858f0bd6)) (q (w 0x9c435186810452 0x56c01f401584f2 0x147c1bb402b8cb2 0xb2c03d403f8efa) (w 0x8c114803f009b 0xec01640598022 0x1b5a016c5c1102e 0x23404980ff1716)))))) (q (q (q (q (q (w 0x8a412788db1332 0x1f7406d83cc8077 0xa40a580930c2a 0xf1c01d849110ee) (w 0x149429382750a36 0xddc3bb891f0e22 0x17ac40b872b0ef2 0x1dd4334865b0b82)) (q (w 0x1a0411480190a5e 0x64c09140298d46 0xdbc4e481dd0077 0xa6114802900bb) (w 0x58403f83e30a25 0xac32c88db0eda 0x443bc82750e56 0xaf404185808057))) (q (q (w 0x1cac114824f0e6a 0xdb420c40618022 0x1842a985df08d6 0x124443b814b0b0a) (w 0x149c13a851b0056 0x1dc41bb8777123e 0x16a4323872b0ef2 0x196c2e0858f0bd6)) (q (w 0x6429787750cd2 0xa435186810452 0x8a402e801100b2 0x20242a88a868053) (w 0x19a43bc8377123e 0x262015c2290eea 0xac05287c9002a 0x442e080590052)))) (q (q (q (w 0x1f5c2d380de802b 0x13c03a87f90e92 0xe441f183230596 0x1f428f85270796) (w 0x9d428b851b052e 0x11c4071816f0176 0x1dc12f882b029e 0x7c009801100d2)) (q (w 0x196c00a800b01da 0x1dd433486a30d02 0x294015401f8452 0x540058011003e) (w 0xd407488dc802b 0xea409286b6803f 0x4bc1fc876d01c2 0x191c3b8813f1136))) (q (q (w 0x1c42014c77d0b52 0x44011801502aa 0xce00a80330057 0x27f429c83450edd) (w 0x19940b5876d0556 0x147c5b883fb0b0a 0x122400984f10452 0x1a4c3428647002a)) (q (w 0x1dcc39585eb0b52 0x17042c7819b1236 0x1cf43be87710022 0x93c00885a90c06) (w 0x8c02640338066 0x1c62019c0330022 0x93c1a68725008e 0x7c01980110046))))) (q (q (q (q (w 0x7e2e085eb0056 0x5042aa80671591 0x9c2db84d50042 0xfec44c814b005e) (w 0x20c4048b710a2e 0x147c46b89e907ce 0x1a4c01189d50452 0x1a042f585d90b52)) (q (w 0x1cac3ba86690d46 0x1de40cd891b0ee6 0x103c2e0858f003e 0x3b4008877d0ee2) (w 0x9ec04e40278066 0x1c92015c027003e 0x8c005802b0082 0x9c00f80330022))) (q (q (w 0x5451080128017 0x4e4373400b8016 0x1fec38740138d8e 0x5600880230016) (w 0x1ad418d82390209 0x29c40fa84a3091e 0x1d743b487630eca 0x443aa875f0ece)) (q (w 0x1a8c32d85a90016 0x1fec00a87750cd2 0x5423a8152802b 0x51c10b86fa802b) (w 0x180c165836f069e 0x1d7c39487650b52 0x1d54003875d0ece 0x33400a800b0022)))) (q (q (q (w 0x5c0354015802a 0x5600a800b002f 0xd2a00fc9eb00d9 0x8941c7402788ea) (w 0x135c15d84e106ba 0x77401d82751316 0x19a450882cb02fe 0xb430180c30b1e)) (q (w 0x29c42d485c10eea 0x1d943af87290eaa 0x1ad4008800b0ec6 0x2c00a837f00b6) (w 0x54097870e802b 0x1fec23a81530016 0x1d9a00ac00b002e 0x2c3aa806b142e))) (q (q (w 0xfaa015c0150022 0x128c46a402d8022 0x1c94388871f03d2 0x20342d486710e46) (w 0x4401180150056 0xe7406089688067 0x1c6405c80bf127a 0x2c38787250e3e)) (q (w 0x8c00a87210336 0x15401840358022 0x17042ec80350072 0xc60088023002a) (w 0x1b541fa80ab01fd 0xe741cc86a90636 0x16a43b4870d13fa 0xd604685d30c7a)))))))) (q (q (q (w 0xee4b48b110add 0x20dc19b84390801 0x24f43f480ff0812 0x23bc02f8769006a) (w 0xef435a81e71026 0x2c043b2803b073a 0x1d543ba866911ea 0xcc00a800b0022)) (q (w 0x79c0e440338062 0xc201acba50d96 0x2c00b8033101a 0x1764162812a802f) (w 0x7a42e08a510e2e 0xa041ab881a8063 0xce0cd833510b2 0x169c05a800101bd))) (q (q (w 0x269404085850b3e 0x25dc49081df03c6 0xdbc09889c90aca 0xe7401980bf0596) (w 0x213c30185d90cd2 0x1dd402889fd0c7a 0x1c2c2e985a90b82 0x1c44390819b0e36)) (w 0x5c155800b002a 0x1c6400880230e4a 0xc0110046 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136353334673440),(1,220454363217930),(3,14564114486),(4,1085481321462227089),(5,55),(7,7600923302827466686495),(8,193),(9,684626315311587361),(10,1695790),(11,16644882639),(12,24831107122),(13,7600923350106466680863),(15,11141373998),(16,1360113478899343374),(17,16644571167),(18,827030388608137522873677111307),(19,1117024664486862894),(20,74960485081951487102664736),(21,16107823286),(22,4295352363),(24,2292164855206196785797651646136352),(26,91283049614549384029397006),(27,72541415890073113474744353),(30,500954136914040568625366293155679532867616),(31,1117019164310503474),(33,11142189240628413808657),(34,616566985867966611231286345760),(41,9731956782),(43,87420906364974),(53,12214255649),(56,1080977172481114166),(59,1035933478015516705),(66,69520835334980021743443982),(67,15053016097089959731289),(71,4560665745252789777623767220060168301769383946),(74,1121497468794830877),(75,130303940411438),(77,247616118444879420900675641354),(87,792727004046802990),(95,1753174),(99,247613398103517349159771635746),(100,132503030603822),(101,7181082671),(102,16711803063),(103,594276206220710150237466394638),(107,1080990366620368943),(116,10671562798),(118,704545),(125,12282290222),(126,96768164479022),(131,87421241925678),(132,1044962122311065646),(134,62266763971481635616194582),(135,1499182),(142,127005405356078),(144,72844274430684240670031904),(145,11812552750),(147,101709188136992),(148,968361341327908910),(154,8892371088854266134561),(155,69823067006094941238853663),(157,6494033123003228889134),(163,792356888744416792031225454624),(164,6641625090540632915998),(167,105563720712225),(168,12282175534),(172,12081004712),(178,88860217178770492046557223),(179,132502292406318),(181,123323420653510604347793440),(182,1121528813869080608),(196,105563317993505),(202,2089335806503677274189877647507487),(215,1116998272919207993),(220,53882311598165),(227,224853550710794),(237,267919560966108545567803073300190202463849940630372383),(240,255045873156969795446852870154),(245,508963937799495697),(250,124523824041332731275378705),(271,9150512881256066572303),(280,9150666042132076609590),(281,8855148782952561377310),(286,123314898163171308555829320),(287,12282224785),(288,1080981568514555993),(293,1657386792058101839),(303,105563720744993),(305,1080969473349263407),(306,100617260703897),(314,199018786078765),(328,12886179901),(329,34155733464320174276730894),(331,927847086958428193),(333,1121515066753458342),(334,8892267458776856535072),(339,927847081589350431),(341,1040445321497026649),(352,436892599731879950),(361,8295785334684867015603541810364448),(362,1035933472109625382),(387,113652235457531251960594505),(390,479134189942218013732409561801003679088665),(391,4549831154690189338890342634581731446555336714),(395,1080969470128021536),(403,4026875930),(412,6752323568832181616776),(423,508960090381361184),(439,4362469408),(441,36574175444396339576037408),(456,1612415116274950179),(459,175934276116528),(466,355810211233259546),(469,6774938895399978805198602399047727),(480,5030631862444790136849077864095777),(481,8486466157489234174016),(492,14429904942),(497,1630361895557521419),(508,864776896872423488),(546,15052993577442286829597),(550,1035911484024758359),(556,105563586428961),(570,227),(582,10671595670),(584,1612345298024603689),(604,15975596522643776733231),(616,100615985537177),(635,7083910055710064762911),(646,1085481871217631337),(670,1693419987324829752),(671,463918595677175822),(672,11806780985167745253406),(676,1121530463204606041),(685,208914994659388),(688,424),(690,53332219789341),(696,508960090113040416),(700,10671595662),(706,15089887040847405711394),(710,3514655),(711,3547451),(724,413),(730,66527433523256),(736,432),(741,3350823),(745,428),(748,3547439),(751,53332488683552),(753,35738154893344),(755,62129386946608),(759,1824012830304206920),(773,3547457),(776,127005874454574),(785,224852409835547),(789,3481935),(790,3514703),(791,114859759901112006355722272),(798,3514711),(800,299613227610234533879222730786),(804,34156102444244794721402912),(805,1824012831176761416),(807,1441187618644819997),(813,3449191),(814,3481959),(816,1837523630058872904),(820,3416427),(821,3481963),(825,118761685475478),(828,13577312604388663763017),(832,3449203),(838,136903627563161),(839,34156139261156903793066016),(849,420),(857,100615985504398),(876,15052993577442018517068),(890,9150296677684942733342),(891,30225543778783187941187601),(893,63779258589244),(902,74960116147105199498666038),(907,508942495779250208),(930,114905475416096),(954,416),(967,136903694680247),(1002,8855121781696299016225),(1007,1117019159009239136),(1009,35738154827808),(1012,53332220182560),(1020,58830784872486),(1025,53332488618016),(1027,100615380738099),(1028,58827899027503),(1030,13893034143),(1039,8486430102296889712670),(1045,105563720646689),(1048,968374535870169230),(1063,3514721),(1072,292764765259038737),(1081,3416445),(1084,12322888959833724805134),(1085,1072111387911702669827462397966),(1097,86868331618334),(1098,15435849824),(1099,463919145969901590),(1102,2007219),(1106,14429905055),(1107,3481969),(1110,12282151055),(1117,208915330203708),(1121,911198830800867222780734087185),(1123,12987052816778052313120),(1130,13577884589029197217822),(1139,105563720335393),(1158,6774919088359350094986369808326673),(1167,126456722907200),(1169,1892457),(1170,136903694032953),(1171,131951999426590),(1182,544988887064903712),(1185,927828394320977935),(1190,8855364983771751915550),(1191,940945655496914586780666634288),(1196,4362534944),(1211,1441218405574549536),(1214,9150296712868308394014),(1221,59380809392170),(1229,1035913680900112412),(1232,827009236169709322316370542671),(1234,122105197422654854925770786),(1249,1630361895557636173),(1278,544988887132012576),(1282,12282282134),(1283,544988887400448032),(1291,62126769430560),(1296,16712081639),(1298,1302685),(1299,15503646879),(1313,175926222979104),(1316,6494033123002691993736),(1318,12987016787981905813536),(1320,508942496047685664),(1321,7600923336362504347663),(1330,131955220938833),(1335,9150512881256066981969),(1336,126456051818550),(1345,8892141388778314014750),(1347,1630362445917470767),(1350,136349643120727),(1351,136353804386393),(1354,7896134288640320413774),(1358,101167352152230),(1362,8855364996965891448886),(1375,12618036865563303231567),(1383,828762948831068310),(1396,35737282256913),(1407,508965588275159088),(1408,100059182391339),(1423,1085497266461343889),(1433,101167352037529),(1434,136904701304985),(1442,3408064),(1454,3506368),(1473,8855473096552094556231),(1475,8855365002463449587776),(1478,1121528813870317752),(1483,13208332681419566997542),(1484,66528037658684),(1506,927827291655610446)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2394478 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x150416585330df5 0x1c9439181e911aa 0x16a433886030e22 0x4401180150e42) (w 0xcc09a80008067 0xa72000c011002e 0xc43f48767073a 0x1ca400887550912)) (q (w 0x1da400b82ab0ebe 0x1d7458080150016 0x5a019c0150016 0x5e0198001144e) (w 0x5c019c80d00d5 0x2c7a000c00b0002 0x1bdc35a836f03ba 0x1d7c394898b09b2))) (q (q (w 0x443aa876300d6 0x2c3b280151602 0x1c3c01580011442 0x33400040178016) (w 0x2c06b4017802e 0xae00080cd002a 0x1d7c3b38b010061 0x2c00887550e52)) (q (w 0x33400a802b0912 0x2435a402b8002 0x1d541b781dd03ce 0x5c00a800b0022) (w 0xcc00080cd0056 0x1d72000c00b002e 0x1d543878009801e 0x3e000800b0022)))) (q (q (q (w 0x102418d8405017d 0x15c427b8293011a 0x294c3b68711021a 0x198200ac0010022) (w 0x136c33c81db011e 0x196c4e183d7004a 0x1634316863d0cd2 0x19c45a286a31006)) (q (w 0x16a42e987e90c8e 0x1cac3088777123e 0x1de43b6877b0ee6 0x8c2978001170e) (w 0x2e1c00a80110e22 0x3c008877b0ee2 0xb4c04340158002 0x1c6c38585710466))) (q (q (w 0x1a3c39181f3074e 0x1c8449382cb0c92 0x1c8c38c8715074e 0x4400080150036) (w 0xf643aa400f801e 0x59200ac0110016 0x1b6416a848f0b96 0x270c00a80bf0786)) (q (w 0x196c3348779123e 0x1a8c3ba85711006 0x1d545c386110eee 0x443b9877b0eda) (w 0x1b5200ac0010016 0x7d420f86b50252 0x1da411885a900e2 0x3c000800b0ece))))) (q (q (q (q (w 0x3ec00f4017802a 0x5e0078017003f 0x5c2d48603028d 0x45528765000e) (w 0x5e00580150ece 0x9654a84d11789 0x9401e80e90899 0x19c432387e91006)) (q (w 0xae2e9862d0b52 0xd3c02b85791789 0x3c00083a714ca 0xce1ec80168063) (w 0x43f480251005 0xee0548106804b 0x3c00a80310049 0xb4a012c033002e))) (q (q (w 0xac57f866103e6 0x15c4526824b081a 0x196c01283a70722 0x16a435186470ce2) (w 0x401980bf144e 0x5600b8015001e 0x2340548241112d 0x1f3c3fc815b140a)) (q (w 0x43cd87cb1706 0x5c00a83d9017e 0x3c00b8a27001e 0x2c1ec875c802b) (w 0x1b7c146853c802f 0x1f7c35f803b151a 0x1d7401387b71186 0x1e4400887710016)))) (q (q (q (w 0x2fc2d486850ce2 0x400787b5002e 0x13e40a34025802a 0x23444b840906de) (w 0x1fe4247815b140a 0x1dc43d88323112a 0x180c00087910022 0x1d74351865b0b52)) (q (w 0x9451387b30016 0x1d743da8017017e 0x56007800b002a 0x7a438b89250bcd) (w 0x2a941b98769000e 0x443aa8001002a 0x20c200bc00b0ece 0x15c401c84090ce6))) (q (q (w 0x3c05b876d019e 0x960008011002e 0x20c400880e10521 0x7a4528887b0072) (w 0x2dc00a85c1004a 0xfe2012c00f002e 0x104436b80a9091a 0x1db45c385711006)) (q (w 0x3c00b80010022 0x52012c025017e 0x5a012c025142e 0x1b22015c00f114a) (w 0x2d74316890d047e 0x289c00080bf0022 0x3c00b80150056 0x4400a8317004a)))))) (q (q (q (q (q (w 0x8fc0f586b6801f 0x1db43bb877d0946 0x5600080110ef6 0x3ec09d81a1015d) (w 0x7419c80530292 0xf04005806b015a 0x53c12f882b129a 0x4388800f0e32)) (q (w 0x1aa00bc0110046 0x96007800b004e 0x150449382cb129d 0x21cc301802503d2) (w 0x15843ba85a9114e 0x4401187110e4a 0x11d40844017802e 0x3c11f806a804b))) (q (q (w 0x1aa013c0170016 0x56007800b002a 0x2c007801f00d5 0xe4042402b802e) (w 0xc605486b30972 0xc400982cb1731 0x15842e0862b0756 0x4005806b01da)) (q (w 0x540088263001e 0x289c00b80270056 0x3c005806b002e 0x8c11f87228027) (w 0x2c007806b0022 0x2b3c3018396802b 0x3400283390b52 0x2a435981330e0e)))) (q (q (q (w 0xdc3ea86c904c6 0x8c391877b002a 0x2c007806b0022 0x152444b40058026) (w 0x99c250808d113a 0x11c40ad848f04da 0x53c15288e70ff2 0x158432e82970646)) (q (w 0x4076801100ee 0x2c007806b000a 0x2c035814f166a 0x160028011001e) (w 0x7413583390459 0x2c0358177015a 0x2a445686b2801b 0x1ac008823f0312))) (q (q (w 0x3c00280138016 0x3e07d8166800b 0x9940ac88ad1491 0xce411680051506) (w 0x2c387801d015a 0x22ec32589a4802b 0x5e1b789770596 0x5600880230029)) (q (w 0x5e34988c7002d 0x8c388897d12b1 0x1c3a00ac0150022 0x44011800b02a2) (w 0x744be8a42803b 0x8c38885a90c06 0x105c063401d8022 0xa1414582c70836))))) (q (q (q (q (w 0x218416087e30dea 0x79c38d870b0e4a 0x250c38a87190752 0x8c38880010d5e) (w 0x5600a801d0022 0x281c2ef839f0479 0x161438c88c7088a 0x213c142828b03be)) (q (w 0x1c945ae85e30fc6 0x1c44164871b0e16 0x400880230e2a 0x7400880230dda) (w 0x3c4154015802a 0x44011870f000a 0x53a007c0150016 0xbc193401d8022))) (q (q (w 0x1240e4853f05ce 0x2842ce80030332 0x18f42ec8abf00fe 0x445ae85c1112e) (w 0x1c6420780ed0016 0x1c54388870b0e4a 0x3c00a80ed0002 0x2ec00880230e3e)) (q (w 0xe0088015029e 0x1c9420789230b69 0x32007c0110046 0x97c076800f04e2) (w 0x44011882b0e32 0x540a78003002a 0xa6c54e40038022 0x152c250849302b6)))) (q (q (q (w 0x158432e81950812 0xa9434680bf0786 0x1db43aa87710eee 0x2c008872b0ee6) (w 0x6c004400d8002 0x26000800b0022 0x1d52006c003001a 0x240058011021e)) (q (w 0x374311830e801f 0x4341d282c1109e 0x1db43b9872b16ba 0x1b5c0008a530ee2) (w 0x3c004800d0022 0x9d4248830c801b 0x1c2c39088931486 0x16a432386030e36))) (q (q (w 0x2d1433485610cba 0x438a80110e22 0x1c3c34686cf0e3e 0x1c6400680030016) (w 0x25c283400f801a 0x1fe4247815b0942 0xdbc0ee87211126 0x158432e80110e22)) (q (w 0xf8c0f04015800a 0x224c06588090ff2 0xb2c1b781df0e42 0x2d1433487110e36) (w 0x1c5440f80150022 0x3c05f871f0002 0x18443aa400d801a 0x1d52007c00b0022))))))) (q (q (q (q (q (w 0x44000800b026e 0x112004c009001a 0x9400780050016 0x1200ac005096e) (w 0x1c44001800d02da 0x72004c0090022 0x24005806b02a2 0x774286848e801b)) (q (w 0x239c0108471150e 0x21e41ce8011000a 0x2d7431680770646 0x158432e8b450cd2) (w 0x12c07685c10bb2 0x340088009054e 0x56c599400d8002 0x7415288e70ff2))) (q (q (w 0xc005806b0022 0x3b4006881f0e3e 0xa004c0010012 0xe00280091442) (w 0x6bc36a841f0241 0x2c008875d0ed2 0x3ec07e4009800a 0xc00280570192)) (q (w 0xc07480c90012 0x19cc4d04009800a 0x24f44fe80bf0e1a 0x1ad42b083a90c56) (w 0x1d743ac8769000e 0x29ba006c0010016 0x1fa4014839d053a 0x1400880e9151e)))) (q (q (q (w 0x341ec80bf0002 0x6e4320848e8037 0xc8c45d82751386 0x22543d982cb12ee) (w 0x1dc43c887b70f62 0xf6405f801b0e62 0x1a4c301800d0022 0x1584335865d0b52)) (q (w 0x2600180090002 0x16a43018647002d 0x1d7c3ae87590ed2 0x2c00887550e52) (w 0xf4c2f7400d8002 0x156c28a8307134a 0x32c28f836f0596 0x1ecc0cd84d706b2))) (q (q (w 0x1e443db87b1112a 0x443d687310ee2 0x19742d486930d0a 0x1a8c34085610cd6) (w 0x2ba438240178002 0x2ba437c401b8d8e 0x201c15d401d8d76 0x10c35682c90c9e)) (q (w 0x180c00d819b003a 0x17042c785d90b52 0x87c01a401b8002 0x7600080110efa) (w 0x1de40b583e3038d 0x1dcc3b6891f007e 0x19ac00080110e56 0x22b408c40218ac2))))) (q (q (q (q (w 0x2cc010801b01c2 0x176400b823f003a 0x445ae85c1109e 0x260018009001a) (w 0x5e00280c90239 0x25dc221841b018d 0x182c0f881ed088e 0x17041b789fd140e)) (q (w 0x1d643b486b50752 0x2c394875f0eba 0xc00b8a270002 0x289c0068009001e) (w 0xa004c0090006 0x8fc22c400d944a 0x24005806b0006 0x26a004c00d0022))) (q (q (w 0x123c26b862f063e 0x36453887650a2a 0x12840918193064e 0x1a042a3854b0a3a) (w 0x180c349865d0cd6 0x158435181dd04e2 0x1d8c3f185e30b52 0x1c37980150592)) (q (w 0x1ca43af806b0eb2 0x400580110eaa 0xc004800d003e 0x178c1388094801f) (w 0x2400686f30592 0x2c008875500d6 0x1d1200ac00b0eba 0x123c250850507f2)))) (q (q (q (w 0x134c26c88a50786 0x1ddc016891f0ef2 0x197400280110ee2 0x5e00085610cd6) (w 0x6e00188a50029 0x763d88895172d 0x7e3c885650df1 0x1b9400c830d0f61)) (q (w 0x2340548221112e 0x66138826d04ce 0x8638183231335 0x56c01085650039) (w 0x102400f83910032 0x78c0ef82710f1e 0x2fc14887e30bc6 0x16a432380110036))) (q (q (w 0x1a8c34085610cba 0x3c00a80170002 0x4c0018009001a 0x49c5c640018006) (w 0x1d5400386f30592 0x16002800b0022 0x140018a270001 0x4c004800d0002)) (w 0x6 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h29 h31 h55 h57 h59 h61 h62 h67 h80 h95 h97 h109 h111 h112 h125 h128
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u121 := (R u57 Z2912 57)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u117 := (R u127 (R u125 (R u109 Z3164 109) 125) 127)
  have good : Claims4 f s2394478 := ⟨⟨⟨⟨⟨(R u1 Z12 1),Z1213,(R Z2218 u111 111),Z3613⟩,⟨(R u1 Z423 1),Z1404,(R u98 (R u82 Z2577 82) 98),Z3837⟩,⟨Z729,(R u34 (R u1 Z1663 1) 34),(R Z2884 u55 55),Z3954⟩,⟨(R u18 Z983 18),Z1959,Z3325,Z4081⟩⟩,⟨⟨(R u67 Z176 67),Z1235,Z2247,Z3654⟩,⟨(R Z533 u3 3),Z1427,Z2647,Z3882⟩,⟨Z781,Z1754,(R u57 Z2968 57),(R Z3976 u117 117)⟩,⟨(R (R (R (R Z1074 u69 69) u81 81) u93 93) u117 117),Z2014,Z3434,Z4116⟩⟩,⟨⟨Z309,(R u82 Z1323 82),Z2329,Z3745⟩,⟨Z600,(R (R (R u29 Z1473 29) u31 31) u61 61),Z2690,Z3910⟩,⟨Z798,(R u34 Z1802 34),Z3117,Z4020⟩,⟨Z1132,Z2056,Z3495,Z4145⟩⟩,⟨⟨(R u67 Z345 67),Z1375,Z2446,Z3794⟩,⟨(R u109 Z648 109),Z1606,(R u62 Z2761 62),Z3932⟩,⟨Z926,(R u109 Z1880 109),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4043⟩,⟨Z1186,(R u98 Z2154 98),Z3572,Z1186⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z1217,Z2223,Z3617⟩,⟨Z497,Z1411,Z2594,Z3860⟩,⟨(R Z749 u31 31),(R u34 Z1719 34),(R (R Z2909 u119 119) u128 128),Z3959⟩,⟨(R u82 Z1000 82),(R Z1982 u55 55),Z3333,(R Z4093 u117 117)⟩⟩,⟨⟨(R u1 Z206 1),(R u57 (R u29 Z1248 29) 57),Z2258,Z3680⟩,⟨Z544,Z1433,Z2655,Z3886⟩,⟨Z785,(R Z1770 u3 3),(R u62 Z2978 62),Z3983⟩,⟨(R u18 Z1083 18),Z2020,Z3456,Z4120⟩⟩,⟨⟨Z316,(R u82 Z1331 82),Z2344,Z3759⟩,⟨(R Z613 u80 80),(R u29 Z1503 29),Z2699,Z3914⟩,⟨(R u18 (R u1 Z840 1) 18),Z1824,(R Z3121 u123 123),Z4026⟩,⟨(R (R Z1153 u31 31) u55 55),(R u57 Z2067 57),Z3505,(R Z4153 u117 117)⟩⟩,⟨⟨Z389,(R (R Z1390 u95 95) u123 123),Z2458,Z3803⟩,⟨Z695,Z1623,(R u62 Z2773 62),Z3936⟩,⟨(R Z941 u3 3),(R u34 Z1911 34),(R u63 (R u62 Z3268 62) 63),Z4048⟩,⟨Z1191,Z2170,Z3578,Z1191⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z1224,Z2230,Z3633⟩,⟨Z515,Z1415,(R (R Z2616 u55 55) u59 59),Z3868⟩,⟨(R (R Z772 u80 80) u111 111),(R u98 Z1736 98),(R u57 Z2921 57),Z3966⟩,⟨Z1021,Z1997,Z3341,(R Z4105 u112 112)⟩⟩,⟨⟨(R u1 Z213 1),(R u18 Z1290 18),(R Z2270 u112 112),Z3703⟩,⟨Z548,Z1444,Z2670,Z3898⟩,⟨Z790,Z1780,Z3085,(R Z3999 u112 112)⟩,⟨(R u82 Z1103 82),Z2029,Z3464,(R Z4135 u112 112)⟩⟩,⟨⟨(R u67 Z331 67),Z1344,(R u109 Z2362 109),Z3764⟩,⟨(R Z617 u80 80),(R u62 (R u29 Z1510 29) 62),(R (R Z2721 u55 55) u61 61),Z3920⟩,⟨(R u82 Z909 82),(R u98 Z1837 98),(R u62 Z3195 62),Z4030⟩,⟨(R Z1176 u95 95),Z2117,Z3536,(R Z4160 u117 117)⟩⟩,⟨⟨Z402,Z1394,(R u57 Z2499 57),Z3826⟩,⟨(R Z719 u80 80),(R Z1631 u31 31),Z2859,Z3943⟩,⟨(R u67 Z960 67),(R u34 Z1922 34),(R u63 Z3272 63),(R Z4070 u112 112)⟩,⟨Z1199,(R Z2191 u59 59),Z3585,Z1199⟩⟩⟩,⟨⟨⟨Z158,Z1228,Z2236,Z3641⟩,⟨Z524,Z1423,(R (R Z2641 u119 119) u123 123),Z3876⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R (R u57 Z2935 57) u59 59) u61 61),(R Z3972 u112 112)⟩,⟨(R u29 Z1037 29),(R (R Z2009 u111 111) u119 119),Z3422,(R Z4109 u117 117)⟩⟩,⟨⟨Z300,(R u18 Z1306 18),(R u109 Z2320 109),Z3718⟩,⟨(R u67 Z558 67),(R u29 Z1464 29),Z2679,Z3904⟩,⟨Z794,(R u67 Z1791 67),(R Z3092 u59 59),Z4009⟩,⟨(R u82 Z1115 82),Z2043,Z3488,Z4141⟩⟩,⟨⟨Z335,(R (R Z1364 u31 31) u59 59),(R u63 Z2392 63),Z3784⟩,⟨(R u29 Z626 29),Z1538,Z2753,Z3926⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1855,(R u62 (R Z3199 u61 61) 62),Z4038⟩,⟨(R (R Z1180 u95 95) u119 119),(R u34 Z2134 34),Z3543,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z408 1),Z1400,(R u34 (R u18 Z2551 18) 34),Z3831⟩,⟨Z724,(R (R (R Z1655 u80 80) u95 95) u128 128),Z2878,Z3949⟩,⟨(R u18 Z971 18),(R u98 Z1942 98),Z3318,(R Z4074 u117 117)⟩,⟨Z1208,Z2198,Z3593,Z1208⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z1214,(R (R Z2219 u111 111) u123 123),Z3614⟩,⟨(R u1 Z424 1),Z1406,(R u98 (R u82 Z2583 82) 98),Z3854⟩,⟨Z735,(R u34 (R u1 Z1666 1) 34),Z2904,Z3955⟩,⟨(R u18 Z985 18),Z1965,Z3327,(R Z4085 u112 112)⟩⟩,⟨⟨Z184,(R u29 Z1236 29),Z2252,Z3661⟩,⟨(R Z534 u3 3),Z1428,Z2652,Z3883⟩,⟨Z782,Z1763,(R u57 Z2969 57),Z3977⟩,⟨Z1076,Z2016,Z3445,Z4117⟩⟩,⟨⟨Z310,(R u82 Z1325 82),(R u62 Z2341 62),Z3749⟩,⟨Z601,Z1500,Z2691,Z3911⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1810 34),(R (R Z3118 u123 123) u128 128),Z4022⟩,⟨Z1135,(R Z2059 u112 112),Z3496,Z4146⟩⟩,⟨⟨Z346,Z1381,Z2448,Z3799⟩,⟨Z671,Z1617,(R u62 Z2762 62),Z3933⟩,⟨Z935,Z1905,(R u63 (R u62 Z3265 62) 63),Z4044⟩,⟨Z1187,(R u98 Z2157 98),Z3574,Z1187⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z1218,Z2224,Z3619⟩,⟨Z498,Z1412,Z2597,Z3861⟩,⟨(R Z750 u31 31),(R u34 Z1726 34),(R (R Z2910 u119 119) u128 128),Z3961⟩,⟨(R u82 Z1007 82),(R Z1983 u55 55),Z3335,Z4095⟩⟩,⟨⟨(R u1 Z207 1),(R u57 (R u29 Z1254 29) 57),Z2259,Z3684⟩,⟨Z545,Z1437,Z2656,Z3895⟩,⟨Z786,Z1777,Z3007,Z3987⟩,⟨(R u18 Z1087 18),Z2021,Z3460,Z4122⟩⟩,⟨⟨Z320,(R u82 Z1332 82),(R u62 Z2345 62),Z3760⟩,⟨(R Z614 u80 80),(R u62 (R u29 Z1504 29) 62),Z2706,Z3916⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1826 98),(R (R Z3122 u123 123) u128 128),Z4027⟩,⟨(R (R Z1154 u31 31) u55 55),(R u57 Z2080 57),Z3506,Z4154⟩⟩,⟨⟨Z395,(R Z1391 u123 123),Z2459,Z3806⟩,⟨Z702,(R Z1628 u31 31),Z2776,Z3938⟩,⟨Z948,(R u34 Z1916 34),(R u63 Z3269 63),Z4065⟩,⟨Z1192,Z2172,Z3579,Z1192⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z1225,Z2231,Z3635⟩,⟨Z518,Z1418,(R (R Z2619 u55 55) u59 59),Z3873⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u98 Z1737 98),(R u57 Z2922 57),Z3967⟩,⟨Z1023,(R (R Z2005 u111 111) u119 119),Z3351,Z4106⟩⟩,⟨⟨Z287,(R u18 Z1293 18),(R Z2271 u112 112),Z3704⟩,⟨(R u67 Z555 67),(R u29 Z1452 29),Z2671,Z3900⟩,⟨Z791,(R u67 Z1781 67),Z3086,Z4002⟩,⟨(R u82 Z1107 82),Z2031,Z3465,(R (R Z4136 u112 112) u117 117)⟩⟩,⟨⟨(R u67 Z332 67),Z1349,(R u109 Z2364 109),Z3765⟩,⟨Z618,(R u62 Z1513 62),(R (R Z2722 u55 55) u61 61),Z3922⟩,⟨(R u82 Z910 82),(R u98 Z1839 98),(R u62 Z3196 62),Z4032⟩,⟨(R (R Z1177 u95 95) u119 119),(R u34 Z2122 34),Z3538,Z4163⟩⟩,⟨⟨(R Z403 u80 80),Z1395,Z2511,Z3828⟩,⟨(R Z720 u80 80),Z1643,Z2871,Z3944⟩,⟨Z961,(R u98 Z1932 98),(R u63 Z3273 63),Z4071⟩,⟨Z1200,(R Z2193 u59 59),Z3586,Z1200⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z1229,Z2240,Z3642⟩,⟨Z525,Z1424,(R (R Z2642 u119 119) u123 123),Z3879⟩,⟨Z778,Z1746,(R (R (R u57 Z2938 57) u59 59) u61 61),Z3973⟩,⟨(R u29 Z1038 29),(R (R Z2010 u111 111) u119 119),Z3424,Z4110⟩⟩,⟨⟨Z302,Z1311,(R u125 (R u109 Z2321 109) 125),Z3719⟩,⟨Z565,(R (R (R u29 Z1469 29) u31 31) u61 61),Z2680,Z3906⟩,⟨Z795,(R u67 Z1792 67),(R Z3093 u59 59),Z4013⟩,⟨(R u82 Z1120 82),Z2044,Z3489,Z4142⟩⟩,⟨⟨Z336,(R (R Z1366 u31 31) u59 59),(R u63 Z2399 63),Z3787⟩,⟨(R u29 Z630 29),Z1540,(R u62 Z2755 62),Z3928⟩,⟨Z917,Z1868,(R u62 (R Z3200 u61 61) 62),Z4039⟩,⟨(R (R Z1181 u95 95) u119 119),(R u34 Z2137 34),Z3545,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z417 1),Z1401,(R u34 (R u18 Z2557 18) 34),Z3832⟩,⟨Z725,(R (R (R Z1656 u80 80) u95 95) u128 128),(R Z2880 u55 55),Z3950⟩,⟨(R u18 Z972 18),(R u98 Z1943 98),Z3319,Z4075⟩,⟨Z1210,Z2200,Z3594,Z1210⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z1215,(R (R Z2221 u111 111) u123 123),Z3615⟩,⟨(R u1 Z426 1),Z1407,(R u98 (R u82 Z2586 82) 98),Z3858⟩,⟨(R Z747 u31 31),(R u34 (R u1 Z1668 1) 34),(R (R Z2906 u119 119) u128 128),(R Z3956 u117 117)⟩,⟨(R u82 Z997 82),Z1971,Z3328,Z4088⟩⟩,⟨⟨(R u1 Z195 1),(R u57 (R u29 Z1242 29) 57),Z2253,Z3665⟩,⟨(R Z536 u3 3),Z1430,Z2653,Z3884⟩,⟨Z783,(R Z1768 u3 3),(R u62 (R u57 Z2971 57) 62),Z3979⟩,⟨(R u18 Z1077 18),Z2017,Z3446,Z4118⟩⟩,⟨⟨Z314,(R u82 Z1328 82),Z2342,Z3756⟩,⟨Z607,(R u29 Z1501 29),Z2696,Z3912⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1811 34),(R (R Z3119 u123 123) u128 128),Z4023⟩,⟨Z1141,(R Z2063 u112 112),Z3498,Z4149⟩⟩,⟨⟨Z353,(R Z1388 u95 95),Z2450,Z3800⟩,⟨Z674,Z1618,(R u62 Z2767 62),Z3934⟩,⟨(R Z938 u3 3),(R u34 Z1906 34),(R u63 (R u62 Z3266 62) 63),(R Z4045 u117 117)⟩,⟨Z1189,(R u98 Z2158 98),Z3575,Z1189⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z1222,Z2228,Z3620⟩,⟨Z512,Z1413,Z2598,Z3864⟩,⟨Z761,(R u34 (R Z1729 u2 2) 34),(R Z2911 u128 128),Z3963⟩,⟨(R u82 Z1009 82),(R Z1984 u55 55),Z3337,Z4099⟩⟩,⟨⟨(R u1 Z211 1),(R (R (R (R Z1286 u73 73) u81 81) u93 93) u121 121),Z2265,Z3686⟩,⟨(R u67 Z546 67),Z1438,Z2664,Z3896⟩,⟨Z787,Z1778,(R (R Z3016 u121 121) u126 126),Z3993⟩,⟨(R u18 Z1089 18),Z2025,Z3462,(R Z4133 u112 112)⟩⟩,⟨⟨(R Z322 u3 3),(R u82 Z1334 82),(R u62 Z2348 62),Z3762⟩,⟨Z615,(R u62 (R u29 Z1507 29) 62),Z2710,Z3918⟩,⟨(R u82 Z906 82),(R u98 Z1828 98),(R Z3123 u128 128),Z4028⟩,⟨(R (R Z1155 u31 31) u55 55),(R Z2086 u45 45),Z3521,Z4156⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z1392 u95 95) u123 123),Z2460,Z3813⟩,⟨Z703,(R Z1629 u31 31),Z2795,Z3940⟩,⟨(R u67 Z951 67),(R u34 Z1917 34),(R u63 Z3270 63),Z4067⟩,⟨Z1196,Z2179,Z3581,Z1196⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z1226,Z2233,Z3637⟩,⟨Z519,Z1420,(R (R Z2620 u55 55) u59 59),Z3874⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u98 Z1739 98),(R (R (R u57 Z2933 57) u59 59) u61 61),Z3969⟩,⟨(R u29 Z1025 29),(R Z2006 u111 111),Z3384,Z4107⟩⟩,⟨⟨Z288,(R u18 Z1299 18),(R Z2275 u112 112),Z3706⟩,⟨(R u67 Z556 67),(R u29 Z1453 29),Z2673,Z3901⟩,⟨Z792,Z1789,Z3087,Z4005⟩,⟨(R u82 Z1109 82),Z2040,Z3467,(R Z4137 u112 112)⟩⟩,⟨⟨(R u67 Z333 67),Z1355,(R u63 Z2388 63),Z3773⟩,⟨(R u29 Z621 29),(R u62 Z1515 62),(R (R Z2724 u55 55) u61 61),Z3923⟩,⟨(R u82 Z912 82),Z1850,(R u62 Z3197 62),Z4035⟩,⟨(R Z1178 u119 119),(R u34 Z2125 34),Z3539,(R Z1178 u119 119)⟩⟩,⟨⟨(R Z404 u80 80),Z1398,(R (R (R (R Z2539 u81 81) u97 97) u117 117) u121 121),Z3829⟩,⟨(R Z721 u80 80),(R (R Z1653 u80 80) u95 95),Z2872,Z3946⟩,⟨(R u67 Z962 67),(R u98 Z1937 98),(R u63 Z3274 63),Z4072⟩,⟨Z1202,(R Z2195 u59 59),Z3589,Z1202⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),Z1230,Z2241,Z3644⟩,⟨Z528,Z1425,(R (R Z2645 u119 119) u123 123),Z3880⟩,⟨Z779,Z1751,Z2965,Z3974⟩,⟨(R u29 Z1043 29),Z2011,Z3427,Z4112⟩⟩,⟨⟨Z303,(R u82 Z1316 82),(R u125 (R u109 Z2322 109) 125),Z3722⟩,⟨Z575,(R (R (R u29 Z1470 29) u31 31) u61 61),Z2681,Z3907⟩,⟨Z796,(R u34 Z1800 34),(R Z3094 u59 59),Z4017⟩,⟨Z1129,Z2047,Z3491,(R Z4143 u117 117)⟩⟩,⟨⟨(R u67 Z343 67),(R (R Z1367 u31 31) u59 59),(R u63 Z2401 63),Z3789⟩,⟨(R u29 Z632 29),(R (R Z1548 u93 93) u126 126),Z2756,Z3929⟩,⟨Z922,(R Z1874 u45 45),(R u62 (R Z3201 u61 61) 62),(R Z4041 u112 112)⟩,⟨Z1182,(R u98 Z2145 98),Z3546,Z1182⟩⟩,⟨⟨(R u1 Z420 1),Z1402,(R u34 (R u18 Z2560 18) 34),Z3833⟩,⟨Z726,(R (R (R Z1657 u80 80) u95 95) u128 128),(R Z2881 u55 55),(R Z3952 u112 112)⟩,⟨(R u18 Z974 18),(R u98 Z1944 98),Z3321,Z4077⟩,⟨Z1211,Z2211,Z3595,Z1211⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z1216,(R (R Z2222 u111 111) u123 123),Z3616⟩,⟨Z459,Z1410,(R u98 (R u82 Z2587 82) 98),Z3859⟩,⟨(R Z748 u31 31),(R u34 (R u1 Z1669 1) 34),(R (R Z2907 u119 119) u128 128),Z3957⟩,⟨(R u82 Z998 82),(R Z1979 u55 55),Z3331,Z4091⟩⟩,⟨⟨(R u1 Z205 1),(R u29 Z1247 29),Z2257,Z3670⟩,⟨(R u67 Z543 67),Z1432,Z2654,Z3885⟩,⟨Z784,(R Z1769 u3 3),(R u62 (R u57 Z2972 57) 62),Z3981⟩,⟨(R u18 Z1081 18),Z2019,Z3447,(R Z4119 u117 117)⟩⟩,⟨⟨Z315,(R u82 Z1329 82),(R u62 Z2343 62),Z3758⟩,⟨(R Z612 u80 80),(R u29 Z1502 29),Z2697,(R Z3913 u117 117)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1813 34),(R (R Z3120 u123 123) u128 128),(R Z4025 u112 112)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2064,Z3500,Z4150⟩⟩,⟨⟨Z373,(R (R Z1389 u95 95) u123 123),Z2456,Z3801⟩,⟨Z694,Z1620,(R u62 Z2768 62),(R Z3935 u117 117)⟩,⟨(R Z940 u3 3),(R u34 Z1910 34),(R u63 (R u62 Z3267 62) 63),Z4046⟩,⟨Z1190,(R u98 Z2163 98),Z3577,Z1190⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z1223,Z2229,Z3632⟩,⟨Z513,Z1414,(R (R Z2615 u55 55) u59 59),Z3866⟩,⟨(R (R Z771 u80 80) u95 95),(R u98 Z1735 98),(R u57 Z2920 57),Z3964⟩,⟨(R u82 Z1011 82),Z1985,Z3339,Z4103⟩⟩,⟨⟨(R u1 Z212 1),Z1288,Z2269,Z3697⟩,⟨(R u67 Z547 67),Z1439,Z2665,Z3897⟩,⟨Z788,(R u67 Z1779 67),Z3071,Z3995⟩,⟨(R u18 Z1094 18),Z2028,Z3463,(R Z4134 u112 112)⟩⟩,⟨⟨(R Z323 u3 3),Z1341,(R Z2351 u45 45),Z3763⟩,⟨(R Z616 u80 80),(R u62 (R u29 Z1509 29) 62),Z2719,Z3919⟩,⟨(R u82 Z907 82),(R u98 Z1836 98),(R u62 Z3194 62),(R Z4029 u117 117)⟩,⟨Z1167,(R u109 Z2091 109),Z3525,(R Z4158 u117 117)⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z1393 u95 95) u123 123),Z2488,Z3823⟩,⟨Z714,(R Z1630 u31 31),(R (R Z2804 u117 117) u126 126),Z3941⟩,⟨Z952,(R u34 Z1918 34),(R u63 Z3271 63),Z4068⟩,⟨Z1197,Z2185,Z3582,Z1197⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),Z1227,Z2235,Z3639⟩,⟨Z522,Z1421,Z2630,Z3875⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u98 Z1742 98),(R (R (R u57 Z2934 57) u59 59) u61 61),Z3970⟩,⟨(R u29 Z1032 29),(R (R Z2008 u111 111) u119 119),Z3385,Z4108⟩⟩,⟨⟨Z293,(R u18 Z1303 18),(R u125 (R u109 Z2319 109) 125),Z3716⟩,⟨Z557,(R u29 Z1455 29),Z2678,Z3903⟩,⟨Z793,(R u67 Z1790 67),Z3091,(R Z4007 u117 117)⟩,⟨(R u82 Z1113 82),Z2041,Z3473,(R Z4139 u112 112)⟩⟩,⟨⟨Z334,(R (R Z1363 u31 31) u59 59),(R u63 Z2390 63),Z3774⟩,⟨(R u29 Z624 29),(R u62 Z1516 62),(R (R Z2726 u55 55) u61 61),Z3925⟩,⟨(R u82 Z914 82),Z1852,(R u62 (R Z3198 u61 61) 62),Z4036⟩,⟨(R (R Z1179 u95 95) u119 119),(R u34 Z2128 34),Z3540,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R Z405 u80 80),Z1399,Z2541,Z3830⟩,⟨(R Z723 u80 80),(R (R Z1654 u95 95) u128 128),Z2875,Z3947⟩,⟨(R u67 Z963 67),(R u98 Z1938 98),Z3317,Z4073⟩,⟨Z1205,(R Z2196 u59 59),Z3591,Z1205⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),Z1231,Z2242,Z3651⟩,⟨Z531,Z1426,(R (R Z2646 u119 119) u123 123),Z3881⟩,⟨Z780,Z1752,(R u62 (R u57 Z2966 57) 62),Z3975⟩,⟨Z1046,Z2013,Z3428,(R Z4115 u112 112)⟩⟩,⟨⟨Z308,(R u82 Z1319 82),(R (R u109 Z2324 109) u111 111),Z3726⟩,⟨Z590,(R (R (R u29 Z1471 29) u31 31) u61 61),Z2682,(R Z3909 u112 112)⟩,⟨Z797,(R u34 Z1801 34),(R Z3096 u59 59),Z4019⟩,⟨Z1130,Z2053,Z3493,(R Z4144 u117 117)⟩⟩,⟨⟨(R u67 Z344 67),Z1370,(R u63 Z2402 63),Z3793⟩,⟨(R Z640 u45 45),(R (R Z1551 u93 93) u126 126),Z2757,(R Z3931 u112 112)⟩,⟨Z924,(R Z1877 u45 45),(R u63 Z3235 63),Z4042⟩,⟨Z1184,(R u98 Z2151 98),Z3566,Z1184⟩⟩,⟨⟨(R u1 Z421 1),Z1403,(R u34 (R u18 Z2561 18) 34),Z3835⟩,⟨Z728,(R (R Z1658 u80 80) u128 128),(R Z2883 u55 55),Z3953⟩,⟨(R u18 Z981 18),Z1958,Z3323,Z4079⟩,⟨Z1212,(R (R Z2217 u111 111) u123 123),Z3596,Z1212⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
