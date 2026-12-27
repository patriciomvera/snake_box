import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2511205 : Store4 := (node (node (node (node (node (lf 90119) (lf 97318524510351) (lf 14564368595) (lf 3326251)) (node (lf 11745222795) (lf 31339772796967) (lf 1827031) (lf 3342697)) (node (lf 10268876937) (lf 68723570860061) (lf 1126029664986939562) (lf 126454307012636)) (node (lf 3825541159) (lf 5436448843) (lf 1693419988130267224) (lf 3825541159))) (node (node (lf 13355786375) (lf 7583703081) (lf 12617996333166656897046) (lf 3391803)) (node (lf 3422740499) (lf 3825655861) (lf 1612345848116068390) (lf 3277173)) (node (lf 10478164998020038606860) (lf 21475328048) (lf 132507057627309) (lf 136351656640566)) (node (lf 32438747504683) (lf 44535523106831) (lf 138555311341754) (lf 32438747504683))) (node (node (lf 1812062219) (lf 3691421747) (lf 66526426882073) (lf 3260741)) (node (lf 117110136316053) (lf 136901614182553) (lf 13282160193960348811304) (lf 3473791)) (node (lf 10470228112) (lf 127007486173319) (lf 132507057660081) (lf 138552290541646)) (node (lf 129204361715851) (lf 7583965263) (lf 9335178535360133824700) (lf 129204361715851))) (node (node (lf 95118293049483) (lf 3825639445) (lf 8389369941) (lf 3318163)) (node (lf 14429659287) (lf 103916399583387) (lf 59930565173291) (lf 85772107743256)) (node (lf 10847144912192706764806) (lf 14564335817) (lf 8121131061) (lf 131957099724906)) (node (lf 11879686315) (lf 1080978823225868432) (lf 3490065) (lf 11879686315)))) (node (node (node (lf 1204359) (lf 96768768688270) (lf 14832836821) (lf 3457327)) (node (lf 13892706439) (lf 1396146674501730326) (lf 193520355475536) (lf 3244397)) (node (lf 32437539397651) (lf 8389107741) (lf 62129722712141) (lf 138548935098396)) (node (lf 7046897705) (lf 7315529805) (lf 136905641238745) (lf 7046897705))) (node (node (lf 11208417415) (lf 132503030849709) (lf 119311441649815) (lf 3522875)) (node (lf 10403094675) (lf 66524279136281) (lf 127008828350631) (lf 3375481)) (node (lf 1826971) (lf 1745097) (lf 1135037413930401964) (lf 1523770)) (node (lf 58827831894059) (lf 12322848423588720590862) (lf 1711436585663037500) (lf 58827831894059))) (node (node (lf 9597722763) (lf 3959873587) (lf 136903762043093) (lf 3211591)) (node (lf 954862087519248530) (lf 1116994424628641944) (lf 132506789404873) (lf 85771570872336)) (node (lf 1482925) (lf 1035945575462789254) (lf 132506990543024) (lf 131955757547606)) (node (lf 1053937981860438154) (lf 5436448785) (lf 2048222) (lf 1053937981860438154))) (node (node (lf 25839664226311) (lf 12416622771) (lf 8389369885) (lf 3490145)) (node (lf 14429642899) (lf 138001260044443) (lf 1630361895557480490) (lf 117657945423896)) (node (lf 100616656707719) (lf 14564270217) (lf 139104933028053) (lf 138554572243056)) (node (lf 11879686285) (lf 1522263958689046546) (lf 3490077) (lf 11879686285)))) (node (node (node (lf 4764803079) (lf 3288719405) (lf 16443416725) (lf 3359031)) (node (lf 10035389090457605750796) (lf 101717107859607) (lf 7181492323) (lf 3375473)) (node (lf 12550643867) (lf 139100906021037) (lf 13429788193594314162220) (lf 136351119769646)) (node (lf 15637749927) (lf 14832738507) (lf 136905574121656) (lf 15637749927))) (node (node (lf 9740205152083657170950) (lf 132503030833297) (lf 972895731106496662) (lf 3440961)) (node (lf 12013723795) (lf 8120639513) (lf 127558852591782) (lf 3219847)) (node (lf 10403111055) (lf 56630687948871) (lf 62129722499121) (lf 136351925076026)) (node (lf 10994736881380184383498) (lf 999913480378728646) (lf 139105067245789) (lf 10994736881380184383498))) (node (node (lf 11476787339) (lf 100617462112403) (lf 136903762043033) (lf 3490127)) (node (lf 47832446984211) (lf 33539064422427) (lf 136905372803273) (lf 113259361976336)) (node (lf 56628003282983) (lf 5973352521) (lf 7852417075) (lf 1917034)) (node (lf 4094009387) (lf 132505178595533) (lf 3350935) (lf 4094009387))) (node (node (lf 96216999387275) (lf 12685090997) (lf 121510263619740) (lf 3342691)) (node (lf 14429905047) (lf 1126003273486385306) (lf 138004616011947) (lf 131951596797976)) (node (lf 127005338427527) (lf 1486246156249423882) (lf 138555110105300) (lf 127005338427527)) (node (lf 1433647) (lf 14363025554) (lf 3260709) (lf 1433647)))) (node (node (node (lf 2617434119) (lf 62125695688721) (lf 48934106587159) (lf 3522871)) (node (lf 14027202705) (lf 101167352135830) (lf 1892455) (lf 3359091)) (node (lf 12550627467) (lf 1135011022027194524) (lf 139104127639757) (lf 1490998)) (node (lf 15637881001) (lf 15906513101) (lf 1121530463204868280) (lf 15637881001))) (node (node (lf 900812294115631238) (lf 1080961229026328720) (lf 5973401685) (lf 3547567)) (node (lf 14161436819) (lf 101717107875993) (lf 62129454243913) (lf 3359103)) (node (lf 1286297) (lf 113812943986823) (lf 1657386792527724592) (lf 126457662455886)) (node (lf 102815948431499) (lf 999912930287337614) (lf 1139548161054703836) (lf 102815948431499))) (node (node (lf 13624500363) (lf 102266662445202) (lf 1117012018962530456) (lf 3359063)) (node (lf 100615582834835) (lf 1414163272302936090) (lf 1080992019110232232) (lf 128652524994576)) (node (lf 56628003266567) (lf 14027399367) (lf 203416228479026) (lf 128658296356966)) (node (lf 3288702989) (lf 132505178595473) (lf 3547567) (lf 3288702989))) (node (node (lf 113809185431687) (lf 16443220149) (lf 778327) (lf 3457383)) (node (lf 48932092846089) (lf 4094124085) (lf 138004481532075) (lf 102265050841116)) (node (lf 1035927981128999046) (lf 128656686547147) (lf 2039929) (lf 1035927981128999046)) (node (lf 1360113478899417102) (lf 6241853525) (lf 3211559) (lf 1360113478899417102))))) (node (node (node (node (lf 155655) (lf 97318524477583) (lf 14832804051) (lf 3359023)) (node (lf 13892706443) (lf 31339772698647) (lf 1827023) (lf 3391851)) (node (lf 14564139161) (lf 4094074909) (lf 1126029114627145898) (lf 128653330300956)) (node (lf 7046766631) (lf 6241755211) (lf 1693419988130267192) (lf 7046766631))) (node (node (lf 10134610055) (lf 7583703057) (lf 12617996333166656798742) (lf 3440955)) (node (lf 5570224147) (lf 3825655849) (lf 1612345298024710182) (lf 3309941)) (node (lf 8117414155484147122316) (lf 21475295280) (lf 1135039063399416012) (lf 138550679928886)) (node (lf 58827026571307) (lf 43435743043599) (lf 2072701) (lf 58827026571307))) (node (node (lf 2885804043) (lf 3959857203) (lf 8120901717) (lf 3293509)) (node (lf 117110136348821) (lf 833265998702641304) (lf 13282196222757367775272) (lf 3506559)) (node (lf 160532187676712) (lf 127008023044231) (lf 132506789224625) (lf 1753174)) (node (lf 129205167022219) (lf 5436465169) (lf 1139544861982818492) (lf 129205167022219))) (node (node (lf 112711552966797) (lf 7852204085) (lf 6241820701) (lf 3375457)) (node (lf 100615582834823) (lf 138001394393259) (lf 1630362445917470794) (lf 100065759117336)) (node (lf 100617059377319) (lf 15638077641) (lf 8389566549) (lf 136355146301546)) (node (lf 12684992683) (lf 1728595) (lf 3162391) (lf 12684992683)))) (node (node (node (lf 1204363) (lf 96768768655502) (lf 16443449557) (lf 3522863)) (node (lf 113811198697607) (lf 1396146124410372118) (lf 193520355442768) (lf 3309933)) (node (lf 1270030489893355530) (lf 103916399665309) (lf 62129722712109) (lf 113261375242286)) (node (lf 11879653543) (lf 5436448781) (lf 136905641238713) (lf 11879653543))) (node (node (lf 13355901063) (lf 97318524493969) (lf 118211661586583) (lf 3350935)) (node (lf 12013707411) (lf 3825639449) (lf 127558852821190) (lf 3424633)) (node (lf 1237135) (lf 1745101) (lf 1135039063399170220) (lf 126456320278586)) (node (lf 58827026554891) (lf 114912858300615) (lf 1711436585662906428) (lf 58827026554891))) (node (node (lf 11476770955) (lf 3691405331) (lf 119311441764505) (lf 3162443)) (node (lf 1237015) (lf 1116994424494424216) (lf 132506789404841) (lf 95667175669776)) (node (lf 12081004712) (lf 1646665) (lf 132506722107568) (lf 136353804124246)) (node (lf 1053944578930204810) (lf 7583965257) (lf 3162371) (lf 1053944578930204810))) (node (node (lf 43433863553039) (lf 12685058227) (lf 12839492372788570325020) (lf 3514795)) (node (lf 118209782145171) (lf 846779546229620890) (lf 138004616012003) (lf 1245208)) (node (lf 127005875314855) (lf 15638012041) (lf 139104933028021) (lf 138555109113976)) (node (lf 15906250925) (lf 118211795902611) (lf 3178789) (lf 15906250925)))) (node (node (node (lf 1543626759) (lf 3288719401) (lf 9003002018649834406036) (lf 3408183)) (node (lf 10035389090457605750792) (lf 100617327796375) (lf 194620672491619) (lf 3457393)) (node (lf 102814874558611) (lf 139100906021021) (lf 139104396091627) (lf 102266795671606)) (node (lf 12416589993) (lf 15906480331) (lf 136905573990584) (lf 12416589993))) (node (node (lf 84122371432583) (lf 132503030800529) (lf 999917878962077846) (lf 3473729)) (node (lf 14161207443) (lf 94300641405253634983526424) (lf 127008761233574) (lf 3375485)) (node (lf 14966546583) (lf 12027664488512367419398) (lf 62129454063665) (lf 138550948364346)) (node (lf 102816082665643) (lf 936862535504150670) (lf 139105067180253) (lf 102816082665643))) (node (node (lf 13624270987) (lf 102816485367955) (lf 136903762026649) (lf 3539279)) (node (lf 47832446984199) (lf 32439015923739) (lf 136905372803241) (lf 117657408552976)) (node (lf 56628540153895) (lf 7047094345) (lf 203417436569682) (lf 1966192)) (node (lf 3020251149) (lf 114912858316945) (lf 3416479) (lf 3020251149))) (node (node (lf 113809185431691) (lf 12416622741) (lf 138553297895580) (lf 3359079)) (node (lf 118209782145159) (lf 9224218816401005428890) (lf 130307900137643) (lf 136349643374616)) (node (lf 127005875298439) (lf 129206509478091) (lf 138555110105268) (lf 127005875298439)) (node (lf 26941189349415) (lf 1744981) (lf 3309861) (lf 26941189349415)))) (node (node (node (lf 4764917767) (lf 3288702993) (lf 48934106488855) (lf 3211577)) (node (lf 7674638247921714299016) (lf 101167352037526) (lf 57731273482279) (lf 3391859)) (node (lf 837755303000948874) (lf 4094107697) (lf 139104127639725) (lf 126456051843126)) (node (lf 15637749897) (lf 15906611405) (lf 16980599019) (lf 15637749897))) (node (node (lf 900812294652502150) (lf 1080961229026295952) (lf 5973401673) (lf 3178821)) (node (lf 7748434236364146507923) (lf 136901614297257) (lf 62129454243881) (lf 3383707)) (node (lf 1286289) (lf 127008023060679) (lf 1657386792259289136) (lf 128656685744206)) (node (lf 129205167038635) (lf 1712209) (lf 1139548161054703804) (lf 129205167038635))) (node (node (lf 7453250302387237781643) (lf 102266796662930) (lf 1117012018962432152) (lf 3424599)) (node (lf 118207768879251) (lf 1414162721943142426) (lf 1117020816129196200) (lf 131951059927056)) (node (lf 56628540137479) (lf 14564270279) (lf 2007157) (lf 131956831289446)) (node (lf 7315267629) (lf 132505178579089) (lf 3383707) (lf 7315267629))) (node (node (lf 11745239183) (lf 16443154581) (lf 778319) (lf 3539303)) (node (lf 12416393367) (lf 4094124077) (lf 1126029664987136202) (lf 113260167282716)) (node (lf 1035927981531652230) (lf 113263389532298) (lf 66528306077753) (lf 1035927981531652230)) (node (lf 1360113478899384334) (lf 5973385237) (lf 3162411) (lf 1360113478899384334))))) (node (node (node (node (lf 141838208024582) (lf 96218744414351) (lf 16443416787) (lf 3408175)) (node (lf 113811198697611) (lf 1396146674501828646) (lf 6241853521) (lf 3457387)) (node (lf 7969822186296669536392) (lf 8389107765) (lf 1941613) (lf 131951865233436)) (node (lf 3825606697) (lf 7315497035) (lf 1693419988130136120) (lf 3825606697))) (node (node (lf 11208351879) (lf 91882494582086001678942224) (lf 12617996332616565440534) (lf 3473723)) (node (lf 5570256915) (lf 3825655833) (lf 128108608643239) (lf 3342709)) (node (lf 1269911) (lf 178126521466952) (lf 1135039063399415980) (lf 113262180548666)) (node (lf 58827831877675) (lf 12322848423588720623686) (lf 68726792364093) (lf 58827831877675))) (node (node (lf 5033287691) (lf 3557187603) (lf 8120901705) (lf 3342661)) (node (lf 954848893111279762) (lf 1116994424628740264) (lf 13282196226605859799080) (lf 3539327)) (node (lf 1417385) (lf 963883583378350214) (lf 132506990739664) (lf 126458199326806)) (node (lf 837765199746654346) (lf 62127843434513) (lf 3129438) (lf 837765199746654346))) (node (node (lf 918828892453732493) (lf 7852236853) (lf 8389369933) (lf 3408225)) (node (lf 118209782161559) (lf 102816351084699) (lf 1630362445917470762) (lf 102264782405656)) (node (lf 96218610196615) (lf 14027399305) (lf 8389566517) (lf 138554169589866)) (node (lf 15906218155) (lf 5839167571) (lf 3162395) (lf 15906218155)))) (node (node (node (lf 9799024774) (lf 96218677297294) (lf 14564368533) (lf 3211569)) (node (lf 13892968591) (lf 101717107957927) (lf 193520221225040) (lf 3342701)) (node (lf 10537361555) (lf 139100906021045) (lf 68727060930637) (lf 1425454)) (node (lf 12416524455) (lf 7315628109) (lf 136904835801273) (lf 12416524455))) (node (node (lf 13356032135) (lf 132503030849705) (lf 999917878962176198) (lf 3375425)) (node (lf 14161191059) (lf 8120639541) (lf 127558852821158) (lf 3449251)) (node (lf 1826967) (lf 14228750536) (lf 1974385) (lf 128655343566906)) (node (lf 58827831861259) (lf 114912858267791) (lf 1711436585126035516) (lf 58827831861259))) (node (node (lf 13624254603) (lf 11289668611578937106450) (lf 136903762043081) (lf 3359055)) (node (lf 30238247673863) (lf 1531963) (lf 136904835915977) (lf 100065222246416)) (node (lf 1368103) (lf 5436416071) (lf 1085497268139327664) (lf 138552827412566)) (node (lf 1417261) (lf 5436416017) (lf 3187075) (lf 1417261))) (node (node (lf 9961593089371192508422) (lf 12148170901) (lf 139103053717661) (lf 3539297)) (node (lf 12282159239) (lf 1126003273486450858) (lf 130307900334251) (lf 126454038577176)) (node (lf 100617059360903) (lf 1663051) (lf 136905641074869) (lf 100617059360903)) (node (lf 15906349229) (lf 14363033811) (lf 3195173) (lf 15906349229)))) (node (node (node (lf 2617368583) (lf 3288719377) (lf 1761367) (lf 3424567)) (node (lf 11879456911) (lf 828762948696850582) (lf 1884387) (lf 3482023)) (node (lf 102814874558603) (lf 139100905906333) (lf 132507057873101) (lf 113261912113206)) (node (lf 15637815465) (lf 13758980237) (lf 1121530463204868280) (lf 15637815465))) (node (node (lf 92919001325703) (lf 797232803100295312) (lf 999917328870719638) (lf 3506497)) (node (lf 12013756563) (lf 101717107974297) (lf 1908841) (lf 3391869)) (node (lf 14966546575) (lf 118211393167559) (lf 1657386792527921232) (lf 117661569302606)) (node (lf 96218878664843) (lf 999913480378728590) (lf 139105067180221) (lf 96218878664843))) (node (node (lf 11476885643) (lf 102816619585683) (lf 136903761928345) (lf 3162451)) (node (lf 10256777027746147745798) (lf 1414163272303001642) (lf 136904835670185) (lf 1179664)) (node (lf 30239724199943) (lf 7047159881) (lf 203417436569650) (lf 2031736)) (node (lf 7315234859) (lf 132505178595529) (lf 3449251) (lf 7315234859))) (node (node (lf 9731956871) (lf 16443187381) (lf 138553297830044) (lf 3408231)) (node (lf 7896026202252887867526) (lf 1126002723126591642) (lf 138004481728683) (lf 138548666662936)) (node (lf 819750800968704134) (lf 113813212455051) (lf 136355885252788) (lf 819750800968704134)) (node (lf 26941189316623) (lf 6241820755) (lf 3326245) (lf 26941189316623)))) (node (node (node (lf 4765048839) (lf 7583703085) (lf 47834326425623) (lf 3326265)) (node (lf 1204243) (lf 100617260679318) (lf 1612345848116297798) (lf 3424627)) (node (lf 1286173) (lf 175925887434800) (lf 139104396091597) (lf 128655075131446)) (node (lf 8560118009301034123400) (lf 8707854109071898132620) (lf 16980598971) (lf 8560118009301034123400))) (node (node (lf 1138699) (lf 1080961228892078224) (lf 8120901719) (lf 3195205)) (node (lf 99516071190675) (lf 136901614297241) (lf 66527500755017) (lf 3408255)) (node (lf 1253521) (lf 127008023109831) (lf 132507057856721) (lf 131955220676686)) (node (lf 102816082649227) (lf 5436465229) (lf 1139548161054572732) (lf 102816082649227))) (node (node (lf 95117487743115) (lf 1482805) (lf 1117012018828214424) (lf 3490135)) (node (lf 10268893319) (lf 103916399648939) (lf 1117024664621220008) (lf 136349106503696)) (node (lf 10846928735012546469894) (lf 15638012103) (lf 8389599349) (lf 136354877866086)) (node (lf 7315365933) (lf 132505178546321) (lf 3293449) (lf 7315365933))) (node (node (lf 13892722831) (lf 9002857885867424759956) (lf 6376054863) (lf 3211625)) (node (lf 14563877015) (lf 4094124061) (lf 1126029664987136170) (lf 117658213859356)) (node (lf 1384489) (lf 128656552321162) (lf 66528305946681) (lf 1384489)) (node (lf 1360112928808026126) (lf 7852499029) (lf 3244331) (lf 1360112928808026126))))) (node (node (node (node (lf 1138823) (lf 96768768688294) (lf 14295916693) (lf 3440943)) (node (lf 11745222791) (lf 1396146674501828630) (lf 193520355475544) (lf 3178861)) (node (lf 1269787) (lf 8389107757) (lf 68727060930667) (lf 136349911810076)) (node (lf 7046832169) (lf 6241787981) (lf 1693419987324829752) (lf 7046832169))) (node (node (lf 13355835527) (lf 97318524526737) (lf 119311441748119) (lf 3506491)) (node (lf 10134659219) (lf 8120639543) (lf 128108608413863) (lf 3252619)) (node (lf 1269903) (lf 1679561) (lf 1080994218401956012) (lf 117660227125306)) (node (lf 32438747488267) (lf 12322848423588720623630) (lf 1711436585663037532) (lf 32438747488267))) (node (node (lf 2885902347) (lf 32439284424723) (lf 8120901657) (lf 3162439)) (node (lf 954862087250813074) (lf 1116994424628740248) (lf 136905372803303) (lf 83572547584016)) (node (lf 1482921) (lf 1035941177416278150) (lf 132506990739632) (lf 128657222615126)) (node (lf 1053944579064430763) (lf 7583965261) (lf 2056415) (lf 1053944579064430763))) (node (node (lf 1171471) (lf 7852171285) (lf 6241755165) (lf 3440993)) (node (lf 12282159251) (lf 138001260109995) (lf 1630362445917274154) (lf 113259898847256)) (node (lf 127005338443943) (lf 15638143177) (lf 13724936103172250435636) (lf 136355548954736)) (node (lf 12685025453) (lf 5704933395) (lf 3293467) (lf 12685025453)))) (node (node (node (lf 2617319431) (lf 1450033) (lf 16443482325) (lf 3326259)) (node (lf 7600842263877932630150) (lf 101717107957911) (lf 1859683) (lf 3285391)) (node (lf 10537361547) (lf 103916399599773) (lf 13429788191944845393964) (lf 131953073193006)) (node (lf 11342766217) (lf 14027432139) (lf 136905574121688) (lf 11342766217))) (node (node (lf 7305658333200028598407) (lf 132503030849681) (lf 999917878962176150) (lf 3408193)) (node (lf 10403111059) (lf 8120639529) (lf 1044962122311188646) (lf 3187075)) (node (lf 1826959) (lf 1630279) (lf 62129722695729) (lf 131953878499386)) (node (lf 10994736874783114616842) (lf 113813078204559) (lf 139105067245805) (lf 10994736874783114616842))) (node (node (lf 10403045515) (lf 102816619602099) (lf 119311441666201) (lf 3457359)) (node (lf 47832447000599) (lf 33539064487979) (lf 136904835915945) (lf 102264245534736)) (node (lf 30239724216359) (lf 7047028807) (lf 7852548179) (lf 1884262)) (node (lf 3288703019) (lf 7583965201) (lf 3293443) (lf 3288703019))) (node (node (lf 9731956875) (lf 16443154611) (lf 139103053652125) (lf 3162467)) (node (lf 14429642887) (lf 1126003273486450842) (lf 138004616011979) (lf 128653061865496)) (node (lf 127005875364007) (lf 58829174300683) (lf 139104664330421) (lf 127005875364007)) (node (lf 8707709976289488486540) (lf 14228807826) (lf 3227941) (lf 8707709976289488486540)))) (node (node (node (lf 4764852231) (lf 7583703087) (lf 48934106587207) (lf 3473719)) (node (lf 14026940559) (lf 101167352135846) (lf 1917155) (lf 3506545)) (node (lf 12550627475) (lf 851282596235411612) (lf 132507057873069) (lf 117659958689846)) (node (lf 12416524425) (lf 14832771277) (lf 136904768684216) (lf 12416524425))) (node (node (lf 900803498022609030) (lf 1080961229026328744) (lf 1777753) (lf 3522881)) (node (lf 14161240211) (lf 136901614297269) (lf 66528037642343) (lf 3416479)) (node (lf 122056126677134) (lf 127007486189767) (lf 1657386792527921200) (lf 1687630)) (node (lf 129204361732267) (lf 999913480378695822) (lf 139104664527037) (lf 129204361732267))) (node (node (lf 13624369291) (lf 100067639189650) (lf 977398781112287384) (lf 3277139)) (node (lf 10268893331) (lf 1414163272303001626) (lf 1117024664621465800) (lf 126453501706256)) (node (lf 56628540203047) (lf 5973286921) (lf 203417436438578) (lf 2064508)) (node (lf 4094042157) (lf 114912858284177) (lf 3482023) (lf 4094042157))) (node (node (lf 96216999387271) (lf 12685058197) (lf 1826911) (lf 3424615)) (node (lf 1253401) (lf 1548349) (lf 129207851638955) (lf 100066027552796)) (node (lf 1035923583082487942) (lf 129206509461643) (lf 138554908508340) (lf 1035923583082487942)) (node (lf 1360113478899417126) (lf 7852433491) (lf 3162407) (lf 1360113478899417126)))) (node (node (node (lf 11208302727) (lf 3288670225) (lf 12617996333166656897094) (lf 3359035)) (node (lf 1812127763) (lf 1515577) (lf 1612345848116297766) (lf 3178869)) (node (lf 10478164998020038606868) (lf 21475328056) (lf 139104396091565) (lf 131953610063926)) (node (lf 1400875) (lf 1695823) (lf 16846250171) (lf 1400875))) (node (node (lf 2885787659) (lf 1466419) (lf 5973401625) (lf 3227973)) (node (lf 99516339658901) (lf 136901614280857) (lf 66527500754985) (lf 3441023)) (node (lf 10537345169) (lf 118211393151111) (lf 132507057856689) (lf 136353267253326)) (node (lf 129205167055019) (lf 5436465225) (lf 1139548160517701820) (lf 129205167055019))) (node (node (lf 112709673787531) (lf 4094107701) (lf 1810525) (lf 3244381)) (node (lf 12282175639) (lf 138001394393267) (lf 1925227) (lf 138548129792016)) (node (lf 10847144907794660253702) (lf 13490512009) (lf 8121131093) (lf 138553901154406)) (node (lf 7315234829) (lf 941365585509941392) (lf 3293455) (lf 7315234829))) (node (node (lf 113811198713999) (lf 1499191) (lf 14967038159) (lf 3309929)) (node (lf 119307280507017) (lf 8389107771) (lf 1062978719843958954) (lf 1277980)) (node (lf 3288670247) (lf 1679437) (lf 66527500640313) (lf 3288670247)) (node (lf 97318524510375) (lf 7852433429) (lf 3309867) (lf 97318524510375))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b2e11182170d95 0xcb23b6c47b0749 0xd641da476f86c2 0x1aec33947718772) (w 0x19dc35686068ee7 0x1dde22386ec8eeb 0x1bc23bcc6bb0c59 0xed23bdc767088e)) (q (w 0x18da3bec07f07a6 0x1ddc3ae46378bb2 0x1dfe35686aa8eef 0xc8c2c187818c62) (w 0x113e227832c8f07 0x199a3c2c6bb0c05 0x161424586ab0d5a 0x1e1e25b85808d57))) (q (q (w 0x176e2ed86b90b89 0x198c3c4c6bb0d71 0x1e36245878b8b8a 0x187a3c7c7730d51) (w 0x1e46331861f8d76 0x1e4e3ad83cf0dad 0x128c3cac5d70cf1 0x1e660c682988f2f)) (q (w 0x17143c4c7890d51 0x180e3bc86028f37 0x1dba3cec023076d 0x1e861db879f871e) (w 0x1ae43d1c6bb0d21 0x1e9e2e2853b0f4b 0xf4e1e983d70659 0x17bc3d4c6a70d11)))) (q (q (q (w 0x1ea431f47ab8a1e 0x17823d4c3250a1e 0x1a5e34b85e18cd6 0x7da3d6c1bf0419) (w 0x1e1434847af82ae 0x1ece10b83228f63 0x1c12361c6c30b89 0xf3c24547b585fa)) (q (w 0x1ee623c87428f6f 0x7e23d0c7a10771 0x10f43c647bb8352 0x122c21e87428f7b) (w 0x15fe2bf853a8f7f 0x198c34883230916 0xcf43a747c18c5a 0x3c409b47c38e86))) (q (q (w 0x1f1e15382848f8b 0x171c1e883750761 0x1f2e17f831c8f93 0x1f362a583990a8d) (w 0x1f3e1ac83610865 0xcb2339c7a30ce5 0x1f461ac834707a2 0x141c3a982290a8d)) (q (w 0x144c2a247d38a0a 0x1f5e26385468fab 0x12b23cfc4010f3d 0x11442cb47d982de) (w 0x19a633586688fb7 0x1a5432747dd8c6a 0x194633586508c9f 0x18ba2eac5d50c29))))) (q (q (q (q (w 0x188230ac6b50d6e 0x45400646218d6e 0x1912089c7290226 0x1f7e2fa83250ba2) (w 0x17123f0c33d0761 0x112c22746bf8d7e 0x1f8e0b78206889f 0x1f96386808d0e6d)) (q (w 0x1f9e00680830e6d 0x7ec3f4c5d70c11 0x1aec30846338c66 0x1fae3c085848c23) (w 0xa243f6c6110c59 0x196e356865a8fdf 0x1b0232cc6bb0cb1 0x7ec2e286090d2a))) (q (q (w 0x182e2ec860a8c13 0xa2a3f8c16f0539 0x10f439047f38492 0x196433147178e2e) (w 0x1fde35b86b48feb 0x17b23fcc4510b25 0x186e0a1861b0d62 0xc923fdc08d0411)) (q (w 0x17442fa47fd8c76 0x98432285d18286 0x1a6c2ab4261864a 0x16742e445f58ba6) (w 0x20063c286628fff 0x323eec7dd0641 0x201608c8803822e 0x464403c081026d)))) (q (q (q (w 0x23424181369013 0x1eae3d581429017 0x1932406c24905ad 0x2046331880f8d76) (w 0x204e3a484c70e89 0x20560b384cb0961 0x16440bc16f0419 0x2141db83b50692)) (q (w 0xbfc17e87089033 0xc843bc86b88e13 0x1de618486b98b8a 0x206e39582fd0e01) (w 0x1d9240ec1bd0419 0x128240fc7030612 0x186c1594821896e 0x208e0de82088c37))) (q (q (w 0xc540914825810a 0xfac217482788de 0x136a225c44b1053 0x20ae2a4854706c6) (w 0xa62416c26f04b1 0x20c606c882f84aa 0x20ce1b083670a95 0xee41b0838f07c1)) (q (w 0x175c3494835876e 0x20de1cc852a8d27 0x20e6194832b07c1 0xb1e1648147058d) (w 0xc8a164c2150645 0x1a72319c2150c66 0xe3c1be469d8d5a 0x20f61db83b91077)))))) (q (q (q (q (q (w 0xb1234cc6bb0d31 0x16aa35dc1450292 0x174c35a883f8aba 0x2106004811a8ba7) (w 0x1d3a421c1930469 0x211e38c884582ae 0x184a424c6990d21 0x161a425c69b0d6e)) (q (w 0x11ec39b484d8d52 0x1e463c8848c909f 0x2146134827105dd 0x172a429c62d063d) (w 0x142f588558d5e 0x68c0d588578286 0x216e2af858490b3 0x128a42ec6b70d35))) (q (q (w 0x212c145485f829a 0xa9c3b1484b8aaa 0x218e2ae875690c3 0x180e0fc86030641) (w 0xa52432c21505fe 0x172c0024867847e 0xd641a445cb8b9a 0x19d631086748b9b)) (q (w 0x155a434c02b076d 0x17341da486b8aba 0x124427445cd8772 0x21b631285d70d0a) (w 0x1812437c1e10395 0x21bc10548718d6e 0x9241434873841a 0xa9415386f290eb)))) (q (q (q (w 0x1cc40d4871090ef 0x21e61ea832c8e23 0x7f243dc24905b5 0x1764314487d82ae) (w 0x18a60ab84a28bb3 0x185a43fc61f0d65 0x15c28145d78bae 0x14c281488180aa)) (q (w 0xa9c191488380a2 0xf3c10c853a910b 0x222628984fc910f 0x16f2326c7a30c99) (w 0x16e23d1c55b05ee 0x4e437f488b8a26 0x21264248558911b 0x1a6a447c40b0ae9))) (q (q (w 0x1a54342469b90e2 0x78c0f382088d0b 0x21c60c582088d2b 0x21ea2ebc5d70cf1) (w 0x55c0d484a30cea 0x1adc34146758922 0x1a0e1ec81408cf3 0x149a448c3d5076d)) (q (w 0x176416a48938a82 0x1ec63d881f8912b 0x213c1cf80890fcd 0x226628284e2912f) (w 0x16fa44dc1170e51 0x1abc32a489d881e 0x192e357864a8cab 0x1b6a44fc55d0e81))))) (q (q (q (q (w 0x85c387c70f042a 0x1b2c38748a183e2 0x228e28385ac8e1f 0x22960448029026d) (w 0xd1a453c477026d 0x10d421788a986b6 0x22b600483ee9157 0x19da457c5070a71)) (q (w 0x1dd425146778d5a 0x1dd63cc81768d5b 0x10d23ccc33d0771 0xed2458c029005a) (w 0x1a6c2ac48b3811a 0x22d60a4823c8d37 0x136a3cfc79f0865 0x22de2a28549032a))) (q (q (w 0x22e620583690659 0x10d245dc05706f9 0x11dc2e448bd867e 0x230611f829c917f) (w 0x15da461c1450595 0x23162c7859704ea 0x231e2ae84410b09 0x8e611d81450471)) (q (w 0xa7c11dc4b50b2d 0x232e20183ee9193 0x163c2c9819909b1 0x14ec33984a0919b) (w 0x64c0ca85968ce7 0x82c10681b5047a 0x23460e0820c919f 0xee23d8c7b10a71)))) (q (q (q (w 0x1dd414e48d3811a 0x1442a863a8eeb 0x10041f7463b864a 0x10d446ac43310ab) (w 0x236625a859091af 0x16e23efc7df0285 0xd6c1a248db8816 0x11cc195847491bb)) (q (w 0x163c0cc859288e7 0x10d41ad842e88eb 0xa1c3f6832291bf 0x238612882988fdb) (w 0x1e262e287890b09 0x1e2c24348e38aba 0xd8c1ac84b091cb 0x23a6184831e91cf))) (q (q (w 0x14a23f5c7eb063d 0x10a420948eb8736 0x156c2c048ed8856 0x141c27148ef896a) (w 0x841af803a91e3 0x152a1afc1970043 0x1fd424548f3898e 0x12d42a547f58846)) (q (w 0xc8c2c3820f11eb 0x7ac47548f78562 0x52a47cc54b0a8a 0x5c40b3800d036a) (w 0x11fc19e843491f7 0x21c6438820c91fb 0x23fe02b804f0769 0x14661b9851909f5))))))) (q (q (q (q (q (q (w 0x240625c83cb0a69 0x240e0b584cb0959 0x5da482c3bf0915 0x1af42e249078316) (w 0x242e23488e49213 0x171435a86b70d79 0xc9235bc5a70d6b 0x1acc2d446458c8a)) (q (w 0x243630a85ac8d7b 0x1fd2487c53d0b1d 0x19ac32e4911819e 0x244e2ec86c48cbb) (w 0x16b216dc5c505b6 0x21fe18082d710fe 0x1b1430cc6390c31 0x10ba31cc5c5050e))) (q (q (w 0xec248ac42d0056 0xa2a48bc3b5004e 0xd1c21649198c32 0x245c1a44915922a) (w 0xd241d9491b8762 0x1e6c3c3491d88fe 0xa6401481768f37 0x1e942e2491f852e)) (q (w 0x248625b849c8f4b 0xa62491c1930535 0x6342cb49258166 0x12b2493c4cf095a) (w 0x24ae267892982d6 0xd1231fc63f0649 0x24b625584ad005a 0x163a497c3410965)))) (q (q (q (w 0x941db4931898e 0x24d60c884d89267 0xc9249bc55b0b55 0x76c3d446438c86) (w 0x128c0c184c49273 0x244c2e24183893a 0x13ec02c837a9227 0x244c16b493b89fa)) (q (w 0x24f619e842c9227 0xea249fc4c70a89 0xa941914941865e 0xa6401482969287) (w 0x22ce24188b2928b 0x234a3f0c47f0fc1 0x36c22548d38906 0x18e031882681b7))) (q (q (w 0x2292225c47f1179 0x20446848278906 0x22f62408136914b 0x1fd23dfc7b90f7d) (w 0x10fc48847f588f2 0x233e04088ce91a3 0x50a002c5cf0009 0x17b40a145cf8bd6)) (q (w 0x17b62f781428bd7 0x50a2f7c5f10285 0x18f419241438be6 0xc9632083248be3) (w 0x17122f9c6c50b89 0x19ac2f445c58d82 0x18f6357866e8bd3 0x178a320c6af0c8d))))) (q (q (q (q (w 0x1abc2f245e38d5e 0x17de35785f68bcb 0x17aa2fdc6af0bf5 0x1ac42f845eb8d62) (w 0x17b635385ec8be3 0x17ba31fc6a70c7d 0x1a3c19245ef8d1e 0x177633085dc864b)) (q (w 0x179a2efc6610bbd 0x198400245e78cc2 0x190e3308642800b 0x183a300c62b0c01) (w 0x18ac30e460f8c56 0x18ae1cc88928c3b 0x152a323c0071031 0x14a40f5814509b6))) (q (q (w 0xc6c2c14661916e 0x1fdc35485370b52 0x171448485db0d26 0x19be17e831e8cd7) (w 0x1f7a347c39b0a91 0x1dd2353c4bd097e 0x722357c0090166 0x1ac617a82ef03c6)) (q (w 0x18b2360c00b016e 0x1e9429c46c58bb6 0x224e28e88b69033 0xec4488c05306f9) (w 0x7ac2944947876e 0xbba4a4c5450a96 0xc1c2e8494b8222 0x253e3628322929b)))) (q (q (q (w 0x722486c90d0641 0x18b4190495180a2 0xc8c3c0858692a7 0x151410784b50f03) (w 0x83c48649558a92 0x131c2a2854b0a0a 0x255e2838818921b 0x95a4acc18b052d)) (q (w 0x256e17882ed022e 0x1c4aec349076d 0x246c1be895f80a6 0x258e067842092c3) (w 0x24ea4b2c0250019 0x19f426049678a26 0x20c4ae467d8bd6 0xe4082495d800e))) (q (q (w 0x1e963d2853492d3 0x24b24b5c5070a69 0x156c2c9496d898e 0x25c617f86b892df) (w 0x16fa357c0b90d5d 0x9e42ba497384f2 0x13ea4bac5b90b7e 0x19a424549778722)) (q (w 0x12042e449798c6a 0x13060c484c092f7 0x25f624080e1085d 0x11b6236846f0659) (w 0x236a237c5d10d19 0x141c2d348db8812 0x10b405983ee8b4f 0x1324255497f8866)))))) (q (q (q (q (q (w 0x260e24785549303 0x15124c2c59f0b91 0x151a4c3c35d06b2 0x10ca4c4c54906c6) (w 0xe0c1d2498b81ca 0x13042c2498d870e 0x197c23544c18b02 0x1141b8446b8c7e)) (q (w 0x24e21b8c3a9074a 0x12dc29a853b071a 0xe341c184e2874b 0x197e2e886808a6b) (w 0xe9a2d3c55d0b4d 0xd7425643a786da 0xc440e449398966 0xd0c219498f85ea))) (q (q (w 0xbc413582569323 0x1f524cac2f51327 0xa624cbc36106ce 0xabc3e54999816a) (w 0x2e4360499b8442 0x1e243d1831e8d83 0xa7c2ad85908f13 0x18dc3fb831f0b56)) (q (w 0xeec244866d0cca 0x17f40d747a3921a 0x3bc4c841af8bda 0x17f626387a28bdb) (w 0x1ff23d1c78b0911 0x5d21b8c3710c96 0x192e25684ab005a 0xa7414d826904b1)))) (q (q (q (w 0x26760768173121b 0xcee19d844d0865 0xa7c4cfc4370b25 0x25024d0c31f11ca) (w 0x250609b843300ce 0xcb24d1c4d10659 0x12aa4d2c44d0892 0xd6c49649a7899a)) (q (w 0x114c19649a98956 0xe5c3b749ab88aa 0x1344462476f8812 0xbfc18f49ad8652) (w 0x26c617f8320935f 0x1642433c29f10cd 0x16f24d9c56b056e 0x95a4dac56b061a))) (q (q (w 0x23124dbc2f1016a 0x154a4dcc32906c6 0x12444ddc6bf0d3a 0x26fe1e08488937b) (w 0x16fa4e0c2550539 0x270e2cd851b062a 0x165a4e2c59b0b91 0x272626789c78576)) (q (w 0x134c2a381930b2d 0x78411a49cb8a26 0x273e0338136939b 0x122a4e8c4810859) (w 0x8c42a649d38782 0xbfc2fe49d58a42 0x275e15e85928bfb 0x16ea4b5c3c112d5))))) (q (q (q (q (w 0x145419649d98a3e 0x277619e84aa93b7 0x277e1d8835b1235 0x12724f0c1e50389) (w 0x15b42c949e38922 0x8942f5860c93cb 0xcfc3ce8432844b 0xca42b488cc8c1b)) (q (w 0x2336202832c8f3b 0x279e26984c702ed 0x27a628b82310a91 0x215a4b1c43f12c5) (w 0x2c417749eb8082 0x27be2cd888a93db 0x27c6194833512fd 0x19224f9c0510769))) (q (q (w 0xca423845f18be2 0x87411085d08c93 0x12fc0a9849e93eb 0x27de1ae83b0897f) (w 0x10ba4fcc3770769 0xe4c2a249fb81d6 0xf4426387e113fb 0x28061b983b093ff)) (q (w 0xcb2501c3d110f1 0x236e289899711b6 0xcf43f08911076d 0x281619a89469223) (w 0x122a4fec9fd1291 0x6b42744a07887a 0x282e0b9892e9413 0x11fc21980b31279)))) (q (q (q (w 0x2bc47e4a0d867a 0x120c1db4a0f816e 0x269a509c07d1423 0xeec3c64337866e) (w 0x28561cc832c934f 0x174250bc3930761 0xcac2934a19855a 0x161c29983229437)) (q (w 0x19a43bf862d0916 0x287636186bf0bb6 0xa5a3f5c55d0fd5 0xbdc35c4a1f847e) (w 0xd6c4cb89469443 0x183c3224997864e 0x15ac2c9424d849a 0x16e43b7858e8c1f))) (q (q (w 0xb662ec82d89447 0x2896196839b0a89 0x1a8a513c4c70955 0x174c3324a29800a) (w 0x102c2bb45d3890e 0x28ae13c85908ccb 0xa5c14d80e704b1 0x28be059800c945b)) (q (w 0x6c2518c33f0865 0xbc22fdc5cf0bf6 0xfec1304a33837a 0x47c0c281d90716) (w 0x43400641d98242 0xfee158872084c3 0x1e8251ac1bf05e9 0x112c19f84330802)))))))) (q (q (q (q (q (q (q (w 0x98608782608f43 0x1c8251bc1c305e9 0xc1418f4a398aba 0x84c2e74a3b855a) (w 0xe242884a3d8422 0xbe4155831e947f 0x84410981428557 0xd7c0cd85969483)) (q (w 0x9ac17a4a438042 0xbf44a94a4585e2 0xc4c17849538bb6 0x292603b820a948f) (w 0x822525c22f0411 0x8a410445418a82 0x21c40bc820c949b 0x29461588584949f))) (q (q (w 0x82a529c59d0b7d 0x59c2564a55845e 0x296604683b694af 0x140c27e839306f5) (w 0x1164194845a94b7 0x85c25b878088b3 0x161c3c784a088b7 0x5e23c0c2b1096e)) (q (w 0x59c103478f8322 0xbc405a82ec94bb 0x29860f3854894bf 0xec2531c4970965) (w 0x156c2ca4a6587aa 0x299e13782568b2b 0x20aa2ebc5d70945 0x7e2534c1450452)))) (q (q (q (w 0xa4c17a4a6b8c16 0x1fb615287ec94db 0x323f7c7ef0645 0x5140e54a6f8162) (w 0x29c64398a4f02f2 0xeda539ca4f00aa 0x29d6469883b9076 0x1df6081877d0281)) (q (w 0xeda53bc2bd0281 0xcfc22588d30f3e 0x29ee0e8885694f3 0xa6a53ec1bd1329) (w 0x9243f64a7f82de 0x2340778a788fdb 0xd7c04d814094f3 0x21bc14c83950206))) (q (q (w 0xeac27c8a7106fa 0x1e0415b875486bf 0x8bc11387530296 0xa6408181410dd6) (w 0x21c45278209029a 0x10dc45f835f041a 0x1d3c21a842f065e 0x283c08680b5016e)) (q (w 0x4dc4028057001a 0x11e43a18a79011a 0x5021afc477109e 0x82414c80990206) (w 0xf643a9486f949e 0xcbc45981410f02 0x4341af88d30f86 0x4dc05b842f086e))))) (q (q (q (q (w 0x11e43a1884f011a 0x26943aa86eb08ee 0xa640a681030efa 0x2d405b842f053a) (w 0xd7c0068137021a 0x11e43a1847714f2 0x1e423bec84f011a 0x166c3ab887b08d2)) (q (w 0x67c3be871914e6 0x2014394810710de 0x22cc1dd88d3067a 0x43437f80b506be) (w 0x3405b842f086e 0x213c046813714f2 0x172423b84790e86 0x2640a0477d88ee))) (q (q (w 0x1d4c25b86728f03 0x113c22883d10eaa 0xeec3e1832f0f02 0x11e43a188d3021e) (w 0x824107820d029a 0x22cc09b877d00aa 0x11dc427808d06be 0x9b408281408ce7)) (q (w 0x2c402828d04b2 0xcf4527820d021e 0x22cc10480990072 0x29e41af88d3066a) (w 0x4dc3be805510e2 0x1d0c339884f011a 0x1d4a136c47708f2 0x1dcc11484a1096e)))) (q (q (q (w 0xc8c15a862d0296 0xa7c53b81410eaa 0x83c04c826d0532 0x21c45278209029a) (w 0x1df40878055041a 0x22cc19787c3067a 0x23409b835f11a6 0x213c23c874314f2)) (q (w 0x164527426d88ee 0xd7e1db83b5067a 0x38437580cb0fd9 0x293c0de87290e32) (w 0x3a4006808d01e2 0x9b4427847714f2 0x19ce10784790e86 0x5343b9c2a50fdd))) (q (q (w 0xcf44698059041a 0x32c046820f0ce6 0x3c438c80e10dd6 0x29e413680e9001a) (w 0x11dc42784790e86 0x12442eb828a8ce7 0x234c19787c30492 0x5340e080590ea2)) (q (w 0x209410582090e52 0x1c64065808d0ce6 0x9b4074800d01e2 0x213c23c874314f2) (w 0x3a4006426d88ee 0x6440ba45d781de 0xa12339c4ab0966 0x18b4308877d8492)))))) (q (q (q (q (q (w 0x10ca3c0c1570646 0x1e4619f844b0802 0x1e0615282150f01 0x1fb628189e109f5) (w 0x16423f7c33d0965 0xcf4339482589b2 0x1d5c234887e90df 0x140c27f859b0a0a)) (q (w 0x1c3412486750ea2 0x96414c487b84da 0x24340bb8147031a 0x125443d871910ff) (w 0xee419787c3067a 0x154083841508ee 0x1ca408786ff00ae 0x9b4092800d0232))) (q (q (w 0x5640a8885690f7 0x1d4423b89c493c3 0xd4c0c487de94e3 0x99c1ff838b03be) (w 0x123414285ab0b5a 0x1acc250811f0242 0x1e542f486690baa 0x189431386230c3e)) (q (w 0x11a4180824905ae 0x55c0838a710eae 0x1c6433a826d0e1a 0xcbc21b870d0dfe) (w 0x1d3c3ba8435085e 0x226c08680b5016e 0x41c136887b141e 0x11c208fc477024a)))) (q (q (q (w 0x4862de85bb0736 0x47c22587911159 0x229c08fc477024a 0x77e24a84fe824b) (w 0x85c37581570ee5 0x384065826d0e1a 0x99e08f8477026e 0x1c621c5c5f10665)) (q (w 0x11dc08f87c504ce 0xffe30581f684cf 0x125a246c2171285 0x3a400685f186ee) (w 0x47c3e280ef0ce6 0x1d3c3cc826d067a 0x1c3230fc47704ce 0x1e7c47e462584da))) (q (q (w 0xcf43cc83b70c3e 0x99e23b82670e9e 0x187e1db87c910f1 0x1f4419683750769) (w 0x187e30f833d066a 0x128433d86190fe5 0xcbc19e874f02ae 0x11dc08f87c50e32)) (q (w 0x12d409280cb0c4a 0xbdc43682d48c4f 0x19cc2e182490e9e 0x1d4424b85a10352) (w 0xddc29e84050806 0xee41db842d06da 0x1c6413682cd0c4e 0x187c312811f0f8a))))) (q (q (q (q (w 0x3bc074800d0b92 0x11dc1338753024a 0x185c15282888a7b 0x55c248849f0f2a) (w 0x1d4424b886f0e9e 0x12d429e87290b3e 0x47c3e2871904da 0x38437580cb0c4a)) (q (w 0x11dc09280ef0b92 0xaa42cb87548a7b 0x12443a84627853e 0xf643c086d48ceb) (w 0x26141bb8729076a 0x1dce31284770cea 0xa2430b87950946 0x10b43a7832f02ae))) (q (q (w 0x32c3128405127a 0x3a400685c90c3e 0x14f431382670ea6 0x49407780e10dd6) (w 0x47c23b87c50e32 0x1e7e2cd88628f03 0x6a41dc836d09d1 0x16742518729065e)) (q (w 0x15743a787570922 0x189423b849713ba 0xcf425847c98ea2 0x18940a681570e9e) (w 0x1e642f8886e8fe7 0xf8c3e485528be3 0x19d4251832f085a 0x1e543c0858f0eaa)))) (q (q (q (w 0x184c42e86170d0a 0x189c06587f30512 0x1c6407086eb0a7a 0x342e485f10e9e) (w 0x1f1409280ef01d2 0x184e23b826d023e 0x1ca412487731095 0x1d3c30989850f3e)) (q (w 0x163c3aa87f30be2 0x1c64136853d0f02 0x1bac065811f0f8a 0x3a400685c901c2) (w 0x99c3a9812501de 0x12d43e4453d88ee 0x1a1435485850b0e 0xa2430b86110f2a))) (q (q (w 0x10dc065862502ae 0x187c22487550552 0x1c6407086eb0b92 0xee41bb811f0f8a) (w 0x10a407780e9001a 0x1d4c23b81250a7a 0x125c437426784ce 0xee41bb82670e9e)) (q (w 0x1f14136853d0852 0x3a40068477023e 0x10ca08fc12501de 0x213a092c36706ba) (w 0x9c454411f823e 0x116a133c435085e 0x9c259445b8562 0x15742c1453d804a))))))) (q (q (q (q (q (q (w 0x1bac21b845a8be3 0x11dc1f580db085e 0x47c44b86250256 0x184e44b811e81b7) (w 0x185e0ab86ad10f9 0x187e19387cf1409 0x1d4c0c981990a95 0xcb43aa80db0596)) (q (w 0x9441d6861f134a 0x1dd405c842f0206 0x184c136884f0112 0x185c38c829b08ee) (w 0x19c312874f065e 0x52a06dc11f0256 0x11740a082bb00c6 0x10bc08180db0656))) (q (q (w 0xa6c12880ab0172 0xcbc30b87190eea 0x1f4093806704da 0x1d3c31286130112) (w 0x47c095884f0c3e 0x92434d40db88ee 0x2e43ba871910fa 0x168406d843507c6)) (q (w 0x4ac033826d08ee 0x184c08f884f0112 0x6a4166874f117e 0x1d3c24887510c4a) (w 0x8540fd40db8ea2 0xcbc251867b0c16 0x1c6421a8157024f 0x19c23b82550172)))) (q (q (q (w 0x1f436a86250256 0x49a30bc11f109e 0x213c03e86d500ce 0x49e3128157023e) (w 0x1d4c1e88a170a91 0x189423b820f0432 0xccc06682888c4f 0x164432086eb053e)) (q (w 0xd3c3aa87fd08a2 0x156c2ae8563096a 0x19dc2a984a3093e 0x1814303885d0baa) (w 0xcb41bf862703f6 0x10d421983e30802 0x1dd438c8157024e 0x16743ab84910c2e))) (q (q (w 0x1d4430f80db0e52 0x9b431286d50e9e 0x11dc0958067082a 0x213c044807d073e) (w 0x33645f8613023e 0x189c3a988330659 0x1b54312820f0432 0x10d4200884f00fa)) (q (w 0x11dc08f812b0866 0x1e1431689b081b7 0x1c640ab80db03f6 0x9b421a80b90eea) (w 0x22423b812b00ce 0x47c42786250c26 0x1ca42cd87570e9e 0x8544d841278b3e))))) (q (q (q (q (w 0x18943c2862d0667 0x166c3ab807d0daa 0x22fc066859f0e52 0x215a2a9c84f023e) (w 0x1fdc28285a90aca 0x18bc0ac815109fe 0x7ec0cf81a70342 0x85443282ff0666)) (q (w 0x1ca409383af0aa6 0x1b543a78757092a 0x3342cd859f0c4a 0x1f40338613013a) (w 0x33645f811f109e 0x1d4c12488490a75 0xeec1e887290e32 0x28042cf829d01b6))) (q (q (w 0x49419684970172 0x1004247800d096a 0x12cc258843307c6 0x22fc066833d11fa) (w 0x22404184770256 0x36a066c11f109e 0x1ca206dc84f067a 0x125c2ac8249130a)) (q (w 0x9b413f8673091e 0x22447e83e3067a 0x217423b812b109e 0x53406d81fb0c0a) (w 0x47c0338625019a 0xa6414f863281b7 0x23f405c80db0e32 0x334006814d00ce)))) (q (q (q (w 0x189409580890106 0x47c427807d0daa 0x1d542bb859081b7 0x1d4c29584b70656) (w 0x1fb427f859b0a96 0x128c25084910ea2 0x634128874f029a 0x9540e2818b0322)) (q (w 0xcbc24a8177028a 0x2e421a83af075a 0x9b406d817b0eea 0x22404180cd001a) (w 0x47c427812b08ee 0x12c62a58752824f 0x19ec30581fb0432 0x2e421a83ad024e))) (q (q (w 0x5dc3ba81910316 0x189436a80db02f6 0x53403e806704da 0x22404180cd001a) (w 0x11dc08f812b109e 0x3b4073800c819b 0x47e4c782ee81b7 0x49e003800b01e9)) (q (w 0x294210cc0db026d 0x53450f426d8882 0x182c2ec81f705aa 0xa5c0768a6e8aa7) (w 0xce444845638536 0x25241ae83b68acb 0x131c256460587aa 0x184e0a681f68c0f)))))) (q (q (q (q (q (w 0x1ee230bc3bb11e9 0x124427240cd819a 0x20cc4ed46258352 0x18be0a688c08c4f) (w 0xd22319c39106f9 0xd6c1a4464186ba 0x1a6e24885548cf7 0x140a356c4d10a89)) (q (w 0xea23b9c4fd0726 0xf1429d47818662 0x1ee623484868f3f 0x13f23e4c1471049) (w 0x22542f947ed8a2e 0x25923fec2ff0fe7 0x20961048207009e 0x32424c25705d5))) (q (q (w 0x464178484b837a 0xbc452f8824909f 0x15d2436c1b310cb 0x21e62df85bb081e) (w 0x151c2a583990a51 0x35c08b813690f7 0x224609e823c90fb 0xbb244ac9390689)) (q (w 0x63410342ed84e2 0xc444ad48978326 0x227644e85749137 0x229e10681b710e5) (w 0x13f2454c51f14d1 0x146e2cd81b70a36 0x22b60d9869505e1 0x10cc1a3832907dd)))) (q (q (q (w 0xe9e40783a6917f 0x15ca176c26905d9 0xf3c39e4573913a 0x5b4106480f8786) (w 0x99c0b7808e913b 0x22fe42a88be91eb 0x23f638384470dc1 0x250e3aa84470dd5)) (q (w 0x26724b2c0b904b1 0x5b4486498f8012 0x276e24b84ac933b 0x2352502c5130a8d) (w 0x4da458c8b1005a 0x5b414e48d5810e 0x285e2cf8a5a941f 0x22c608c88b10019))) (q (q (w 0x287e03780750019 0x4da528c027026d 0x3bc5284a71811e 0x11a43ab4a518902) (w 0x157436f4a738dfe 0xbac058884894ef 0x2a06248871a94f3 0x2a0e2e482e90419)) (q (w 0x285a542c39b0a4d 0x2a142de4a17837e 0x82a543c5bb150b 0x276a544c53d02e2) (w 0xa410549db8b3e 0x2a365378a8b8046 0x103c236839708e1 0x2a460db87ec951f))))) (q (q (q (q (w 0x16442c983671269 0xca449a85969527 0x2a5654985770816 0x2a5e1ab800f0061) (w 0x74c54b85dd0285 0xf7a0e9c0910126 0x1440e54a978656 0x51444b8a998416)) (q (w 0x14da54dc193031a 0x2a7e10b8a9d896e 0xea41ab80110061 0x461e180930916) (w 0xc628989731115 0x222e2dd8a8f0b7d 0x16742b5830d0b75 0x2a3e06686c492e7))) (q (q (w 0xd1a550c3dd0659 0x2a8e1f7897f0012 0x12b23d2c5070f49 0x24741da4aa5899e) (w 0xd241c88946923b 0x170a553c5c71236 0x253a554c46d062a 0x1e5c2e24aab854a)) (q (w 0xd8c26e47978922 0x10f421f86f2955b 0x2ac622386e8955f 0x8224b2c26f12c9) (w 0x2ace1b184d90a86 0x2ad60a381631459 0x2ac65578ab10e95 0x2ade373843f0e69)))) (q (q (q (w 0x20b255cc26f052d 0x2452416c299016a 0x1bba55dc42d06ba 0x1441034abd887e) (w 0x2b0620283ee957f 0x82a1afc08506bd 0x102c3134abf957e 0x189e2cb887b0b22)) (q (w 0x2b0e0ca81910415 0xeda562c8050f89 0x1812559c6411566 0xdf43b84605864e) (w 0x134c43d4ac7864e 0x206611188189593 0x208a417c0e7105d 0x171c17848238102))) (q (q (w 0x2b2e08c81bd026e 0x2b3621183310e9d 0x2b3e21b85971561 0x115a2b7c56f0659) (w 0x18aa568c3270656 0x2dc465462b83d6 0x26d62ce89b49197 0x1e623e2c4810f89)) (q (w 0x11fc49e479988fe 0x27561ed89d4927b 0x1e42569c3d50d59 0x6dc526479188fe) (w 0xc62cd803095ab 0x1832507c0f3141d 0x11fc4f8460d88fe 0x265e1b0899693e3))))))))) (q (q (q (q (q (q (q (q (w 0x234246bc5c711ad 0x11fc48848d188f2 0x236e2cd88da9223 0x187a1afc00706bd) (w 0x514564461f88fe 0x2b5e2418a749593 0x250247ac02511e9 0x11ec4e949418902)) (q (w 0x4623d801093a7 0x27c24b1c47912c5 0x11ec4df49f1889a 0xd7e23f835e937f) (w 0x2b1253ec00b14f9 0x23456b4ac58902 0x1e8623f87a095b3 0x149a559c8711565))) (q (q (w 0x1ac1d4452783ca 0x2b6e23c83310786 0x127a56ec1dd0fbd 0x1c4204adf8922) (w 0xb4253878e9083 0x1d041e186de95c3 0x1b241e186fa95c7 0x2b9e0f281ca95cb)) (q (w 0x2b9a574c4f300b2 0x1282573c207157e 0x39c4704aeb8662 0xdee1c7837a95db) (w 0x5da577c26b0531 0x125a578c2590012 0x58c4154af3836e 0x5bc5494af582de)))) (q (q (q (w 0x20b6416813695ef 0x2be656c8ac70691 0x125a57dc0590b99 0x24e426e44f589ea) (w 0x2bb40a544dd895a 0x1d7c25b876a95fb 0x2c060b58a2c95ff 0x13f427d80590389)) (q (w 0x5762fc815c838b 0x1722261c65f0985 0x131c2c8465f8b42 0x2c1604485649607) (w 0x2c1e2b1816d0019 0xa5a584c2590529 0x9bc14c4b0b94de 0x1dcc2954b0d8b22))) (q (q (w 0x3b4486452b89fa 0x225644a84b2961f 0x17324ccc0e71331 0x202a588c00706ee) (w 0x2c4e58380db1332 0x22ca58ac0e7026d 0x22ce25688950a86 0x2c1a58bc4811155)) (q (w 0x6fc4324b198012 0x2c76202842e9637 0xea58fc1b7040d 0x58c14a4b2186d6) (w 0x2c9607282989647 0x16fa593c59d10f1 0x15cc4ec4b298a3e 0x1a5c0494b2b8a3e))))) (q (q (q (q (w 0x2cb6127814a8d2f 0x1da2597c4050aed 0xd8c4fb4b318aba 0x12dc2c149f789b2) (w 0x2c6e2cf8b1a9667 0x2cd6185824f05d5 0xa6259bc02b0535 0x2ce60148169165a)) (q (w 0x13f259dc59d0b75 0x15cc59d4b3d8b3e 0x2a165428b3a8ae7 0x2a1259fc2ed12b5) (w 0x286c2ba4a858b3a 0x286e542859d0ae6 0x2a1601280230535 0x2d061b183610b2d))) (q (q (w 0x2cd22bbc24f0aed 0x2bc14c4115822a 0x13f259ac25505d6 0x572295c52b03d6) (w 0x3ac14c415d8bd6 0x2d160b782969687 0xa6414d816b1659 0x2d261278a1a968f)) (q (w 0x165a41fc6b5107d 0x2d362c88b4b8cca 0x22ca5a7c0f114fd 0x205c105887300b2) (w 0x263c0b78895011a 0xaec0a548b3892e 0xc341774b51856e 0x58c14d4b538b3a)))) (q (q (q (w 0x14741ef4b558572 0x1c525abc5470a96 0xa5a5acc73902ae 0x166c4444b5b84a2) (w 0x2d76263864a9113 0x1d3a5afc9ab0b31 0x6a438e4b618922 0x20040fc4b638e26)) (q (w 0x14141b684e69003 0x2d961ff85f289cf 0x29ea5b3c0a50ab1 0x29ee0fd81f70086) (w 0xa2a5b4c2170641 0x98c0a14247848e 0x39c5834b6b8302 0x267e2ad899e96db))) (q (q (w 0x1eec38e81570eb1 0x64c11b4b6f83f6 0x253e153894e96e3 0x2dce15f82c10295) (w 0x230a5bac07b1495 0x59410548c38292 0x2de6230864296ef 0x25325bdc2b1063d)) (q (w 0x15743cd494d860a 0x1194230864496fb 0x2416222890496ff 0xa6a5bcc46516f1) (w 0x5c44974b8181c6 0x7e400a8160925f 0x640af416183ee 0x12b456184dc9707)))))) (q (q (q (q (q (w 0x173c2fb8160970b 0xc44186814a82c3 0x1ea61c687a8970f 0x2e2644181c10411) (w 0x13925adcb5b1459 0x13925c5c2cf0a5e 0x2141044b8d8d0a 0x2e4629e8894971f)) (q (w 0x2e4e045816d0415 0x21ea552c1671549 0x17ca5cac7d703ca 0x8a40a542d985b2) (w 0x1e7a5ccc22d172f 0xf0c3d14b9b8446 0x2e7e1e186d2973b 0x2e860668ab10f19))) (q (q (w 0xd961b583650a95 0x159a3c7c0250f1d 0x17dc2e74ba387ee 0x2e9e2698546974b) (w 0x2ea616084d30b31 0x147426989ab0b2d 0x147c0a54bab8582 0x2ebe06685f2975b)) (q (w 0xa945d8ca8f063d 0x2a3e54783229767 0x9244894bb5841e 0x2ede10b89709227) (w 0x26862f986371341 0x127c251834f0989 0x1fce0d487f2898b 0x15625dcc5691405)))) (q (q (q (w 0x124c5d1c5551746 0x173c2e8863d0d4a 0x2eee0d081f68c7b 0x29025dec5130a91) (w 0x134c0a54bbf96f2 0x7840f585009783 0x152c29089a29787 0xf6c55049a38a92)) (q (w 0xb525e2c9a31543 0x8c40a54bc78352 0x24dc4d04bc98466 0xa5c55f8a8c926f) (w 0x2a524d0c16f14fe 0x16ea546ca9304de 0x23da5e5c27504e2 0x262444549a7934e))) (q (q (w 0x2ed25e7c549179b 0x176c3e04bd1853e 0x2f5606c800c97a7 0x15ac26c83670b25) (w 0x6644944bd79366 0x1b1636287b29253 0x1442237c46f0a21 0xf742a54bd9870a)) (q (w 0x33451043dd8992 0x17225edc2170993 0x85c5104bdd8906 0x2f7e3528ba29443) (w 0x1e9a5f0c2170d71 0x19e427447a7896e 0x13125f1c4911212 0xa5a5f2c5d10d02))))) (q (q (q (q (w 0x12b25f3c26b04e2 0x151a5f4c1a90c26 0x1ac0fc46278c4e 0x79c18c4beb842a) (w 0x10f45ce873e97db 0x2e76539848311ca 0x2e725f7c2151109 0xc242e94b9d8272)) (q (w 0x10f409c86c914e6 0x2e765ce86df0dba 0x122421e83c30e7d 0x78c18c4bf1890e) (w 0xbc25f9c2ef05ea 0x4f45ce4bf583ca 0x1e2c5398486973b 0x1ad635a89368f17))) (q (q (w 0x7d449bc20b0e19 0x7d61078067029a 0xa8c5fbc21f0645 0x2fee21b810497f3) (w 0x1ad25fec3090df5 0x4e45ce86ff0612 0x1ad423486fe8d6b 0x79c3eb46b58272)) (q (w 0x2b8c3d14b9d83da 0x1ad45398483027a 0xc2437f46b58272 0x3006045820c97ff) (w 0x1b72601c2150d71 0x2fc42438c05887a 0x1c1c5728a0697e3 0x1dac5718a06980f)))) (q (q (q (w 0x281e5f88c0708d2 0x1b6a5f8c36b0071 0x203e40786d10782 0x15da603c43d0ea9) (w 0x18b41644c09881e 0xf0c39b4c0b8bb6 0x115a607c48b181b 0x164c2c8840906ce)) (q (w 0x134c119854a9823 0x82260ac3d91827 0x30660d98c17844e 0xfee43b83fb0dc5) (w 0x82a60dc3c30da9 0x164a60ec22b02c6 0x41260fc56b057e 0x55c3044c218192))) (q (q (w 0x30960c5864a9847 0xae4613c2b50295 0x26da615c2991853 0x26de2e3814903ca) (w 0x95c00581c914bd 0x171c4db8a870ad6 0x55c1988796936f 0x30be1e0878c985b)) (q (w 0x2fd62e3831117e9 0x2c4d58c1f04ad 0xbc44db81c90a3a 0x1e324dbcbf50b8e) (w 0x11d45d58437101e 0x16de18685b70296 0x206636888190e79 0x1b543a9806b0f61))))))) (q (q (q (q (q (q (w 0x144c40788a11032 0x16dc17889b7033e 0x1c345fa85050b8e 0x152440787a28b6f) (w 0x103c0f08471072e 0x16fc59d82f108be 0x1b52207c5c70622 0x2e9c0a544719806)) (q (w 0xbdc35c820f0e1e 0x2c2e381c914be 0x200424447b184ae 0x16fc178845f033e) (w 0xe9c31648018b8e 0xbdc16e83210a02 0xf0c10a806b1002 0xe9e2e387370daa))) (q (q (w 0x1ec21ffc3ff0cd9 0x16dc4b9840f074e 0x1ac30143a78e1a 0x1c3439b86d5042a) (w 0xbbc17a82f7033e 0x1ad424185c7074e 0xe9e09e81290272 0x7842b48bcd1345)) (q (w 0xc445fa82f113b2 0xc44594440f8b8e 0x180e5fa85728b6f 0x1cfc3688215129d) (w 0x25e45f747b18e2a 0x1c6436a843d0786 0x1ec638687b10eaa 0x200636e82a70d99)))) (q (q (q (w 0x2066190831f042a 0xe9c241813d0f61 0x22841ff848a874f 0x10dc22a8b57101e) (w 0x1c340c581910b2e 0x12223d8c14d057a 0x103c40788a107fe 0x2cb45fa85bf08be)) (q (w 0x171c178819f0f62 0x122a1ffc14d0e1a 0x2d5c40788a10fba 0x6442cb843708aa) (w 0xbdc188814b0316 0x93c15e870d07fe 0x103e035860887ff 0x4f414c83ff0535))) (q (q (w 0x120c15e8129025a 0x321ffc3a70d6a 0x308222aca1b0386 0x11545ab83291066) (w 0x2ce40c7818b0322 0xbc42b98bf50296 0xa6412788310b8e 0xbdc23844558536)) (q (w 0x52a22ac70d08aa 0x52c18885c70c06 0x4f422a82b9056a 0x120c09c8129025a) (w 0xe9e1ff83a70d6a 0x3221ffc5c712b5 0xf7a054c0a90822 0xc243b440c9872e))))) (q (q (q (q (w 0xd1c21844558e0a 0x12041d387428863 0x119c2318644874f 0x119e157894c88c7) (w 0x30aa238c309107d 0x17740084573965a 0x2fe437d814300d6 0x18dc17e82f905f6)) (q (w 0x1ae42f086510cd2 0x1b5410a86c30be6 0x3dc09c87190e1a 0x4f41d384830e52) (w 0xe9e1d387288023 0xbf4364840f0df5 0x1cdc03586d4881f 0x18b43c281fb0bbb))) (q (q (w 0x1b52207c40f0642 0x53420785f3842a 0x120c09c812d0536 0x1c3400883a7057a) (w 0x1ef43aa4011827a 0x120c39b86d50786 0x4609e87430022 0xe9e2318a19063d)) (q (w 0xa6a207c13d0da9 0x7ec191814d053e 0xa7c11f8b248c07 0x4624080108c13) (w 0x115235ac4c70b2d 0x2d4a364c31f0f66 0x2dfa3d8c14b165a 0x9bc0a547bd929a)))) (q (q (q (w 0x20c626985968fbb 0x253a388c7110ec5 0x6342564979842e 0x120c39b49b78332) (w 0x28662e38a5a93b3 0x20c250dc0dd0019 0x141c39e48318582 0xc2c0a54a5b8e76)) (q (w 0x1c54153873e9653 0x280c28a893e96af 0x131c2cb84531356 0x7840a54453857a) (w 0x2b7a5d5c195174f 0x2ccc3b14bcd82ae 0x1cc25fac7590ec2 0x2fe6395872f1666))) (q (q (w 0x300e39881a90ec5 0x308639781a90ec1 0x1c02615c3d10a91 0x30442de46258c4a) (w 0x1b9c223873e9863 0x30d622387309867 0x1daa307c2b70c1d 0x1b9261bc6f5088e)) (q (w 0x10fc3a64c35986a 0xf043bd4c398dea 0x30ee24384891866 0x1d0261ec43f0dd9) (w 0x15b422b4a5b94b6 0x71628981c4987f 0xa6c21a802d1155 0x1b544a18c0e9883)))))) (q (q (q (q (q (w 0x311602e809a9887 0x311e07580f30019 0x1da2624c0210135 0x6a43b24c4b91c6) (w 0x51c5804c4d8e66 0x1b6c53b87869603 0x10ca3c3c6dd0f26 0x176c4264a77867a)) (q (w 0x10d41ad845c909b 0x12dc426435b885e 0x223c58e857488bb 0x313e265887a963b) (w 0x2376015842911b9 0x28b2470c0d911c1 0x12dc4434c51952a 0x314e0168176910f))) (q (q (w 0x2bc648f8af11459 0x31563b08b310d35 0x1ada62bc3cf115d 0x101c0824c598a0e) (w 0x2b8c2348ae498b7 0x1bc421f874895c7 0x2af655e874698bb 0x317e372843f0e4d)) (q (w 0x3186370843f0df9 0x318e00681730ac5 0x319636e806b0e7d 0x22ea633c083026d) (w 0x66c59048bb8722 0x2a613d80a89643 0x2c12008c4770021 0x120c52c427b8906)))) (q (q (q (w 0x1e0623e878088ef 0x2b2a52cc2b71619 0x11ec4824acb8102 0x7162cd81c488f7) (w 0x2bba08fc59d023d 0x524595490584e2 0x11f623e8c2c95df 0x2be223cc479140d)) (q (w 0xd844dc4a078906 0x2be61188bc49373 0x2a5a582c3c30f01 0x31543ad4a978652) (w 0xf3c3c34b0d8ece 0x22c607888b08f0f 0x52a595ca9d0ea5 0x18943814bc583ca))) (q (q (w 0x1d6c56d873c8c4b 0x30b60f081c895b7 0x1b543aa88870ea5 0x238c57f48878e9e) (w 0x9540064aff909a 0x2bfe57f8c4a98ab 0x1c9a625c16f09b9 0xd9401c4727887a)) (q (w 0x31a60428b1086cb 0xa62635c43d0e99 0x8041da4c6d81e2 0x2cac3aa4c6f83be) (w 0x256448f4b2b8e9e 0x2a6654c820692b3 0x31c63b3843d0e91 0x1a9a393c7270e61))))) (q (q (q (q (w 0x5344104c738ac2 0x18bc2514c75865e 0x10cc1f1832f0ab2 0x9545a144a3885e) (w 0x31de0d9814a8c5f 0x1afc3bf87870f19 0x31e624884a28f0f 0x1ccc3978b7d0e55)) (q (w 0x31ee0b18abe96fb 0x1dec35484b70be1 0x2bfc2ed8777186e 0x17c415886ea8be3) (w 0x95407587748be3 0xed40f588368ef7 0xddc042820903be 0xac422e48378382))) (q (q (w 0x3263ec74f0dd6 0x1e1a63fc82f1012 0x1e1e3a985f1027a 0x2de44a68a410d71) (w 0x320625e88e516fe 0x19aa05ec0bd0209 0x1d143a384b70a0e 0x27d45bf85a68cd7)) (q (w 0x2c9414f832317ea 0x10bc1f18557047e 0x28ec2ae866b01ca 0x18b4222843d086e) (w 0x21742ed86b30d52 0x39463c45a79212 0x169c3af8c6b0eca 0x242442e8437130a)))) (q (q (q (w 0x26f22d3c6bf0cee 0x394217876107c6 0x1d6c5988c71130a 0x17c43c384370b4e) (w 0x157429885a88b4f 0x19ae3af82ff12e2 0x50c4fa82fb0d71 0x1e6c1fe86430c8a)) (q (w 0xab41e383cb0cd6 0x1e3447286b3055e 0x169c5be85db15fe 0x1a9c0ed86b88cd7) (w 0x119423085810b52 0x20fc35486b3055a 0x2cc43ad85db15fe 0x2df4335876905fe))) (q (q (w 0x18242ab466b8b4e 0x11943ef455797f2 0x266c17f821d0b56 0x28ec2ae855712e2) (w 0x10bc1f184450886 0x10f43a180e5086e 0x176c35986a90c5a 0x24322abc90910ba)) (q (w 0x1d7a304c29d0172 0x1afc33b88210aae 0x18240a68433065e 0x1d0c0728437085e) (w 0x169c33585f1087a 0xc443d845578ea6 0x5022d3c59d05e2 0x6e43d845f180f6)))))))) (q (q (q (q (q (q (q (w 0x14142e045a78b4e 0x156c22f82f7153e 0x1e6c47286b90d22 0x17062ce82170bb6) (w 0x170437682b10d89 0x2ac22e0c5570e1a 0x291c0a0466b81e2 0x167409b806f00a2)) (q (w 0x3433581190d8b 0x155c2e08ab10ef6 0x70c0dc8b488b83 0x155c2ce82f105de) (w 0xbba335c70d1442 0x1e14309478798aa 0xc8415c862d052a 0xbdc188819f0296))) (q (q (w 0x9543c382f516a6 0x16743358bd5001a 0x170438682170aae 0x2f822e0c753100a) (w 0xab456e46139036 0x1ecc54f83c7055e 0x2f8431686910f82 0x1e6a335c2170bb6)) (q (w 0xf2c33584430abe 0x19ae38682170f4e 0x85c09d879317a5 0x1c342e0866b0c26) (w 0x10f421787428b83 0x2bc0064613886e 0x17062e087528cd7 0x1f1406f8ab118f9)))) (q (q (q (w 0x1e4e2e08081026e 0x1c023d8cc2f0e6d 0x534107882112a6 0x164197820d0412) (w 0x1ca404283b5076e 0xeec35f86770f62 0x77454e47b18f1a 0x19144fa85d10d72)) (q (w 0x1e6c15782ad07fa 0x1e6e2ed869108ba 0x19dc410814d1219 0x10cc197874f0d7e) (w 0x10dc21e874301e2 0x2c08c810f0f62 0xf1c1e5879a8f63 0x17023cdc78d11ca))) (q (q (w 0x2c8a3c9c7930f62 0xc4418f814b053e 0x1e1c5ea8b5305ee 0x167400686e904aa) (w 0xa7c317800c8f63 0x1ec43c382f7063e 0x18b43cd843d088e 0xe9a3d8c59d0bb6)) (q (w 0x2394316821d0796 0xe9e2ed86b90f1a 0x1ddc3a282b91649 0x1c040be83a7087a) (w 0xbdc18983110296 0x3412a878716a6 0x18221d3c59d0f62 0x3ac309843318ea))))) (q (q (q (q (w 0x10dc21e8743001a 0x1d3c35f86770f36 0x17042ab83a70797 0x95417a43a78f26) (w 0x1e4c4014557837e 0xe9e3c983cb074e 0x1d4a1e5c59b0a05 0xbec35343a7874e)) (q (w 0xac45bd82ab109a 0x1d52281c5db0c5a 0x2043e243a7874e 0x108c47b86e88b83) (w 0x18dc32c877f065e 0x19b43318667076e 0x2ac40a0848707b2 0x20c09b80cb01be))) (q (q (w 0x1cd409e8b9e8ccf 0x1e8c472843d1562 0x37c0a046678cce 0x4dc06f86ea8cdb) (w 0x1b12374c08311ee 0xf0c06586d5027a 0xeec3748737159a 0x1e3431686a90cba)) (q (w 0x1d0c2ed843d0d86 0x48a333c66714e6 0x4545cb46c58822 0x6f4040882310e2) (w 0x454605870c822b 0x4e437586d50562 0x4561d386670276 0x3c404188bf04cd)))) (q (q (q (w 0x45608a800b0f8a 0x27ca032c3d100c9 0x1c4525466780b2 0x1bfc53984708dd3) (w 0x1dec00644718eae 0x167c2ab800c8eef 0x16041578c808aaf 0x1dfc2ae88e31476)) (q (w 0x1e4e2ed862d0d7e 0x144c4ba8329116d 0x1e4c3ab859d023e 0x23943c6845f0776) (w 0x1c343bb8743087a 0x343a78255074e 0x12f41264777822a 0x28ec23085810aaa))) (q (q (w 0x36414a424d8aba 0x52c37581630572 0x1d5c4548b5311ee 0x1e3429a83bb049a) (w 0x274166827f11ca 0x1a743bf849104aa 0x19e42ed862d0d7e 0x128a126c74f1212)) (q (w 0x10f44a1874317aa 0x19dc34e824d086e 0x155c3a884910d7e 0x343a783a70eee) (w 0x3c443f4115822a 0x22aa2abc00b049b 0x32c4034777917e 0x1ec61578bf68f37)))))) (q (q (q (q (q (w 0xe41148c270209 0x13fa401c6e90412 0xddc04283b50a82 0x8543dd45418382) (w 0x224e449832c9043 0xeec4f788ef0fa9 0x23943c6877f08be 0x8b463d48bf8d7e)) (q (w 0x25d621b84a291df 0x71444481e315dd 0xe4c45b499b8b36 0x26f64a383b1064e) (w 0x224e19583d11125 0x964137826b0b85 0xec4198873693df 0x151425a8641093a))) (q (q (w 0x13941b685050e9e 0xeec0d4849117c6 0x1e343a886770cf2 0x1d5c45f86bf1212) (w 0x10f4394874f0f26 0x16a40ed86a68763 0xbfc4b88a3b0b02 0x1aa431684610aba)) (q (w 0x23941c385db0d66 0x190c5b544618f1a 0x1b54426849f079a 0x67c0d286e90d4e) (w 0x155428283e509ca 0x10f411f89ef0ab2 0x19e435f869d0cee 0x1a9e24887291212)))) (q (q (q (w 0xcbc19889bd0e6d 0x37c14a814d0f2e 0x1bac12e82b50d4e 0x22fc47b814b0ea2) (w 0xeec23087571152 0x18b4354845f070e 0x1d3c2ed88e50f1a 0x34477843d0e52)) (q (w 0xe9c3a183b10e1a 0x8b40b182068d4f 0x94415a829891df 0x1bac06c88ef0296) (w 0x22a445f88f70396 0x18b435483bb0eae 0x1d3c2ed878d08c2 0x2c3a1843d0e52))) (q (q (w 0x1d0c1d8870d0d4e 0x2efa45fc115074e 0x25c451d883f088a 0x176c31682ff0f26) (w 0x22ac4cb88b68f27 0xeec07586af0946 0x1afc34e86770f1a 0x9340758975074e)) (q (w 0x6a424884e50a0a 0x1e4c3ab899b0ea2 0x242433b869d0cf2 0x1d3c1d3870d0d7e) (w 0x1f7a126c4950e52 0x110c2228465055e 0x20fc18f85a903b6 0xbfc4b884611476))))) (q (q (q (q (w 0x176c359862d0aba 0x187c449844e88c3 0x271407287770946 0x1bac4a189a6889f) (w 0x27143a88491089e 0x19dc34e84610eae 0x176c35f862d0d52 0x1baa227c74f074e)) (q (w 0xad429a885b0a06 0x10dc14c88e5053e 0x12440a584a304a2 0x27140e5875111de) (w 0x1a7433c87571152 0x242423086a90cee 0x1ca43a785db0d7e 0x93422780eb0016))) (q (q (w 0x45439483a7117e 0x176c3168788822b 0x22240f181c4849b 0x11865198786889f) (w 0x2492251c85f0535 0x1abc43f45038172 0xb3408984708c3f 0x11c632f8113822a)) (q (w 0x1e2a32fc0f10eed 0x1a9a3c3c00d021a 0x155a3c4c1130016 0x197a089c7890226) (w 0x2c3c481130a82 0x44e24a8471074e 0x32238c1150f0e 0x11c43358613016e)))) (q (q (q (w 0x452089c1150226 0x15063538471900a 0x150407888ff0eed 0x45408d878d0776) (w 0x43c006454188e2 0x5022a0c1150a82 0x1dc437484071006 0x15408783ef02c6)) (q (w 0x1ddc43f8057009e 0x3c40068613121a 0x150421e8743086e 0x13e23883a7022a) (w 0x2344a986250e19 0x1514563820f0a0a 0x26f432083490a96 0xec61d887428a83))) (q (q (w 0x2dd42abcc0d0da9 0xec438688a90396 0x19e439483bb0a82 0x5021d8c9090f1a) (w 0x23408181cb1496 0x22ac3ba842f1152 0x2bc05a800b1686 0x4341d8810d016e)) (q (w 0x184c0058113074e 0x45402780af016e 0x13e08989c508e2 0x10dc21741138eaa) (w 0xec60c9823c822b 0x11c60b6808b10e5 0x82c106819318ed 0x241f7844a8a83))))))) (q (q (q (q (q (q (w 0x6f417a46258f22 0x31e06381228cbf 0x3112335c255023d 0x6fc11a42318462) (w 0x1ba61ae83468d4f 0x323c3c08313f1 0x24a45804789941a 0x1f841c889108f17)) (q (w 0x1e4e003837c8f23 0x1c543668b9b0e3d 0x216e26389a89007 0x15140ca81e10d4d) (w 0x2b2227ec54909fa 0x131c25686a78316 0x243c2e1485f96ba 0x243e0de8a4e917f))) (q (q (w 0x22f2488c37d0771 0x176a45ec0ef0112 0xe5c34745db819a 0x10c21cbc3911786) (w 0x271a218c0090162 0xaf4592468f89a6 0x17b624085ec924b 0x24a639b83c10ea5)) (q (w 0x2622429c2fd10a5 0xc9c32449758a26 0x262610b831c8c93 0x1d02472c0cd11c9) (w 0x18545b4499b97fa 0x1b5c0ab86cc8c2b 0x26f60a28c4e934f 0x228a4e3c1711491)))) (q (q (q (w 0xbdc43246158c2a 0x1c7a432c31f041e 0xc8a451c75b02ae 0x17c409b486590ca) (w 0x27be26985448be3 0x3244fc89f0e7d 0x27ce14e8a0f01d6 0x122a20fc0cd083d)) (q (w 0x334243448b819a 0x1ede06687b6890f 0x108a244c0cd0911 0x3342124423819a) (w 0x10860668420884b 0xea23e0c0cd0f81 0x3343bc43a9819a 0x238e06688e28ef3))) (q (q (w 0x1afa31cc0cd0c71 0x33448446bf819a 0x1b0e06686c29213 0xb6a2e2c0cd0b89) (w 0x3344c642db819a 0x17f606685fc931b 0xdc24a0c0cd1281 0x3344b84371819a)) (q (w 0x1e36066878c92e3 0x1e923fec0cd0ff9 0x3343cb47a5819a 0x26ee06689ba8f2f) (w 0x2aaa355c0cd0d55 0x3343d149f9819a 0x1ade06686b68f47 0x253a41fc0cd107d))))) (q (q (q (q (w 0x3343f9494f819a 0x255e06689568fe7 0x1ae2506c0cd176d 0x3345f146b9819a) (w 0x28860668b64941f 0x303a519c0cd1845 0x33416c4a47819a 0x29260668c3a85b3)) (q (w 0x25e24a9c0cd12a5 0x3345f04979819a 0x244e06689129497 0x316222ec0cd08b9) (w 0x3345664a9f819a 0x1ee606687b89557 0x2132566c0cd1885 0x334485484d819a))) (q (q (w 0x174e06685d29217 0x302a027c0cd009d 0x3341d34add819a 0x2bfe0668c2e874f) (w 0x1e9a50ec0cd1439 0x33412647a7819a 0x3360668112849b 0x2c0c263851f1695)) (q (w 0x8c10641138fae 0x2c8e12a8293001a 0x1c3244ec0231139 0x19c0358b258412) (w 0x2d2632e84229663 0x18ca59bc02d166d 0x18ce553891b000e 0x2d2e104802502f1)))) (q (q (q (w 0x1e3e103878f0411 0x1e063a787810e85 0xb0a44dc59d1135 0x1a9c4ed4b6584ea) (w 0x1c32353c4c70b3e 0xc7c14f820f1342 0x164a4edc32116d2 0x22525b5c2b71572)) (q (w 0x89c4e3820715e6 0xd044c28a62844f 0x9445a149c782e6 0x20a6075882884a3) (w 0x1a44244838d0a71 0x28c21c6c3c70cc6 0x23321e3c47f01e6 0x23362cb859309a2))) (q (q (w 0x10c6218847f085d 0x2ad2092c12509b1 0x2ae45814a318326 0x6040fb4a63856e) (w 0x298628f8a609573 0x23ca5a1c5691261 0x22aa5bec93f03d6 0x143a455c0090d5e)) (q (w 0x29da287c1a91362 0x624261447f88fe 0x29de55c81608987 0x180e31b860b0c05) (w 0x50c15082f90639 0x5540d081a7000a 0x182c0fd81f9029e 0xcbc211431d8c6e)))))) (q (q (q (q (q (w 0x4642cf8a369573 0x2e7e1cc8500946f 0xbaa5dbc7f71211 0x83c35c4bc3833e) (w 0x2f560d482da97a7 0xf0424588110751 0x2f861848b689023 0x16a5f1c16d0f59)) (q (w 0x3152032c3b500ca 0x2fd614d829902da 0x28d25fbc985092d 0x21c40a54a358b3e) (w 0xa625fcc1bd115a 0x5bc2594bfd8576 0x303654181369817 0xf82607c59d14bd))) (q (q (w 0x235c4bd4c238132 0x1204458829a984f 0x20c2458c0ef022e 0x9c42de48319356) (w 0x13f62cf84fc985f 0x52a61dc1fb0e19 0xd7c3864ad595aa 0xd7c04688729887)) (q (w 0x25440038afa86bf 0x81c38649518392 0x2d2e5a5820695f7 0x152c28e84d112c1) (w 0x25865de854911e6 0x16ec2e1859b0c65 0x1344263853f0b16 0x2f1c3a8463392c2)))) (q (q (q (w 0x19ec3c989de988b 0x28b23c9c947134a 0x2aec2c749df8b16 0x2a8e55183ec9577) (w 0x272e49389cb092d 0x1c9424b8be90e75 0x117c2df859d0b36 0x18d43c286690912)) (q (w 0x8a438582c90c5a 0x1f5c1dd86d1041e 0x147c5be8af9173a 0x272c2638b430296) (w 0x1ad414f89310ad6 0x280c5be814a8593 0x2d0c4e5856b0592 0x2f442cb42c99262))) (q (q (w 0x134c5d6470b8a96 0x16745ee4bad8e16 0x2f065e0870a97bb 0x25f25f4c1190b4d) (w 0x164c2e182c30806 0xdd43e2832d0ad2 0x20c47f83b512be 0x134c268800d0906)) (q (w 0x2eb45e08a610e16 0x277e4ef85ba92bf 0x28b435789fb0c65 0x241c60789df0b8e) (w 0x2f442a446af8a92 0xebc05b813693bf 0x1c4a1d7c97f085e 0x27ee5b7872b1466))))) (q (q (q (q (w 0xedc32080e9075d 0x15a42d8832d073a 0x7a42e389df0b26 0x1fa44fd806709a2) (w 0x257c357870d0b8a 0x1254444870b0452 0x83c5e081e114c2 0x24720f4cbad0a92)) (q (w 0x16fc2b4832d0722 0x27ec03381e90b76 0x83c26885c50fd2 0x1c2c4af86af0e1a) (w 0x298424a88890452 0x2eb42a48bc103c2 0x1c2c4af86af1136 0x29842a4822903c2))) (q (q (w 0x245a0f4cbad1782 0xffc17985bf1176 0xbce00482570b3a 0xe441cec483122d) (w 0x16ec2df8569065a 0x1c6c4fc86ec8723 0x55c4f1871c875f 0x4e41d783ff8942)) (q (w 0xcbc01581370236 0x19c1c885c7076e 0x171433b87e913f6 0x12d438682f30d7e) (w 0x8a4107870b09a2 0x15240f084951112 0x29840f48009000e 0x2562179cbad1782)))) (q (q (q (w 0x18341148a610c66 0x25142c585ba8723 0x152453083910b8e 0xe445ee82588723) (w 0x2f040f4800905e6 0x25820f4c70b175a 0x23fc63342f38906 0x23b41f5800d0723)) (q (w 0x16cc4b089470826 0xcb429f82730b92 0x164c28984d10a3a 0x120c38581e90ad6) (w 0xcbc33b83fe8b63 0x1f41db86bf075e 0x83c1af82350e1a 0x16c45e585490b36))) (q (q (w 0x12d4319860d02f2 0xadc60f814909a6 0x7a42b5859304e2 0xb242418bdd0e16) (w 0xb26289888a83d3 0xa7c1afc2f71761 0xffe22f87a2875f 0x2ee42c983af117e)) (q (w 0x1c48843af8776 0x2c3a2d8c9e7005a 0xebc0f446338012 0x13ec1c7893a83d3) (w 0x1c942ed8852875f 0x1abe114886c89f7 0x22241cb81e30b7d 0x7a439b43978a3e)))))))))) (q (q (q (q (q (w 0x14ec2ed86908e17 0x21b615886e690a7 0xd6649683590955 0x171454786930afd) (w 0x22fe0db8c168aff 0x2422476c217151d 0x125c1ac45f58bea 0x247610a86b89223)) (q (w 0x2ca249dc62d0f65 0x10dc3c64945861e 0x257e265854a92b3 0x165a4b0c2711455) (w 0x1aba4efc58f16ca 0x1a142e246af973a 0x141c2ed86bc93f7 0x7b40f58b1a8d7b))) (q (q (w 0x2c3e2ed86629457 0x300258dc3cf0911 0x15ac5434b2982e2 0x88c62b4b658292) (w 0x2eb629f84ac96df 0x185e3c686171099 0xbaa33ec1870cf9 0xa042624bc1900a)) (q (w 0x131622f84888503 0x151410784b50f05 0x1dbc4e547838a92 0x144c2cf85bf164e) (w 0x125426587d5028e 0x199435a4bcb892e 0xa9c5d846659606 0x303e1dd878c97bb)))) (q (q (q (w 0x14fc5af4c1791e6 0x26d42b589730736 0x1c5c23485d28737 0x2d7e37b87230e42) (w 0x19125dbcbb70b59 0x23da627c4390876 0x29ba62bc62d0d52 0xa63d68a350052)) (q (w 0x1e8a090c8390241 0x8b45bb483988d2 0x2d265a486c296ef 0xbfc5db4c598662) (w 0x16744028460976f 0x31ae0b18b8702da 0x2cb40a582710531 0x2a345864c7182c6))) (q (q (w 0xc7c14f8299047e 0x1afc5d7869d0c6e 0x78c24a8b3d05ee 0x31ac0b78c7103da) (w 0xbac1468c7e83db 0x5b423085c70366 0x81409b4b0d83da 0x58c5868b2d05d6)) (q (w 0x7b40b684610b8e 0xa6c0f6c16d100a 0x2c360f3814a88c3 0x225e1388207112e) (w 0x2b2c23081bd03da 0x93c043854088c3 0xa6c4e0829d001a 0x197a0f6c46103da))))) (q (q (q (q (w 0x39c076800d100a 0x208c006446183da 0x64c0f680e701da 0x1c411e465f8296) (w 0x6f4038cabf041a 0xa4432f80db028e 0x4c4175465f83da 0xa3c1488541112e)) (q (w 0x197c0d9814903da 0x8340408b228263 0x11860f684610526 0x227410682931781) (w 0x2cd4006808103da 0x197e0f6889d0262 0xb7c14b816f009d 0x11842e3889d0cbe))) (q (q (w 0x11863b3813103da 0x7b423081bd01b5 0x4c45b681ec88c3 0x2a5413c8af68cbf) (w 0xa4c0b182eb0b4e 0x2014230813103da 0x6f40408817000e 0x6f4040820d0cbe)) (q (w 0x27ec27441318cbe 0x1186153873083db 0x13a651b81c31325 0x20aa2d3c919175d) (w 0xb6a32fc1450a3e 0x85c0fb42db8492 0x20ae46d870a83ef 0x27b244bc36709b1)))) (q (w 0x62c3d6489d815e 0x158a46dc1bf0412 0x2466178895b00ae 0x213a189c3131295) (w 0x2e5c103484f8386 0x255a4a5c24f11de 0x9578782 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,222652312666118),(8,14966702233),(16,109412682498185),(20,71031291772857638706069642),(24,1139543212648267957),(39,9150621010532305518713),(49,9334975834338937225364),(50,328069091987626677916016112658617287688331),(56,72542006312016154497171595),(84,134700644655253),(94,65288783476244755810246792),(99,4462655056206179551408873255616652),(100,995410430440046736),(102,1117019166324744326),(109,12282159242),(137,75264524642086875202715821),(138,999917328870326361),(143,76473192009122789901680778),(144,626473226745220420214788948112),(146,72544146395566073649102998),(147,963870386017198219),(152,1080966727188471920),(161,222104838832168),(174,16322417233370934451429382),(176,6125540256393235927987932551790632),(193,891425031574052344718489616454),(215,32038452888361113923944458),(226,76473450479738993033724076),(233,370242004494155684002153376734995344924686),(236,47189460052425859839010432891090083866),(239,1062978720112394410),(244,9335174030109896728654),(246,58830449360938),(250,3288653839),(251,1360149213027319846),(268,999899732926120074),(274,33851841631294956146851856),(275,69823362217046124644319377),(280,72845455256518530608226440),(284,131953275027600),(285,136903694680169),(291,11437247068317056942099),(294,9335178522158275690552),(296,968375087236817043),(304,10537361542),(307,69521425950599287017750671),(310,1693419988130127897),(317,132505044328583),(320,59822521210098784730594229708680224808),(341,175925820301337),(355,136351858475160),(356,76473782548158866915918012),(364,32989308600346),(365,32439284351002),(374,1126002723596443818),(377,76473745654659174557671600),(393,1139548157229023389),(398,130868396936808676827742222),(402,220457719136328),(409,1441220604195102737),(411,1121523315976560841),(413,9187519002281500024982),(428,8560329705974331482318),(429,74961592138866218084008086),(431,1548344),(434,8892123369431062618246),(440,826975985876267147094949167174),(445,114912791191690),(453,25995004526041467670028294),(454,226506979254320),(456,999913480378302603),(459,76473782548158868056809645),(461,626472924402846347590622388377),(462,114363102478471),(466,61147003124512628533347499552801423432),(467,9150666050929243381894),(468,1504246261309030414),(471,9224435015574619824334),(472,1080965627274166416),(483,972895730905047175),(485,1139539913509257386),(489,116562259992721),(494,1085494517279621265),(509,136351656902713),(511,1810512),(519,1253392),(527,1540279456911474758),(528,1540279456911474710),(529,1540279456911376406),(530,1540278906820018198),(536,569517707998579934009062768787),(549,968389382498336903),(551,76473450479738993235148974),(553,75264524660127114047447193),(554,1135039057962598461),(556,136354006220952),(557,4464621029226359152665),(558,544997684231733304),(560,1116994966062047287),(561,224306613780509),(563,1842040975191941177),(565,4575211411229903487004),(566,139103053611165),(567,37480832969660159670714408),(568,70729798237272470224715911),(569,16913244316),(570,136905573990569),(571,114363102445743),(572,106394770402106484743864407),(573,193522167308361),(574,3948067150369521066031),(575,1040450275608486038),(579,23623073880),(580,23623073872),(581,23623041104),(582,1441214006856900633),(593,108205650081569638345097286),(600,127557308907632),(607,13208413748962376736809),(608,931039717331005828323848421448),(609,36271648864101102483046444),(610,23624130640),(612,1548336),(622,9150666051479267508390),(627,1630433370859986986),(628,75566534537902163120767115),(634,16846184619),(637,927843783054655517),(638,72846488553454369890590864),(641,116010826260627),(647,7383589410300383433029353218605099),(652,9335178530411660304589),(653,1139539913509036205),(659,1080994218401956011),(661,76171551088751611135533226),(666,1630361895557636173),(670,127008760782983),(672,6899915548466227757198),(681,1072111691360620170398830813226),(683,13825605713),(689,101167352037514),(690,8892330556458223648903),(695,1139545409590984885),(697,6899906536868456636566),(699,9298262511619103187123),(703,544997683292143664),(714,1121523865061097589),(723,30239925518358),(728,41377110008946353102540412852773380238),(731,9335178533709792370861),(736,968374536943911051),(738,424),(741,213856219643910),(742,69521425946094037854437510),(743,213308745809960),(744,224853617901608),(745,563016480049528892),(746,3449143),(747,14429642890),(748,3547451),(749,413),(750,113259361722383),(751,3318031),(752,3514641),(753,3186967),(754,3186971),(755,3318043),(756,3514653),(757,216057524879400),(758,127008090284167),(759,220455571390504),(760,8191142584434073731222),(761,9664077871),(762,7785300018),(763,3186983),(765,32038674276311596202786826),(766,9187564043219535364155),(768,3350827),(769,15975704609030874193934),(770,76171219020329538498928782),(771,1121528813870399654),(772,950361788238839958),(773,3547439),(774,972895730972352647),(775,1139547609419407541),(776,3383607),(777,999914576064487513),(778,4612194984015327363119),(779,1085464275340427320),(780,3547447),(781,36269877760486248263516184),(782,3350841),(783,69521019991610430659412102),(784,3416379),(786,118211392749703),(787,76171514199765411257778348),(788,13208332681418425950255),(789,130307833077937),(791,968376736571383955),(793,102266863665287),(795,3547457),(796,30790016974870),(797,3099395317538511470598),(798,7504798598752546588746912274677800),(799,218258695880776),(800,1049465171377447046),(801,222656742391880),(802,224306009833544),(803,549710062648836114465542234251),(804,14832705692),(805,8560329705972183711912),(806,3023183),(807,3481935),(808,3514703),(810,3187027),(812,3383639),(813,3449175),(814,3514711),(815,9335169526511208628397),(816,623996742093032377856596476104),(818,9298280541963484070068),(819,999913480378474635),(820,3514721),(821,626468388938756412872705859722),(822,100615784161424),(823,175925820325917),(825,8523413684433464967302),(826,15704318051),(827,3449191),(828,3416427),(829,1035947225669755014),(830,33853797224871843798065196),(833,1085482423054205080),(834,3481963),(839,1121528812863414441),(841,3481969),(842,103915594293390),(843,13614057440757258764296),(844,3383667),(845,1666395640982986802),(846,3449203),(851,76171588022775454071480489),(853,544999332492476472),(854,1121528814205796553),(855,75567051289957547115929773),(856,75566497644411818020651146),(858,1121528813870317752),(859,68727262249052),(860,491568),(861,136351858475181),(862,563013732679901244),(863,420),(864,9224425995178608017555),(865,428),(866,74054823978158554413744268),(868,11807051246232075173935),(869,95667176218673),(884,1049465170840576134),(900,138548934582331),(901,1139547611097399374),(903,131953073455153),(904,9150639005139001606187),(907,1117010367546597430),(915,1117010367815032890),(950,1504246261309063238),(951,14832836817),(952,999912930287362190),(953,1126029114627170474),(954,8486326530506415587462),(955,69521425950597084236365958),(956,8389001245),(957,69521167570066619963170950),(958,1396148323836420134),(959,3449209),(960,12323460986805389221902),(961,8892393607397393727544),(962,3383599),(963,1058467972183089291),(964,8523368657784717525126),(965,1040455771220271273),(966,720976),(967,8597218666330316988586),(968,8634116679520457720015),(969,616564870211069025041126121676),(970,3481959),(971,58830784872486),(972,1040449725315760270),(973,999895334879584279),(974,9335174029561080512725),(975,13577312602188029493265),(976,968387729405624455),(977,753744),(978,563012083009781840),(979,544997684231667760),(980,37480722275694266527842348),(981,37480722275684918531293224),(982,1058448728514674830),(983,11142297321521979711530),(984,175929980952593),(985,175929444204591),(986,1080949679992578107),(987,193521630511121),(988,193522435817501),(989,11142315338119512449038),(990,563001085544341544),(991,193528408776784),(992,1855549574514081840),(993,113812808974422),(994,118209782169742),(995,1396182408629731366),(996,75264635363109004216041653),(997,1441220604195176496),(998,132506722082992),(999,999917328803635350),(1000,8892366588004559020166),(1001,8560077475252167090283),(1002,1139543212648366288),(1003,1121528814205984944),(1004,1044962122311065775),(1005,1121523864993988761),(1006,134702188298408),(1007,3099395317540793450536),(1008,1040449725382910154),(1009,1040432131049119914),(1010,9597206574),(1011,80273946493006),(1012,3481903),(1013,563016479780864056),(1014,9224457533572756381866),(1015,1040455773166624934),(1016,1040432131183337622),(1017,481918149437308975),(1018,396364601333694486),(1019,3416445),(1020,1121530462063755417),(1021,113811266068650),(1022,68723436568618),(1023,16980361403),(1024,1116992772810154000),(1025,111230030769542853118722102),(1026,12550627462),(1027,999895334879674507),(1028,999901933358727307),(1029,113811198787734),(1030,1414163272303042586),(1031,131955220938833),(1032,508955141706661902),(1033,9187528005075795230806),(1034,1085494517078286505),(1035,1040432130981970062),(1036,11807033199946923212847),(1037,1035930179346415677),(1038,842269348726947979),(1039,1135035759427665981),(1040,11142315338119445094414),(1041,102816149790859),(1042,792729753094414482),(1043,113810661916807),(1044,8191327264458348617875),(1045,9335174030111171772494),(1046,74054897643535462034489486),(1047,102816686727315),(1048,1121528812057993369),(1049,132505715417264),(1050,72543740508641409404895374),(1051,623994324020014200917109104779),(1052,8389263389),(1053,70730351734181270345859210),(1054,8634076139426088599690),(1055,68727597662268),(1056,102265051635847),(1057,833263249520951440),(1058,126447528566823),(1059,126456051392551),(1060,56826413423925238221193362),(1061,842269349062525062),(1062,66527433523256),(1063,1126029112076886155),(1064,1126002723596443802),(1065,62129386946608),(1066,14564352146),(1067,1918659564040838266886),(1068,32340684347767820887670790),(1069,75264524642109967430238414),(1070,3416435),(1071,623997044324487282064853745838),(1072,1117021357562339383),(1073,16912425077),(1074,11807042209897038299192),(1075,824250001340702771),(1076,8191291231259122057351),(1077,1666400589724663858),(1078,927825094242844729),(1079,69823804979453883109982342),(1080,96218677321870),(1081,8633913992245169733770),(1082,1396148323836420118),(1083,136349642858551),(1084,9335178537559156818100),(1085,9298244509318241452204),(1086,999901931882307726),(1087,69520097640890996886749318),(1088,1126029114626760843),(1089,1126029114626662539),(1090,175929981067312),(1091,13577920662914649423919),(1092,1139543212648317098),(1093,9335178530960275210428),(1094,1253404),(1095,136355885293748),(1096,1080961228892078233),(1097,76473708761179823164465352),(1098,8523413693231168536710),(1099,1080992019110371496),(1100,1630433364417462346),(1101,9334894774494990540970),(1102,1126003273486229651),(1103,1135043459364593742),(1104,131951059410991),(1105,8855473083357954695207),(1106,129204361674891),(1107,6862977020473640075402),(1108,9335169526511208620205),(1109,569519521387291332208130965651),(1110,9224214306203972616334),(1111,13577366650333239574576),(1112,7932942225992777425031),(1113,72846414748457077996708015),(1114,1080963428250878096),(1115,9150670557827942711496),(1116,134704738697353),(1117,128657693171867),(1118,118211392782471),(1119,1058442131310518414),(1120,100616455241779),(1121,136351858401432),(1122,1135044010866049236),(1123,13872514559909296537625),(1124,136903694032953),(1125,14832787611),(1126,9187564034978970435768),(1127,75264487681039784630943883),(1128,391857152744415257),(1129,113813011087535),(1130,999895334879674503),(1131,1130521717258764434),(1132,136905573728361),(1133,1058448728514699406),(1134,119310837670039),(1135,999917328870744214),(1136,828762948898070675),(1137,68727597629496),(1138,753752),(1139,127007620407462),(1140,175930249510941),(1141,1135037413930541228),(1142,7583760431),(1143,1085468127255675049),(1144,13356005721448725102666),(1145,1121528813870252208),(1146,36890438121093283514052178030439293066),(1147,113650834045464184061886489),(1148,9298244509318241820880),(1149,8523206506205483950226),(1150,1116978479696125980),(1151,999913480378343563),(1152,1657386792527913033),(1153,1085494518957400233),(1154,103916131229846),(1155,1035925232752582790),(1156,416),(1157,8389328925),(1158,837770147146154130),(1159,69520134529876093897367686),(1160,8634121188617576128718),(1161,32989308706842),(1162,69521425955105635693084872),(1163,999913480378728583),(1164,619031379564853625892438884518),(1165,69521425946094587946287304),(1166,4026916881),(1167,8486331036855090659496),(1168,13208413754460270772294),(1169,824256049930616982),(1170,1121514516997619865),(1171,1121523315976634537),(1172,16107814993),(1173,1121523315976364201),(1174,8560329705974331457736),(1175,1040455772629491847),(1176,1121530463808970968),(1177,8191291231262276378759),(1178,1080992019110232231),(1179,96768164479022),(1180,127008761258150),(1181,226506979082287),(1182,1040450275608510671),(1183,1121528814205984976),(1184,100953275899619970961244239),(1185,16644243545),(1186,103916399558813),(1187,8634076139976448901318),(1188,9298244509318241714380),(1189,72844680538322124993282214),(1190,224858516987944),(1191,8120623152),(1192,579425459811504062688765771947),(1193,3959816221),(1194,8892393607397393498168),(1195,563012083009577008),(1196,1777744),(1197,9224218816401273946282),(1198,69521425946094587946270859),(1199,1085494517749383337),(1200,136904768463029),(1201,1540278906819895321),(1202,134704335896755),(1203,76473782548158868056817868),(1204,4381495706021261461097490666356870),(1205,13577366650333239771215),(1206,75264524642109967228846280),(1207,136903694680181),(1208,8389091376),(1209,1139547610761617589),(1210,1139543212648112304),(1211,9224435015574619922637),(1212,66528037232687),(1213,2048215),(1214,118761685926041),(1215,999917878962192582),(1216,1085494518957547718),(1217,203424885801010),(1218,15772401851),(1219,132506990485703),(1220,1441214007192518703),(1221,8191327264457341984921),(1222,1504253408134668358),(1223,127006076756103),(1224,8523395679932774531207),(1226,9224214310052061986962),(1227,9335137990867584409801),(1228,101167351947411),(1229,1135020366264647741),(1230,6863013050369096958087),(1231,136901546647641),(1232,1040432681274704047),(1233,9187564032779745624237),(1234,136903762043084),(1235,8486322008206566809616),(1236,8560329705974532849870),(1237,136903761952921),(1238,1135044011470029001),(1239,175930249535544),(1240,175930249535536),(1241,1139547610493149365),(1242,1139547609687875765),(1243,127008761127081),(1244,138555176919241),(1245,7785431122),(1246,9298244509318174343337),(1247,193521630543951),(1248,842273746773524627),(1249,1139539913106366621),(1250,16980467934),(1251,8523395674983093428359),(1252,1121523315305275561),(1253,9335174030110903435433),(1254,797232803033186448),(1255,122056126677007),(1256,118761685926086),(1257,193521630511183),(1258,1085495067303846033),(1259,1121530462130856089),(1260,1826894),(1261,1441278886633414716),(1262,1044962122311327951),(1263,9187523502580377649304),(1264,31131758528153741401669642),(1265,1612347497450889286),(1266,1121515068766748853),(1267,9187564044322335940742),(1268,1085496716772614289),(1269,15717659148627495421599750),(1271,1121528814205796521),(1272,136903627759817),(1273,7932924208295196278922),(1274,224857711607857),(1275,72544146395566073112510632),(1276,3691380761),(1278,9298244509318241714379),(1279,9187564043225576104141),(1280,8670969628123868012742),(1281,132505379938511),(1282,1139543212648366256),(1283,579425459516324614717687545990),(1284,13355924648406880313355),(1285,1040455772629557383),(1286,68727060521007),(1287,58830784905258),(1288,114363102445710),(1289,114363102445713),(1290,130306356682952),(1291,8670987641421523443850),(1292,8670987650768647307402),(1293,84122774159498),(1294,66528037503032),(1295,9799082127),(1296,26391433527334),(1297,76473782584192613549408465),(1298,8892375600151817486536),(1299,1121528813870399686),(1300,205060126621702),(1301,1067482316853862573),(1302,837770698043064486),(1303,116008611299462),(1304,837770147884556457),(1305,463901001410535438),(1306,1058448728716075162),(1308,1116992771535577142),(1309,175930250043445),(1310,213308745850927),(1311,13429788193594314203180),(1312,222104838873135),(1313,1121515067826962569),(1314,1126002723327918234),(1315,193527871635473),(1316,12987624852554333225052),(1317,7583793199),(1318,1085463729074946190),(1319,8486322025257252274310),(1320,118210855911559),(1321,1139540462862303419),(1322,1085463728604979342),(1323,1044962122311000233),(1324,1121523862846480534),(1325,9298240005716868702286),(1326,1040428282691272873),(1327,1126003273486385299),(1328,1139543210836074669),(1329,9187564043223428407462),(1330,8892330556458291241158),(1331,134702389682322),(1332,9150670557827942441133),(1333,1950085030084952078),(1334,75564763632450092297044119),(1335,98416425255046),(1336,549707643542579569924284432518),(1337,16912711773),(1338,70730351734178520023285898),(1339,6125540257300004097690147737665578),(1340,56826413423925238221193367),(1341,6125438744705404038538038238920710),(1342,9224214310052397531275),(1343,1040432681274695830),(1344,1035927977034801206),(1345,8191196638075767971982),(1346,101167351849095),(1347,76473782561672416254722220),(1348,1040455770549117063),(1349,96768768532615),(1350,76171514195260712118804647),(1351,458800),(1352,9224457533572756398253),(1353,9187577558973266985127),(1354,76171514195260712118812839),(1355,117112015798416),(1356,8633913992795529773222),(1357,1053944579802652841),(1358,13577348635934797389872),(1359,563013732679901276),(1360,132505379938449),(1361,69521425955103986492752072),(1362,1121523315976298665),(1363,5091464235976343886985853390094470),(1364,9335151509361906786461),(1365,12618608822715979259926),(1366,1117024664621293736),(1367,136349643120727),(1368,136353804386393),(1369,4726370957172189611122971573862534),(1370,837770698043023529),(1371,963883580156223566),(1372,1540340479873966102),(1373,616567892525618061064776859854),(1374,1053959970750283865),(1375,96768768655499),(1376,16443400338),(1377,128104850071694),(1378,968376736503939206),(1379,8634076139426289926282),(1380,9298280541963685331113),(1382,1585403422101930128),(1383,1044952773643403353),(1384,119311374590104),(1385,1121528814205788361),(1386,8892389088408227872910),(1387,8634008580482332213386),(1388,1053956125547159690),(1389,827016490278240978391219429393),(1390,3758481425),(1391,1612347497450889254),(1392,128106460790951),(1393,9298086840444423741521),(1394,927827294809628700),(1395,8744810635517526139046),(1396,130305752514731),(1397,13208337187767973437478),(1398,101167352160403),(1399,9335178537559492362413),(1400,69520097645399546329940136),(1401,124806315221163),(1402,74962293209700666021634215),(1404,1121528812594897041),(1405,96768433111086),(1406,828762948294213779),(1407,7584022607),(1408,1040433780853498025),(1409,1121530463808970936),(1410,12322888959833657188366),(1411,828762948495360138),(1412,56221839838157080735432850),(1413,6789226069126523469958),(1414,103915929870504),(1415,353),(1416,71032878404550149320851595),(1417,932346290217803914),(1418,999899732926161038),(1419,8486470663288824971398),(1420,828762948495294599),(1421,193521630543889),(1422,9150688564528863936662),(1423,1058442681200779430),(1424,128103306305670),(1426,96768432914478),(1427,9335169523759611076788),(1428,1040445325121503367),(1429,13577920662914649129008),(1430,842273747646120104),(1431,138554908500148),(1432,792726998207307791),(1433,13872496542763753201720),(1435,109413756493959),(1436,6899911046515666509959),(1437,1139544861982556347),(1438,1062978719843836074),(1439,9224218816401475289258),(1440,136903225057464),(1441,9335174030110903435477),(1442,1040432681274720431),(1443,8523238036351483216022),(1444,48384350666774),(1445,8486322025807343861928),(1446,1135044010865787060),(1447,1040449723772100783),(1448,136901614297260),(1449,1139513522210095258),(1450,824254950418882710),(1451,1117005969499996217),(1452,8486430115490425069607),(1453,837770698042949779),(1454,75264524642109965081100456),(1455,76171477184652584228978742),(1456,15435915363),(1457,8633913996085943459883),(1458,76473782584190414391574709),(1459,1666385741552508947),(1460,175929444237359),(1461,1121515066753458342),(1463,1657393389933256721),(1464,1080965627274182828),(1465,136901614207129),(1466,132502896590993),(1467,1085463728806281351),(1468,222659493994568),(1469,175929981108249),(1470,1121528813870252205),(1471,224308761436232),(1472,828762947891437703),(1473,10847144907794660253719),(1474,74962256293718159898493070),(1475,139100906021032),(1476,9224430507023834407051),(1477,7342512083313423121744144143638577),(1478,1914089222441812010),(1479,932341891634380939),(1480,8523413693231168536719),(1481,932345739992227975),(1482,623997044324487282614945054891),(1484,132503232192687),(1485,1657386792259280913),(1486,1121528813870096557),(1487,9224430497679931949226),(1488,136353804386384),(1489,112443752373287389384572978),(1490,162181455118376),(1491,98967926169768),(1492,9187577559522083152025),(1493,128105185681579),(1494,8892398123648451748006),(1495,432),(1496,491576),(1497,4026982425),(1498,1450040),(1499,68726725247035),(1500,9335174032310597722319),(1501,11142099159290017587238),(1502,1139543212648169648),(1503,4612104892778642022447),(1505,846779546229489707),(1506,130304208887976),(1507,11585037196439035723823),(1508,132503232192657),(1509,9335137993614417158313),(1510,13208350699117684908079),(1511,9335178533710866120880),(1512,1515697),(1513,1450044),(1514,481917599077490714),(1515,626472924366146514227314466984),(1516,13429788193594314154028),(1517,12684501039),(1518,8120664119),(1519,123324084749819051956928562),(1520,1441220607818981405),(1521,8670811988390866698375),(1522,7261399777570449922909246547361830),(1523,103916131229862),(1524,1139513522344231051),(1525,1360130521329647633),(1526,1135011022027235484),(1527,1441218404903411729),(1528,1049431081818857606),(1529,76171550850030591093735578),(1530,6899911046515867697290),(1531,15235530939),(1532,75564763618942041321488523),(1533,6789090952341407989849),(1534,1121496924475957398),(1535,10470006845),(1536,932341341542989959),(1537,9150639005135377129515),(1538,1116971878398484496),(1539,16643727447),(1540,9298262516566905512115),(1541,1040455772025577647),(1542,8191196638075767931022),(1543,1712216),(1544,9187577548526832779416),(1545,1121528812326428817),(1546,1121528812259319953),(1547,1121528813869989976),(1548,842269349196734606),(1549,9664340047),(1550,824254950418817166),(1551,1139547609419391129),(1552,8855491099955487432747),(1553,1080978823225868465),(1554,70126220951324129169359015),(1555,118210788769938),(1556,101717107900569),(1557,1085497266461581488),(1558,1053939631262097546),(1559,9335178535359059796149),(1560,626473226929705878099173245080),(1561,1117005967486820430),(1562,1116994972370542650),(1563,1135043455740772441),(1564,1135024764043100249),(1565,1360182748199043086),(1566,1035911484024758359),(1567,75264672153005564112576664),(1568,569519521387309359251695526038),(1569,7933036814229268684846),(1570,11585609153591711776815),(1571,118209782145162),(1572,515043206896254624415253381260),(1573,74962256293718160435437736),(1574,9298212957725321977899),(1575,224306345467980),(1576,623997044287575754777094971572),(1577,1035937327380496551),(1578,842273747645841542),(1579,15201202598604197003289),(1580,463919145969901590),(1581,65289853522526062416937096),(1582,1080981568514555993),(1583,963872585039945786),(1584,963856092365529116),(1585,1040432681274458250),(1586,9150512881256066572303),(1587,999912927065718923),(1588,71032878404550149321121931),(1590,118209849516210),(1591,4787230567801684267853193982386351),(1593,36574323054390371930439724),(1595,842272098110234792)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2511205,get4 s2511205 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2511205 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x264e2e482e70419 0x1b1a4f6cc091821 0x85c45749fb887e 0x28de1c78b9e915f) (w 0x1532565c0ed18a9 0x22e401b851d07b6 0xde0ce836901fe 0x1fb207fc1bd1295)) (q (w 0x1a6c3a843698b3e 0x1a6e34d870287b7 0x1b1660486c50aed 0x115c4f6840d0245) (w 0x37c078830f00c2 0x52c2688acb0232 0x93c1478b4d09a6 0xde61ec8378881b))) (q (q (w 0x50402d8bc90136 0x46406f824f0256 0x1c06f8b210656 0x52c56581b906d2) (w 0x199424a8b4d09a6 0x1fb6206828f049e 0x22e636b8c590da5 0x1fb44a5c05d0281)) (q (w 0x134406f840d08ae 0x134c0a58acb01e2 0x1036147824f169a 0x134618780610d89) (w 0x17404d837900b5 0x2c8408c8bc900de 0x52c0dc800701be 0xcac268866d049e)))) (q (q (q (w 0xda420685930aee 0x134c24a814b0372 0xa3c1278b4d0cca 0xbc202ecacb0232) (w 0x22e21bcc59d0992 0x120c4a8440d80d6 0x182c0fc840d0e6e 0x2f2c481870d175e)) (q (w 0xde40cf82dd0386 0x10dc01b820f0466 0x514269868f0b22 0x3c408c805d17d2) (w 0xa4c14780cb01fe 0x246201bcacb000e 0x16741d982f700b2 0x1d4c53983bb16d2))) (q (q (w 0x20c09d88e50f1a 0x120c41a85db0c5a 0xa3c12784370106 0x1c33d80370526) (w 0x207202ec0f11596 0x19042cb40ff8106 0x70c60783b68387 0x20c2418007051e)) (q (w 0x3fc078870d00ba 0x2a7a02ec2931596 0x14ea0e1c7a5090a 0xecc1dd83d31142) (w 0x1e7426a832d06ea 0x20c0e18c3917d2 0x2af42ed8691086e 0x31740038641096a))))) (q (q (q (q (w 0x10dc4b784370b2e 0xdc56580df051e 0x3fc386805d01e2 0x185202ec2931596) (w 0x1d1c3a686fd0612 0xb763868b491026 0x164c2ad81c31871 0xb7421b8abd18ba)) (q (w 0x12d411c813b14e6 0xdd429181ef0387 0x252a0f7c1b9009a 0x70c04d406180c2) (w 0x70e0038b210282 0x16c5f4830f03dd 0x6e4041811900c2 0x18402d83ab0386))) (q (q (w 0xcbc5f4814b0372 0x126425984ad1256 0x93c04180ff00ba 0xdc149828f0196) (w 0x2b2c08c80df01e2 0x2bfc3a4405d892e 0x1b0c32e87371556 0x2af44b58c3880c3)) (q (w 0x2b3c2ce84b518ba 0x176c34887370b92 0x32c24b889500c2 0x4b406f80f1000e) (w 0xa4c565803700ba 0x2aac39b405d851e 0x1ae20e1c65d00c3 0x2f6c42741ef8e1e)))) (q (q (q (w 0x22943a9870d0b3e 0x2b2c01b829300ba 0x17622a8320806f 0x8e642a8ac10b25) (w 0x2ec2147c8a1151d 0x6fc59e42dd853e 0x31741e08ab686f3 0xf161e283a8881b)) (q (w 0x23c2242c3530985 0x20cc22b44d186da 0x135658186b50816 0x205a291c02d1079) (w 0x3c406d8c690382 0x19ea2bbc08d0906 0xe3c1db46158852 0xc9c1be438f8772))) (q (q (w 0x24ca320c93513ee 0xa6a332c17718a6 0x52444d466d806e 0x1b1621e84868cf7) (w 0x4da336c66d052d 0x134c2a546fd8112 0x5a415d866c8f3b 0xe7c4d281e88fdb)) (q (w 0x204e44e813683d3 0xc4a40ec2171841 0x167c42743138b3a 0x6ee0dd83689067) (w 0x1dea1b4c2b511c1 0x120c633477b8012 0x1bf624186fc909f 0x19aa353c59d0d4d)))))) (q (q (q (q (q (w 0x28ac1bc466b8016 0x226e2cd896686f3 0x281a218c0b90861 0x4645fc489d811a) (w 0x13a600584e891c3 0x13fa287c1d50a1d 0x14c0ef8547094a 0x6dc1038517149a)) (q (w 0xac30a44a58452 0x1856241878689ff 0xe5a027c579009d 0x52408943978b36) (w 0x10c605884308227 0x22aa3c3c2b717ad 0x166c16440eb81d6 0x22ae04088e08593))) (q (q (w 0xe6a274c59f09d1 0x37446a439b857e 0x23863fd870c91ab 0x84433e4919841e) (w 0x1dc450a83b49267 0x24d627a84b28ee3 0x2a5236dc06b0db5 0x225c2c8494b828e)) (q (w 0x30e441c8c60912f 0x2b8c47249518f1a 0x120447a49678f1a 0x21741ed874e91eb) (w 0x122c21f86ea92d7 0x15241bd850092df 0x145c0db84a50452 0x220c295820886f7)))) (q (q (q (w 0x15245d58544894b 0xebe3b98515075e 0x14060ba818b1379 0x286228bc1b71695) (w 0x248a252c5c7094a 0x6d410648838316 0x1184389492390e6 0x1c7c153876688c3)) (q (w 0xebe1d7889a937b 0x29224f6caff0ecd 0xa9c4d749f7961e 0x1cfc619845a940f) (w 0x116e39c873d0dce 0x1c2437c83090e65 0x1bd462b87688e13 0x28ae198841e942b))) (q (q (w 0x14ec29b83c114b5 0x26c09f80209493 0x4fe07e880a8043 0x1026204876f1449) (w 0x1cba512c13b0d9d 0x8b43ce4a9f8782 0x27be28a89ee8f3b 0xdc21b5c36b0209)) (q (w 0x1c21b8c76d0706 0xefc5bf40718382 0x6ba1c1c4870916 0xb5c16a8047039e) (w 0x73e14f8c6c835f 0x154a0ecc35103b1 0x68610881a105f6 0x121e2a285b311f1))))) (q (q (q (q (w 0x1d8a3b6c00714e9 0x1bea442c71d110a 0x6a439d48f985fa 0x2b0610a8952957b) (w 0x1baa192c37f0649 0x2cc1f8437f854a 0x1d5413686ea9597 0x14c3c4426d8e86)) (q (w 0x183630687e1076e 0x1e262e38275185d 0x1e5a3f0c9ed0e7d 0xa543a5814d0662) (w 0x27b6073829f039e 0x15ca571c5570f19 0x2eec2e7457396aa 0x28f615082a3147a))) (q (q (w 0x138a068c0d1048d 0x127a123c3810712 0x23ca1c0c1890302 0x14ea271c7d70732) (w 0xd5e1aa83570d2e 0x1caa34bc877063d 0x1c7257bc72d0922 0x10f43c64a819502)) (q (w 0x293c016876c9643 0x1db6241808d041a 0x226a591c1a90f5d 0x25de2cd851312ee) (w 0x181c3eb818b16b9 0x2cf60cd8bf0966b 0x82a5b6c2c90fa9 0xf0c3c64af595ea)))) (q (q (q (w 0x2e7e07686fc972f 0xb2a5d5c08b17c5 0xa6c0198197049e 0x1c02019c02f053a) (w 0x251a0cbc75f0612 0x1364193833906c6 0x2f064c2837c9777 0x13f40a584f305d9)) (q (w 0x29941be859f0376 0x1c193833907aa 0x1524290837c85db 0x1b4a1eac007122e) (w 0x1b0c56e866912de 0x2e4c38644fd8776 0x2ed41ea84fd0a43 0xaf415b89850296))) (q (q (w 0xa7c24a82ed09b6 0x2eea176c9c70332 0x271c0cc82ed130a 0x19b44c2864085db) (w 0xeda320c0070fda 0x135c19c83630112 0xe3c2d843398c82 0x2614542816d005a)) (q (w 0x12743a744d78cda 0x1d8c21e841e8b63 0x1d3c1ed84910a9e 0x278c3a3441f8b62) (w 0xcbc11f841f0e8a 0x2174076802f052a 0x1714484865d0f2a 0x136c0c8819b0d86))))))) (q (q (q (q (q (q (w 0xce426b84b5158e 0x2241768007138e 0x6440cd802e883f 0x224076827b09b6) (w 0xbb44e3833909ae 0x1d5c3bc86fe805f 0x222436a82150337 0x12545cf811105ca)) (q (w 0xa545d5870d138e 0xbc016802b09af 0xbb44e38339083e 0xbb614f828e805f) (w 0x300410581b30761 0xbb4386808b02da 0xce64b5890885db 0xac14a82e5173d))) (q (q (w 0x5b46008bab14ea 0xec617680070116 0x16f445d8121122d 0x2e7c0888a4b05ee) (w 0x4440cd41218b3a 0x156c0908b9f0337 0x1d4c387870d0672 0x20f2090c9c70762)) (q (w 0xec600380230056 0xec414a80250a45 0xbb40038121047e 0x2f041dc4121930a) (w 0x1c011802b071e 0xec66038c0e85db 0x19a41d887bf0e95 0x13f220fc3bb0d86)))) (q (q (q (w 0x16745a6829f057a 0xbc20f85c914b2 0x62c26b441f85da 0xe4c421823506fa) (w 0x245c2a5854503d6 0x1c38682ed083e 0xa72017c121005e 0x2eac53a802b1326)) (q (w 0x1c017808b02da 0x4863878a8e805f 0x2e82017c483005d 0xff463941eb8776) (w 0x2dec547858503ae 0x2ebc31b82b10b0e 0x23941c385db0d52 0x2ac437587550f1a))) (q (q (w 0x1bb41588a1c85db 0x2ac4176875d0eb6 0x2ac42ed8c5685db 0x7ac17687550dd6) (w 0xca0f5c02f027a 0x7ac0b9834101da 0xa52019c02f00f2 0x7ae5d38b2d056a)) (q (w 0x2a4a14ac3d31425 0xf52176ca8d0ad2 0xf640dd8bc90906 0x125414a82ed0377) (w 0x247c59b8b39049e 0xcc3f6802f0cda 0x18dc3d98752852b 0x12540dd870d175e))))) (q (q (q (q (w 0xadc0a5829f005e 0x6ee01987ed052a 0x2fda14ac2170ea5 0x6ee0dd8a0b0906) (w 0x5b41058bd10cd9 0xbc03c80330376 0xce453814a805f 0x22c0b68007005e)) (q (w 0x5b4105802f1462 0xadc58c40798116 0x2e0203cc00700f2 0x104419641bb857a) (w 0x26ac0828b410b26 0xaf40718665071e 0x5cc01280790022 0x6ec00f802d02d2))) (q (q (w 0x1cbc09d87b4803f 0x4845d88a8f042e 0x20b454941218e1a 0x120c04480ed0c66) (w 0xa7c0904169805e 0x486017807902d2 0x5a60038c470c49 0x5cc0b4802f0c65)) (q (w 0x6ee004899c82e7 0x18ca011c02310d1 0x120c04483b7005a 0x215422542ed805e) (w 0x2417683c701e6 0xf444d283c685db 0xbfc48e43c785da 0x317c21f8c390d8e)))) (q (q (q (w 0xe7c21b870b0e86 0x7c386878d07b2 0xeec1e3802f00f2 0x5a4090401f85da) (w 0x11c200fc173003e 0x2144874079800e 0x8a41034085800e 0x16a090c16d0366)) (q (w 0x23fc1ba805f0cce 0x14c45db405b80e6 0x22d202fc9710f46 0x15fc3c64073828e) (w 0x66426e4173842e 0x38c0dd4199895a 0xbb63018bae81c7 0xf1e19e838f0659))) (q (q (w 0xac48682e70539 0x13d449a88950012 0xac606898e87ab 0x5bc6058895004e) (w 0x220c1348ba687fb 0x1282208cb07053a 0x7fc208441f91b2 0x112e59e85988823)) (q (w 0x822238c64d0f3d 0xcc43a144d780f6 0x27b405c88f50f2e 0x1d7400680e71762) (w 0x5340b7816d0102 0x1d8c26b82070412 0x1fec39f873105a2 0x13d6388819f041e)))))) (q (q (q (q (q (w 0x1400d83c30751 0x27c39082a10286 0x534142828b030a 0x1fec39f82071662) (w 0x2ebc30c8721041e 0x135a27ec5c50c9e 0xb4436e8bd3033e 0x13f226bc7110e62)) (q (w 0x67c26b86b909ea 0x1d8c0d28711035a 0xb4639882d105a6 0x962169c43d0f71) (w 0x5dc218826f0cda 0x10c635a891f0b26 0x1b0c07c85e10125 0xf0c10a8b9715ba))) (q (q (w 0x17a40ec40f980d6 0x1b0c48588391762 0xe243d541d988d2 0x13d60ff887a89af) (w 0xb2227ec2bf04f9 0x64454c42c992ea 0xaf414c4523828a 0x104e2b684128a63)) (q (w 0x15165be84c706b1 0x29fa134c2690fe1 0x16453a454f81be 0x164563457f8772) (w 0x2ec22d8c3490b9a 0x27d44a686bd04c6 0x17a62638b9484c7 0x2702312c94d17b9)))) (q (q (q (w 0x2b841db463382de 0xb245de46418416 0x152e320854a8593 0x23cc26383ad0955) (w 0xac4220824c8c83 0x3406c88c28883 0x11c41e240d98396 0x11c621f89d2878b)) (q (w 0x18fc12283e70ab1 0x11bc34386890b96 0x76c0c3852f0a22 0x28841a78045002e) (w 0x2ebc3058adf03fa 0x242442e85c50f2a 0x91624881ed070a 0x2a3a1a7c33d0c19))) (q (q (w 0x277c5574385853e 0x7cc16a43e7886e 0x2142237c2490efa 0x6cc33d41298252) (w 0x14be32983a88a23 0x1b52211caaf0845 0x99c09b460d8f6e 0x120421742678902)) (q (w 0x19364b2842e8c7f 0x18f2329cc250959 0x150c55646658d3a 0x1292343c4ab076e) (w 0x125c5c844a5836e 0x92415081ae8d13 0x8a458f4185830a 0x269c0358b58835f))))) (q (q (q (q (w 0x1b4e36d873c8d7b 0x1cba365c6cb1875 0x4f401c46db8f6a 0x2ac0048105031e) (w 0x7da01cc28d0162 0x1ca43a987510352 0x394228864c831f 0x171c15e87f9124a)) (q (w 0xe4055836a8c9b 0xaf4307859704b2 0xdae24084328073 0x270415d82b70065) (w 0xce073800b0536 0x235a307c5d50d7d 0x12042e48c0d005a 0x1c3e04380ef0012))) (q (q (w 0x45c08c8711801a 0x1eae334848a8f3f 0x52a3d9c59f0ea1 0x1ecc4bd47b5861e) (w 0x1d5c3d287528f67 0x1e323d2c59d101e 0x291c36847b99836 0xfac4bf84370f72)) (q (w 0x1e9426382670dd2 0x120407485db0cc6 0x227c2c146e9896a 0x218c2c147a596ae) (w 0x1aa23dcc5db0d52 0xa9c3dc47bf8bb6 0x1c3c25a86e90eaa 0x120409b807b1016)))) (q (q (q (w 0x1ba63cf80e90b3a 0x88c18284910cf9 0x253c5d889bb0436 0x10dc1aa842f07c6) (w 0x227c3df87a50b0a 0x1ec40586d10e82 0x3a42ce8481026e 0x86e2bc879f04fe)) (q (w 0x25041dd85330961 0x238c3ab44b1841e 0x253c32884b1086e 0x167410d87b90d86) (w 0x86e374879f01d2 0x1f34258c80f0f19 0x2312299c437134a 0x14ca33ec42f07d6))) (q (q (w 0x1d5433e8a8f041e 0x4dc03d880b0436 0x1e7c074859d0902 0x1f6c1bf421b8dd2) (w 0x86c14f82a70eaa 0x12043d985c90dd2 0xd7c175421b8e22 0x9544e0829f040a)) (q (w 0x3a409b87190c5e 0x1c3c240821b001a 0x2f4c411421b8f3e 0x170438c45338436) (w 0x8fc2d3821b0f3e 0x53429982f705d6 0x20440480cb041a 0x12043cf821b037a)))))))) (q (q (q (q (q (q (q (w 0x14ce1e187a28437 0x1c04081c1149d 0x17061dd84888b4f 0x1df233ec10f100d) (w 0x1643fd460f8c1e 0x1ba60468799001a 0x1bfa387c3fb151d 0x704459471185fa)) (q (w 0x15ba3cfc081102e 0x15be2df85bd0a3a 0x2e321eac16f07a9 0x13922dec5c50922) (w 0x1e962e2868516c2 0x24523d9c19f0a0a 0x1d423dcc5c71546 0x2eba3d9c4f10f66))) (q (q (w 0x27cc1ea47bf8c16 0x7fc2f443d582de 0x13d425645e98c0e 0x1fe627885a089eb) (w 0x1df23fdcbad15cd 0x1c6430c882d854e 0x48a41ecbaf0eaa 0x20f439440c38186)) (q (w 0x1fec428c16f029a 0x13c40f281c7092e 0x26941ac48558f66 0x215426388f31262) (w 0x125c28e87fb03fe 0x13c40f281c70f66 0xa2a0ffc7f90b5e 0x186438c82490f36)))) (q (q (q (w 0x5bc2e38729175e 0x71c02a87b3029a 0x164a3cdc4f103ca 0x83c4038429070a) (w 0x1e6c57384b3112a 0x1c3d984970b8e 0x16bc0f281c700aa 0x2e123cdc7f909e2)) (q (w 0x125c0ff879b10a2 0x7940e380510f66 0x8456641ff89e2 0x4da010c123017e) (w 0x5023cdc5c711ba 0xfbc3cd897d1892 0x2f1436186690042 0x12b444a84cb0a7e))) (q (q (w 0x125c42f85010ce6 0x15400580070f66 0x6f417180510096 0x14a41cc832b11d6) (w 0x13c40ff859d0a4a 0x37c5a3402183ca 0x844818bc5056a 0x167429287b3092e)) (q (w 0xad60f284f103fe 0x171c44a8291026d 0x15c413e8ac5092e 0x237452c479b8b3a) (w 0x289c4b682b70862 0x1e6a218c903098e 0x14402a82b5018a 0x2c19582e705c6))))) (q (q (q (q (w 0x844818bc50862 0x16742928529064e 0x1c0ff81bd03ca 0x31627884970f66) (w 0x2884107809b1599 0x1c340a686c30cd2 0x2fc139803b052e 0x2f1421880c50246)) (q (w 0xc9c1cc80211206 0x6f447585290a4a 0x7fc2ce82e305ce 0x1c02a804b00a2) (w 0x13c424b81e5033e 0x4542c340218f66 0x171c1028755112a 0x9f405680a7026e))) (q (q (w 0xb9c2e382c707f6 0xee17482e31512 0x86c43e82051129 0x171c35f877f0076) (w 0xf542f4832b0ae2 0x2a2400684b505ce 0x13d42658bc50a7e 0x14943d984970392)) (q (w 0x840e5859d0a52 0x1d0a010c1e509e2 0x2340e4403b8866 0xf441c98667076a) (w 0x79427885c70a52 0x1f1c3aa409b8042 0x188c06085d509fa 0x92446882d50dd6)))) (q (q (q (w 0x1ca437f871905fa 0x23ec3a1825b0186 0x16d40cf879902de 0x15400585af0b66) (w 0xcbc1dd87710096 0x53457480510772 0x171c333862b157e 0x16740e381cb0042)) (q (w 0x12e27881e50136 0x15638187970e01 0x2fe39687970e55 0x10543a887970f85) (w 0x2afc0a6804b0b9a 0x199c1dc862b065e 0x71c574800700a2 0x171c04d859d0396))) (q (q (w 0x12e01081e509e2 0xe642ce86670395 0x8402585270a4a 0x12e2e384f103ca) (w 0x26e2cd859d1531 0x30612482a70c71 0x167439487550e32 0x105c21687428187)) (q (w 0x1f7c1578587086e 0xf6c2ac855f07c6 0x28b414b825d047e 0x1d44248859d0b8e) (w 0x5341c2832f0b36 0x248456f853b069a 0x124425b850b0a12 0x28c4625874f1656)))))) (q (q (q (q (q (w 0x1d4c3a88497041e 0x21742e287950d26 0x1d5435f877f1212 0x81a062c59b0b3a) (w 0x16741488abf01b2 0x2c2a06cca8b0b36 0x12dc56f814d157e 0x2a2c06c89a10e9e)) (q (w 0x1e543a98751018a 0x30c2cd87550b8a 0x2d9c4f040c58196 0x2f543a780410922) (w 0xbe40a3823f09ba 0x6842a98a2d052e 0x534484885d092e 0x30c10b81f9031e))) (q (q (w 0x1c340d487530196 0x2ebc3058751018a 0x3662cd859d0e52 0x24841a6855f0fbd) (w 0x1e9c0a88b330a12 0x2cac17d82f90922 0xa7c0cc89890e9e 0x63c10b814d01b2)) (q (w 0x1d4424b80c50e1a 0x2ebc30586370ea6 0x1dfc2e287950d26 0x167439487550d7e) (w 0x230406140c58b36 0x1d0c20b841b0ab2 0x248421b832f0866 0x6643a7849108ba)))) (q (q (q (w 0x1d4c3a884970b8e 0x242442e85c50f2a 0xa7c062859b0eaa 0x45625b8ade81b3) (w 0x63c3868c4b0e9e 0x5340c6877d0e32 0x1d4424b829f01b2 0x2ebc30c860b0ea6)) (q (w 0x166c3aa85c50f2a 0x1c3206cc59d0e52 0x6660a6816f031e 0x1d3c0cc882d0e31) (w 0x1d4c3a8814d022a 0x1e545d786190c16 0x1ca42cd87550b8a 0xa6c41e41a18b3a))) (q (q (w 0x1ca406c80c50342 0xcbc01d41c78b3a 0x24842ac84370832 0xee2e3849108ba) (w 0xbec10b89eb0639 0x15845ea8bc7013e 0x65429185830e1a 0x1374256817d096a)) (q (w 0x64141803b0e9e 0x1c640618249038e 0x31406c81a10536 0x17643ca885d0efe) (w 0x2ebc2e289090d7e 0x1d4c3a884970eaa 0xee2ce87290b36 0x41c06585c7139d))))) (q (q (q (q (w 0xb5417c85ea8187 0x57c0e6819f0bf2 0x83c0bf809b040e 0x12645d785d90492) (w 0x1674394870d029a 0x1ec1e286d48137 0x30c2e381370fca 0x1c3419780cb020e)) (q (w 0x28a42b340c38ea6 0x15641fb82650146 0x244c27081ad0aaa 0x26c29b80c305b6) (w 0x12b425984b511da 0x1df4143814d0032 0x1d4c3a884970b46 0x1864124803b0af2))) (q (q (w 0x21742e28693175e 0x1674394859b1212 0x2e8c0518a288137 0x121429b40c38ab2) (w 0x19541f440c58a72 0x28c06cc69f01a6 0x15645d180c307ee 0x97c06284e10aaa)) (q (w 0xb6c48981ad034a 0x21742e286930492 0xfdc06c417d9212 0x15542ac8ba30186) (w 0x6b40d280c509c2 0x21742e286930492 0x30e0be809f1212 0xb541bf82fd1119)))) (q (q (q (w 0x15e43a885a30186 0x1ca45d785d90492 0x166c15084990b3a 0xdfc111840e8187) (w 0x1f0c2ee40c38186 0x29437f84250276 0x142c2e785cb0212 0x19740fa80410a6e)) (q (w 0xcbc2e286930d86 0x29410b87ba814b 0x5545ea8bc704be 0xa2c0c085d90c16) (w 0xb52052cbaf0c32 0x83c103819f0636 0xb6a06cc59d0e52 0x138416a82fd0216))) (q (q (w 0x57c5d180030002 0x17442f285f70d4a 0x36429b850b0b9e 0x12d4052870d0542) (w 0x5340c084ad0966 0x126404d80c30516 0x1d4c3a884970b46 0x1864124803b0af2)) (q (w 0x17143498baf0bb2 0x1ca42cd890910ba 0x65429140018b3a 0xd9c5e684d90e1a) (w 0x1d442c88593096a 0x156c2e287950076 0x924000874f07b6 0x1ca42cd890910ba))))))) (q (q (q (q (q (q (w 0x10743a140038b3a 0x171c25a8125093a 0x10d43a1409b8196 0xf8c2e3832f083a) (w 0xc9432b40a58196 0x30e3a183e9134a 0x33c375813d0c19 0x29424e84b90186)) (q (w 0x2a6c04d858f086e 0xa1c42380a30e1a 0xfdc001829f0efa 0x12441ed85590ab6) (w 0x1e5442e80010e9e 0x171448486190cd2 0x9fc1248baf0d86 0x1ca42cd87530ea2))) (q (q (w 0x2f7a000c03b0b3a 0x1bac19182ab13ea 0x156c2c8829f057a 0x167439485a307b6) (w 0x166c3a884910af2 0xc8c5c58bb08007 0x11aa04dc5c50d0a 0x1e341c383f508c6)) (q (w 0x52c0e685d111ca 0x26ec0c7870d156a 0x28b421b855b029a 0x26c14f85970b22) (w 0x12e44d980030486 0x1d4c2d184b50976 0x124400087190076 0x182c2ed862d0ea2)))) (q (q (q (w 0x166c484885d175e 0x1e1a001c59d0e52 0x5fc0ae409b828e 0x734155832311da) (w 0xaec15e814b0dd6 0x7404d8a2d053e 0xc56f849d029a 0x12442e2862d0f2a)) (q (w 0x1d4c3a884990bb6 0xec2ce87290b36 0x1bfa001c0010e32 0xbf43868ae71552) (w 0x2a3c5d888ed041e 0x162c2ce87290b36 0xa7c3a984ad1272 0x1d3c3c582b70296))) (q (q (w 0x166c24b859d0006 0x29601d80010e32 0x5bc3c2893b0e19 0x167414f80a50332) (w 0x438c87530b36 0x662052c0030e9e 0x16742cd80c38f7e 0xc3a780010e32)) (q (w 0x10a45a4874281b3 0xcbc0658b6b086e 0x364259829b145a 0x1c64001874f014a) (w 0x125c2ce803b0002 0x197436140018b36 0x1cac5e687128007 0x117c472403b8e5a))))) (q (q (q (q (w 0x3663508ba2814b 0x1c7a0aac24917a9 0x1ec105415d95fe 0x1bda0afc1670456) (w 0x122a0bec71f17c2 0xbfc5d8418f8cc6 0x68638987230333 0x6b625a84c71005)) (q (w 0x141c2ed86910a6d 0xb520e3c7230e3a 0x147c35641ff85a2 0x1c340358a328457) (w 0x16da12dc20f0452 0x121c2e1425d8b3a 0xc541b3836115de 0x524447851f1552))) (q (q (w 0x5241888b2684cb 0xce41248728852f 0x1f5c1148b5c8557 0x125c15582b5828a) (w 0x9742e189c30ab6 0x97618a851f04fe 0x8ae12e822b08d9 0x97411583bb07fd)) (q (w 0x97621b88e48457 0xc54577859b04c9 0x261c4c042658456 0x2bbc2cd849708da) (w 0xaae28f822b062a 0x10bc06580c10e51 0xeec21e86aa8183 0x170c2ad82a70f06)))) (q (q (q (w 0xb8e28f83150556 0xa5c17180c10e85 0x10141328aef0b8e 0x170c11581490aea) (w 0x1d5428f83150556 0x2c8c3ae40c18456 0x182c442894f0e62 0x1c341078baf0c6e)) (q (w 0x166c06088a90cbe 0x147c13f829715de 0x10ba060c22b062a 0x264459e85c718b6) (w 0x2cf4082422b8b8e 0x17b411583ef015a 0xeec4ac80e112fa 0x147c32f85490a8e))) (q (q (w 0x5240a2827f058a 0x22dc3c88ae28457 0x99632484370ede 0x2b44658a5112d1) (w 0x25f41b5840307de 0x79c2e1864904ca 0x4f40708b1d0456 0x166c2e380c10a3e)) (q (w 0x51413f8149058a 0x19bc4aa87068457 0x2ebc31b878d0776 0x147c3a18729180e) (w 0x996115859d0182 0x1bfa155c21503f1 0x6042e785cb0212 0x1a409b80cb0516)))))) (q (q (q (q (q (w 0x200441080670082 0x97c09e860b0c32 0x2f543f98107175e 0x1d52020c24904fe) (w 0xec42a440699642 0x1d0c020870d0452 0x99423088610456 0x30428f81cd04fe)) (q (w 0x1062cd859d0b8e 0x1c3a084c4fb0df5 0x1c3a115c27f041e 0x12cc19783a903ea) (w 0x7d62e2864f029a 0x125c0fa877d0e51 0x2ebc30c827f07f6 0x1a0c08441f58776))) (q (q (w 0x8ac32f854903ea 0x166c2ce80c10a3e 0x10613f804107f6 0xb520fac59b0ea1) (w 0x9245d785d90e22 0x3040a28b4b033e 0x166c24b8041056a 0x2f32115c51f04fe)) (q (w 0x1c3435f874f0cee 0xad42a384b50456 0x147c2cd84970082 0x2882115c1f504fe) (w 0x1c340d4874f02ae 0xad4115820f0452 0x147c2cd84970082 0x2e8a020c1f504fe)))) (q (q (q (w 0x174435086810502 0x7d615082a30bde 0x1062ce80410e51 0x2ed45d882f7179d) (w 0x7342d1852d03ea 0x1a7433b80410a3e 0x84c5f2422b8d7e 0x5140d98b4a84cb)) (q (w 0x226c1cf882a8503 0x2b4c20442e3872e 0x147c385873b0b12 0x2be412d86d885cf) (w 0xb9c020851f179e 0xc445298b3b0ad2 0x147c115849115ee 0x8ae24a82e30af2))) (q (q (w 0x2bbc14b846106bd 0x8ac3a7425b8a3e 0x8ae020827f04b6 0x67c444867503e9) (w 0xbf433782d5054e 0x12540e685a30a5a 0x2ebc2ec86370492 0x1d3c35f869d0cee)) (q (w 0x1244381425b8456 0x156c171869a85cf 0xb8e28f85bb15de 0x222415382e703e9) (w 0xb8c17b81e31762 0x19dc34e874f04b6 0x125411582490d7e 0x3040e685a30a5a))))) (q (q (q (q (w 0x83c3eb422b8082 0x156c4c182b484b7 0xb8e28f85bb15de 0x15542ad83ff0b71) (w 0xeec35f869d091e 0x22245ee82d085cf 0x298440682d505ce 0xb8c17b8b9d03c6)) (q (w 0x147c13f82cd0492 0x2ebc2ec822b0082 0x16fa0f1c6bf0d3a 0x2e7424b8b6d0c92) (w 0xad628f82b5098e 0x160c2ad84c50b71 0x18c431a877f0cd2 0x12d43988461063e))) (q (q (w 0x29841dd81e30a8e 0x2bbc14b82f703ce 0x147c13f822b056a 0xa12020c0410182) (w 0x30aa060c2871706 0x19a430641e38a3a 0x28e433f84c08457 0x52a14bc72116f2)) (q (w 0x10041f642b59586 0xb8e40787a285a3 0x103447242e794e6 0x14cc36a42e98f46) (w 0x57438a431193b2 0x1d5415488e282bb 0x2ac437587190eae 0xa7c0cc87568553)))) (q (q (q (w 0x244447941998e52 0x2e4218ac4c70592 0x81e105820715e6 0x81c0a6877d0e31) (w 0x120c0a586bf0baa 0xaf45da80110902 0xc7616082bf053e 0xc5618a8b9d0295)) (q (w 0xc76394831d0dd5 0xae40b782070295 0x2a6c2768878840f 0x81c16289b714ba) (w 0x4e418b43258b8e 0x120419282070d76 0xc42103c0110906 0x81c3c4845f027a))) (q (q (w 0x294126420797a2 0x81c55886f3049b 0x120414f85c7063a 0x6fc24b41998332) (w 0x64c4db8a5d040f 0x4a62e381288623 0xb963f882e5102d 0x31dc1048bed167d)) (q (w 0xc5c288814a862f 0x444099813505ca 0x4a400883110b8e 0x1ec35782e28267) (w 0x2e1c53983170632 0xc4416282f10906 0x4cc2e380110252 0x4a400883110f6a))))))))) (q (q (q (q (q (q (q (q (w 0x4d62e3813305e2 0xbc409a8b0d0fc5 0x4a400883110b8e 0xc440948c770266) (w 0x4a60cc86eb0022 0x1d4c36a822310a5 0x4d608c8a7c8267 0x125a097c12f1499)) (q (w 0x12d409941998f5a 0x1d5421b85970d6a 0x1b541e18b210f1a 0xb8e17d863c8267) (w 0x4a44ec813d0265 0x3de24080f70e86 0x3444a81c1092d 0x21c0b8820c8253))) (q (q (w 0x2a5c4e588c48267 0x2ac426388f307ce 0xc5446242e58e86 0x131c47982b7152e) (w 0x2b3a188c9c90d6a 0x2e6c54784b5053e 0x27ec2ed86910446 0xc5e62e8ab7062b)) (q (w 0x1d0a18ccab10622 0xac456e431d8902 0xcae3318acc864b 0xc6425883110bb6) (w 0x3dc2418481063a 0x1d0c17283168623 0x120407b848315c6 0x23cc40742e58622)))) (q (q (q (w 0xb9422c89590776 0xb9624180f70902 0x276437580f90da9 0x1c644fc86ea81f3) (w 0x3e607b80f88623 0x1ad449882750295 0x1d0a13ac22d0452 0x2adc13a8c5d062a)) (q (w 0x120424184371562 0x3e438682e501ee 0xc5424184b0862b 0xc5e1bf8718862b) (w 0x52c2b1824f0f3d 0xe140b78481168a 0x8b410780f70622 0x3e438683150452))) (q (q (w 0x29cc17440f985ca 0x27642388752849f 0x3dc36186690dd6 0x305a172c4810e86) (w 0x1d0c188843f041e 0xb9424080f70dd6 0x1c84052844085cb 0x9b42a8896285d3)) (q (w 0x1afc31c865d0efe 0xba617480cf0d86 0xaa417480f70dd5 0x1d0c1728ab107f6) (w 0xb9607b84810b8e 0x15bc24b89030295 0x83c57783dd0592 0x2945d88a8f05ee))))) (q (q (q (q (w 0x29422087e085d3 0xac43aa40a585d2 0x2852052cab1014a 0x231c2ed88ed181e) (w 0x1d5435f877f0562 0x315a052cab1014a 0x1d242ed878d0776 0x29439a874b15fe)) (q (w 0x2df449440a59562 0x29421f878d0776 0x171c24080f701f2 0xba618e848305ca) (w 0x62c188c66d1601 0x29620c5c23716e2 0x131c119814b025a 0xb9405281f10316))) (q (q (w 0x120424180f701f2 0x1352096c2e90b8e 0x24a43c6418b96a2 0x4b40c5843f046f) (w 0x3e405282e9063a 0x120c17285c701ee 0x5ac18840a58902 0x2c1c0038128825b)) (q (w 0x120c113803316a2 0xb940b7820d0902 0x9a2019c0f900f6 0x125c0e0856301b6) (w 0x8340a580331896 0x1ec0af822714aa 0x3e4240848302de 0x294375403385ca)))) (q (q (q (w 0xce01980f70e1a 0xcc2e440a58ffe 0x297c102881281ef 0xa9c18f40f9822e) (w 0xcbc00184228253 0xdfc0e3400395b2 0x4ec35c8455151e 0x1d520afc20f047a)) (q (w 0x65443e815f098e 0x82c256800d096a 0x24bc046803301fe 0x10dc5a4415f892e) (w 0x4dc065816713be 0x234019811710fa 0x165a0c5c4a7065e 0x464093813f01f6))) (q (q (w 0x1d540c5800d1012 0x125c4978033094e 0x26403940fb82be 0x29d423b88230a86) (w 0x125c07d84ab056a 0xcc4c2808d0066 0x36c319884a81f7 0x5bc017881701fe)) (q (w 0x21f4001413f811a 0x2c01480cb0af2 0x2340198117026e 0xe09f874301f6) (w 0xa65948207125d 0xdd41d584a71291 0x125c11e80650d0e 0x49c2cf813d0272)))))) (q (q (q (q (q (w 0x202409a811910e2 0x3442580ff1046 0x3ec2bc80030052 0x4fc3a1808d0066) (w 0xcc40281368007 0xcc5fb88948053 0x19605280870006 0x201417582530019)) (q (w 0x3ee1028081010e 0x35c07fc37f0511 0xb4400680bb0196 0x1a4c4b08593035a) (w 0x201435f85c50baa 0x9e41358277029a 0x29cc41f413f84e2 0x57c094872282bf))) (q (q (w 0x4fc3aa8baf0c6e 0x52c07d82f7128a 0x1ec032816702de 0x29400180870102) (w 0xfec43e800c80cb 0x208c0b88bb101f7 0x4fe17b80330416 0xb840afc1330019)) (q (w 0x4fa0b3c1170232 0x57a09fc2f717a6 0x6fc3d6883301f2 0xa2439040f98b3e) (w 0x1afc3bf85d50b06 0x15c4194892d096a 0x29c163827d0ab6 0x32c006887d04a6)))) (q (q (q (w 0x3e424b802901f6 0x29e0b8814d0066 0x4f42ed866308f1 0x202409380fb8272) (w 0x29e0198743014e 0x1d520afc87d1435 0xcbc25784b5109a 0x57c1fd8ab11692)) (q (w 0xcc07c84970e86 0x4da0afc20d037a 0x32c0af418b8336 0x82c10780330316) (w 0x2b0c52b40a7814e 0x3e424b80a70296 0x2940328003027e 0x4ec12740a78066))) (q (q (w 0x82c303823d027a 0x4fe24b8aa50006 0x1c62014c1710051 0x1ad411e415f81fe) (w 0x49c15f813d01fa 0x216c4d6418b9046 0x21f40af419592da 0x53435f85d5001a)) (q (w 0xa4065818b0066 0x2a940a5813f02e2 0x59c5224029892e 0x6fc46d80f90296) (w 0x29c01480330b3e 0xff2014c065014a 0x194014816f0332 0x1c3405280330006))))) (q (q (q (q (w 0xa628385bc8007 0x6ea032c1d50361 0x3e61d380a781e6 0x14e209fc2bd0fb5) (w 0x14e20afc3cf0446 0x23b439741678776 0x62e2158aca82e3 0x8f20ccc0f11595)) (q (w 0x19640c7419b9462 0x2ac401184210776 0xf8c065874301ea 0x63e0cc84830166) (w 0x176c33189430915 0x14c00641c78776 0x2cc0e38053876e 0x63c21580ef0906))) (q (q (w 0x14e2418052831f 0x9c40918a730f45 0xdf41618057009a 0x101420188cd08ea) (w 0xeec50183d1080e 0x109c215870b00a6 0x664059839f01de 0xac41d404d831e)) (q (w 0x13407a81270112 0x1360cc84830166 0x1341bb85d71595 0x14e0778a2e809b) (w 0xa7c1fd80b30471 0x71e0658289031f 0x55c451848d0dd9 0x63c47641c7838e)))) (q (q (q (w 0x1afc2ea81c70e3e 0x1c320c7c5db0c5a 0x6640c781c7949e 0x63e029808301de) (w 0x21bc1b18c230dd1 0x63c1a7849713ba 0x3bc0cc84830166 0xddc1ba8059084e)) (q (w 0x2cc1f8804d00a6 0x1340708aca809b 0x62c09583b8809b 0x29aa026c483009a) (w 0x14e5108baf0d7a 0x52415b8b390cd9 0x62e1418a8e8167 0x63e49e804d08fd))) (q (q (w 0x7564ff8199934a 0xbfc4d781851361 0x83c17b82c8840f 0x89e15383230252) (w 0x17ea11ec7950b89 0x1fb40a5424f83a2 0x167c24b40b38166 0x133c15d8b4c84e3)) (q (w 0x9e62b6832c84ef 0x4da13ec3bd0911 0x29140a5407580ea 0x6fe0df88db115a) (w 0x117c141cab111c9 0xb0e0a28516856b 0xb1e3b3894f0e3d 0x2c004813b14e1))))))) (q (q (q (q (q (q (w 0x2ec2168c0e7021a 0x176c3168b69137a 0xc64bb803085cb 0xff2174c2bb1569) (w 0x4e423c43118066 0xc6609a8a16862b 0xf0c24883710f45 0x4f425a86d5093a)) (q (w 0x19dc3a183310b2e 0x1d3c2e2864f0d7e 0x120424187370066 0x5342a08922869b) (w 0x1e043a880670f2e 0x52c020851b1252 0x1cdc3a78495183e 0x1ef42d4434f8582))) (q (q (w 0x163c3e9855b0d6e 0x1e5c24e8153096a 0x19dc48487f70922 0x14ac16141538d7e) (w 0x54c3a8837b036e 0xd3c15f814b0eae 0x1714327834d0582 0xcc24a874f0662)) (q (w 0x1cdc24087430b8e 0x1bac00887190906 0x10ec21f84390eaa 0x10dc2408743087a) (w 0x6de11e849e82a7 0x1cfa15fc43d0915 0x10fc24542c19642 0x11a418085d28587)))) (q (q (q (w 0xc662e38318869b 0x2ec2018c031075d 0xe843c6434f8db6 0x19c30143619692) (w 0xbdc5e181fc86cf 0xdee5d78bb10c16 0xe420dfc59f037d 0x14040bd43918906)) (q (w 0xc62cd803082f7 0x1b320a2c14502f1 0x1d8a0bcc71f1636 0x1d9438e872d140e) (w 0x269c3cb86d6872f 0x30e41b043998db2 0xe860b78a6286c3 0xa1a11ec23d15bd))) (q (q (w 0xa1e15385850aa2 0x1c221d4c4831629 0x29521d5c119021e 0x219c16b407780ee) (w 0x64c0a543af863e 0x222a1d8c20b1612 0x3cc3d043b785ee 0xdbe1b78a0881e7)) (q (w 0x11e16a804705ad 0xbec3ca869d03e9 0x171435f8a8f0922 0x1d844a789710d72) (w 0x91612285bc85af 0x5160e5814510e5 0x72e18481d90d71 0x274c12f83550985))))) (q (q (q (q (w 0x18b433183210646 0xd5624d855483b3 0xf1627189a51261 0x44e26381130c4d) (w 0x29fa1eac5c71711 0x146c252426984d2 0x8ce119895e87b7 0x14ec29c81dd03b1)) (q (w 0xbec0bf822487bb 0x4a44a787c705f2 0xf9e0ab860e844b 0x2e9a1f4c8730e19) (w 0x64e105820d0326 0x82e24088df0659 0xfbe10785491141 0x262a1f8cb750e19))) (q (q (w 0x1fc38643f58902 0xff6117870c80ff 0x5600a80170f2d 0x1c3200bc2290e19) (w 0x48438643ff8366 0x1bac21f831c8243 0x100e17f8bb28803 0x1d5a203caab13b1)) (q (w 0x1d542ae82b50882 0x1aa42e3831d04da 0x29da136c4810bb6 0x6fc38642b585f6) (w 0x196c1438420837f 0x1baa143c77f0baa 0xbfc4ed426d84da 0x2c0c61f86b4881b)))) (q (q (q (w 0x1b5409d8a72882b 0x30c45cb88e5082f 0x32c14c87dd04d6 0x5240a385c71556) (w 0x9b415b86c30cba 0x27642008481063a 0x33c203426b8066 0x197413587430e32)) (q (w 0x120401984010d86 0x27a433a818284d7 0x304c321814b0cfe 0xeec49483bf07ca) (w 0xcc451586d5131a 0x2e5c472878d15fe 0x9b42bc84010e9e 0x19dc361865d0ca2))) (q (q (w 0xcc4ec831d0d7e 0x1820c1c48304d6 0x1c6435f80cf0cb6 0x33e526870c80c3) (w 0x1baa135c79d0e19 0xc6c0c241838306 0x9b61438754830b 0xc82143c78b1895)) (q (w 0x9e40a542e385c6 0x20c44d58593135a 0x9e60c18b731056 0x12043a180fb0305) (w 0x3ee01984950062 0x2baa18ec7fd0ead 0xefe35f874f0cee 0x9e400681c10ee5)))))) (q (q (q (q (q (w 0x12d41df85c71522 0x52c57e814d14b2 0x38c06f8ab50536 0x60c0088a91057a) (w 0x125424087430b8e 0x1ca4124831c84f3 0x67c38c84950062 0x125413c85a71432)) (q (w 0x3ec0c180110066 0x9e606f857281f7 0xc660c180110632 0x442e38a9101f6) (w 0x3ee01984950306 0x37c5aa889107a9 0x52c1b4800d0306 0x38c0c180df16aa))) (q (q (w 0x44019849507b6 0x54c11b431d8306 0xc6207dc0fb063a 0x60c00880fb06f2) (w 0x3ee2418033092a 0x30a419884910945 0x19dc3a187370ea2 0x60c24080df0d7e)) (q (w 0x29a40f2812e8633 0x107a097c1830022 0x1cdc19c83310ab6 0x14c4516823f029a) (w 0xc640a4812f057a 0x60c3a1874f01be 0x3ec24086bf0cee 0x420f2c4830066)))) (q (q (q (w 0x2fd213cc18304f2 0x4bc06f8081057a 0x9e40d982290412 0xcc0f281830022) (w 0x54c09e8ae2825f 0x120c09781538306 0x7961148280825f 0x82639c8aff0eb5)) (q (w 0x14c4516803918a1 0x60c21b8c07057a 0x203a114c4810e86 0x8a43c68279827a) (w 0x60c06f83190292 0xa7c43242298e9e 0x15cc0d985c717ea 0x15cc0a488ab0306))) (q (q (w 0x442e380df0452 0x4bc2ed862d0306 0x54c24180fb0066 0x18b410340118906) (w 0xce48486210bb6 0x64c53f40fb941a 0x54e15e854e825f 0x60e4df86c50e7d)) (q (w 0xa12060cba50181 0x20740fd4193847e 0x9a409741b383fa 0xac4337412f82de) (w 0x81e124822483fb 0x89607286090c25 0x1bac4a182b10fd5 0x444e242298eaa))))) (q (q (q (q (w 0x118447187328503 0x89461943198e62 0x1f02112c0110e7e 0x1d0a18ec223079e) (w 0xde621b843d031e 0x7661e081d90a75 0x12221dfc5d1189d 0x20fa1dec3bd08ca)) (q (w 0x1ccc37c870908d2 0x1600285fe87ab 0xf6e3b584df0065 0x1b9a0ecc69103b1) (w 0xac45ad800d01c6 0x8943a140e3853e 0x1c2112c73f087a 0x38c5168ab50292))) (q (q (w 0x5bc1128a1d053e 0x5ca038c73f0e7a 0xa1c38640e38782 0xbe411080c0844b) (w 0x10ac304428785f6 0x81e10387228563 0x38e39280e30e5d 0xe0a143c2870251)) (q (w 0xef423d86450886 0xb560d282d48707 0xa5e14b83530b01 0xd4e0b78b5b0019) (w 0x1d021decaf50e19 0x6ec3864401941a 0x33600880cc8377 0x1744321846304f9)))) (q (q (q (w 0x1d0a13ec3030286 0xee41dd833f1642 0x1594449837d076a 0x13a181c011000e) (w 0x146219fc01101e6 0x4407c44078b36 0x11ec22183a481f3 0xe961e08aff137e)) (q (w 0x253c1538979050d 0x18b43ad871b0492 0xa1e35f85d50bb6 0xfcc22285350715) (w 0xf4c3c68b210f46 0x2dfa1c5c39f0776 0x2f640f643d39202 0x1a945d182cf09ca))) (q (q (w 0xbe417d85d10d1a 0x13920f6c6bf0d3a 0x8f20d2c1a503b6 0x2a3c0f6818702fe) (w 0x135a0c3c4911762 0xc6c54e853b03ba 0x76e25b82ad055e 0x28fc22186430d15)) (q (w 0x1e8c472824706a2 0x15941dd88b6847b 0x91e008804f057e 0x13a15fc35d116d) (w 0x1f52027c0110606 0x1c3215fc513057e 0x2d045b6407980f2 0x2a3c35c829f05ee)))))))) (q (q (q (q (q (q (q (w 0xc0e3ea8a05041e 0x1f5451185691541 0x210a1a8c5130b36 0x216c47986b504ea) (w 0x9d626383590a8a 0x52c11789b316b9 0x131c5be88f30466 0xd642248b42845f)) (q (w 0x8be263822f1542 0xc8a119c5690659 0x2a7c39243598442 0xd66151835886bb) (w 0x52a128c2b704a1 0x10ba1f9c8bf183a 0x138c1e289a5165e 0x8bc13a43c58022))) (q (q (w 0xc0e2638303092e 0x26bc107829f0225 0x442e441139362 0x106e15884b28833) (w 0x22240e281e10591 0x11344d641c5889e 0xd4424b822e83c3 0x6940fa422f898e)) (q (w 0x1d92164c491030e 0x1ff43af43518066 0x1a441ee86b8883b 0xb2416b43dd8bb6) (w 0xf4e13183d28593 0xf1a091c3950245 0x63e008818f0892 0xe562ed8691110d)))) (q (q (q (w 0x1e8a1e3c0cb0fe9 0xdc220fc9f704f2 0x10e41e089bf0662 0x4455d43718876) (w 0x63e4f8818e8847 0x1b3c37c83cf1071 0x2312212c72f0e66 0x267c2d543298652)) (q (w 0x1acc23483011216 0x4421a43018bb6 0x10a600887ce884f 0xed21dcc0110771) (w 0x4409b43b58022 0x10b60088834826f 0x246a217c0110c8d 0x443ff44318022))) (q (q (w 0x10d6008895c8867 0x2802220c011132d 0x444a3444d8022 0x8660088218889f) (w 0x2a0a22ac0111309 0x4443e44598022 0x11a6008860488cb 0x2c42236c011158d)) (q (w 0x4455944718022 0x11fe00885cc88eb 0xd6a240c01118dd 0x44620435b8022) (w 0xe9e00883a68907 0x1dda242c011106d 0x4433344878022 0x122e00888088913))))) (q (q (q (q (w 0x492247c0110be1 0x4407541258022 0x126e008879281d7 0x204a24fc0111051) (w 0x441c744a38022 0x129600888d4871f 0x8a02dc01100b5 0x442d840238022)) (q (w 0x12be008857e8957 0x19f2258c0110a95 0x4419d44c18022 0xb4600882d08677) (w 0x20e2008c01100e9 0x1b3c37c87250786 0xd542c140758e66 0xd56124855d0efa))) (q (q (w 0x5d20b1c1630e19 0x704386417583e2 0x5b60b6870c8383 0x1c32045c08b0e19) (w 0x21c386416582ca 0x23e0f8808e810f 0x722116c22d0e19 0x7c411a41c983e2)) (q (w 0x836106870c846b 0x1c320dec1bd0e19 0x204386416f82de 0x1ee03d870c8103) (w 0x1c32102c2050e19 0x23438642038406 0x806100870c811b 0x5da0dac1b50e19)))) (q (q (q (w 0x10bc386417783e2 0x130e469870c885f 0x1c32262c6950e19 0x233c38644d7914a) (w 0x13860f886c089b3 0x1c32271c1f10c95 0x7c443f44e5902a 0x13d60f8877489e3)) (q (w 0x1c3227dcad90e19 0x7c408f44fd94fa 0x14060f88672823f 0x1c32284c1f110dd) (w 0x229c386445988b2 0x1446412870c8a17 0x1c32289ca170e19 0x202c3864517957e))) (q (q (w 0x146e583870c8a33 0x279a291cb130e19 0x11dc386452583e2 0x149e411870c88ef) (w 0x1c32294c8170e19 0x11d4386452b913a 0x14ce3ec870c88eb 0x247a29fcb4f0e19)) (q (w 0x7c45ae454183e2 0x152e438870c8a8b 0x1c322a7cc010e19 0x7c457845519832) (w 0x1206240870c8aa7 0x187a2afc1f10ef5 0x23bc386456583e2 0x1216242870c8acf)))))) (q (q (q (q (q (w 0x1c320e2c1f10389 0x7c4483448b8916 0x15b60f8885e8ad3 0x1c32247c48f0e19) (w 0x7c4358456f954a 0x15ce0f889cc8ae3 0x1c322bacad50e19 0x7c4629457f8f1e)) (q (w 0x3ae0f880ea8b03 0x1c322c2ca350e19 0x7c4335458795ae 0x4c6098870c8b13) (w 0x30b22c5cb4b0e19 0x2ddc386459b83e2 0x16a65c7870c8b4f 0x1c32252c4a50e19))) (q (q (w 0x7c40f745778aee 0x5ee0f8817a83df 0x2cd22d7cb990e19 0x1db438645b183e2) (w 0x1046208870c8b67 0x1c32188c3110e19 0x21438645b594aa 0x16de0f88652810b)) (q (w 0x1c32257c4af0e19 0x6bc38644b18962 0x16e60f886ca835f 0x1c322ddc84b0e19) (w 0x17a438641e583ca 0x4ce099870c8b7f 0x1c3210dc21b0e19 0x13043864135826a)))) (q (q (q (w 0x171e54c870c8983 0x1c320f8c1f105a1 0xe84386419b8336 0x54e0a9870c85a3) (w 0x1c321d0c3b10e19 0x1dc3864145828a 0x9a6134870c80ef 0x1c3207cc0f90e19)) (q (w 0xba438643b187e6 0x4be097870c85d3 0x1c321a9c3530e19 0x29c386407180e2) (w 0xfce0418470814f 0x8ce26682330b25 0x5340ab808d126d 0xa1c30c820f0f8e))) (q (q (w 0x92413f8baf129e 0x534107893688e3 0x2ebc30c877d151e 0x133409c8876899b) (w 0x12e43d445c9811a 0x1ae4429853905f6 0x4f436744b9830a 0x176c22e831d186a)) (q (w 0x1184398872f0e56 0x7743d445cd84fe 0x174e0cf891883bb 0x1d7a238c4710b99) (w 0x1a443b48741074a 0x2ec42ed82ff0cc6 0x137c23882a70b9a 0x137c07d44718502))))) (q (q (q (q (w 0x11c4398876b0ece 0x13cc2a344718502 0xb40b284c309b6 0x32c28c826104f6) (w 0x238449b814d0512 0x2ec410786190e12 0x11c4140894f175e 0x1d3a0b2c08d054e)) (q (w 0x184434c877f06aa 0x986503862d0c62 0xa9c39983e70ebd 0x2ec409d870886ab) (w 0xd541308add0d9e 0x596153828102ca 0xe0c312821f1449 0x176c5d886630e12))) (q (q (w 0xa9c3998725129e 0x1e3409c8c36843f 0x18b413f82070786 0x81e5d786190bb6) (w 0x14b43a08bb10e12 0x59410f82a708e2 0xbfc5ee42618502 0xa040b2821f04c2)) (q (w 0xd5609d86de84c3 0x2b745d8870905fe 0xa9c140821f04c2 0xf6c398416582ca) (w 0x206210fc1650502 0x18b417f827f027a 0x176c31686970bb6 0x1cc43b582ff043e)))) (q (q (q (w 0x29ea0b2c28102ca 0x55c14580d101a6 0x93a130c2cf043f 0x1cac51987af0086) (w 0xbec10f863c849f 0x23b412f824f0492 0x18b410b8a4b06b2 0x2ebc30c860b0bb6)) (q (w 0x1210fc6bf0d3a 0x4c0e881b10142 0x1df414282890086 0x160ab8a330f5e) (w 0x1df417c814f0c79 0x14395824905f6 0x6da002c2171312 0xa84127401382ae))) (q (q (w 0x5c410b8a4b06b2 0x182c2ed862d0e5e 0x12d42ca4043975e 0xcbc1f184a10bea) (w 0xa2c065836b0c7e 0x1afc33b8baf0c32 0x1be41118a24829f 0x176c31688e9151e)) (q (w 0x4e409e84248363 0x1cbc0d882a50dca 0x1c220d8c2810e66 0xa9437a86b90272) (w 0x2342668033030a 0x176414084df036f 0x1b7a127c1b1175e 0x2a3c266822300f6))))))) (q (q (q (q (w 0x2bfc4df83f90972 0x1d7c3b487410782 0x1a442ec824f0066 0x137c2ed8baf0cc6) (w 0x53a0d8c1b10502 0x93e3a1814f88a2 0x1d7c10f86f502ae 0x23b4506848d053e)) (q (w 0x9242ed862d0af2 0x7bc09e86f0850b 0xa143b482ff0806 0x59426f80430502) (w 0x41c0e540438362 0xe7c203882a8363 0x2ebc2ec81b687b7 0x42e180810a836f))) (q (q (w 0x173c14585e5013e 0xa84489804703e6 0x1ff41088213053e 0x1d5c4b889af05fe) (w 0xf6c3948249036e 0x18b402184df092a 0x2ebc2ec86190bb6 0xa8c13041b782ca)) (q (w 0x1ae454787af04be 0x9865d786190c16 0xf441b984810a91 0x210437e43018a2a) (w 0xcc3ab43db8046 0x6dc26f80310e52 0x42a018c043092a 0x2904145809f0bce)))) (q (w 0xa840d381f31226 0x1ff417f8971053e 0x1ca41248757135e 0x2ebc30c85db0c5a) (w 0x10c24a81c502ca 0x318062 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16980599024),(1,1040449174217523246),(2,33800793904509212887382192755900795065663308095535),(8,84672462856327),(9,468430992672481327),(10,58830784421895),(11,132503030833198),(15,136903090692231),(16,138004615774379),(17,114363102060679),(20,563012083009773610),(23,963884132261617799),(24,129208052826167),(25,563008231497457710),(27,1121499123834839191),(28,5132066189152294008878099034480790),(29,886435798775119776134115835951),(32,139104395567159),(35,1414163272303001611),(37,16846266539),(38,14161666199),(39,5132063720829772909824634417954937),(41,69520835506133846121111594),(42,8634112140176970268700),(45,936862535705043083),(46,11807051246232075632688),(47,68727060791355),(48,8486430115491096485913),(49,9334975834338937225364),(50,10994750418568285085706),(52,16643711056),(56,5030631863957386473636177826660398),(57,131953543487632),(58,9298086856937903882298),(59,1085458779393286190),(60,8634008573885799260206),(61,9731956782),(63,113809185431598),(64,9597706286),(66,8486434621845811585070),(67,9597673518),(69,113809051148334),(70,13892706350),(71,7600707155339020124207),(77,9335174029561080242357),(82,16980435131),(83,968376186748067886),(84,134700644655253),(89,1121499123834781831),(94,65288783476244755810246792),(95,8634112156669644849190),(96,6287799533827022899667315317899304),(97,8855491124699466227879),(98,7464223873909382567510261274902572),(99,4462655056206179551408873255616652),(100,995410430440046736),(102,136354878382214),(103,1085462629361762350),(104,11437373171306787553299),(108,120906233110589793607516210),(109,12282159242),(113,8855364999166525128751),(117,8486470661088258187311),(121,968387731620216967),(123,2048231),(124,74962256289208513695506478),(125,563012082942304311),(127,1396199451059863574),(132,927843788289327160),(137,96723363849712297460080699),(138,13208413754460539248678),(143,76473192009122788559372335),(144,8892172917275247042606),(145,66498484158208914511577236),(146,8855486620552029077654),(147,963870386017198219),(148,175929981108279),(150,1121523313157791913),(151,1040432129304018990),(152,1080966727187955758),(153,127005002620974),(154,1126002723394773038),(155,10335993998),(159,1121523864993980569),(161,222104838832168),(162,4746653355894328151246808166744110),(167,616559126116014589714547228710),(169,1121523313090437166),(170,481917599413035034),(174,1080977172481114166),(175,202317723697169),(176,6125540256393235927987932551790632),(177,100616656707630),(179,1657439569421631536),(180,118211393020039),(182,100616522227758),(183,127005875298350),(184,1080966169043075119),(185,66528037437487),(186,819747502366441519),(187,1035920284480225327),(188,12987588791867315814454),(189,76171219020307545581469743),(190,96722920826066617038716975),(193,12987624833856393936983),(194,94904587815235734427017262),(195,896306069570746412210724495416),(197,30239791308823),(199,1121523315238363278),(201,1396214294534086694),(202,76171514199764864320848078),(203,1135033560404377661),(204,1121523315238363340),(205,72542412189929220567334958),(208,1135009372893020214),(210,13355924648405873598509),(214,911199133143534076116367179830),(215,1085496714423746606),(216,10402897949),(217,91282754872004453815599118),(218,95119232557102),(221,837770146072289326),(222,102815813951534),(223,1058448727105191982),(224,129204093018158),(225,15828342356412694454294),(226,9335137998015013797935),(227,8486322022506594091054),(228,1053936882281431087),(229,8388845594),(231,118209782366265),(233,370242004494155684002153376734995344924686),(234,1121528813870309583),(236,124523787147847333575000108),(237,911161350079068966706804662329),(238,37480722275694266527842365),(239,1062978720112394410),(240,1135044011470020809),(241,1139543210769096880),(242,8892366574258851520558),(244,9335174030109829619916),(245,3793263735438554786575352534868118),(246,7342539321923554608827506421620776),(247,131951059501103),(248,927842139089559599),(250,61484056214735868069710193856604463148),(251,1360149213027319846),(254,1441218405171699737),(255,6369290704535133238451958136061979),(256,97318255845422),(257,97317987409966),(258,94019452526638),(259,41875712293557209111369033570536841262),(260,1080990368231374936),(261,968390482211733654),(262,93469629595694),(268,100615649869962),(269,14429937710),(271,4665414760015626494566362826334255),(274,74962256293718160636829742),(275,11807055750386760491063),(276,136349643415612),(277,235854908760152),(278,132503030800430),(279,9335174030110903353489),(280,72845455256518530608226440),(281,76473745618639723924390072),(282,797231703320035375),(283,16107815000),(284,136903359135890),(285,136903694680169),(286,7342539322225786072743313255661612),(290,37480648475195075696345126),(291,58491062448876438067377824837443461207),(294,1139548152799100984),(295,616549755796989254441233694758),(296,1121514516997644435),(301,1121528814205984817),(302,1777756),(304,3800421124791033266223),(305,15089999664377422553128),(306,59485386977857125768472550465236992038),(307,8486470663288825004182),(308,1040432131384459310),(309,1121528812326428718),(310,15533275451155380887574),(312,16846184635),(314,75264524642109967228846224),(315,9298280536462704672937),(316,131955221012561),(317,132505044328583),(318,871535178014029477098989879325),(320,2072811),(321,136353804386396),(322,5111783783779882391813240555757615),(323,8855473083358559125563),(327,131951059468335),(330,16106528815),(331,4192877687674215226488315758594009882761502774),(340,1135043459901997208),(341,1360112928807854094),(344,7933050320630373081254),(346,50180425797706665224329715836525076522),(351,76473708761182573487063239),(352,1117005963124670542),(353,193519885615129),(355,1117024661197946928),(356,4126130650083287969152484073907683203379322935),(360,9187564043223428407342),(361,1585335796432035869),(362,11585037196439035723821),(363,72544182757564033626726448),(364,32989308600346),(365,32439284351002),(366,1515580),(369,503671074678136251063243816436541667278888),(370,1117024661197520943),(371,1135039061318402192),(372,1121498574078943278),(374,824241198402494478),(377,76473745654659174557671600),(384,8892389115898166353966),(385,9335174030110903419086),(392,8523413693231168675886),(393,139100771729565),(394,106394770402106484542537815),(395,12215058489),(396,9298276008123997814842),(398,226507516420113),(402,66523607801873),(404,1135044010866049225),(405,1855619399744159888),(409,1441220604195102737),(411,1121523315976560841),(412,128658296438834),(413,1121523315238314134),(415,8486470661638013960313),(422,563016479780855837),(423,1080966175620202552),(424,9298212913740494856238),(425,69822329100303200804716590),(426,138549002207248),(427,34155438284886500071055374),(428,175929444196393),(429,9150553451042148909206),(430,1080977172749492282),(431,1548344),(432,623986462939549733805560610831),(434,8892123369431062618246),(435,15975704609037249544239),(436,100617461899411),(437,118761685827734),(439,13355924648407215857675),(440,871610737132287133914753589327),(444,127007485534297),(445,56523849801459286612951054),(447,10201014327),(448,1612345298024603689),(449,1837662170403250255),(450,1515568),(453,7342749798025587248256633721643014),(454,226506979254320),(455,113813212414094),(456,114363102052491),(458,1117024664419434543),(459,96723363845204846522581098),(460,70730646769464014830690320),(461,76473745654644329338511513),(462,114363102478471),(464,3772981326741597458334482080841774),(466,911230258961503497657531555919),(467,1117024664419754118),(468,932345738515603598),(469,138548868112445),(471,792376532571739135308892430362),(472,8670793972341076508718),(474,114363102478478),(475,9335178530960275210301),(476,113813011087502),(478,74962293209700666021363758),(479,3283912300072813297704),(482,623997044324473762466791555222),(483,680091928083693638),(485,1139539913509257386),(489,7464236253309775443856299921907752),(490,1135009371148722234),(493,936862534430064775),(494,4427727540528647626800),(500,8633913987295756763182),(503,1062963870932803631),(504,132502560841774),(505,1058472370632253579),(506,972895730301067417),(509,136351656902713),(510,132503030603822),(511,102815948431406),(512,9298086816800494280751),(516,1085495068377948360),(518,11806956639301739094075),(519,1253392),(520,55314887164969387375542318),(521,75263749811297729922900116),(522,616566985868110800645122334872),(523,16912195600),(524,250),(525,69823804979456082401747110),(526,9298194897142962077738),(527,136355549659228),(528,1540279456911474710),(529,75264635318065312367788238),(531,118211594469526),(532,118211527385238),(534,8855414550312466382990),(535,64685206127272410330783790),(536,8486466158589753508040),(537,2072763),(538,8486466158589753491595),(544,1139543211440201929),(549,75264635254997320633229446),(550,1058460275534569670),(551,1053956675907190982),(553,75264524660127114047447193),(554,1925307),(556,842264400186425390),(557,74962256289203563610619951),(558,544997684231733304),(560,1116994974383554617),(561,224306613780509),(562,102814606057614),(563,1842040975191941177),(564,9298244509316563935374),(565,4575211411229903487004),(566,1053956125748215946),(567,777520038636113978410867761199),(569,16913244316),(570,576949579437753851419110195246),(571,114363102445614),(572,106394770402106484743864407),(573,193522167308361),(574,3948067150369521066031),(575,8486466158039661658246),(577,69521167673662056447795350),(578,76171182131349388753199150),(579,8486470661086043586694),(580,114363102224523),(581,102814404665390),(582,1441214006856900633),(583,702646214466912302),(589,75264266383184387462783180),(591,972895731307700371),(593,9224218816399394627726),(594,84672664100910),(597,579425459516324627913773269126),(599,8634008580482063777838),(600,72845455409661261185663022),(607,13208413748962376736809),(608,86321730248750),(610,103915459821614),(612,1548336),(616,13356357008817132494946),(618,75264524642103368145567896),(619,129203757473838),(620,75264487681034835352182830),(622,9150666051479267508390),(624,9224425995178607796271),(625,8560329705972183662639),(626,1085494517078237230),(627,1630433370859986986),(628,1058448728984338571),(632,69520097640877802478682159),(634,8486326530504804843567),(637,1053956125546856494),(638,9224214310050988122158),(639,126458401448087),(640,8523413684433464639535),(641,116010826260627),(644,69823804979453883109654575),(645,6862968009424483991598),(647,901317066687058524539715969067),(648,792727003308638254),(649,8670987641421523140654),(651,96768164454446),(652,113809789468718),(653,828762946549137454),(656,932345739991900206),(657,932346290217500718),(658,9187564044321865908271),(659,102816149495854),(660,1040432130646196270),(661,70730646913613842086936622),(663,1945599024791339022),(664,1121496924475826326),(665,1044962122311065646),(666,1630361895557636173),(670,127008760782983),(671,1040449723772100654),(672,8486331036855090610223),(674,75264524642109965081051183),(677,93469830922286),(679,932338592495231022),(680,842268247806033966),(681,69520097645399546329890863),(683,13825605713),(687,8486470650642897723439),(689,101167352037514),(690,69521019991610429048668207),(691,1085468126920122414),(692,1035925232282550319),(694,623997044324487282064853745711),(695,1121523315976249390),(696,75566497644411816678342703),(697,797231153564221487),(698,8892389088407757897774),(699,1058459724167700526),(703,8597218666330316947502),(704,1035937326977835055),(706,1058448728715903022),(707,8634008580480117588014),(708,76473192009125537338515503),(709,8486322025807008301102),(717,1053939631060500527),(723,1085460428459401262),(724,932341891298582574),(727,132503232192558),(728,75264524664630714949877807),(729,8634112168222034051118),(730,1085458779393343534),(731,8560329705972183736367),(732,11142482000992471924750),(733,842267148361449518),(734,59380809392170),(735,623997044324487282064853655598),(736,23624032348),(738,424),(739,8633913992795328397358),(740,9150517391998425948206),(741,213856219643910),(743,213308745809960),(744,224853617901608),(745,113802742186027),(747,14429642890),(748,3547451),(749,413),(751,3318031),(752,3514641),(753,3186967),(759,220455571390504),(761,9664077871),(762,7785300018),(766,9187564043219535364155),(768,3350827),(769,15975704609030874193934),(771,1121528813870399654),(772,950361788238839958),(773,3547439),(774,193523711090776),(778,129206576603275),(779,1085464275340427320),(780,3547447),(781,36269877760486248263516184),(782,3350841),(788,13208332681418425950255),(791,968376736571383955),(795,3547457),(796,30790016974870),(797,3099395317538511470598),(799,118761685926038),(800,75264524642109966758838415),(801,222656742391880),(802,224306009833544),(806,9261387039519393898649),(807,3481935),(808,3514703),(814,3514711),(816,623996742093032377856596476104),(818,8539201488538781780368222090264616),(820,3514721),(822,1121499123901980838),(823,175925820325917),(827,3449191),(828,3416427),(829,1139513522277163178),(834,3481963),(836,8634116675671562698895),(839,1121528812863414441),(846,3449203),(851,9261387053816064991401),(860,491568),(863,420),(865,428),(866,193522167414871),(868,11807051246232075173935),(873,8855364976076176875535),(894,113809789468807),(900,138550948626493),(901,1139547611097399374),(903,136351656902704),(907,1117010367546597430),(915,1117010367815032890),(956,8389001245),(958,1396148323836420134),(960,12323460986805389221902),(965,1040455771220271273),(966,720976),(970,3481959),(971,58830784872486),(977,753744),(978,126451085828138),(981,28790423632),(983,11142297321521979711530),(984,175929980952593),(987,193521630511121),(988,75868581655987618347335880),(989,11142315338119512449038),(990,563001085544341544),(994,118209782169742),(995,1396182408629731366),(996,75264635363109004216041653),(997,1441220604195176496),(998,132506722082992),(1000,8892366588004559020166),(1007,3099395317540793450536),(1008,1117024662808625240),(1010,9597206574),(1011,80273946493006),(1012,3481903),(1015,1040455773166624934),(1017,481918149437308975),(1022,68723436568618),(1024,1116992772810154000),(1026,12550627462),(1031,131955220938833),(1032,508955141706661902),(1036,11807033199946923212847),(1037,1035930179346415677),(1039,1135035759427665981),(1043,113810661916807),(1047,102816686727315),(1052,8389263389),(1055,68727597662268),(1056,102265051635847),(1058,126447528566823),(1059,126456051392551),(1060,56826413423925238221193362),(1063,113809789468811),(1065,62129386946608),(1067,1918659564040838266886),(1068,32340684347767820887670790),(1077,1666400589724663858),(1078,927825094242844729),(1082,1396148323836420118),(1083,136349642858551),(1085,9298244509318241452204),(1088,1126029114626760843),(1089,100617193595030),(1094,1253404),(1098,8523413693231168536710),(1099,75264635363109005356892328),(1100,1630433364417462346),(1104,131951059410991),(1111,13577366650333239574575),(1112,7932942225992777425031),(1115,9150670557827942711496),(1116,69521130482871455388450832),(1118,118211392782471),(1121,136351858401432),(1122,1135044010866049236),(1124,136903694032953),(1131,1130521717258764434),(1134,119310837670039),(1137,68727597629496),(1138,753752),(1139,127007620407462),(1140,175930249510941),(1142,7583760431),(1144,13356005721448725102666),(1145,1121528813870252208),(1147,113650834045464184061886489),(1148,927827290380279867),(1150,1116978479696125980),(1153,1085494518957400233),(1154,103916131229846),(1156,416),(1158,837770147146154130),(1161,32989308706842),(1171,1121523315976634537),(1173,1121523315976364201),(1177,33853797224871843798065199),(1179,96768164479022),(1180,127008761258150),(1183,1121528814205984976),(1185,16644243545),(1189,76171514195260712118722727),(1190,224858516987944),(1191,8120623152),(1192,1135024764311765072),(1193,3959816221),(1194,8892393607397393498168),(1195,563012083009577008),(1197,9224218816401273946282),(1203,1135020366265188440),(1206,75264524642109967228846280),(1207,193524247748688),(1208,8389091376),(1209,1139547610761617589),(1212,66528037232687),(1213,2048215),(1222,1504253408134668358),(1223,127006076756103),(1226,9224214310052061986962),(1228,101167351947411),(1229,1135020366264647741),(1233,9187564032779745624237),(1234,136903762043084),(1235,8486322008206566809616),(1236,8560329705974532849870),(1237,136903761952921),(1238,1135044011470029001),(1239,175930249535544),(1241,1139547610493149365),(1242,1139547609687875765),(1244,138555176919241),(1247,193521630543951),(1253,9335174030110903435433),(1256,118761685926086),(1257,193521630511183),(1258,1085495067303846033),(1259,1121530462130856089),(1264,31131758528153741401669642),(1266,1121515068766748853),(1271,9187564045424129581225),(1272,136903627759817),(1274,224857711607857),(1277,684626314170916880),(1278,9298244509318241714379),(1283,1441220608355950647),(1286,68727060521007),(1287,58830784905258),(1288,114363102445710),(1289,114363102445713),(1295,9799082127),(1296,26391433527334),(1298,102265117949968),(1302,837770698043064486),(1307,1126029113486319786),(1308,1116992771535577142),(1309,175930250043445),(1310,117276946601783268303298598),(1313,1121515067826962569),(1314,1126002723327918234),(1315,193527871635473),(1316,911200040096166714914433204272),(1317,7583793199),(1320,118210855911559),(1324,1121523862846480534),(1325,9298240005716868702286),(1331,134702389682322),(1334,75564763632450092297044119),(1335,98416425255046),(1337,16912711773),(1339,6125540257300004097690147737665578),(1340,56826413423925238221193367),(1344,1053968768856514614),(1347,76473782561672416254722220),(1351,458800),(1354,76171514195260712118812839),(1355,117112015798416),(1363,5091464235976343886985853390094470),(1368,136353804386393),(1371,963883580156223566),(1372,1540340479873966102),(1374,8634004010904221769771),(1376,32438747373585),(1380,9298280541963685331113),(1382,1585403422101930128),(1383,1044952773643403353),(1384,119311374590104),(1385,1121528814205788361),(1389,827016490278240978391219429393),(1390,3758481425),(1393,13825605720),(1394,927827294809628700),(1398,101167352160403),(1403,1053968769124950074),(1405,96768433111086),(1407,7584022607),(1409,1121530463808970936),(1410,12322888959833657188366),(1415,353),(1419,8486470663288824971398),(1421,193521630543889),(1424,8120885328),(1425,91277847448039477437923375),(1426,96768432914478),(1430,842273747646120104),(1438,128102769434758),(1444,48384350666774),(1446,1135044010865787060),(1449,1139513522210095258),(1451,1117005969499996217),(1455,76171477184652584228978742),(1457,8633913996085943459883),(1458,76473782584190414391574709),(1460,175929444237359),(1463,1657393389933256721),(1465,136901614207129),(1470,1121528813870252205),(1471,224308761436232),(1486,1121528813870096557),(1487,113811735658631),(1489,112443752373287389384572978),(1491,98967926169768),(1492,9187577559522083152025),(1495,432),(1496,491576),(1497,4026982425),(1500,9335174032310597722319),(1503,4612104892778642022447),(1513,1450044),(1518,8120664119),(1520,1441220607818981405),(1522,7261399777570449922909246547361830),(1523,103916131229862),(1524,1139513522344231051),(1525,1360130521329647633),(1527,1441218404903411729),(1529,76171550850030591093735578),(1533,6789090952341407989849),(1534,1121496924475957398),(1535,10470006845),(1537,9150639005135377129515),(1538,1116971878398484496),(1539,16643727447),(1546,1121528812259319953),(1555,118210788769938),(1562,1116994972370542650),(1563,1135043455740772441),(1564,1135024764043100249),(1566,1035911484024758359),(1569,7933036814229268684846),(1570,11585609153591711776815),(1574,9298212957725321977899),(1575,224306345467980),(1578,842273747645841542),(1579,15201202598604197003289),(1583,963872585039945786),(1585,1040432681274458250),(1586,9150512881256066572303)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2511205 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbec17c817f0181 0x18645d88a8f0efa 0xb8a021c249175e 0xa9c15182a1030a) (w 0x176434e80330086 0x176c5d786bf0c5a 0x126426f87290492 0x25e439740338062)) (q (w 0xb1a060c0330e62 0x4ec1a7410b9142 0x25e4153827f0216 0xbec332410b8066) (w 0x292c35f82a30542 0x42c3b388ed141a 0xcc018849909be 0x1f2a060c0c10492))) (q (q (w 0x18dc30c85d908de 0xd54384410b85fe 0x89c0948a0717de 0x1ca42ed862d0066) (w 0x284a019c0c10eaa 0x8cc2cb40c187b2 0x26a449341659356 0x85c29b417f899e)) (q (w 0xd7410b83dc834f 0x1cf20dbc72f0e4a 0x3ec3ab41f38802 0xa0439484df0ea6) (w 0x89e140875681f7 0x1ca42ed862d0225 0xa040198031044e 0x26426c403181f6)))) (q (q (q (w 0x384621851707f6 0xa2c2558145029a 0x32c27f802b10ea 0x12bc16d81070a32) (w 0x9fc04685b3033e 0x9240188baf0c32 0x1cec1d287588067 0x1a4433187610ec6)) (q (w 0xa1c3ae40fb8bb6 0x87417c88568227 0x2a3c5d8815b0146 0x2ebc30c877d10ea) (w 0x28e2ed862d06b2 0xdbc051857d0ea9 0x176c331873713a6 0x1afc34e85550ab2))) (q (q (w 0x124448486790492 0x1f7a0a2c27f0226 0x12fc2b0847b034a 0x5143b382d70e7a) (w 0x176c331841f0a6a 0xfdc48486790cee 0x44c24885550ab2 0x92435f869d04fe)) (q (w 0x4e438140fb81f6 0x10ec32186a28227 0x108c15087431746 0xdbc21b85350146) (w 0x156c39b89d3137e 0x15642aa83e307ee 0x19e42ed86630922 0x1afc34e82491212))))) (q (q (q (q (w 0x28e3a8874f0af2 0x19e433b82c90eb5 0x28c35f869d1212 0xcc07d85790ea2) (w 0xce39480310b46 0x1d5c5b7841700bd 0xcc1a885db0d22 0xce3a987290062)) (q (w 0x18b409481ff1225 0xc45d785d90bb6 0x92c06c40a38492 0x74400a88590bde) (w 0x2da415081b303ee 0x5c40ab84b70976 0x2bdc01d872d0e5e 0x176c316827f0e56))) (q (q (w 0x1a7433b8baf0c16 0x5601980310d7e 0x87c0ab829f049d 0x1d843ac80050dde) (w 0x92430c85db0c5a 0x1afc01980150d3a 0x15e40188baf0c16 0x1d844bc848d0ec6)) (q (w 0xc401985db0c5a 0x2c8c18d877c800b 0x36612487f302ae 0x3643ad884703ed) (w 0x9fc00a80050352 0xcc5d786190c16 0xecc39240058b46 0xdb41d183bb00ce)))) (q (q (q (w 0x23c445781b3065e 0x1cbc39981570c52 0x1a443958af70e5a 0x19dc5d7860b0bb6) (w 0xc448486790d7e 0xe5a00ac0050066 0x18b413f8761050a 0x1401980310bb6)) (q (w 0x36420e40fb802a 0x3ec0a2c2490352 0x18640198005002a 0x3da002cbaf0c16) (w 0x1c1a00ac0050002 0x21dc17e80338272 0x126402182a70146 0x56e2d080f681f7))) (q (q (w 0x1600a80050062 0x5628383070189 0x118c32283c90f45 0x1b3c37c87b10ba2) (w 0x1f1c09e81390482 0x53461a8443088a 0x83c0eb85c70c2e 0x253c5d8862d0c32)) (q (w 0x1402085db175e 0x9fc23087310062 0x178c21e80d482e3 0xbec10785cf0c2e) (w 0x1f1c00c80a3129e 0x92431c8baf0c32 0x83c2e34019800a 0x1f1c4a780d5829a)))))) (q (q (q (q (q (w 0x7d40c341a58062 0x6943b1875d0922 0x168c29680a305f6 0x19dc5d786190082) (w 0x1afc34e89090cf2 0x1401881710492 0x1b5207dc17101f6 0xa9c07d8add0276)) (q (w 0x216411e85bc82e3 0x174425e801b08c6 0xec05f80a10482 0x1f1c3968af70df2) (w 0x206c0ab877d0512 0x14296803104fe 0x2ebc30c82a71762 0x242433c86bf0cee))) (q (q (w 0x6e4a782130422 0x6201dc27d0df1 0xbe443a8155013e 0x11141bc81090076) (w 0x185c3a884470886 0x168c01881710036 0x1b0c33482a71762 0x83c0028baf0c32)) (q (w 0x3ec4a782130422 0x6e21e824c8033 0x1eba00cc0190ea9 0x135201dc1a30422) (w 0x272c0c68165134a 0x16c42a285b70a3a 0x125c04fc4c7095a 0x3ee16a81f48143)))) (q (q (q (w 0xc43be80d5151d 0x145d786190082 0x1bbc4a9811281ab 0x2ebc2ec8031030a) (w 0x7b407d4109854a 0x19dc5d785d90922 0x1a7412489090cf2 0x1d3c07dc2a30d7e)) (q (w 0x642bc85a30a5a 0x35408480d5000a 0xa7c58140d58e52 0x52c0a6856b0efa) (w 0x10424b856f095a 0x186401880d5098e 0x640028729175e 0x1864422877c8083))) (q (q (w 0x3563948041175e 0x9842e5831b008d 0x53c3a180d301a2 0x36414586ef147a) (w 0x176430c860b02ae 0xa9414f8249175e 0xc406a874f008f 0x28402080190e52)) (q (w 0x14018827f0082 0x83c25840198032 0x4e41ea40418776 0x9fc3988319186a) (w 0x17243a040a18032 0xbfc384876b040e 0x1429680a10146 0x28941ea40a18032))))) (q (q (q (q (w 0x51400c873117de 0x18b413f83970142 0x2ebc30c860b0bb6 0x1522050c0310032) (w 0x16f428285a50b82 0x83c564858b033e 0x198c316831f151e 0x10441c40a38bb6)) (q (w 0x1d437c86b9011a 0x1b9409e81390e12 0x1cac39980a3054a 0xc400c827f0e5a) (w 0x1d7a020c0050142 0x2b242c5407581f6 0x25c43fe820f033e 0x61c021407580ea))) (q (q (w 0x19e42ed862d135e 0x9241a880751212 0x14296827f0082 0x2842bc80310032) (w 0x2a3c18282648083 0x19dc2ed862d063e 0xa8c5f240438d7e 0x55c01d80430542)) (q (w 0x1cb457b872b0e66 0x2ebc30580050a5a 0xc400c86bf0cee 0x1d64023810a800b) (w 0x10400281450eca 0x182c30c80a10af2 0x160188019175e 0x56a01dc0171345)))) (q (q (q (w 0x1600280310032 0x1cc1d040198e32 0x340b685210a16 0x1464046813b021a) (w 0xc442083a68063 0x121400c85770a32 0xe2c23b40418502 0x1274366801d065e)) (q (w 0x2a0418e8115096e 0x1c7c390871b0e3a 0x1afc33b85db000a 0x7602089090cf2) (w 0x10400e8079074d 0x1484208854e803b 0x106003800902da 0x4ba018c4c10061))) (q (q (w 0x10e04680190aee 0x89438c4047803a 0x740028047092e 0xadc1d88140803b) (w 0xc42428523057a 0x23400c85770502 0x420c4047803a 0x17c1c083d28003)) (q (w 0x1c8c0d0850712e2 0x1afc34886770002 0x1c6c38e8a810bb6 0x11c00287130e3e) (w 0xed4107816680bf 0xdb4367807f164a 0xa44788b6f033e 0x1cac3998af70a0e))))))) (q (q (q (q (q (q (w 0x176c348872d0e5e 0xb62014c9090cf2 0x41c38486b90ba6 0x23407887c50062) (w 0x83c4b887568063 0x11fc29580590b52 0x404680290062 0x17c00e801f008e)) (q (w 0x2e9c15b83528053 0xba429489370382 0x2640cd403182de 0x24dc1f481b50912) (w 0x7c0b785290062 0x74014808d0032 0x161c2368348803b 0x11e24b82248053))) (q (q (w 0x7844d289e50659 0x269424f832c80bf 0x102c196407383c2 0x11d456985910b2e) (w 0x17c23f84f909de 0xa0400f8575056e 0x52a03ac4190602 0x16406784751366)) (q (w 0x7403c847f0052 0xdd4128800c80ff 0xf4401d83b50296 0x7403f81e90892) (w 0x1e4066407f80f2 0x6203cc0190502 0x642bb8041019a 0x2662d084188083)))) (q (q (q (w 0x1c2a020c0790082 0xba403a85a100fe 0xe7c04680410832 0x10c020c019003a) (w 0x145c2a1842e8087 0x1d404683e880eb 0x125c29987ef1272 0x1040b7801d0086)) (q (w 0x1a440ed401d8032 0x1c842ed82e511da 0x14389871f141a 0x137c00e80050e36) (w 0x4409d88408083 0x4ec1ca404381da 0x1c07686fd0236 0x1d600e83a70012))) (q (q (w 0x2d427840418082 0x1e607887c509ea 0xc740368045141d 0x182c0a187bb0bbe) (w 0x5640a882f905f6 0x85c51085db175e 0x1c8438d871d05ca 0x14389871f16c6)) (q (w 0x1d4020801d073e 0x1b341fd8adc8083 0x116002813b0272 0x2064036c13d0dc5) (w 0x11437b82fd03fa 0x18b400287210e26 0x1d600e80458bb6 0x1fe1ce84e7116d))))) (q (q (q (q (w 0x1b72050c0cd00e9 0xca051cc030556 0x1b74379821512a6 0xeec1ec8b210586) (w 0x1bd2019c6c30cd2 0xbfc3b586df064a 0xf6c1d7813b0272 0x7450882bf005a)) (q (w 0x1bf439481070112 0x18b402080a101da 0x1d45d785d90bb6 0x5a43a1801d0066) (w 0x10405080750e52 0x91c57b889881a3 0xdb439686c30cd2 0x1d0c59083bb073a))) (q (q (w 0x19e40448731067e 0x28406880751212 0x13c02040d38082 0x34403a80a10112) (w 0x1d7c6268a0e809f 0xe741b6804f0eca 0x284401683af05fe 0x2ebc2ec87430066)) (q (w 0x176c31686fd020e 0x34c076801d01a2 0x1d4020808901e6 0x1fc3b1404f8142) (w 0x9ec019804f1806 0x10404480f30e86 0x34448486790142 0xce0698075003a)))) (q (q (q (w 0x69c42983890a1d 0x1a3424985550af6 0x5842e882cf0ce2 0x18b4348860b0d3a) (w 0x1afc17c82fb055e 0x292c47685db175e 0xbe415a4041842e 0x2ebc52588ed0c16)) (q (w 0x2234114404f842e 0x1ca411382ff069a 0x1fe3aa803306f2 0x125c3c580c309b9) (w 0x286019807500fe 0x29da061c07f0ea1 0x15244aa820f055a 0xda40a581cd0a3e))) (q (q (w 0x6a406f8391001a 0x1447b87290dd6 0x125c3c5898f0932 0x2ebc30586370142) (w 0x1aa43c683bb00fe 0x1d400e80c30bb6 0x1fc0ad803306f2 0x2ae2019c7550066)) (q (w 0x20c1c88a110196 0x5612f801480eb 0x2df45ce8bb90b85 0x1d5a03fc14b0a3e) (w 0x26641d440a1941a 0x23b4301829f00ce 0x7405087288187 0x2eba000c7530002)))))) (q (q (q (q (q (w 0x28610b80e70186 0x27bc2a4857303bd 0x1cc1b9851507a2 0x3c403c84f100fa) (w 0xa0400f801d03aa 0x85430140c38066 0x2bb460a855281a3 0x3410a829f0daa)) (q (w 0xbfc00f89711762 0xa0406183f30eae 0x7401980010032 0xcbc1e340d38e52) (w 0x43c1dc83bb026e 0x1f9c00683770c2a 0xeec3d540d5873e 0x52c1998b7d0c6a))) (q (q (w 0x4ec52c86d504ee 0x1bac21f80d501ce 0x1ca43ab85fd14e6 0x7406984c708a6) (w 0x30c3a18281003e 0x30e01980010032 0x50403188830469 0x1f405580b503c6)) (q (w 0x13c427a85650416 0x3c4326844900f2 0x1c2c20c801f003a 0x158a031c033073e) (w 0x10d42b48ad1057a 0x1e341dd82f30936 0x30c00f801d00c6 0xe7c3858441086e)))) (q (q (q (w 0x7600080330032 0x24ac4d9840900fd 0x110424b801d098e 0x64000839f0e16) (w 0x262000c0c30066 0x1b32000c0010186 0x57418e844700da 0x1438f87210bb6)) (q (w 0x2044038401d8002 0x109c3a98437065e 0x11c30480670c7e 0x3e4078816f025e) (w 0x4f443640338002 0x10f439c880f08ba 0x439f80710582 0x11e00e80330e86))) (q (q (w 0x57c4b881dd0d71 0x10ec09e86dd0446 0x2c8455887270872 0x60c02383c115fe) (w 0x42ed86630d22 0x137c00e80330e86 0x5b404383e8808f 0x125c18883a7000e)) (q (w 0x11c3a940638002 0x7600e803300c6 0x10dc1b58329068d 0x49407880010f1a) (w 0x29c00e828105d2 0x1f92019c01901e2 0x109c21b832f1022 0xc430480670c7e))))) (q (q (q (q (w 0x29c00e803302de 0x1bea018c01901e2 0x1ec09d87c50362 0xc41e0880f0e82) (w 0xc600c82810002 0xdc438081391879 0x1e3439b87571072 0x1b0c32885db0cc6)) (q (w 0x41e087368067 0x30e42068c5e808f 0x11c3c6803302a6 0x1d0c00085db0c5a) (w 0x7426f82810062 0x263436840318032 0x27d402a86450276 0xd2c12182fd0446))) (q (q (w 0x17d45d88a8f017e 0x156c14f832f068e 0xfe42c7859706d6 0x1e343d18651086e) (w 0x458b83e30d86 0x1f1403d880f01e2 0x18240a68487016e 0x741748b17024a)) (q (w 0x3c405380010062 0x163431f40478032 0x5bc29f85330836 0x7400c80f1008e) (w 0x28b2023c031092e 0xaf406f85310072 0x1b6000873680c7 0xc4404d80630dd5)))) (q (q (q (w 0x18e21b8001092e 0x255c5bf822104c5 0x10ec03180330eae 0xf0457f89bf0586) (w 0xc442ed866300da 0xc424b80470e86 0x7600c801d0002 0x3c4486816f090d)) (q (w 0x1d4a018c001014e 0x2324429401d803a 0x76a019c21711da 0x1f84104886b022a) (w 0x16041f1836b086e 0x1a7433b8a4b0906 0x1a440e7823f0d7e 0xa7c14d814d0bb6))) (q (q (w 0x23e2023c0f111da 0x300c0b980e30782 0x43c61384a90796 0x11c63183ab00ae) (w 0x26640cf8259028e 0x19c0a687c503ee 0x73c30586030536 0x23b45258baf053e)) (q (w 0x85c00c80f10002 0x16046134047803a 0x23e202bc14701e2 0x318c0db81d9021e) (w 0x9640e880570932 0x1f140a680b503ee 0xa7c033829b0532 0x85c4768a4b0c06)))))))) (q (q (q (q (q (q (q (w 0x742ed8baf0c16 0x15e400c80f10002 0x2af43924047808e 0x180c29740578002) (w 0xb0413c845a80c7 0x11c3a18001003a 0x10fc17d861a80e3 0x214c0c4825f0e4e)) (q (w 0x23b45258aff02e6 0x1d0c00280710782 0x1c600e8217008e 0x1cfc02781a90081) (w 0x10600080050e4a 0xf0410b817307b9 0x1c424c8041009f 0x2b3c1154041803a))) (q (q (w 0xa640c880df0276 0x7c412c8553145a 0x1c940f988f90136 0x23b414f80010d86) (w 0xaca038c01d1496 0xf7462784bb0c3a 0xf0457f88530586 0x23b4525825f071a)) (q (w 0x29da03cc2170bb6 0xbec24c828100ae 0x1e4392807103e6 0x292c334860b04be) (w 0x15e43618baf11da 0x11c3a182170082 0x64000801d000a 0x3b40dd401d8ea6)))) (q (q (q (w 0x121c016890c8083 0x407880eb184e 0x125c0d7814a808f 0x14cc168816f05d2) (w 0x15e00e84c70032 0xfec37184470c2d 0x1c600e80050e42 0x741de804b0831)) (q (w 0x1ec09e83fd00e2 0x332038c01d07e2 0x41954079814e 0x1e4603874280ff) (w 0x1c400c800115c6 0x1e3415681d280e3 0x2b743d88beb03f6 0x1b3c03582150786))) (q (q (w 0x1b0c2f080010e4a 0x2ebc30585db0c5a 0x1b4456086fa80f3 0x463280a28133) (w 0x6402180cc8137 0x71418a807e8087 0x11c3a18495003a 0x1b0c33485db0032)) (q (w 0x2b8a051c0430002 0x10c051809b087a 0x11c3a18baf0c16 0x10e00080710032) (w 0x1c62038c1030595 0x1403d85b502de 0xd6c1a24005803a 0x13b42a68a9711ce))))) (q (q (q (q (w 0x139426582b91206 0x18240a585af0ace 0xd4c00680e704d2 0x7400081af09ae) (w 0x1c204dc16f131e 0x14fc158863f04d2 0x240c259831101e2 0x640b7809b092e)) (q (w 0x740218001000a 0x1baa021c045000b 0x250c3c683bb18ae 0x1d542ed801d027a) (w 0x11409c807e808b 0x111c03c40718bb6 0xf0c03140798e62 0x1b54197806b042a))) (q (q (w 0x250c3a180df07ea 0x1e404c8437087a 0x1c43aa800115c6 0x160228043000a) (w 0x1b9c3638b050dd9 0xdac2c687cc8087 0xec3e8842907be 0x18240a582190406)) (q (w 0x944086850307d6 0x3c401884c1162e 0x10417480570002 0x4ec002801d0032) (w 0x10c2ab82c28077 0x34086813700ce 0x4e409d800101b6 0x198c3a180190082)))) (q (q (q (w 0x15c2e2864f0bb6 0x1b0a022c03b000a 0x1bac21f80638386 0x1d0c02284c10196) (w 0x15c00081390076 0x324063403b800a 0x52c5be8b9d152e 0x5ac09b8a590092)) (q (w 0x243408784c70676 0x4ec078800d09e2 0x11600081f1003a 0xccc1c383e508d5) (w 0x23943c68421079a 0x18b43928ab70da2 0x42ed86c30cba 0x27ec45c40498e86))) (q (q (w 0xf0c161804280e3 0x4ec024807100d6 0x193c2ed8663023a 0x32c3a180010b8a) (w 0x11400081f109e2 0x2a5c22b88c48093 0x13ac140893f1372 0x3dc09d8275092e)) (q (w 0x4e40228049098e 0x400c8005003a 0x1ac06840458076 0x2ebc03680498daa) (w 0x6402280ed0276 0x16ac3ab403b8076 0xe42ad8a730e12 0x1acc571843713ae)))))) (q (q (q (q (q (w 0xa6c09e80010bb6 0x6415e80df0a62 0x123a01cc0050076 0x3c40188b17016e) (w 0x1522018c0410002 0xeec1f883fd0042 0x1bac21f82c315c6 0x176c331801d0002)) (q (w 0x6401887430832 0x1c0a010c0390076 0x15c0104031830e 0x9bc2a94021800a) (w 0x7434785930a82 0x2ec414f825d0073 0x740e28a730e12 0xc43804041892a))) (q (q (w 0x1a142ed862d0cde 0xcc402a40318b8a 0x32c03140458e02 0x401c829b086e) (w 0xa7c018872880ab 0xc62bc801d0a5a 0xbf414c823f1889 0x1ca403180450196)) (q (w 0xe402a8437029a 0xe60008baf0bb2 0xc45d885a30e11 0x1d0c0368039053e) (w 0x8401d8041008e 0xf12010c019000a 0x504117870917a6 0x4078864d14b2)))) (q (q (q (w 0x6400e80f7098e 0x66002803b0042 0x65435c84eb04b5 0x418187090b42) (w 0x8407b8019003a 0xb34000c0050076 0x661298000800b 0x200ec30d0001)) (q (w 0x167c00040218616 0xe608c80008063 0x201dc1110001 0xbc40004041822e) (w 0x11e1778000808b 0x202ac59d0001 0xbac000405785ea 0x1c61ff800080db))) (q (q (w 0x203cc1bd0001 0xb7c000407f84aa 0x26e0dc80008133 0x2051c30f0001) (w 0x201400040a785c2 0x2de2198000816b 0x205fc4e10001 0x115400040c3936a)) (q (w 0x32627e8000818f 0x2068c11f0001 0x119400040d388b2 0x36653c800081ab) (w 0x2071c8490001 0x25cc00040eb8a26 0x3e6596800081ef 0x207dc5270001))))) (q (q (q (q (w 0x1544000410396a6 0x42e2af80008213 0x2086c62f0001 0x20bc000410f8916) (w 0x44e5f980008223 0x208ac5710001 0x256c00040a5814a 0x4662c28000822f)) (q (w 0x208dc6a70001 0x1624000411d9162 0x4965f48000823f 0x2097c1310001) (w 0xe6c000413189d2 0x51633680008287 0x201bc0370001 0x2654000414f8946))) (q (q (w 0x54e189800082a3 0x20aac67b0001 0x7ac0004085810a 0xbe017800082b3) (w 0x2090c1210001 0x16ec000415b948a 0x16002806482bb 0x2032c1e50001)) (q (w 0x4d4000415f8436 0xe0018000826b 0x20b0cc550001 0x9c400040b38166) (w 0x59e536800082cb 0x20b5c1bf0001 0x72c382400186f6 0xb4c37b41718ed2)))) (q (q (q (w 0x3ca0c1c7210e46 0x512045c02f0116 0x3aa079c2bb02c6 0x3aa0b1c0311102) (w 0xc424a81630192 0x1942bf887a8193 0xe0c25f894c81d7 0x1d443ab81290922)) (q (w 0x1c6439b87550e9e 0x176c3318baf0c6e 0x332094c5c50f2a 0xadc0a2408b8116) (w 0x3cc03882050296 0x1c4059815c81e7 0xac06985188167 0x21427d8029005a))) (q (q (w 0xb60af80c7011a 0xb406380b70251 0x1cfc5ab801a81a7 0x58e06b815c8037) (w 0x6160768087026d 0x8b40ac4187819a 0x1dc10689370282 0x1cdc1e0812f0242)) (q (w 0x21c0b6874300d2 0xe4020800d01da 0x22c0af81870076 0x21c040816080ef) (w 0x34a045c16b0232 0xac014407780ee 0x21428c816b09f6 0x324014c15f011a))))))) (q (q (q (q (q (q (w 0x10142258104810b 0x1b52056c0ad07da 0x1d4c407853b0446 0x4040ce84b509a6) (w 0x2dcc081814b0176 0x156c5d4880e8177 0x1cdc19c814b0f02 0x2ec11f801901a7)) (q (w 0x8141008b73015a 0x1dc0af807102ba 0x2b609b807b00ce 0x56c0aa823f01a5) (w 0x2b8c21b80ad00ae 0x19442ed869100ee 0x57c01480850d86 0x4dc03d806700aa))) (q (q (w 0x18621f8060815b 0x2b4033807b0085 0x1843618651026e 0x2b60af87430052) (w 0x29bc375816300ad 0x18402a8135015a 0x2b60af87430052 0x2dcc0a583650179)) (q (w 0x1de205dc15d0402 0x9ac05d80eb041e 0xeec4078ae500ca 0x259c53984370f46) (w 0x1ec3ab80430272 0x194403b813700ce 0xa404280610d86 0x10e056815f0e86)))) (q (q (q (w 0x5740e380810019 0x18402186eb01ae 0x10e014815f0e86 0x1294032c0610dd5) (w 0x57c3a180290086 0x10e01680c88053 0x2dcc01a8bfb15c5 0x52c05486eb027a)) (q (w 0x15401d8b65150e 0x1e943a84035814e 0x192040c0f70a0a 0x169c0a5406581ba) (w 0x67c0388081006a 0x2d4032808700c2 0x45a01ac15f0e86 0x1d4c06182230992))) (q (q (w 0x203c3d1845f0daa 0x4f4375408180aa 0x50c0a540818102 0xfc4288854b0282) (w 0x1dc01a81550102 0x21c030803b0082 0xa40168043016a 0x1baa01ac15f0e86)) (q (w 0x29cc3d183c3081e 0x1d0c39b8061006a 0x57c01680290076 0x1e407982188053) (w 0xd6088851a805b 0x58403682f705ba 0x13240364043805a 0x43c07d8037041e))))) (q (q (q (q (w 0x1e40c2804280f3 0xb603b8029005a 0x83c59280870019 0xa7c0208039151e) (w 0xe402080350166 0xa603b8029005a 0xb64cd8bb30dcd 0x1d5c37f837f11d1)) (q (w 0x28c010814a806b 0x36405785108043 0x26e4320896d078a 0x2df45ce8017019e) (w 0x125c2df811b0296 0xa40638419014a 0x146426280d88087 0x4cc0064077811a))) (q (q (w 0x10401c802900e2 0x203c09c896e80f3 0x1d0c36186690276 0x1ec084408182be) (w 0x29404082e680f7 0x524038807900ee 0xa40af800300f6 0x28c5ee8b5e80ef)) (q (w 0x1f1c38c407b85ee 0x55403d806d047e 0x5343aa8baf0c32 0xc038801715f6) (w 0x52403c804302be 0x1dc0af80290006 0x22c0468688802f 0xc03880790a52)))) (q (q (q (w 0xa400b816f02be 0x1d6400a875e8007 0x17143f481f8802f 0x1e5a021c0670053) (w 0x62c0fd4071848a 0x2c8414b86c480ef 0x28e439087430e2e 0x1ee15d812c80f3)) (q (w 0x23b452586910029 0x129c1b540818bb6 0x216228813f01ca 0x20fa00ec01d16c9) (w 0x24cc2c1831b177e 0x1aa4361866908f6 0x2ebc31b8a3b0bb6 0x119c54740878aba))) (q (q (w 0x19a41c180870d72 0x180462740878d86 0x14342d2800511ca 0xc1c3a380c514ee) (w 0x292c10b825f002a 0x2ebc305857911da 0x1600185db0d22 0xa7c0a2894b02ed)) (q (w 0x1b200ac00311da 0xf64118408b851a 0x5dc0a38b4c811b 0xba053c1450a4a) (w 0xaf40a2402f82d2 0x2bfc21b80328153 0x4da019c7350e92 0x2b609e806f024e)))))) (q (q (q (q (q (w 0x29bc09b40af801a 0x10a059c003011e 0x1140a78043833e 0x266a05ec2f70177) (w 0xf0437840c3937e 0x1c643d1802d054a 0x18dc09e8a730d92 0x4ec05b8003175e)) (q (w 0x22540bf8174805b 0x95c0a481c88193 0x4da067c11502a2 0x34e001808f0bae) (w 0x1b4c29c83dd14b5 0x22842ed80290d22 0x299c03640d9901e 0x237406c8593033e))) (q (q (w 0x10dc52340d98af2 0xa7c11c80d90c7e 0x7bc54786d505ee 0x140445086c30cd2) (w 0x126405b80d30016 0x31c24b802d0006 0x3660cf802881a7 0x235c09b804302a1)) (q (w 0x34c004834301de 0x10e001802d1142 0x31c02184970191 0x292437840c98006) (w 0x12d40d682a501ba 0x14f42718a8f026e 0x176c34880c902fe 0x228406384970086)))) (q (q (q (w 0xb605b8003005a 0x292a021c0bd1495 0x19a43a980bd8186 0x2dc09d8a730d86) (w 0x225c2c940c38006 0x3260718a67028e 0xa7c03680b30016 0x7bc147819f05ee)) (q (w 0x30c450802d00a6 0x32403640b38006 0xa3c0cf82f7053e 0x2cc004805303de) (w 0xc01680c31142 0x5c433480bc805b 0x41c01d8a730d86 0x2dc001802d0167))) (q (q (w 0x3c414a8602805b 0x2ebc05ec7c500ce 0x5340fb87528187 0x11c089819f17ce) (w 0x1bc09b803700ae 0x26c07c40578276 0xc8417b8045008e 0x182c31b80571142)) (q (w 0xd843a64045975e 0x292c00281fb1336 0x4f40658753042e 0xc09d806f026e) (w 0xf45d7860b04fe 0x1ac52d80c4800b 0x7ec12f81d10da6 0x1b540f783231442))))) (q (q (q (q (w 0x22540a680051142 0x34022803102ca 0x18dc03d84990af2 0x2ebc30585db0d22) (w 0xc01680b70186 0xa6414f86c8800b 0xf603f80e703e2 0x4409b88a106cd)) (q (w 0xf4002804581da 0x2dc0018baf0c6e 0x51c2a04005805a 0xa7c01b8145152a) (w 0x4ec03786c9026e 0xcc00a8ada80af 0x3402b880f0daa 0xf436186510186))) (q (q (w 0xb40028baf0c6e 0x2ebc0228003016e 0x2a2002c02d0006 0x2cc0024015810a) (w 0x32002c003016e 0x1b52016c18f0106 0x18dc539805d1636 0x2ebc45081390cd2)) (q (w 0x213c05681270d86 0x2dc001802d001a 0x36451b402d800a 0x19c03e844d1142) (w 0x63c0cc8165092e 0xce0018509067a 0x2041978c391691 0xc40b2881f0a02)))) (q (q (q (w 0x1f409b814f0196 0x1d0c24c813b027a 0x1d4c10b86b905ee 0x7440c083be807b) (w 0x19c01481fb0c1a 0x1d4c1c6831701aa 0x1b0c33485db0e86 0x11612f8baf0c16)) (q (w 0x85c35c8a8f007a 0xc01687530066 0xb600280b70af2 0x59424b84f702a1) (w 0x209c04483b90966 0x1401680090682 0xc5258752805b 0x7412b804705ee))) (q (q (w 0x1b8200ec0550502 0xa9437a86f117c2 0x211c51040338d92 0xcc0be8722807b) (w 0x1f22023c13b027a 0x15e03680e314ce 0xa7c02b819f0079 0x22840f7828f05ee)) (q (w 0x2ebc31b89f1008e 0x7401680050006 0x5e411d8012807b 0x65c40f8a730922) (w 0x4c409380fd0272 0xa3c14f800d109e 0x1b0c33480af03de 0x14001801d007a))))))))) (q (q (q (q (q (q (q (w 0xfc31d4013805a 0x2441ab83f9001e 0xf3c58d87b70126 0x182c2dc89a7071a) (w 0x176c01485e10cd2 0x1f445086c3175e 0x274074813700ce 0x2284021400f8ea6)) (q (w 0x344537813700fa 0x2c00180550502 0x1344391401d8ea6 0x207c019847f0922) (w 0x292c09d813d00fa 0xc400b80450ea6 0x85c47682f70176 0x18dc34886791496))) (q (q (w 0x745d785db1212 0x142bc8003001e 0x3e0098753005a 0xc41dc838f06f9) (w 0x13cc1db8a4a8027 0xc1eb837d0ea6 0xd8c5338598802f 0x10b41f08153053e)) (q (w 0xc00b8141051e 0xe3c1dc801302a2 0x4ec18b828e802f 0x8c1dd801712a2) (w 0x22f404480dd0056 0x3c00380090dfa 0x1d5a007c0050006 0x2dc0b88a4b17fe)))) (q (q (q (w 0xc007803b020e 0x7dc0cf806c801f 0x514427814d0526 0x28417b829f001a) (w 0x7c0018a4b11da 0x143a98baf0c16 0x3c00f80b5001e 0x23c06a4005800a)) (q (w 0x1d52007c00b027a 0x200200bc75302e6 0x23b4387813d079e 0xc00b8753042e) (w 0x13c39b4017800a 0x1400183a70932 0x3200ec753002e 0x1d0a00fc0030142))) (q (q (w 0x2ac43c683bb00ea 0x2f400f884f01be 0xc3618baf0cba 0x1d4c00b801d000a) (w 0x228403382ec803b 0x7407681370022 0x47200ec0170006 0x1a43a5401f870a)) (q (w 0x2ac409e880f02e6 0xc10b801f046e 0x5c01c8041001a 0xbc3a98005003a) (w 0x7401c8041001a 0x27c2b64005802e 0x55c07f40178006 0x2ebc30c87190e9e))))) (q (q (q (q (w 0x5c24380cb01c2 0xc0068131092e 0x14141f7401d800a 0x2b9418487790b5a) (w 0x1acc53987a30776 0x11f436c401f8bb6 0x14c10a86d10dae 0xf0c4b740238e32)) (q (w 0x7c09c86e70d8e 0x1b0c3348061005b 0x67c0a880550eae 0x125c13a87430046) (w 0x7400680ad0262 0x1ee200ec0050006 0x3440f08a7304ba 0xfac05c80c7017e))) (q (q (w 0x4ec04b88f304ce 0x3a409b808f012a 0x11f437740238016 0x1cdc03086e30dda) (w 0x31c24b80170e86 0xc00e800f0046 0x4c4006401d800a 0x30dc47488fc8047)) (q (w 0x2b3409d8a7311ca 0x18dc361866907f6 0x7c3ab402f975e 0x1540178139027a) (w 0xc600e800312f6 0x2b8c00d83c31809 0x3d409c847900d2 0x3402880ad026e)))) (q (q (q (w 0x74361866902a2 0x225200dc0310e86 0x154094805502f6 0x8c24b80310036) (w 0x6e00e80050006 0x7400780b7005d 0x309a00dc0030036 0x7600480ef14a2)) (q (w 0x1d0c154813d0629 0x4401687568047 0x1b0c334806100ca 0x15424b8005002e) (w 0x31c067801d0e86 0x6c00180070012 0xb45878022805b 0x31c0678055003a))) (q (q (w 0x6c00480070006 0x4f453982828037 0xc54566401d8276 0xb607884868047) (w 0x67c3a380710e89 0x534065816700c6 0x4dc0378ae2805f 0xaec21b8145005e)) (q (w 0x49402a85a30d1e 0x3401680cd014a 0xb60528003023e 0x194439b85570f01) (w 0x19c0138c270d86 0xb40768011026e 0xb6001811f014a 0x2964010808b1699)))))) (q (q (q (q (q (w 0x181c26380510282 0x3450f807b002a 0x5607887c5090e 0x2ff426389d50295) (w 0x42c1288073011e 0xc00a800b00fe 0x563e280f1000a 0x85436e80870da1)) (q (w 0x12645d786030eae 0x19c0788487143e 0x52c482806c8043 0x43446189030392) (w 0x2c03f800f0216 0x3c43e280150042 0xb424b852d0006 0x3e002801b018e))) (q (q (w 0x52c04d835f00d9 0x1cda00ac03701b6 0x4dc0b0806f0092 0xaec5d7801509ea) (w 0x654053829f056e 0x31c01684970006 0x5600780050036 0x1d5c5668139003d)) (q (w 0x5400e86c30cd2 0x31c0168003001e 0x2a3a007c0050036 0x51414f80158be6) (w 0x19a40118742803f 0x94613801f0d86 0x3b40088137004e 0x31c016800f0012)))) (q (q (q (w 0x3e00280030036 0x104a008c4c90175 0x2340a5805f04e6 0xcb43308c151486) (w 0x3a4006805b08e6 0x4dc19a84ff0856 0x1f409e83d90182 0xc24b85090276)) (q (w 0x52c1e8805e8037 0x134c036809b0912 0xbdc2c9859714ce 0x85456e86b9053e) (w 0xcbc27f800d0732 0x3a400184970a12 0x26943f3838e803f 0x6c1cf801f13a2))) (q (q (w 0x3a40638005016e 0x5200fc00f009a 0x6c070801f07f6 0x31c0028003016e) (w 0x211c0fd4015801e 0x17cc5d7860b003f 0x4dc03384970a12 0x269c0c980008043)) (q (w 0x186410a831b0d9a 0x540104023975e 0x3c00180b70036 0x1c6200ac0c7000a) (w 0x18dc09d813d006a 0x1704508401b975e 0x11a409c834914e6 0x3d409586c30cd2))))) (q (q (q (q (w 0x8d40f3806c8043 0xe4c26985490b36 0xd24227843113fa 0xc9c24d89ac804b) (w 0xeec016c025004f 0x2c06b80b112de 0x125c00180170042 0x6c3a186c30cd2)) (q (w 0x31c0028015016e 0x301c136400b801e 0x1aa4334852d00f2 0x1d5c35f80050bb6) (w 0x1d0c05b86c30016 0x8200dc0150196 0x5405b801b0932 0x6e00780c7000a))) (q (q (w 0x2ac41fd88e30ea9 0x2c3ab801b01ae 0x42005c0b7002a 0x2ac09140118be6) (w 0x2a9c012844f0132 0xeec01383490862 0x1d0c001814112de 0x6e0028497002e)) (q (w 0x207c0cb81ab13c1 0xa40fd81cd04be 0xfbc0a58a8f0d72 0x113c4fe839309a6) (w 0xb41a484310032 0x4e453985c1004e 0xc00b80110036 0x1b0c3348497000a)))) (q (q (q (w 0x19c05b8baf0c16 0x4dc03e800d013a 0x31c00a800b109e 0x166c2a44017801e) (w 0x1dc136401b8096 0x4e40828183086e 0x1b5416282150e1e 0x6c03680190156)) (q (w 0x12b41d684cb167a 0xbdc008817b0a02 0x1b0c33484971032 0x1afc5d7860b0c6e) (w 0x4dc03e8067109e 0x2064011801e8023 0x1f400680170022 0x2c427813700ce))) (q (q (w 0x2ebc31b860b016e 0x1400180150e86 0x4a005c0c7001e 0x22437e80cf0056) (w 0x31c00580070012 0x2d32003c00f0006 0xcdc2638291082a 0x1ef43a640098c0e)) (q (w 0x8543d880750d72 0x1e3436a83bb079a 0x18dc3aa801d11ca 0x2ac43618baf0cba) (w 0x52c05181408017 0xadc15d83d900da 0x11fc053843500b2 0x2c01b800908d2))))))) (q (q (w 0x37c06d8083016e 0x125c002800301e2 0x16003800f018e 0xa640a6829f0001) (w 0x4dc0b08067053a 0x1c0018005109e 0x3c0038b9f001e 0x1d5c0e586fe8003)) (w 0x401d8107016e 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h31 h32 h45 h48 h55 h57 h59 h61 h79 h80 h95 h96 h97 h109 h112 h119 h123 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3997 u45 45) u109 109)
  have u81 := (R (R Z3998 u45 45) u109 109)
  have u33 := (R (R Z4083 u45 45) u109 109)
  have u50 := (R (R Z4125 u45 45) u109 109)
  have u114 := (R (R Z4126 u45 45) u109 109)
  have good : Claims4 f s2511205 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1158,(R u98 Z2145 98),Z3525⟩,⟨(R u79 Z340 79),Z1343,(R u127 (R u79 Z2427 79) 127),Z3800⟩,⟨(R u80 Z602 80),Z1510,(R Z2750 u119 119),Z3955⟩,⟨(R u18 Z972 18),(R u34 Z1906 34),(R (R Z3092 u59 59) u64 64),(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z118 65),(R u32 Z1200 32),(R Z2193 u59 59),Z3591⟩,⟨(R u1 Z420 1),(R u32 Z1395 32),(R (R Z2619 u55 55) u59 59),Z3847⟩,⟨(R Z695 u16 16),(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),Z2795,Z4048⟩,⟨Z1025,Z1965,(R (R Z3175 u109 109) u121 121),Z1025⟩⟩,⟨⟨(R u1 Z205 1),(R u57 Z1239 57),Z2233,Z3637⟩,⟨Z501,Z1440,(R Z2670 u50 50),Z3884⟩,⟨(R (R (R u80 Z829 80) u96 96) u112 112),Z1791,Z2901,Z4113⟩,⟨Z1065,(R u48 Z2019 48),Z3228,Z1065⟩⟩,⟨⟨Z281,(R u18 Z1302 18),(R u48 Z2341 48),Z3756⟩,⟨(R u79 Z545 79),Z1481,Z2707,Z3918⟩,⟨(R Z941 u17 17),(R u98 Z1836 98),(R u57 Z2969 57),Z4158⟩,⟨(R u82 Z1103 82),(R Z2063 u112 112),Z3397,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1179 u95 95) u119 119),(R u98 Z2154 98),Z3540⟩,⟨(R u79 Z344 79),(R (R Z1366 u31 31) u59 59),(R (R u48 (R Z2459 u16 16) 48) u64 64),Z3813⟩,⟨Z624,(R u32 Z1516 32),Z2756,Z3960⟩,⟨(R u18 Z985 18),(R u34 Z1917 34),Z3111,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z128 65),Z1212,Z2205,Z3596⟩,⟨(R u65 Z437 65),Z1404,Z2636,Z3858⟩,⟨(R u80 (R u79 Z754 79) 80),(R u98 Z1736 98),(R Z2804 u114 114),(R (R Z4055 u45 45) u109 109)⟩,⟨Z1038,(R Z1983 u55 55),(R (R Z3199 u61 61) u64 64),Z1038⟩⟩,⟨⟨(R u65 Z221 65),(R u57 Z1248 57),Z2252,Z3644⟩,⟨(R Z510 u66 66),(R Z1445 u96 96),Z2679,Z3896⟩,⟨(R u82 Z910 82),(R Z1796 u97 97),(R (R Z2909 u119 119) u128 128),Z4120⟩,⟨(R Z1072 u81 81),(R u48 Z2026 48),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),(R Z1072 u81 81)⟩⟩,⟨⟨Z306,(R u82 Z1316 82),(R u48 Z2345 48),Z3762⟩,⟨(R u79 Z551 79),Z1493,(R (R Z2726 u55 55) u61 61),Z3929⟩,⟨Z951,(R u98 Z1840 98),Z3003,Z4164⟩,⟨(R u82 Z1114 82),(R (R Z2086 u33 33) u45 45),Z3456,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u32 Z1184 32),(R u98 Z2163 98),Z3572⟩,⟨(R Z377 u16 16),Z1375,(R u57 Z2499 57),Z3826⟩,⟨(R u79 Z647 79),Z1535,(R Z2779 u50 50),Z4032⟩,⟨(R u82 Z1000 82),(R u98 Z1936 98),(R (R Z3119 u123 123) u128 128),(R u82 Z1000 82)⟩⟩,⟨⟨(R Z165 u2 2),Z1224,(R Z2220 u123 123),Z3616⟩,⟨(R u65 Z446 65),(R u32 Z1413 32),(R (R Z2645 u119 119) u123 123),Z3868⟩,⟨(R u79 Z761 79),Z1763,Z2875,Z4063⟩,⟨(R Z1048 u17 17),(R Z2005 u119 119),Z3209,(R Z1048 u17 17)⟩⟩,⟨⟨(R u65 Z232 65),Z1264,Z2259,Z3686⟩,⟨Z528,Z1455,Z2690,Z3906⟩,⟨Z924,(R u34 Z1810 34),(R u57 Z2922 57),(R (R Z4128 u45 45) u109 109)⟩,⟨(R u18 Z1081 18),Z2040,Z3328,(R u18 Z1081 18)⟩⟩,⟨⟨Z329,(R u82 Z1325 82),(R (R Z2377 u109 109) u112 112),Z3774⟩,⟨(R u79 Z557 79),(R Z1497 u95 95),Z2735,Z3936⟩,⟨Z962,(R (R Z1877 u33 33) u45 45),(R (R Z3012 u114 114) u121 121),Z962⟩,⟨Z1129,(R (R (R Z2116 u97 97) u109 109) u121 121),Z3493,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1192,Z2174,Z3579⟩,⟨(R u80 Z399 80),(R (R Z1390 u95 95) u123 123),Z2594,Z3833⟩,⟨(R u79 Z658 79),(R Z1552 u96 96),Z2787,(R (R Z4040 u45 45) u109 109)⟩,⟨(R u82 Z1011 82),(R u98 Z1943 98),(R Z3123 u128 128),(R u82 Z1011 82)⟩⟩,⟨⟨(R Z190 u66 66),(R Z1232 u96 96),(R u48 Z2224 48),Z3620⟩,⟨(R u65 Z452 65),Z1428,Z2653,Z3880⟩,⟨(R u80 (R u79 Z804 79) 80),Z1779,(R (R Z2883 u55 55) u64 64),Z4108⟩,⟨Z1057,(R Z2010 u119 119),(R Z3224 u128 128),Z1057⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1286 u81 81) u121 121),(R Z2272 u112 112),Z3716⟩,⟨Z541,(R (R Z1471 u31 31) u61 61),(R Z2696 u114 114),Z3913⟩,⟨Z936,(R u98 Z1826 98),(R (R (R u57 Z2938 57) u59 59) u61 61),Z4153⟩,⟨(R u18 Z1088 18),Z2047,Z3339,(R u18 Z1088 18)⟩⟩,⟨⟨Z333,(R u82 Z1332 82),(R u63 (R u48 Z2388 48) 63),Z3789⟩,⟨Z585,(R u32 Z1501 32),Z2746,Z3945⟩,⟨(R Z967 u81 81),(R (R Z1899 u97 97) u109 109),Z3071,(R Z967 u81 81)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u34 Z2128 34),Z3500,(R (R Z1153 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1161,(R u98 Z2148 98),Z3536⟩,⟨(R u79 Z341 79),Z1349,(R u127 (R u79 Z2428 79) 127),Z3803⟩,⟨(R u80 Z610 80),(R u32 Z1512 32),(R Z2752 u119 119),Z3956⟩,⟨(R u18 Z974 18),(R u34 Z1910 34),(R (R Z3093 u59 59) u64 64),(R u18 Z974 18)⟩⟩,⟨⟨(R u65 Z125 65),(R u32 Z1202 32),(R Z2195 u59 59),Z3593⟩,⟨(R u1 Z421 1),(R u32 Z1399 32),(R (R Z2620 u55 55) u59 59),Z3848⟩,⟨Z722,(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),(R Z2800 u114 114),Z4049⟩,⟨Z1027,Z1971,Z3177,Z1027⟩⟩,⟨⟨(R u1 Z206 1),(R u57 Z1242 57),(R u48 Z2235 48),Z3639⟩,⟨Z504,(R Z1441 u96 96),(R Z2671 u50 50),Z3885⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1792,Z2904,(R (R Z4114 u45 45) u109 109)⟩,⟨Z1069,(R u48 Z2020 48),(R Z3229 u128 128),Z1069⟩⟩,⟨⟨Z293,(R u18 Z1303 18),(R u48 Z2342 48),Z3758⟩,⟨Z546,Z1482,(R (R Z2721 u55 55) u61 61),Z3923⟩,⟨Z948,(R u98 Z1837 98),(R u57 Z2971 57),Z4160⟩,⟨(R u82 Z1107 82),Z2064,Z3422,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1180 u95 95) u119 119),(R u98 Z2157 98),Z3543⟩,⟨Z345,(R (R Z1367 u31 31) u59 59),(R (R u48 (R Z2460 u16 16) 48) u64 64),Z3816⟩,⟨(R (R Z640 u15 15) u45 45),Z1532,Z2757,Z4022⟩,⟨(R u82 Z997 82),(R u34 Z1918 34),Z3112,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1214,Z2211,Z3613⟩,⟨(R u65 Z440 65),(R u32 Z1406 32),(R (R Z2641 u119 119) u123 123),Z3860⟩,⟨(R u80 (R u79 Z755 79) 80),(R u98 Z1739 98),(R Z2805 u114 114),Z4059⟩,⟨Z1039,Z1985,(R (R Z3200 u61 61) u64 64),Z1039⟩⟩,⟨⟨(R u65 Z226 65),(R u57 Z1251 57),Z2253,Z3661⟩,⟨Z512,(R Z1446 u96 96),Z2680,Z3900⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1799,(R (R Z2910 u119 119) u128 128),Z4122⟩,⟨(R Z1074 u81 81),(R u48 Z2028 48),Z3317,(R Z1074 u81 81)⟩⟩,⟨⟨Z310,(R u82 Z1319 82),(R Z2354 u45 45),Z3763⟩,⟨Z554,(R Z1494 u95 95),Z2731,(R (R Z3930 u45 45) u109 109)⟩,⟨Z952,(R u98 Z1841 98),Z3004,Z4167⟩,⟨(R u82 Z1115 82),Z2094,Z3488,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u32 Z1187 32),Z2166,Z3574⟩,⟨(R Z378 u16 16),Z1381,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3829⟩,⟨Z650,Z1536,Z2781,Z4034⟩,⟨(R u82 Z1007 82),(R u98 Z1937 98),(R (R Z3120 u123 123) u128 128),(R u82 Z1007 82)⟩⟩,⟨⟨Z172,Z1227,(R Z2221 u123 123),Z3617⟩,⟨(R u65 Z447 65),Z1418,(R (R Z2646 u119 119) u123 123),Z3873⟩,⟨(R u79 Z763 79),(R Z1768 u33 33),Z2878,Z4064⟩,⟨Z1051,(R Z2007 u119 119),Z3211,Z1051⟩⟩,⟨⟨(R u65 Z233 65),Z1267,Z2265,Z3688⟩,⟨Z532,Z1464,Z2691,Z3907⟩,⟨Z926,(R u34 Z1811 34),(R (R (R u57 Z2933 57) u59 59) u61 61),(R (R Z4129 u45 45) u109 109)⟩,⟨(R u18 Z1082 18),Z2041,Z3331,(R u18 Z1082 18)⟩⟩,⟨⟨Z330,(R u82 Z1328 82),(R (R Z2378 u109 109) u112 112),Z3784⟩,⟨Z558,Z1498,Z2736,Z3938⟩,⟨Z963,Z1881,(R (R Z3013 u114 114) u121 121),Z963⟩,⟨Z1130,Z2117,Z3495,Z1130⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u32 Z1196 32),Z2179,Z3582⟩,⟨Z402,(R (R Z1392 u95 95) u123 123),Z2598,Z3835⟩,⟨(R Z669 u109 109),(R u32 Z1617 32),Z2788,Z4044⟩,⟨(R u82 Z1012 82),(R u98 Z1948 98),(R u127 Z3152 127),(R u82 Z1012 82)⟩⟩,⟨⟨(R Z191 u66 66),(R Z1233 u96 96),(R u48 Z2228 48),Z3632⟩,⟨Z455,Z1429,Z2654,Z3881⟩,⟨(R u80 (R u79 Z805 79) 80),Z1780,(R (R Z2884 u55 55) u64 64),Z4109⟩,⟨Z1058,Z2011,(R Z3225 u128 128),Z1058⟩⟩,⟨⟨Z244,(R (R Z1287 u81 81) u121 121),(R Z2274 u112 112),Z3719⟩,⟨Z542,(R (R Z1473 u31 31) u61 61),(R Z2697 u114 114),Z3914⟩,⟨Z937,(R u98 Z1827 98),Z2965,Z4154⟩,⟨(R u18 Z1089 18),Z2053,Z3341,(R u18 Z1089 18)⟩⟩,⟨⟨(R u79 Z334 79),(R u82 Z1334 82),(R u63 (R u48 Z2390 48) 63),Z3792⟩,⟨(R u80 Z597 80),(R u32 Z1502 32),(R Z2747 u119 119),Z3949⟩,⟨(R Z969 u81 81),(R (R Z1900 u97 97) u109 109),Z3086,(R Z969 u81 81)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u34 Z2132 34),Z3517,(R (R Z1154 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1167,(R u98 Z2151 98),Z3538⟩,⟨Z342,(R (R Z1363 u31 31) u59 59),(R u48 Z2446 48),Z3806⟩,⟨Z615,(R u32 Z1513 32),Z2753,Z3957⟩,⟨(R u18 Z981 18),(R u34 Z1911 34),(R (R Z3094 u59 59) u64 64),(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z126 65),Z1205,(R Z2196 u59 59),Z3594⟩,⟨(R u1 Z424 1),(R u32 Z1400 32),Z2624,Z3849⟩,⟨(R u80 (R u79 Z751 79) 80),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2801 u114 114),Z4053⟩,⟨Z1032,(R Z1979 u55 55),Z3197,Z1032⟩⟩,⟨⟨(R u1 Z207 1),(R u57 Z1245 57),(R u48 Z2240 48),Z3641⟩,⟨(R Z507 u66 66),(R Z1442 u96 96),(R Z2673 u50 50),Z3886⟩,⟨(R u82 Z906 82),(R Z1794 u97 97),(R (R Z2906 u119 119) u128 128),Z4118⟩,⟨(R Z1070 u81 81),Z2021,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R Z1070 u81 81)⟩⟩,⟨⟨(R Z299 u66 66),(R u18 Z1306 18),(R u48 Z2343 48),Z3759⟩,⟨Z548,Z1490,(R (R Z2722 u55 55) u61 61),Z3924⟩,⟨Z949,(R u98 Z1838 98),(R u57 Z2972 57),Z4161⟩,⟨(R u82 Z1109 82),(R u57 Z2067 57),Z3441,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1181 u95 95) u119 119),(R u98 Z2158 98),Z3546⟩,⟨(R u79 Z346 79),Z1369,(R (R u48 (R Z2461 u16 16) 48) u64 64),Z3817⟩,⟨(R u79 Z645 79),Z1533,Z2767,(R (R Z4024 u45 45) u109 109)⟩,⟨(R u82 Z998 82),(R u34 Z1922 34),Z3117,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1215,(R Z2217 u123 123),Z3614⟩,⟨(R u65 Z441 65),(R u32 Z1407 32),(R (R Z2642 u119 119) u123 123),Z3861⟩,⟨(R u80 (R u79 Z757 79) 80),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2859,Z4060⟩,⟨Z1043,Z1991,(R (R Z3201 u61 61) u64 64),Z1043⟩⟩,⟨⟨(R u65 Z227 65),(R Z1256 u17 17),Z2257,Z3680⟩,⟨Z520,Z1447,Z2681,Z3901⟩,⟨Z917,(R u34 Z1800 34),(R Z2911 u128 128),Z4123⟩,⟨Z1076,(R u48 Z2029 48),Z3318,Z1076⟩⟩,⟨⟨(R Z322 u15 15),(R u82 Z1322 82),Z2374,Z3764⟩,⟨(R u79 Z555 79),(R Z1495 u95 95),Z2733,Z3934⟩,⟨Z960,Z1852,Z3007,Z960⟩,⟨(R u82 Z1120 82),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3489,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u32 Z1190 32),Z2170,Z3575⟩,⟨(R u80 Z387 80),(R Z1388 u95 95),(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3830⟩,⟨Z652,Z1546,Z2782,Z4038⟩,⟨(R u82 Z1009 82),(R u98 Z1938 98),(R Z3121 u123 123),(R u82 Z1009 82)⟩⟩,⟨⟨Z175,(R Z1229 u96 96),(R Z2222 u123 123),Z3618⟩,⟨(R u65 Z449 65),Z1423,Z2647,Z3874⟩,⟨(R u79 Z765 79),Z1777,(R (R Z2880 u55 55) u64 64),Z4103⟩,⟨Z1052,(R Z2008 u119 119),Z3212,Z1052⟩⟩,⟨⟨(R u65 Z237 65),Z1273,Z2269,Z3697⟩,⟨(R Z534 u15 15),(R (R Z1469 u31 31) u61 61),Z2693,(R (R Z3908 u45 45) u109 109)⟩,⟨Z934,(R u34 Z1813 34),(R (R (R u57 Z2934 57) u59 59) u61 61),(R (R Z4131 u45 45) u109 109)⟩,⟨(R u18 Z1083 18),Z2043,Z3333,(R u18 Z1083 18)⟩⟩,⟨⟨(R u79 Z331 79),(R u82 Z1329 82),(R (R Z2379 u109 109) u112 112),Z3786⟩,⟨Z562,(R Z1499 u95 95),Z2744,Z3939⟩,⟨(R Z964 u81 81),Z1882,(R (R Z3015 u114 114) u121 121),(R Z964 u81 81)⟩,⟨Z1135,(R u34 Z2122 34),Z3496,Z1135⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u32 Z1197 32),Z2185,Z3587⟩,⟨Z406,(R (R Z1393 u95 95) u123 123),(R (R Z2615 u55 55) u59 59),Z3837⟩,⟨Z671,(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2793,Z4045⟩,⟨Z1021,Z1955,(R u127 Z3154 127),Z1021⟩⟩,⟨⟨Z194,(R Z1234 u96 96),(R u48 Z2229 48),Z3633⟩,⟨Z488,Z1430,Z2655,Z3882⟩,⟨(R u80 (R u79 Z808 79) 80),Z1789,Z2897,Z4110⟩,⟨Z1063,(R u48 Z2013 48),(R Z3226 u128 128),Z1063⟩⟩,⟨⟨Z276,Z1288,(R Z2275 u112 112),Z3722⟩,⟨(R u79 Z543 79),Z1478,(R Z2699 u114 114),Z3916⟩,⟨(R Z938 u17 17),(R u98 Z1828 98),(R u57 Z2966 57),Z4156⟩,⟨(R u18 Z1094 18),Z2056,Z3357,(R u18 Z1094 18)⟩⟩,⟨⟨(R u79 Z335 79),Z1337,(R u63 Z2399 63),Z3794⟩,⟨(R u80 Z598 80),(R u32 Z1503 32),(R Z2748 u119 119),Z3950⟩,⟨Z970,(R (R Z1903 u97 97) u109 109),Z3087,Z970⟩,⟨(R (R Z1155 u31 31) u55 55),(R u34 Z2134 34),Z3521,(R (R Z1155 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1177 u95 95) u119 119),(R u98 Z2152 98),Z3539⟩,⟨(R u79 Z343 79),(R (R Z1364 u31 31) u59 59),(R (R u48 (R Z2458 u16 16) 48) u64 64),Z3810⟩,⟨Z618,(R u32 Z1515 32),Z2755,Z3959⟩,⟨(R u18 Z983 18),(R u34 Z1916 34),(R (R Z3096 u59 59) u64 64),(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z127 65),Z1211,Z2200,Z3595⟩,⟨(R u65 Z434 65),(R u32 Z1401 32),Z2630,Z3854⟩,⟨(R u80 (R u79 Z752 79) 80),(R u98 Z1735 98),(R Z2802 u114 114),Z4054⟩,⟨Z1037,(R Z1982 u55 55),(R (R Z3198 u61 61) u64 64),Z1037⟩⟩,⟨⟨(R u1 Z211 1),Z1247,(R u48 Z2242 48),Z3642⟩,⟨(R Z509 u66 66),(R Z1443 u96 96),Z2678,Z3895⟩,⟨(R u82 Z907 82),(R Z1795 u97 97),(R (R Z2907 u119 119) u128 128),Z4119⟩,⟨(R Z1071 u81 81),(R u48 Z2025 48),(R u127 Z3255 127),(R Z1071 u81 81)⟩⟩,⟨⟨Z300,(R u18 Z1308 18),(R u48 Z2344 48),Z3760⟩,⟨(R u79 Z550 79),Z1491,(R (R Z2724 u55 55) u61 61),Z3928⟩,⟨Z950,(R u98 Z1839 98),(R Z2991 u50 50),Z4163⟩,⟨(R u82 Z1113 82),(R u57 Z2074 57),Z3447,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1182,(R u98 Z2160 98),Z3561⟩,⟨Z349,Z1370,Z2488,Z3823⟩,⟨(R u79 Z646 79),Z1534,(R Z2778 u50 50),Z4030⟩,⟨(R u82 Z999 82),(R u98 Z1932 98),(R (R Z3118 u123 123) u128 128),(R u82 Z999 82)⟩⟩,⟨⟨Z139,Z1218,(R Z2219 u123 123),Z3615⟩,⟨(R u65 Z443 65),(R u32 Z1412 32),(R Z2643 u119 119),Z3866⟩,⟨(R u80 (R u79 Z759 79) 80),Z1746,Z2872,Z4061⟩,⟨(R Z1046 u17 17),Z1997,Z3208,(R Z1046 u17 17)⟩⟩,⟨⟨(R u65 Z231 65),Z1262,Z2258,Z3684⟩,⟨Z522,Z1452,Z2682,Z3902⟩,⟨Z922,(R u34 Z1802 34),(R u57 Z2920 57),(R (R Z4127 u45 45) u109 109)⟩,⟨(R u18 Z1077 18),(R u48 Z2031 48),Z3325,(R u18 Z1077 18)⟩⟩,⟨⟨(R u79 Z328 79),(R u82 Z1323 82),Z2375,Z3765⟩,⟨(R u79 Z556 79),(R Z1496 u95 95),Z2734,Z3935⟩,⟨Z961,Z1868,Z3010,Z961⟩,⟨Z1126,(R (R (R Z2115 u97 97) u109 109) u121 121),Z3491,Z1126⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u32 Z1191 32),Z2172,Z3577⟩,⟨(R u80 Z388 80),(R (R Z1389 u95 95) u123 123),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z3831⟩,⟨(R u79 Z656 79),(R Z1547 u96 96),Z2783,Z4039⟩,⟨(R u82 Z1010 82),(R u98 Z1942 98),(R (R Z3122 u123 123) u128 128),(R u82 Z1010 82)⟩⟩,⟨⟨(R Z189 u66 66),(R Z1230 u96 96),Z2223,Z3619⟩,⟨(R u65 Z450 65),Z1424,Z2652,Z3875⟩,⟨(R (R u79 Z776 79) u95 95),Z1778,(R (R Z2881 u55 55) u64 64),(R (R Z4104 u45 45) u109 109)⟩,⟨Z1053,(R Z2009 u119 119),Z3221,Z1053⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1285 u81 81) u121 121),(R Z2271 u112 112),Z3703⟩,⟨(R u79 Z539 79),(R (R Z1470 u31 31) u61 61),(R Z2694 u114 114),Z3912⟩,⟨Z935,(R u34 Z1814 34),(R (R (R u57 Z2935 57) u59 59) u61 61),(R (R Z4132 u45 45) u109 109)⟩,⟨(R u18 Z1087 18),Z2044,Z3335,(R u18 Z1087 18)⟩⟩,⟨⟨Z332,(R u82 Z1331 82),Z2382,Z3787⟩,⟨Z565,Z1500,Z2745,Z3944⟩,⟨(R Z966 u81 81),Z1894,(R (R Z3016 u114 114) u121 121),(R Z966 u81 81)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u34 Z2125 34),Z3498,(R (R Z1151 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u32 Z1199 32),(R Z2191 u59 59),Z3589⟩,⟨(R u1 Z417 1),Z1394,(R (R Z2616 u55 55) u59 59),Z3842⟩,⟨(R Z694 u16 16),(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),Z2794,Z4046⟩,⟨Z1023,Z1958,(R u127 Z3165 127),Z1023⟩⟩,⟨⟨(R u1 Z200 1),Z1235,(R u48 Z2230 48),Z3635⟩,⟨Z497,Z1436,Z2656,Z3883⟩,⟨(R u80 Z814 80),Z1790,Z2898,Z4112⟩,⟨Z1064,(R u48 Z2016 48),(R Z3227 u128 128),Z1064⟩⟩,⟨⟨Z277,(R u18 Z1299 18),Z2329,Z3745⟩,⟨(R u79 Z544 79),Z1480,Z2700,Z3917⟩,⟨(R Z940 u17 17),(R u98 Z1829 98),(R u57 Z2968 57),Z4157⟩,⟨(R u18 Z1095 18),(R Z2059 u112 112),Z3388,(R u18 Z1095 18)⟩⟩,⟨⟨Z336,Z1341,(R u127 Z2425 127),Z3799⟩,⟨Z600,(R u32 Z1504 32),(R Z2749 u119 119),(R (R Z3951 u45 45) u109 109)⟩,⟨(R u18 Z971 18),Z1905,Z3091,(R u18 Z971 18)⟩,⟨Z1156,(R u34 Z2137 34),Z3524,Z1156⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
