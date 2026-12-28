import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2569631 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 15906513101) (lf 3228003) (lf 141838208024582)) (node (lf 118207768879239) (lf 1117012018828214424) (lf 133055269191766) (lf 118207768879239)) (node (lf 1450033) (lf 130857723052202) (lf 1450033) (lf 1450033)) (node (lf 846779546229620890) (lf 8389566573) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 2885804043) (lf 114912656949392) (lf 3506553) (lf 2885804043)) (node (lf 12550627467) (lf 8389369941) (lf 12550627467) (lf 12550627467)) (node (lf 131954281685136) (lf 1657386792527921200) (lf 131954281685136) (lf 131954281685136)) (node (lf 16980123837) (lf 3350935) (lf 16980123837) (lf 16980123837))) (node (node (lf 3154255887) (lf 14832836821) (lf 136349643374616) (lf 3154255887)) (node (lf 1368103) (lf 23757471843) (lf 1368103) (lf 1368103)) (node (lf 2007219) (lf 134156727894226) (lf 2007219) (lf 2007219)) (node (lf 1679561) (lf 3326259) (lf 1679561) (lf 1679561))) (node (node (lf 10403094675) (lf 5973401673) (lf 105565330604086) (lf 10403094675)) (node (lf 4094009387) (lf 132506789404873) (lf 4094009387) (lf 4094009387)) (node (lf 35737953558553) (lf 2039929) (lf 35737953558553) (lf 35737953558553)) (node (lf 14564335817) (lf 3342667) (lf 14564335817) (lf 14564335817)))) (node (node (node (lf 1543626759) (lf 183623811153990) (lf 3506535) (lf 1543626759)) (node (lf 819738705199775878) (lf 14832787611) (lf 138553901154406) (lf 819738705199775878)) (node (lf 62125695688745) (lf 16980517101) (lf 62125695688745) (lf 62125695688745)) (node (lf 846779546229620890) (lf 8389500989) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 13624254603) (lf 14430150867) (lf 3383707) (lf 13624254603)) (node (lf 6936696433977169445004) (lf 8389369885) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12282388627) (lf 1085498367919587536) (lf 12282388627) (lf 12282388627)) (node (lf 1441187618913452080) (lf 3522833) (lf 1441187618913452080) (lf 1441187618913452080))) (node (node (lf 10035389090457605750796) (lf 1540279456911474758) (lf 131951865233436) (lf 10035389090457605750796)) (node (lf 127005338427527) (lf 1612345848116297766) (lf 127005338427527) (lf 127005338427527)) (node (lf 2007229) (lf 2007157) (lf 2007229) (lf 2007229)) (node (lf 1630279) (lf 3522871) (lf 1630279) (lf 1630279))) (node (node (lf 12013756563) (lf 5973385241) (lf 105565599039546) (lf 12013756563)) (node (lf 26941189316623) (lf 131957033582792) (lf 26941189316623) (lf 26941189316623)) (node (lf 12953526455) (lf 1693419987324829752) (lf 12953526455) (lf 12953526455)) (node (lf 8560262142083443769480) (lf 3342675) (lf 8560262142083443769480) (lf 8560262142083443769480)))) (node (node (node (lf 11208351879) (lf 663629) (lf 3457393) (lf 11208351879)) (node (lf 119307817394327) (lf 14966939803) (lf 138555109113976) (lf 119307817394327)) (node (lf 62126769446953) (lf 138554573168844) (lf 62126769446953) (lf 62126769446953)) (node (lf 68723839311931) (lf 139104597410012) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 11476885643) (lf 133605092909203) (lf 138548129792016) (lf 11476885643)) (node (lf 88521223381137) (lf 16980353181) (lf 88521223381137) (lf 88521223381137)) (node (lf 16308920467) (lf 1990771) (lf 16308920467) (lf 16308920467)) (node (lf 106115557171377) (lf 3326245) (lf 106115557171377) (lf 106115557171377))) (node (node (lf 6493974569610265067656) (lf 122610110882003) (lf 1523770) (lf 6493974569610265067656)) (node (lf 2751782921) (lf 1071984270166999238) (lf 2751782921) (lf 2751782921)) (node (lf 1396146674501730326) (lf 139104933028083) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 127007083520135) (lf 3473729) (lf 127007083520135) (lf 127007083520135))) (node (node (lf 954848893111279762) (lf 8120901657) (lf 133053390143546) (lf 954848893111279762)) (node (lf 1360113478899384334) (lf 16040960171) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 136901614297241) (lf 136905573990584) (lf 136901614297241) (lf 136901614297241)) (node (lf 1663115) (lf 3539287) (lf 1663115) (lf 1663115)))) (node (node (node (lf 13356032135) (lf 7583965201) (lf 3252619) (lf 13356032135)) (node (lf 102814874558603) (lf 122060556288154) (lf 102814874558603) (lf 102814874558603)) (node (lf 132504104607889) (lf 1958119) (lf 132504104607889) (lf 132504104607889)) (node (lf 139101174472891) (lf 1958111) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 9887797121271134789642) (lf 6241820755) (lf 117657945423896) (lf 9887797121271134789642)) (node (lf 88521156264080) (lf 23623073880) (lf 88521156264080) (lf 88521156264080)) (node (lf 133603213598867) (lf 64329148424243) (lf 133603213598867) (lf 133603213598867)) (node (lf 106115489988768) (lf 3457327) (lf 106115489988768) (lf 106115489988768))) (node (node (lf 3422724115) (lf 999917878962077846) (lf 1966192) (lf 3422724115)) (node (lf 12550791339) (lf 1908841) (lf 12550791339) (lf 12550791339)) (node (lf 101167352037526) (lf 16443662549) (lf 101167352037526) (lf 101167352037526)) (node (lf 126458200121478) (lf 3178821) (lf 126458200121478) (lf 126458200121478))) (node (node (lf 47832446984199) (lf 119311441666201) (lf 131954281152576) (lf 47832446984199)) (node (lf 1071953480082866342) (lf 16040681643) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 136902151184537) (lf 1024059) (lf 136902151184537) (lf 136902151184537)) (node (lf 14832738507) (lf 3473761) (lf 14832738507) (lf 14832738507))))) (node (node (node (node (lf 1138823) (lf 15906611405) (lf 3309923) (lf 1138823)) (node (lf 118209782161559) (lf 14967087315) (lf 136353804124246) (lf 118209782161559)) (node (lf 35737416622125) (lf 129757540335786) (lf 35737416622125) (lf 35737416622125)) (node (lf 103366643826858) (lf 8389566557) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 5033287691) (lf 1728595) (lf 3539321) (lf 5033287691)) (node (lf 1286173) (lf 6241820701) (lf 1286173) (lf 1286173)) (node (lf 1466419) (lf 1657386792527724592) (lf 1466419) (lf 1466419)) (node (lf 139101174472861) (lf 3482023) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 3154239499) (lf 16443449557) (lf 138548666662936) (lf 3154239499)) (node (lf 56628540203047) (lf 16309346531) (lf 56628540203047) (lf 56628540203047)) (node (lf 1548473) (lf 134156727894194) (lf 1548473) (lf 1548473)) (node (lf 1745097) (lf 3359031) (lf 1745097) (lf 1745097))) (node (node (lf 10403111059) (lf 8120901719) (lf 126456051843126) (lf 10403111059)) (node (lf 3020251149) (lf 136904835915977) (lf 3020251149) (lf 3020251149)) (node (lf 66524816023607) (lf 1693419988130267224) (lf 66524816023607) (lf 66524816023607)) (node (lf 15638077641) (lf 3359055) (lf 15638077641) (lf 15638077641)))) (node (node (node (lf 10134560903) (lf 183623811153934) (lf 3539303) (lf 10134560903)) (node (lf 963853893275631750) (lf 14832722075) (lf 133057014022256) (lf 963853893275631750)) (node (lf 35737416622097) (lf 16175177933) (lf 35737416622097) (lf 35737416622097)) (node (lf 102816283967642) (lf 8389369917) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 10403045515) (lf 16309199059) (lf 1179664) (lf 10403045515)) (node (lf 8117414157133615939732) (lf 16980353237) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 16308953267) (lf 1085498367919587504) (lf 16308953267) (lf 16308953267)) (node (lf 175926223011896) (lf 3522841) (lf 175926223011896) (lf 175926223011896))) (node (node (lf 10035389090457605750792) (lf 1540279456911474710) (lf 138548935098396) (lf 10035389090457605750792)) (node (lf 100067236438150) (lf 1612345848116068390) (lf 100067236438150) (lf 100067236438150)) (node (lf 1098981675520901268) (lf 68727597867123) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 5839069255) (lf 3350935) (lf 5839069255) (lf 5839069255))) (node (node (lf 14161240211) (lf 66526426865689) (lf 117660227125306) (lf 14161240211)) (node (lf 11142049619144025096206) (lf 136355080093896) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 12416639129) (lf 136905641238745) (lf 12416639129) (lf 12416639129)) (node (lf 1663051) (lf 3359063) (lf 1663051) (lf 1663051)))) (node (node (node (lf 13355835527) (lf 663625) (lf 3506545) (lf 13355835527)) (node (lf 6789122479188201341064) (lf 14161633435) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106114751783057) (lf 1974511) (lf 106114751783057) (lf 106114751783057)) (node (lf 68723839311901) (lf 139104597409980) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 13624369291) (lf 16309182611) (lf 1245208) (lf 13624369291)) (node (lf 106113677893785) (lf 139103053652125) (lf 106113677893785) (lf 106113677893785)) (node (lf 102816619585683) (lf 7852679267) (lf 102816619585683) (lf 102816619585683)) (node (lf 106115557105825) (lf 3162411) (lf 106115557105825) (lf 106115557105825))) (node (node (lf 7674566190327676371080) (lf 122610110881943) (lf 1572928) (lf 7674566190327676371080)) (node (lf 1400875) (lf 1071984270166999206) (lf 1400875) (lf 1400875)) (node (lf 1396146124410372118) (lf 16712114419) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 127008023044231) (lf 3506497) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 1237015) (lf 136903762043093) (lf 136351925076026) (lf 1237015)) (node (lf 1360112928808026126) (lf 15906660523) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 12953526425) (lf 136904768684216) (lf 12953526425) (lf 12953526425)) (node (lf 6241755211) (lf 3318163) (lf 6241755211) (lf 6241755211)))) (node (node (node (lf 110510650499207) (lf 7583965201) (lf 3375481) (lf 110510650499207)) (node (lf 10537361547) (lf 120960373571738) (lf 10537361547) (lf 10537361547)) (node (lf 105564995960976) (lf 1958063) (lf 105564995960976) (lf 105564995960976)) (node (lf 12685107357) (lf 1949918) (lf 12685107357) (lf 12685107357))) (node (node (lf 112159850864778) (lf 7852433429) (lf 126454038577176) (lf 112159850864778)) (node (lf 105563922071704) (lf 23623073872) (lf 105563922071704) (lf 105563922071704)) (node (lf 1515699) (lf 7718330419) (lf 1515699) (lf 1515699)) (node (lf 106115221553312) (lf 3506479) (lf 106115221553312) (lf 106115221553312))) (node (node (lf 3422740499) (lf 999917328870719638) (lf 1982578) (lf 3422740499)) (node (lf 11745452171) (lf 66528037642343) (lf 11745452171) (lf 11745452171)) (node (lf 100617260679318) (lf 139104933028053) (lf 100617260679318) (lf 100617260679318)) (node (lf 14027399367) (lf 3293509) (lf 14027399367) (lf 14027399367))) (node (node (lf 100615582834835) (lf 136903762026649) (lf 136352327729216) (lf 100615582834835)) (node (lf 1071953480082866318) (lf 15235375275) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 1531963) (lf 942139) (lf 1531963) (lf 1531963)) (node (lf 15906480331) (lf 3490145) (lf 15906480331) (lf 15906480331))))) (node (node (node (node (lf 1204359) (lf 14832738445) (lf 3342691) (lf 1204359)) (node (lf 118209782145171) (lf 14967087307) (lf 138552827412566) (lf 118209782145171)) (node (lf 62125695688749) (lf 130857051963562) (lf 62125695688749) (lf 62125695688749)) (node (lf 103366643826842) (lf 8389566525) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 5033517067) (lf 47834460741651) (lf 3187075) (lf 5033517067)) (node (lf 121506840682651) (lf 8389369933) (lf 121506840682651) (lf 121506840682651)) (node (lf 1378164162030886930) (lf 1657386792259289136) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 16980091037) (lf 3547567) (lf 16980091037) (lf 16980091037))) (node (node (lf 96216999387275) (lf 14832803989) (lf 1277980) (lf 96216999387275)) (node (lf 100617059360903) (lf 16242229475) (lf 100617059360903) (lf 100617059360903)) (node (lf 2007225) (lf 134156727763122) (lf 2007225) (lf 2007225)) (node (lf 1745101) (lf 3424567) (lf 1745101) (lf 1745101))) (node (node (lf 12013723795) (lf 5973401625) (lf 136351656640566) (lf 12013723795)) (node (lf 7315234859) (lf 136905372803273) (lf 7315234859) (lf 7315234859)) (node (lf 66524279136281) (lf 1693419988130267192) (lf 66524279136281) (lf 66524279136281)) (node (lf 15638143177) (lf 3490127) (lf 15638143177) (lf 15638143177)))) (node (node (node (lf 11208302727) (lf 183623811121166) (lf 3375473) (lf 11208302727)) (node (lf 10330573028832560988180) (lf 14967005387) (lf 138554572243056) (lf 10330573028832560988180)) (node (lf 62126769446959) (lf 16980484301) (lf 62126769446959) (lf 62126769446959)) (node (lf 1548349) (lf 139104664527069) (lf 1548349) (lf 1548349))) (node (node (lf 11476787339) (lf 16309215443) (lf 102264245534736) (lf 11476787339)) (node (lf 8117414155484147122316) (lf 16980353229) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12550824083) (lf 1085498367919390896) (lf 12550824083) (lf 12550824083)) (node (lf 175926223011888) (lf 3178789) (lf 175926223011888) (lf 175926223011888))) (node (node (lf 97316510998665) (lf 1540279456911376406) (lf 1425454) (lf 97316510998665)) (node (lf 126455515504774) (lf 1612345298024710182) (lf 126455515504774) (lf 126455515504774)) (node (lf 1396146674501828646) (lf 68727597867093) (lf 1396146674501828646) (lf 1396146674501828646)) (node (lf 6912925767) (lf 3375425) (lf 6912925767) (lf 6912925767))) (node (node (lf 14161436819) (lf 8120901705) (lf 126456320278586) (lf 14161436819)) (node (lf 1360113478899417126) (lf 136355549880520) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 16711622839) (lf 136905574121688) (lf 16711622839) (lf 16711622839)) (node (lf 181424519471114) (lf 3424599) (lf 181424519471114) (lf 181424519471114)))) (node (node (node (lf 11208417415) (lf 925777) (lf 3309941) (lf 11208417415)) (node (lf 7969822186296669536392) (lf 122060556353738) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 132504104607919) (lf 16175194343) (lf 132504104607919) (lf 132504104607919)) (node (lf 12953559227) (lf 139104597278908) (lf 12953559227) (lf 12953559227))) (node (node (lf 13624500363) (lf 1089988771796639890) (lf 100065759117336) (lf 13624500363)) (node (lf 106113677893777) (lf 1827031) (lf 106113677893777) (lf 106113677893777)) (node (lf 133603213631667) (lf 7852679251) (lf 133603213631667) (lf 133603213631667)) (node (lf 106115490054320) (lf 3359023) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 7674638247921714299016) (lf 999917878962176198) (lf 1753174) (lf 7674638247921714299016)) (node (lf 1342104577746755594) (lf 1071984270166769830) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 101167352135846) (lf 139104664576213) (lf 101167352135846) (lf 101167352135846)) (node (lf 117661167575174) (lf 3522881) (lf 117661167575174) (lf 117661167575174))) (node (node (lf 47832447000599) (lf 119311441764505) (lf 138550948364346) (lf 47832447000599)) (node (lf 97318524510375) (lf 15906463915) (lf 97318524510375) (lf 97318524510375)) (node (lf 16711688377) (lf 1121530463204868280) (lf 16711688377) (lf 16711688377)) (node (lf 5167996941) (lf 3375457) (lf 5167996941) (lf 5167996941)))) (node (node (node (lf 110511187370119) (lf 132505178579089) (lf 3424633) (lf 110511187370119)) (node (lf 12550643867) (lf 122059885199514) (lf 12550643867) (lf 12550643867)) (node (lf 131954281685166) (lf 16040911023) (lf 131954281685166) (lf 131954281685166)) (node (lf 16980091067) (lf 3293443) (lf 16980091067) (lf 16980091067))) (node (node (lf 112160656171146) (lf 14564368595) (lf 131951596797976) (lf 112160656171146)) (node (lf 105563922071696) (lf 23623041104) (lf 105563922071696) (lf 105563922071696)) (node (lf 1548467) (lf 134706483716307) (lf 1548467) (lf 1548467)) (node (lf 696397) (lf 3522863) (lf 696397) (lf 696397))) (node (node (lf 5570224147) (lf 1777753) (lf 2031736) (lf 5570224147)) (node (lf 12550758539) (lf 66528037642281) (lf 12550758539) (lf 12550758539)) (node (lf 1515577) (lf 16980582645) (lf 1515577) (lf 1515577)) (node (lf 14564270279) (lf 3342661) (lf 14564270279) (lf 14564270279))) (node (node (lf 118207768879251) (lf 136903761928345) (lf 138551351017536) (lf 118207768879251)) (node (lf 1071953480082833550) (lf 130857723248842) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 103916399583387) (lf 207816020082746) (lf 103916399583387) (lf 103916399583387)) (node (lf 13758980237) (lf 3514795) (lf 13758980237) (lf 13758980237))))) (node (node (node (node (lf 9799024774) (lf 15906480269) (lf 3359079) (lf 9799024774)) (node (lf 118209782145159) (lf 14967087259) (lf 131956831289446) (lf 118209782145159)) (node (lf 35737416622121) (lf 1941613) (lf 35737416622121) (lf 35737416622121)) (node (lf 103366643761306) (lf 8389501021) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 10403029131) (lf 1522279351851835410) (lf 3244411) (lf 10403029131)) (node (lf 121506840682645) (lf 6241755165) (lf 121506840682645) (lf 121506840682645)) (node (lf 12550856883) (lf 132507057856689) (lf 12550856883) (lf 12550856883)) (node (lf 1581121) (lf 3293453) (lf 1581121) (lf 1581121))) (node (node (lf 96216999387271) (lf 1761367) (lf 117658213859356) (lf 96216999387271)) (node (lf 127005875364007) (lf 1612345848116297798) (lf 127005875364007) (lf 127005875364007)) (node (lf 1548437) (lf 133605831098546) (lf 1548437) (lf 1548437)) (node (lf 14228750536) (lf 3473719) (lf 14228750536) (lf 14228750536))) (node (node (lf 14161207443) (lf 66526426882073) (lf 138550679928886) (lf 14161207443)) (node (lf 1433647) (lf 136355549880550) (lf 1433647) (lf 1433647)) (node (lf 66524816023577) (lf 1693419988130136120) (lf 66524816023577) (lf 66524816023577)) (node (lf 15638012041) (lf 3539279) (lf 15638012041) (lf 15638012041)))) (node (node (node (lf 10134610055) (lf 1712209) (lf 3441009) (lf 10134610055)) (node (lf 88520954929301) (lf 14967005339) (lf 138554706460786) (lf 88520954929301)) (node (lf 62125695688721) (lf 139104396091597) (lf 62125695688721) (lf 62125695688721)) (node (lf 35738222026781) (lf 139104127525053) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 13624270987) (lf 14430134419) (lf 117657408552976) (lf 13624270987)) (node (lf 8117414157133615890572) (lf 14832738461) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 16308986035) (lf 1085498367650955440) (lf 16308986035) (lf 16308986035)) (node (lf 175926222979120) (lf 3309861) (lf 175926222979120) (lf 175926222979120))) (node (node (lf 114910844559501) (lf 1540278906820018198) (lf 1490998) (lf 114910844559501)) (node (lf 126456052375686) (lf 131407143526567) (lf 126456052375686) (lf 126456052375686)) (node (lf 1396146674501828630) (lf 1675407238955417684) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 118210990497927) (lf 3440961) (lf 118210990497927) (lf 118210990497927))) (node (node (lf 10537345173) (lf 5973286937) (lf 131953878499386) (lf 10537345173)) (node (lf 1360113478899417102) (lf 16040960203) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 106115288719513) (lf 136905574121656) (lf 106115288719513) (lf 106115288719513)) (node (lf 1679563) (lf 3490135) (lf 1679563) (lf 1679563)))) (node (node (node (lf 13355901063) (lf 663569) (lf 3342709) (lf 13355901063)) (node (lf 7969822190145161560200) (lf 122060556353690) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 132503030849681) (lf 16175194287) (lf 132503030849681) (lf 132503030849681)) (node (lf 106115557187741) (lf 139104060407996) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 7453250302387237781643) (lf 1744981) (lf 105563317338136) (lf 7453250302387237781643)) (node (lf 106113677861009) (lf 193520221225040) (lf 106113677861009) (lf 106113677861009)) (node (lf 133602945163411) (lf 7852679219) (lf 133602945163411) (lf 133602945163411)) (node (lf 106115490054304) (lf 3440943) (lf 106115490054304) (lf 106115490054304))) (node (node (lf 7674638256168252850316) (lf 999917878962176150) (lf 1884262) (lf 7674638256168252850316)) (node (lf 102816082649227) (lf 1071983720075411622) (lf 102816082649227) (lf 102816082649227)) (node (lf 101167352135830) (lf 16980549875) (lf 101167352135830) (lf 101167352135830)) (node (lf 126457260597382) (lf 3547567) (lf 126457260597382) (lf 126457260597382))) (node (node (lf 47832446984211) (lf 136903762043081) (lf 126456722931776) (lf 47832446984211)) (node (lf 97318524510351) (lf 16040878251) (lf 97318524510351) (lf 97318524510351)) (node (lf 16711622809) (lf 1024115) (lf 16711622809) (lf 16711622809)) (node (lf 14027432139) (lf 3440993) (lf 14027432139) (lf 14027432139)))) (node (node (node (lf 110511187435657) (lf 132505178546321) (lf 3449251) (lf 110511187435657)) (node (lf 12550627475) (lf 1810525) (lf 12550627475) (lf 12550627475)) (node (lf 131953275027600) (lf 1657386792527921232) (lf 131953275027600) (lf 131953275027600)) (node (lf 139100906021021) (lf 3326211) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 1171471) (lf 16443416787) (lf 133051108442136) (lf 1171471)) (node (lf 19596148776) (lf 1859683) (lf 19596148776) (lf 19596148776)) (node (lf 1466517) (lf 134706483716275) (lf 1466517) (lf 1466517)) (node (lf 178126521466952) (lf 3309875) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 10134659219) (lf 5973401685) (lf 2064508) (lf 10134659219)) (node (lf 102266259726474) (lf 136905372803303) (lf 102266259726474) (lf 102266259726474)) (node (lf 35737953558569) (lf 16712114389) (lf 35737953558569) (lf 35737953558569)) (node (lf 15638012103) (lf 3162443) (lf 15638012103) (lf 15638012103))) (node (node (lf 100615582834823) (lf 977398781112287384) (lf 131955757547606) (lf 100615582834823)) (node (lf 1071952929991475342) (lf 130857723248810) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 102816351084699) (lf 2072701) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832771277) (lf 3539297) (lf 14832771277) (lf 14832771277))))))
set_option maxRecDepth 65536 in
private def p2569631 : Prog := (q (q (q (q (q (q (q (q (q (w 0x822249c22d04a9 0x7840e34495842a 0x101e2148406892f 0x107c1db4499879a) (w 0x126e21483cc876f 0x10721eac3a507a9 0x127e1e7849d883e 0x103e20e841f081d)) (q (w 0x71a250c2c305a1 0x10a41da44a384f2 0x107e20f83f6894b 0x129e15e841d883a) (w 0xb6c1b144a986ce 0x12b6203841a8957 0x12be22c821b0855 0x3fa1dac49b0769))) (q (q (w 0x30c076449b81b2 0x1fc06281588963 0x12d609a81828967 0x112225bc10d035d) (w 0x3642284449831e 0x20412c44b9889a 0x12f60b1814c8977 0x42608482dd0641)) (q (w 0xb760ed81e104b1 0xd1225fc3090651 0xb941b644c186a2 0x13161fe83fa8987) (w 0x132615d84c787a6 0xeec1f2c3fd07c9 0x9d613a84a28997 0xee2251c4c70359)))) (q (q (q (w 0xee61e880f10746 0xd9a1e1c4290785 0xf0c1e644cd893e 0x10a41f544cf82a2) (w 0xe961d283bc87d7 0xfd21dec2ad038d 0xf640df44d187d6 0x2fc1d083b087b3)) (q (w 0xec61a883708743 0xdc2269c0a1030d 0x6640c244d586a6 0x614018818289af) (w 0x136e06b800689b3 0x6d226ec0d90601 0xb0c17f44df822a 0x138e1dc81ac89c3))) (q (q (w 0xdb21f1c42907c5 0xc3c196442986a2 0xede1db83c489cb 0xf16063813d02a9) (w 0xde422d813508a1 0x112a273c45f06ee 0xbaa0c8c191031e 0x112e196832b03c6)) (q (w 0x13a603d813302ad 0x13ae0f081e5065d 0x612276c3a30821 0x1172277c13b0286) (w 0x11021a5c45f0696 0xd9a278c16102c6 0x30c16644f382ca 0x13d60b181ae859b))))) (q (q (q (q (w 0xf4227bc30905fd 0xe521d1c4110746 0xe42208c349031a 0x58c22944f98612) (w 0xef615583bc89f7 0x8bc14e44fd852a 0xd241ca422f813e 0x5241c844ff853e)) (q (w 0xc1c1cb4501872e 0xb841944503831a 0xf7e21283de8a0b 0x11ea283c1990729) (w 0x8b414e450982ca 0x143612081c68a17 0x3b2175c2eb0651 0xb641b943b7876e))) (q (q (w 0x14460f8829c8a1f 0x6e2289c0cd02b5 0x56a0dcc1bb0286 0x4d40c54515826a) (w 0x146612183908a2f 0xaf2251c4a30571 0xff4209451b8436 0x147e11682568a3b)) (q (w 0x148615681ef0531 0xae225dc2750975 0xc64270452384ca 0xa740fc829689c3) (w 0xa7609a834683f3 0xb52292c12902ad 0xd0216ac1e303b6 0x50c1b845278586)))) (q (q (q (w 0x14ae0c981aa8a53 0xaf2266c4cd0355 0x6da296c24d09a2 0x5240c1452f8166) (w 0x129c1b445318282 0xbf2253c2db04e2 0x14741fd4533861a 0x14760f8830487f7)) (q (w 0xdc229ac3590681 0x107c15c45378276 0x85418f43ed87da 0x145e06e8516883f) (w 0x14ba29cc2130579 0xf740df4197832e 0x14be095834487bb 0xfba29dc29f0571))) (q (q (w 0x75c12a43ef87fa 0xffc1ea852a87fb 0xf261eb83c88a57 0x14f612a801704ad) (w 0x14fe18f83fb056d 0xc8a1fec53d07f9 0x540664541842a 0xd1a2a1c15502ae)) (q (w 0xb0c2a2c3410282 0x14a629483948a8f 0x7522a4c3530685 0x75616882d30032) (w 0xe422a5c2ed05a1 0x7ac180454d86a2 0xef42a6454f81a6 0x14be1a9852e8aa3)))))) (q (q (q (q (q (w 0x134612684d1056d 0xd8a0dfc3db037d 0x87419643db883a 0x155609e83928aa7) (w 0xbaa2abc3130735 0xaac1c842eb8626 0xe4629582b88557 0x1a295c1ff0529)) (q (w 0x7bc0e3455980ca 0x15760b384cc8ab7 0x5522afc161035d 0x142a2b0c157002a) (w 0x6c41e2450b856a 0xe761ce80008363 0x2fa000c39f0001 0xebc05f439f875a))) (q (q (w 0xdf6213837c817f 0xeaa1d4c3d70751 0x10941d943ab87ae 0xebe20c8400875b) (w 0xe721d3c3f3074d 0xfcc0df439d87e6 0xece1e583c0837f 0x144a000c3cb0001)) (q (w 0xc8a1e0c00500ce 0x8fc1a343c58746 0x4202423f8686 0x6bc24f83688797) (w 0xca408082d907af 0x6641cb43f3865a 0x101618382fc8803 0xd9a20cc011000d)))) (q (q (q (w 0xf5420d81ab0822 0x1a208c3f107d6 0xa5414b80630066 0x1a019c2570a7a) (w 0x50c1ca44258102 0xf0603683c0884f 0xb4224fc2410a31 0x5040c2451985c2)) (q (w 0x77c0ed83288ac7 0xcb40f1832a8653 0x128618c84a083c7 0xc642b2c2c305f9) (w 0xd8e1a783628acf 0x22b4c3570685 0x83410480230012 0x17411383e90ad7))) (q (q (w 0x140202ec249049a 0x131415e42278612 0x15b60d081b687d3 0x15be18581ef05f9) (w 0x834104802303d9 0x12fe18984be8ae3 0xce15a822d0065 0xae22b9c3ed0491)) (q (w 0x15de0d58575898e 0x147a2bcc2b50735 0x284288457b8106 0x15f618c839a8a23) (w 0x15fe05081f10531 0xf822c0c19d0729 0xe4a2b5c5710ad6 0xcd41254583833a))))) (q (q (q (q (w 0xb5c0ef82d28b0b 0x16260ce81848b0f 0x128a2c5c309072d 0x6841c9458d831e) (w 0x16460a483428b1f 0x104a2c9c2a90571 0xc7e18f83e987d2 0x104e0c5813d030d)) (q (w 0x12fa2cac32904a9 0x155a2cbc1e103ca 0x165c2ca4599856a 0x5522cac3130612) (w 0xf7c1ec459b826a 0x32a0f9c1f30ae2 0xf6616982d10032 0xf7e0ad813b02b1))) (q (q (w 0x61a2b8c25d06e1 0x9cc0e3459d871e 0x7740ea427384ee 0x9ec0e3459f85a2) (w 0x7fc24b45a184fa 0xad42be41ff8482 0xd740b6836e892f 0x14ce0f785328b47)) (q (w 0xc0a2c0c35d0b01 0x1484186839702fa 0xd741b6417d83de 0x14cc1cc817c8a43) (w 0x14ce18c82c482fb 0xf822d2c17d0736 0x4cc0ad40018002 0x169e0b6837087c3)))) (q (q (q (w 0x12fa2d4c1270309 0xd4c2d345ab85b2 0x80c0fd82948b4f 0x16be156854c8b5b) (w 0x8b415a85ad04e5 0x16c609a81848b5b 0x16ce1a9812f0689 0x16b613985ad0b5d)) (q (w 0xaea2d7c14306dd 0x5dc1b845b5898a 0x89400081ec8b6f 0x9240118009037a) (w 0xfac24a820d00ba 0xadc26883f507c6 0x50c1c94001842a 0x8e09a85428013))) (q (q (w 0x3320f6c30b038d 0xfec19142df85be 0x107620e82b8892b 0x6da19cc339029d) (w 0x28428b44d182e6 0x8c404282568a2f 0x165c24f81c68b73 0x4e40c5449f8612)) (q (w 0x16f60df84148b77 0x152a2dfc2630579 0xaf2168c2d103ca 0xc3c28043db87b6) (w 0x17061fd83248a97 0xdc210dc21b0a36 0xd5c1ca451b86ba 0x17161ab83928b87))))))) (q (q (q (q (q (q (w 0xea2e0c5c10579 0x19c00341fd83fa 0x34c07745c7802a 0xe4615483908b93) (w 0x172e0c982a90945 0x15da232c16708c9 0x13922bbc27102ce 0x2740c344e5843a)) (q (w 0x90c11e83408b9b 0x174606c81868b9f 0x60a2e9c13d0729 0x16f41b145d5825e) (w 0x43416d83d686c7 0xda425682ca87af 0xe0424e84aa895b 0xb6c15b853f07ee))) (q (q (w 0xfde18885648703 0x152229fc1e5038d 0x1a40c14549825e 0xfd415c45bd830e) (w 0x4941bc834e8baf 0x8821dfc3bf082a 0x133c0d741f783ee 0x95c0ee81d6882b)) (q (w 0x8b41a341d784b6 0x17661168544899f 0x10522edc0c702b1 0x32c16b441582c2) (w 0x177e06683de8bbb 0x157a1cfc3ad073d 0xed407643ad821a 0xf341e1814c876b)))) (q (q (q (w 0xa6410183028abf 0x4c16b45e183de 0x13ac0f640138022 0x4ec29f836e83db) (w 0x14fe186855489d7 0x13aa2aac13b06dd 0x173c1a883430a7e 0x14fe1a883430a6e)) (q (w 0x7ee17f81fb0609 0x8322f1c0410855 0x79417445e5839a 0xc7e10a831e8bcf) (w 0x15561a185e70aa9 0xc1c16c831f08b1 0x94414685670b3e 0x9741a0857d0632))) (q (q (w 0x15bc27542518aaa 0xd0c2e782510626 0x3fa128c3430a6e 0x1062146c31b01b6) (w 0x16f407d80f90056 0xad422a431f830e 0x107620e83668833 0x60a275c2c305ad)) (q (w 0x101c16445378286 0x14de09d85368aab 0x75a2cfc3090655 0x85c15e45bd8462) (w 0x17a61a883928b9f 0xc1224dc31b0935 0x8cc1a245eb81b2 0x95c29e80888bdb))))) (q (q (q (q (w 0x4c06480fc8bdf 0x3c00a80fc8027 0x17ce1de83968be3 0xdbc2f3c5e706e1) (w 0x14c401881848beb 0xaea2fbc1410292 0xb6c19045f9842a 0x17360cf85cc8bf7)) (q (w 0xc8a2fec1990369 0xf5427681ad0a06 0x140e15e83ff07f2 0x2e2282c3150a09) (w 0xd742c145ff8562 0x18061bd845a8b07 0x50c301c3bd0729 0xe4a302c2e506ba))) (q (q (w 0x18141b846078612 0x13e2290c35d0a42 0x148417283bd06d6 0x14840ff84be86d7) (w 0x16bc1ca44bf86d6 0xdae1b584bf06ba 0x128225fc21f038d 0x14d2290c1e503ba)) (q (w 0x16be0e385358456 0x4c400381d103de 0x1a302c0350586 0x1a304c1d30462) (w 0x8fc2ad81d10466 0xb0c01a8605068e 0x8cc0f880068ab7 0x132e26580f08c0b)))) (q (q (q (w 0xb0c0e886050a89 0xc642ad81fb0b5e 0x18242a2455b8586 0x15bc17645af8586) (w 0xc640ea8535038e 0xc42d741d58586 0x156c18281d50a16 0x117a018c2c30632)) (q (w 0xd0c1ab81d586f2 0x37422883d90256 0x77c2ad830501b6 0x156e16183190062) (w 0x156c00382330a89 0xc6161803103a2 0xb0c12841d186a6 0x14fa018c03103a2))) (q (q (w 0xb840e341d18586 0x7041fb42518616 0xb861ab825105da 0x4ac1a1823f06a6) (w 0xd406d85670bba 0x128416183190006 0x324003423f8062 0xd041a180df00da)) (q (w 0x37a1fbc3530a92 0x1b409780070192 0xb82036c3410686 0xbd41fb806d06b2) (w 0x1284161831905ae 0x612170c23f0062 0xb842b280df0526 0x1b40a085450292)))))) (q (q (q (q (q (w 0xc6401882d7047e 0x324302406d8586 0xb5c2a2806d047f 0xb842b280310586) (w 0xa7c1cb406d8632 0x9ac20b834e8527 0xda41b281050742 0x13b420d83210212)) (q (w 0x5940a683c70786 0x177400a80950866 0x113c16b80c101ce 0x41411f844c820b) (w 0x48c095813b027e 0x79c1ab83410686 0x117422c82ed05a2 0xcc41bf81d10612))) (q (q (w 0xc425082d705b2 0x1b417f8307060a 0xc42082c3190586 0x1b417f810503f6) (w 0x942082c3190586 0xc425081050a6a 0xc64161806d05fe 0x1b60ea84508063)) (q (w 0x1102082c1950342 0x10e2084c26304ca 0x9c4219414d84e2 0x4240a6848283cf) (w 0x9540ef83fc8213 0xb601680f883f7 0x3f211fc31b0735 0x81c01d402d805a)))) (q (q (q (w 0x2bc1cb80270077 0x153c10540278156 0x10ac2f1821701de 0xc422d40af889a) (w 0xdbc12181ec84a3 0x36429841ed86e6 0x9ae1af81c684ab 0xaf204bc06f012d)) (q (w 0x5dc04b42d1842a 0x71413f40978b42 0xa40fe42e18382 0x7f615a84928053) (w 0x137217ac3130add 0x98c0a643438636 0xaae1aa82aa829b 0x167a19bc337077d))) (q (q (w 0xab40be43598626 0xd7e15685a482fb 0x73410b80410419 0xf1e0d081b4877f) (w 0xb2a1fbc1690369 0x73424443fd839a 0xb4c2c382ec8873 0xd601a80de85a7)) (q (w 0x159a176c2ff05fa 0xdba01ac4e1006a 0x18c04444418292 0x124e03181848907) (w 0xa62250c22d0a79 0x49c0c044dd813a 0x14cc18141818336 0x18c0c543038602))))) (q (q (q (q (w 0x166c00a815689c3 0x49c0ab4533826a 0x96a29ec0150a6b 0x7742864545856a) (w 0xa02286c25704b6 0x31407f41dd83ba 0x26604c81808503 0x5520c0c10f0855)) (q (w 0xddc22d4549818e 0x1760e6805c8a9f 0x7240e681fd08a9 0x156e1b982d90596) (w 0x6a22b2c37704a1 0xe6400945678772 0x15be09481548027 0xdd42d085ff0729))) (q (q (w 0x6dc1c9830f064e 0x6841ae81b50232 0x166e1a8836e8b0f 0xf622cfc21d038d) (w 0x6640c14315862a 0x13de18984f687b3 0xa5a2c3c1750b0d 0xad411681f90a1a)) (q (w 0x77c0f281fc83f3 0x76c0f081fc83bf 0x7861da81a883b7 0x7f61b283330591) (w 0x6b214bc12f0ad1 0x14f40ac42c9821a 0xd9603e84248667 0x5242fb8493000d)))) (q (q (q (w 0x5140aa8157002a 0xecc20b43b58282 0x15e08e80568767 0xc4c18481190659) (w 0x6fe15081be882f 0x1732212c1670355 0x8406a449381b2 0xa9415083dc8a1b)) (q (w 0x3b428680f08543 0x9b613685388a1b 0x134a0dfc2a5037d 0x36c07d44d381ba) (w 0xc5e18b839a8a73 0x15a609e813b09bd 0xc8c15d83070525 0xf441e984ed098a))) (q (q (w 0x169614f82268527 0x16822d7c1a50b85 0xd441ca45c3855a 0x177610a84a68b9b) (w 0xb0c01a83270629 0xc560ba81b6806b 0x9f42d0830d0aa1 0xede1db84bc864f)) (q (w 0xcb40f182ab0b3d 0xcb22cfc3090626 0x12fa2fbc3090626 0x4ac2a1421d843a) (w 0xb42f88558897f 0x176e06385db02aa 0xc24004c1450011 0x17fe15883968be3)))))))) (q (q (q (q (q (q (q (w 0x1a302c1e30be5 0xd742f3460980f6 0x97428745e78b46 0x182e14f84f88a1f) (w 0xcaa306c2ab038d 0x58c0d541ed83da 0x183e1c184cc8657 0x27406c819b030d)) (q (w 0xee01d80ac8c23 0x13d2308c6110179 0x13142e744f58216 0x13d422945cf87a6) (w 0x184e22e844f0b9e 0x184c30ac26308b9 0x115a308c611089a 0xfd41f185e50aca))) (q (q (w 0x136a309c217057a 0x113407e80fb018a 0x13a4309803f0bc6 0x1c06b809881fb) (w 0x35e07e845e8133 0x46c25984e90131 0x2f4308861501ae 0x35e0cd81848133)) (q (w 0x10aa04cc0990855 0x26604c816b0c22 0x111207ec163089d 0x98c07e811b8722) (w 0x2c4229845d08be 0x37400340fd8132 0x49c0ab818b00fe 0x14cc00344db89d2)))) (q (q (q (w 0xddc26d845b0142 0x3f426dc45f09d2 0x574131811a81fb 0x3f422e845f08a6) (w 0xa6a04cc0990162 0xa413d80fd846a 0x50409680ad06e2 0x91c0cd806f025e)) (q (w 0x27404c80b101ae 0xb32014c09902ee 0xc2c22c40ad839a 0xdc412e85a10002) (w 0x5fc1828301067e 0x36420940d78662 0x88c12e85728237 0x7341a985b306e2))) (q (q (w 0xddc2b2845b08ae 0x26604c81770132 0x264096c2a90889 0x84c29640298052) (w 0x117a04cc1cb04c2 0x1fc00340298052 0x13a4050812702ae 0x61c0d980fa82ff)) (q (w 0x8d613182b88397 0x7ac0c180d70395 0x82401f844d0972 0xfd41f185e5077e) (w 0x116c10b81cd0576 0x10ac2b2837708ae 0x5e422f8195025a 0x35e05b80b302f6))))) (q (q (q (q (w 0x12e422c85690305 0x85c1df8381089a 0x115c15c83f507c6 0x4b4215856504c6) (w 0x35c22f819508ba 0xa405b80b302f6 0x2ce097845a8053 0x117a06bc45f06ee)) (q (w 0x5e622d812d86ee 0xa1c0c28149068a 0xa601480d70506 0x90406bc1e504fd) (w 0x10d20e5c37106de 0x10da0f5c4f108ca 0x10ca120c4f10a12 0xddc21f424780ea))) (q (q (w 0xd742db427b8886 0xc162aa83f48537 0x13141b384ff0571 0xcfe1e783d3093a) (w 0xe060ce83b50725 0x10721dfc16b02ad 0xe4c1cb8349053e 0x60e2e48182886b)) (q (w 0x10fe18685a10535 0xa42c183990052 0x5dc1b744658732 0xf44276841f05b2) (w 0x61225cc10d035a 0x140a278c397050e 0xa6a27fc10d042a 0xe5214dc5810b86)))) (q (q (q (w 0xac40cf809d0ac6 0x98c27f8458833f 0x85414984b68a13 0x113c0b18459021a) (w 0xa4c1c785088527 0xa4e226830908ba 0x14240d5829f0ae9 0x10d2284c26302c6)) (q (w 0x113c1318163033a 0x1194229829308ba 0x1502149c3990052 0x7c41804435821a) (w 0xc9428782bc88cb 0xf441e984ed098a 0xf460868215035a 0xcce0b8807f0665))) (q (q (w 0x1a0bfc17f0b51 0x6740bf450f8ac2 0x5ac14983990052 0xfec2fc417f8526) (w 0xfec20f4293886a 0x43422943fb8bf2 0x17e426384b6883f 0x158e0cd85628aab)) (q (w 0x18120bfc17f0831 0x11622b4c3090732 0xdac0c683070972 0x116c1a885cd0a9a) (w 0x114405e82b106f6 0x12e60bf844d00da 0x132e06184cb0bc9 0x4342b9c36b08b1)))))) (q (q (q (q (q (w 0x115c15f80ac8aeb 0x116c20381d10a7e 0x15d40d6837b079a 0x11442278445031e) (w 0x12e4058844d00da 0x13d225cc17f08aa 0x117421582630b9e 0x12e422a844d089e)) (q (w 0x131430582b889eb 0x117c1e983490a12 0x58c1c881ab099a 0x113c228818f04c6) (w 0x13d4058844508ba 0x5fc22a844d0972 0x5fc22844b988a6 0x14261bc843089eb))) (q (q (w 0x166c12e82d90435 0x13e422c45b78762 0x116c15883510b6e 0xdec05e842b0aea) (w 0x12e427a817103aa 0xf442b945b7889a 0x16dc0588445031e 0x5c422684f503aa)) (q (w 0xc2405744b98972 0xfd422c83a507c6 0xac415e850307fe 0x10ac0ea8263042e) (w 0x114405e839908ba 0x2be0bf84550972 0x11641b1820f0b55 0x131427f826d057a)))) (q (q (q (w 0xa7c15382a3093a 0x117c1bd83cf07a6 0x98c1bc81ad0946 0x2c4222845d031e) (w 0x115425c8451015e 0x116a057c17f089a 0xde422f837b0b3e 0x434085842b08b2)) (q (w 0x113422880af0202 0xc9c1d840af82fe 0x2be05784528163 0x6bc060815d02b1) (w 0xad405740bd81e2 0xdc410285a0815f 0x66c2b180ab0152 0x183a054c06f02ee))) (q (q (w 0x27405440ab8716 0xc3c10080568153 0x9f42d08551040e 0x49c2a140578762) (w 0x24e09f809282ff 0x1a100c1270b11 0x81e0508205813e 0x1322028c11d00a1)) (q (w 0x34049411d8552 0x3603f856102b2 0x24e246837908dd 0x168400f826b06e1) (w 0xacc1ca401f812e 0x5dc1ae81a5003e 0x1bc0d28026803f 0x11c200fc2b1003e))))) (q (q (q (q (w 0xcfc0d7402786ee 0x25e1cc84e480df 0x1a135c4d90a1d 0x36274800d09a6) (w 0x25c18481e30c19 0x101c0bb855a812f 0x64c12e81ad079a 0x30c05484450b96)) (q (w 0xddc2b2845b08ae 0x2a6228844f08be 0x159422b80c3076d 0x6140c3812301a6) (w 0x98c2e58445013a 0x1144227845f08ba 0x2bc22680a908aa 0x98c0b1806e8153))) (q (q (w 0x113c22a829b08ba 0x9b621f85e880df 0x1be054806f08a1 0x5c427484e704d5) (w 0x111404e85a88153 0x117c22e82630b96 0x32054c0a908aa 0x1fc304400d82e2)) (q (w 0x12d409a80dd077e 0x8541f4843484d7 0xe04183830908b2 0x1154006845d04c6) (w 0x1144057844d0152 0x1352006c2b500de 0xc2c2a9406f82ee 0x1bc22d40a98732)))) (q (q (q (w 0x2a42d083770537 0xfac02e42a388be 0xe0c1b3405d87c6 0x1741fa841b056e) (w 0x83c10f81c7046e 0x30c25682d9065e 0xddc2b28457039a 0x8de22e816304c6)) (q (w 0x11541cc845f0546 0x42c21580a9089e 0x404226810d08b2 0xc2410f85f2854f) (w 0x116421582a70bee 0x34085810d0202 0x30c1fe421f889a 0x58c1318368854f))) (q (q (w 0x117c135854e8567 0xe02135c21f08a2 0x43422884590612 0x34226821f04d6) (w 0x66c222400d856a 0x178c10b84ca843f 0x172c10f426b8856 0xddc22d806f04ba)) (q (w 0x841ce406f88be 0x159c02d833700f2 0x30c25e815103c2 0xd3422d803108ae) (w 0xf0c24e83670696 0x98c0d483cd079e 0x1134037845d02c6 0x1154227845f031a))))))) (q (q (q (q (q (q (w 0x42c151842a8043 0x404226810d08b2 0x10ac05482370042 0x404086810b08b2) (w 0x1144227845f0042 0x34226839908aa 0x340ce84508043 0x32010c2b50042)) (q (w 0xed42b8405b8336 0x117c02d84450b96 0x55202dc02102e2 0x11640f6812705be) (w 0xccc02d8101021a 0x840b8844d0732 0xe440ae84da80b7 0x1174131845f088a))) (q (q (w 0x3402d84550336 0x1144006819d0042 0x9b422d400d856a 0x103c21a402186f6) (w 0xe5c1a4830706ce 0x98c0b182b1072a 0x116418485fe80b7 0x117422a844f00b6)) (q (w 0x131429d839480b7 0x6ac26683d30692 0x98c02d8445031e 0x754010845d02c6) (w 0x3422a844d089e 0x16e0ea800c8043 0xf442f4830908b1 0x11140c7837b08b6)))) (q (q (q (w 0x92200fc171003e 0x10341f5805d0472 0x85416d8001064a 0x1112000c1cd04c6) (w 0xe5c14f82b10b1a 0x98c00084590612 0x1be22d803108ae 0x404086856908b1)) (q (w 0x7c22e837b00de 0x3422a80af089a 0x15a00fc05b0042 0x6a4078815d007e) (w 0x2b420583d5074a 0x115c15f80c304d6 0xdec22d80310a7e 0x115400f818d089e))) (q (q (w 0x113402d8575001a 0x2c422d4021815e 0x16c010817106f6 0x16942c64021801a) (w 0x422c81a5088a 0x116c018845704c6 0x116404b842a80af 0x15c080810d0216)) (q (w 0x8422e837b08b6 0x3422a844d0732 0xbb2006c05b003e 0xad4006401f8732) (w 0xd4c1b7400d88a6 0x15e28b80068043 0x115a02dc37908d1 0x60422c406f8bca))))) (q (q (q (q (w 0x2a61d280f1012f 0x1342057c13d0b21 0x6540da40b1832a 0x5c605b811e8217) (w 0x1222058c0b70161 0x119c24784cb006a 0x142410b837906f6 0x6da01ac101089a)) (q (w 0x18020c0c00d020a 0x66e13584570062 0x78c1de854b0441 0x69618483990bee) (w 0x141400180cb05a9 0xd5c18082c501be 0xe5c1c98285077a 0x7c1cc81a50366))) (q (q (w 0xd422840cb8612 0x2dc22685e308aa 0x4140da82b5001a 0x340c080b70196) (w 0x114404b819a806b 0xd415a8455089e 0x342268181016e 0xdec1bc848e806b)) (q (w 0x25c0138474812f 0x340b98034804f 0x25e0b9810a806b 0xc241c9814109e1) (w 0x32e00680350332 0xffc09783a50305 0x85c1bb82bb0902 0x1214223842f0552)))) (q (q (q (w 0x6dc01485e3056a 0xe640cb80cb032a 0xd405880970202 0x340b9800d089a) (w 0x6dc0b881b48053 0xa401a800d032a 0x117a014c00d02e6 0x41400640358aca)) (q (w 0xd601a8542812f 0x3ac10785b50775 0x55406985050182 0xd5c0a08301058a) (w 0xe4c14f8285077a 0xe64184801f072e 0x7e0da8101089a 0x6dc05b85e3006a))) (q (q (w 0xa40b78097089a 0x178c00f84e7001a 0x5bc04b81b7016e 0x47c226800d0052) (w 0x25c0db81b5016e 0x7e006802902de 0x49c2b082070309 0x7c04bc195006b)) (q (w 0x36006802902de 0x115422b800108b9 0x72c1ca401f88b2 0x2e2058c35d0053) (w 0x3060db81b50232 0x122a065c3f50a75 0x180422840df86f6 0xe4c1c0835701d7)))))) (q (q (q (q (q (w 0xfe42768323060e 0x342198271057a 0x117415a80b08217 0x116408082150216) (w 0x2c600680c1036a 0x73416d80e90595 0xc422b806f003e 0xdec1f1840708b6)) (q (w 0x116410a82bd07ea 0x7e22a845d08a2 0x39c0b481a10161 0x1be16d821a8063) (w 0x7d401c83a7017d 0x82c01280e301a2 0x3c4077804b0092 0xfd41d283a907c6))) (q (q (w 0x117413882bd07fe 0x10ac10b811f0b0e 0x6d405a81010bc6 0x68c0518169036e) (w 0x39c00684330062 0x5b428d402588a6 0xd601a806c8063 0xe622182650909)) (q (w 0x1b201ac1690069 0x11f201ac035032a 0xd4229404980b6 0xbdc14e4025804a) (w 0xf0403185bb006b 0x942be404b8116 0x39c25f8025834e 0xc2417640a382d2)))) (q (q (q (w 0x642ef40b18626 0x77412d401987be 0x85422c40b584ae 0x11440518600817f) (w 0x5a401280e702fe 0x28e03d8524804b 0x123424880010911 0xde4244400186f2)) (q (w 0x8542f240c188da 0x38e2f0831081a3 0x3a621e826508fd 0x176a077c2b50941) (w 0xa2c0c3410b863a 0x5c60b4856c82df 0x11b20bfc1cd08ad 0x103c2554181839a))) (q (q (w 0x98c23541838bf6 0x9411f844c832f 0x113408a81b88337 0x69613184848347) (w 0xfda012c0250899 0x65c23941a78342 0x6a60228538832f 0x2141a282430169)) (q (w 0x2d611885b9026e 0xb4209bc41f01d9 0x33428a41dd898a 0xe6c18d804b03c3) (w 0xc0a025c06d02f2 0x2840f880dd01c6 0x21428940e3858a 0x38c00341798266))))) (q (q (q (q (w 0x8fc025817901c7 0x5e405a805682f3 0x6442bb41798096 0xa7c228843308a6) (w 0x7c428582950136 0x66c11680b5000e 0x12e0bc804b004e 0x1ee03d80cd07c1)) (q (w 0x26e11f804b01c6 0x2d61c283830945 0xe6c18d807b00ad 0x9c02bc04b0136) (w 0x26e11681d680f7 0x60c1c483870945 0x2d61bc80b508da 0x20c000c00108a9))) (q (q (w 0xcc400040e388ea 0x2d423a80e30136 0x1134024810d0662 0x15c025807b0336) (w 0x602b8093047e 0x974131857b08a9 0x6025807b0002 0x1261eb81670865)) (q (w 0x2025c0cd02b1 0x81405080018402 0x20c00f40018002 0xf5c0ae804b0092) (w 0x66c226800108a6 0x20c219400188ae 0x7c00c8258803f 0x974131827108aa)))) (q (q (q (w 0x73412440018002 0x7e1fa83eb0033 0x1472000c00108b1 0x12e18d804981b6) (w 0x6a2000c23f0001 0x422e40578636 0x1ee0a085d28003 0x24e21c83790301)) (q (w 0xc2417e828b044d 0x1ac1a3409b8626 0x155c000406980d2 0x12dc08683b880d7) (w 0x3361238454816b 0x1182029c03d00a5 0x73c25d40e38482 0xc2418981e282b3))) (q (q (w 0x606224847882f3 0x6ac080818d063d 0xafc1824183835e 0x6a618485f28323) (w 0x113a0e7c00f0501 0x4406740cd819a 0x9a413783dc8023 0x7b626382bc83c7)) (q (w 0x7d600283c103ad 0x2f61ea83a50179 0x7b625b821503d9 0x4961a783b30249) (w 0x1220c9c1930591 0xfac1254049858a 0x4ce09984e08403 0x14a20e7c1cf0115))))))))) (q (q (q (q (q (q (q (q (w 0xdac22e420586ba 0x86e0f2836e8417 0xdb2071c1eb01c5 0x14dc1b841fb83f6) (w 0x4f41a2421f86ba 0x5742aa42278292 0x8de0a184408463 0x3e2010c1750041)) (q (w 0x60a008c0fb0022 0xd0a07cc0d90636 0x87a07dc30d03de 0x3ee06c80fb0b42) (w 0x60e0ce85310725 0xd1210fc5a106e9 0xd5c2c485070512 0x341cd412f825e))) (q (q (w 0x9060f784dc8473 0x9240de82250ad5 0xfd41f183eb00ba 0x48202ec1cd057a) (w 0xb601680ff008a 0x10d2076c10d01d9 0x1372090c2c90746 0x7404a41bd8562)) (q (w 0x2560e08158803b 0x87a0acc4950575 0x5dc2c1835d061a 0x102c21181fc8383) (w 0x87e18d85ea83fb 0x2e2112c41f08b1 0x5a404b419f833e 0x3d416282fe812f)))) (q (q (q (w 0x69c0a081550a92 0xe4c1cc83570012 0x90e141834081eb 0x56207ac1a101e9) (w 0x4041838159895e 0x68426f81a70226 0x55403d829f01ea 0x68426f845902d2)) (q (w 0xe3401d424782d2 0x2e4031805f0296 0x1c09480a302ae 0xe541ab80488077) (w 0x23c05c40498732 0x1241c6814b014e 0xa7c0ac404982ae 0x31c080804900f6))) (q (q (w 0x91c06284df0076 0x5c40b481a70226 0x17e07a81a1060e 0x11bc024812b01bd) (w 0x314063803b00be 0x69c26f8113048e 0x3d40d0817102d2 0x4ac1df403b812e)) (q (w 0x17e063828c8093 0x55c095803b004d 0x10c2031c169012e 0x23e0d2848d00de) (w 0x11bc216819700dd 0xad4060808f06f2 0x40404b803b08ba 0x35a037c113022a))))) (q (q (q (q (w 0x8415a822b0122 0x25c013852f0b4e 0x94c04880288043 0x1bc010803106ba) (w 0x8603181690366 0x5a401081050369 0x71410180fc8043 0x3dc01783010622)) (q (w 0x1c02f802b0076 0x15bc03184b30106 0x31c1cc810b022a 0x5a401085490256) (w 0xbcc1c980268053 0x22c0e7801705ae 0x5042b781b1012e 0x18c01485490256))) (q (q (w 0x8406383990216 0x1ba00bc2b502d2 0x6dc0a481b10bea 0x5a400b81a30376) (w 0x93200bc02501ce 0x1ea010c26500ea 0x960cc83d902de 0x9e09980670069)) (q (w 0x4d40ab81430b61 0xc6c16781e08053 0x9c0ad802900d2 0x12da013c135000a) (w 0xd6c30140298abe 0x49c0aa402b8386 0xc61f58584805f 0xd1200bc0170335)))) (q (q (q (w 0x28a01ac3550456 0xd84035403b82d6 0x18e0b685e680bf 0x492033c08503e9) (w 0x2340a7823b00b2 0x99c03a816509e6 0x106c1f883c90756 0x974100405987d6)) (q (w 0x1044125406f879a 0x216131841c8107 0x8d2045c4fb089d 0x23622981ab098e) (w 0x23e2038093058d 0x129a045c08b08b9 0x177423c409182ce 0x24e23b847b086e))) (q (q (w 0x17b204bc1650bb9 0x17429640a38272 0x2e61bd8450814f 0x31611b81d105d1) (w 0x93a063c13b0981 0xb1c20483ef019a 0xfec24340d7839a 0x5dc29f82bf01ae)) (q (w 0x31c22a822302da 0xec416c81df05c6 0x10ea06bc0eb0852 0x64125846300ea) (w 0x168c063822307da 0x11540e5829f01d6 0x148413e827703ca 0x155c14f80d704ba)))))) (q (q (q (q (q (w 0xc1c1de80eb06a2 0x2200cc0eb0bd2 0xec2004c019071e 0xef4004859b03ca) (w 0xec2004c06d01d6 0x31c0e54019818e 0xd4415a80190b42 0x3ac0048283055a)) (q (w 0x1d609d81ca8033 0x3ac15a8283068a 0x23c2eb40c78012 0x5dc1b782d9011f) (w 0x115414f825d018e 0x30412182bf056a 0x2414180eb0a4e 0xe404740c78032))) (q (q (w 0xdc41b6817705b2 0x149c15f80c1018e 0xad422a829f0486 0xa0c228837901d6) (w 0x3ac1a980190012 0x660f982088013 0x8dc0f283090189 0x1b42e6854d040a)) (q (w 0x922004c00901d6 0x7c168408f82fe 0xb606d802c803f 0xae415e82130541) (w 0x10cc0b3845c8183 0x98c0778454818b 0x43c26540c784ba 0x51421340418082)))) (q (q (q (w 0x1415a85bc81af 0xf0c19c824a81bf 0x50c1d840f587d6 0xc6427540f78b9a) (w 0x42e0ca85d481fb 0x8b411081f70a55 0x5342ae410f83b6 0x49606482d2822b)) (q (w 0x87a094c2630b25 0x126a012c0d9004a 0x6a2007c015001e 0x14dc2a4413382f2) (w 0x116a093c0d9024e 0x14fc22d40fd81fa 0x50e267845a8273 0x15f2085c0d90215))) (q (q (w 0x174401282c5050e 0x95408581990a0e 0x13bc14380d6804b 0x5361f3820c8217) (w 0x1c203ac35d00e9 0x52a030c24500c2 0xc54052806102ea 0x6641ae8075030a)) (q (w 0xbc429840618b02 0x14b2038c5070802 0x113a03ac1cd042e 0x17c40da40a5802e) (w 0x3d41fa414b8232 0x59405f84a9057a 0x4bc22d843308ba 0x1840528109019a))))) (q (q (q (q (w 0x6640a5801708aa 0x3d406585068297 0x52c0cf40cb8692 0x1174065841c81eb) (w 0x5740528455019a 0x141c14f812f08b6 0x18400b8109028a 0x1860cc80f5036e)) (q (w 0x29603080250471 0x2dc2fe8025023d 0x1840cc8173036e 0x125c012c0a50626) (w 0x296139851a80c3 0x116a020c2190081 0xc3405240cb81be 0x2960ba8583004a))) (q (q (w 0x37e1bd8451025a 0x116a052c0a50011 0x1841a540df81be 0x594254845701d6) (w 0x10cc05f809704e2 0x113c22d845908ba 0x79c22e4061802e 0x37c05b806081d7)) (q (w 0x116a030c5e30232 0x4ac22d40df845a 0x466098845a81eb 0x116a08fc35308b5) (w 0xd1422d412b86ae 0x4c6161845a825f 0x116a0a5c33d08b5 0x8cc22d414f86a2)))) (q (q (q (w 0x4d609a845a82ab 0xb120abc50b08b5 0x153422d41598662 0x5962a3845a82b7) (w 0x116a0b4c2ab08b5 0xcc41af416f8b5a 0x8e011845a82e3 0x116a0b9c5d908b5)) (q (w 0x14cc22d40ef81de 0x5de2f4845a82eb 0x116a0c2c5b308b5 0x7e422d41958aa2) (w 0x66614b845a832f 0x116a0cdc3310605 0x74422d419f8b9a 0x2be057845a8343))) (q (q (w 0x116a034c06908b5 0x90c22d41a3844e 0x69e198827a834b 0x116a013c02708b5) (w 0xcc22d4035806a 0x6a62d7845a8067 0x116a063c0c708b5 0x3dc22d40a38146)) (q (w 0x6ae28b845a81ef 0x116a0d8c51f08b5 0x171422d410f821e 0x126024845a8367) (w 0x11ba030c33100c1 0xca428c41818302 0x1a40328196836f 0x6dc0e340658286))))))) (q (q (q (q (q (q (w 0x4c417a830902d2 0x53c2cb84c280d3 0x3520a1c309032a 0xa7c2fc40d581ca) (w 0x48e09184d6836f 0xae422f85a5095d 0x4a61318129057a 0xbe0b6853d005d)) (q (w 0x4ca0a4c149025d 0x6bc1958101031a 0xcd41ed416382c6 0x7e10a82db003e) (w 0x9620b6c21d0659 0x60a0ddc2b504ba 0xad41cd82f905de 0x2ea0c1c0b9025a))) (q (q (w 0x178c029805500c2 0x562029c03d007e 0x126c003821f0192 0x71c11484fc80ab) (w 0x25400d805280c3 0x5c403085e305ba 0xfc1178055089a 0x4b405c8183037a)) (q (w 0x60c1178007056a 0x62a00dc2b50172 0x81c2ac822f05f2 0xad405c8579000e) (w 0x48c09b40558036 0x116422b80c302a6 0xaec1ff83a50792 0xa6414f8053041e)))) (q (q (q (w 0x104c06982f9037a 0x113c040800b00e6 0x154043800f089a 0x5c418c83130036) (w 0x17ba030c12d056a 0x274144805303fe 0xfc05d805080a7 0x14c038803d0bc6)) (q (w 0xc4c0b88061013a 0x21c002812d056a 0x3c22680810016 0x11442bc801b00aa) (w 0x16740cd400586f6 0x2e406e80a10afe 0x4b415a800503e2 0x74c06f825a800b))) (q (q (w 0x1a4225400b856a 0x1d2007c3990612 0x10ac128845700ba 0x115422e82630172) (w 0x85c215401b856a 0xaf200dc0090036 0x74c07e403d84ca 0xe6a005c00b002a)) (q (w 0xad40d84027804e 0x14618e8124807f 0xb2029c2b5021d 0x50c007402d8636) (w 0x22c046845c801f 0x117c0c9844480ab 0x45c1ac405d88a6 0x1c606d846480c3))))) (q (q (q (q (w 0x4ba046c2b10351 0x32a04ec1450276 0x44c0dc407d80fa 0x131401e40bb816e) (w 0xe0c27940c9841e 0xe41ae81088197 0x10141fd40fd856a 0xb9417180e902b2)) (q (w 0xb641cc8285077a 0x3f4102829f06da 0x97415a81090072 0x3a4141809c81d3) (w 0xe407e8371040a 0xe615a810904ba 0xe601c837f034d 0x3a615a80090211))) (q (q (w 0x47c14784ef06e1 0x97407480fd830a 0xe601c82b50212 0xe601c82650831) (w 0xfd2074c10b0a69 0xc629180850062 0x12a40c6858b017d 0xa7c0418335022a)) (q (w 0x117c01c82b50062 0x1174018c16706ee 0x1142041c01708a6 0x117c041807301d2) (w 0x20e20c837706f6 0x2e4012803108a5 0x3341bb845f08ba 0xc615a808308aa)))) (q (q (q (w 0xf4a041c20f07e5 0xc240b183f30192 0xf5421240c98732 0xf601e818d07fe) (w 0x6a007c117001d 0xc240b483f3043a 0x24422b40e98732 0x59c0748459017e)) (q (w 0xc422e82510072 0x212048c01708a6 0x2ac2bb8085870a 0x117c02d80e982ce) (w 0x117400b80390122 0x83c01e405b8832 0x116418483f309e2 0x117c12884570bba))) (q (q (w 0x4d41cc816701d2 0xc401c805b08a6 0xf620c845d002e 0x2fc296405b889e) (w 0x117c064825102fe 0xe40f5845d01d2 0xad406684550062 0x10aa048c05b007a)) (q (w 0x1d410780bf082e 0x5fc22984570a5a 0xe4048806d04a2 0xc415a80cd08aa) (w 0x32c15c403d807a 0xfac02c83f50836 0x1174128817f0042 0xad422a80310072)))))) (q (q (q (q (q (w 0x10cc02d803d02f6 0x72a01cc0090063 0x16041ae828709de 0x4b401c8031056a) (w 0x47c05180068073 0xbe004802f0356 0xa3c13f84ef0435 0x47c07e8185047a)) (q (w 0x2401c8031056a 0x9422f40318062 0x185420c403986ee 0x16e09380b8807b) (w 0x4a416c806108b1 0x127426282b305a2 0x113c07c83cf07a6 0x124c222805b0116))) (q (q (w 0x106422e84530172 0x3401e837708be 0x3ec22f403d8062 0x3401e800906ee) (w 0xf340b1403d8062 0x186186850080b7 0x2e410f82910235 0xf40ac8031001a)) (q (w 0x1d605d801a807b 0xc4006803d0062 0xe615a803d0072 0x2bc09581a50729) (w 0x45c009403d8072 0x12c0aa800700a2 0x3401c813102ca 0x4e004801b0062)))) (q (q (q (w 0xe6418481170895 0x7a403781ac8097 0x71c027804d031a 0xc340808037072a) (w 0x36c111828f0506 0x7c4038804500ae 0x1cc01a812f03b2 0x3d409584b3000e)) (q (w 0xe640b5803b0092 0xc40068039056a 0x6c229804b05ce 0xad422a8031001a) (w 0x3a01bc06d0026 0x3e018800d0072 0x1c0aa8119025d 0x3401c812b005a))) (q (q (w 0x1502016c0cf0062 0x128c1fc818109da 0x5400e825d0572 0xbcc00880ff0202) (w 0x4bc0d9813f060e 0xa0c1de81a3013a 0xf40958399053e 0xc4006802d008e)) (q (w 0xdc00d800f08a6 0x23a00ac0130072 0x6b412e83cd07d6 0x88c2e38101003a) (w 0x51c00880ff038e 0xbcc01a812f031a 0x18406b807b072a 0xc400683990a02))))) (q (q (q (q (w 0xc01e80390256 0xad422a8453002a 0xdc007802d008e 0x6c018800d0026) (w 0xe0368039011a 0x9f42d0830d0329 0xe0048002801f 0x954209828f025d)) (q (w 0x3406c80390166 0xe00180118062 0xc01880750019 0xf2c16040038022) (w 0x46001823e801b 0xc5a009c0030aad 0xa9415d40158006 0x78c060401b8422))) (q (q (w 0x113200dc01b0742 0xc1cd40118022 0x54226401d8632 0x13e40a580b0802b) (w 0xc242ca82ea805b 0xb414a40318006 0x17dc0b683bd03ee 0xc240b4831302f2)) (q (w 0x14c018402d8006 0xa7c019403581be 0xce16885f904ba 0x6ba01bc07f0091) (w 0x7ea01cc15f0222 0xc06f814f02de 0xf609881728077 0x8542fc81cd0031)))) (q (q (q (w 0x5ca00cc26104be 0x29a022c0330322 0x11422a817f04c6 0x11e004845c808b) (w 0x94422b82db0089 0x30c02380bf08b2 0x8fc226825108ae 0xc2ab80030172)) (q (w 0x11e001857e808b 0x75a024c00309f9 0xc288404b8006 0x13e001805e809b) (w 0x252000c0030001 0xc03540518006 0x15e001806680a7 0x9a02fc0030481))) (q (q (w 0x39c01140038006 0x9e07380568047 0x113a016c0e70059 0x18600b8057808a) (w 0xb6c1b481dd0841 0x98c04185be80cf 0x37c10e803080d7 0xc61848169006a)) (q (w 0xb340e480730a89 0x30c1e1840702a2 0x58c263806a806b 0x1be086832080d7) (w 0xc1c26281b702b5 0x1c6164812107a6 0x1ce14f83070525 0x1c40c6819f02ee)))))))) (q (q (q (q (q (q (w 0x114a038c45308b2 0x31c2e0407580c2 0x85422e800105b6 0xca000c45708b2) (w 0x752019c3d3098a 0x944086800100e2 0x15c03a845108b2 0x603080110172)) (q (w 0x94202bc0bd0299 0xb6403740758172 0x2e4046806c80df 0x5600a800080f7) (w 0x13c06385a50945 0x2e4036802d0202 0x114227845d0002 0x114c03d8445031e))) (q (q (w 0x1d400a806108a2 0x260bd80018012 0x200ac0b30001 0x374000402d833a) (w 0x13e0508000808b 0x2030c09f0001 0x624000406d830e 0x11e023800080eb)) (q (w 0x203dc00906f9 0x5f400040238046 0x20e2c0800080ff 0x2046c5830001) (w 0x134000408f89de 0x246004850c809b 0x204ac1850001 0xf64000409d8332)))) (q (q (q (w 0x2860e08000813f 0x202cc00900b1 0x6ac00040a389ae 0x960128000814f) (w 0x352057c1750001 0x17c00040098012 0x6001800080bf 0x1174045826300cd)) (q (w 0xb42001c45908ae 0x4ec0da40198032 0x5540a44067827a 0x3841cf80908163) (w 0xcec20382cc8123 0x30c25b8029079a 0x3941cf80088053 0x23e04783c68013))) (q (q (w 0x28c252805b08a5 0x181c06981410962 0x117c105802d09ee 0x163a02dc3770022) (w 0x11740a085fb060e 0x28e22c80a50146 0x234050830700dd 0x2d41d6808b0866)) (q (w 0xf3420680a308a6 0x4406180f1094a 0x1cc041406f88b2 0x114c014808b011a) (w 0x1422a802502fe 0x16c22c845f00de 0x5641bb84570022 0x23c099822480b7))))) (q (q (q (q (w 0x16c080845f005a 0x16e22783770022 0x4040698067013d 0xc92033c0f101e6) (w 0x5741e38101042a 0x1172037c2db03fa 0xe94206806f014a 0x26c0338459094a)) (q (w 0x16c0ac8025000a 0x4422b80c3025a 0x3b404882c8804b 0x115201cc10d0072) (w 0x1fc0e380d100a2 0x6341f2802b0866 0x138c1dd808b02c2 0x43406180f1016a))) (q (q (w 0xf12015c01108a6 0x43407680390012 0xf9426280188013 0x2fc00483bb0033) (w 0x11540bf802902be 0x116401580050086 0x184027809b000e 0x115c061802508a6)) (q (w 0x4b402d81590022 0xb42004c01d089e 0x1140cd402584ba 0xe3c036402983e2) (w 0x114023804f0052 0x7e131801e8053 0xffc0e481bb05a1 0x1c04380bd00ae)))) (q (q (q (w 0x114c0868027000a 0x7c22e4005802e 0xa4002845500c6 0x7422b80110012) (w 0x4c09680bf08b2 0x40c083801a800b 0xbec03a400987ea 0x7e132852c8037)) (q (w 0x9e00280710021 0x254179828900e9 0x3dc0168393002a 0x127a00ac139029e) (w 0xec00a802705c2 0x6a00ac0050342 0x2242ac80650162 0x37c0ab8197009a))) (q (q (w 0x94077401b800a 0x12dc1e984c5000a 0x4400d800b0126 0x1422c801501c6) (w 0x120c06f804a8037 0x6e00d8005007a 0xebc160803508ad 0x4406f844f00f6)) (q (w 0x24c25b83cd000a 0x1422c801b0016 0x4400a80e306fe 0x24c0f684588017) (w 0x4c404e401b81c6 0x4400581090036 0xc2005c015000a 0x6e002803d000a)))))) (q (q (q (q (q (w 0x96189800500d1 0x5fc22e80590041 0x941bf8433089e 0x14005801b08aa) (w 0x574057400b802a 0x7b200dc0530126 0x1164062801101d6 0x4c00e80050036)) (q (w 0x12da005c0150016 0x4422980158066 0x113a00dc00508b2 0x114c010c43302c2) (w 0xf0c004401b8036 0x6a004c41502a2 0x30c004401b8026 0x10cc227845708be))) (q (q (w 0x6c06680210022 0x2600e800b08a6 0x2e00280150021 0x2c00ac01308b1) (w 0x9940f680148017 0x2c22a40158022 0x8a005c433002a 0x14229800b02ba)) (q (w 0x26004801d0022 0x1172005c0430019 0x36184844f00d6 0x5600280df0129) (w 0x10cc22b809708b9 0x540098459003a 0x6e0048017089e 0x10cc0bf80bf003d)))) (q (q (q (w 0x6c06684550026 0x2600e8009002e 0x3c00480050535 0xb32007c009000a) (w 0x47200dc05d0932 0x117c222805d017e 0x7e007801108b2 0x8c200cc0190811)) (q (w 0xb642018373037e 0x6405682a70582 0x114c22f84570132 0x5422a8011000a) (w 0x2b2007c01d001e 0x43400c84cb0016 0x1dc03c8453017e 0x44002800f08ae))) (q (q (w 0x2e00a8455003a 0x1162007c2af00bd 0x7c00785a10016 0xba005c44f0012) (w 0x4c005401f800a 0xd9401f400b803e 0x1406f804d0012 0x15140e4801a803f)) (q (w 0x5cc00382bf0102 0x9e40f7800f0092 0x13422b801f04ea 0x1406f845900fa) (w 0x3e00e80110012 0x74007800308a9 0x152001c44f0016 0x98c22f80ab010a))))) (q (q (q (w 0x114c045845d001a 0xc2cc84550626 0xdc00340038016 0x1400180a70002) (w 0x6416540018012 0x11640bf80c305b6 0x44227845708ba 0xe0008017003a)) (q (w 0x405b810509a1 0x10422c400b8012 0x1154227842b08ae 0x400b8013002a) (w 0x36008800b003a 0x724054840b0599 0x30c15f80810a8a 0x13422b8173000e))) (q (w 0x1422780df00fa 0x4400585e30012 0x60008017003a 0x422a800d0005) (w 0x26 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2569631 : (runProg 5 (evenMask 217) (s2569631,get4 s2569631 0) p2569631).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h39 h55 h59 h61 h79 h86 h90 h95 h97 h103 h109 h112 h117 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u48 := (R (R (R Z3972 u15 15) u79 79) u112 112)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have good : Claims4 f s2569631 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u98 Z1943 98),Z3769,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z547,(R Z2275 u112 112),Z4121,Z547⟩,⟨Z1182,(R (R u117 Z2750 117) u125 125),Z1182,Z1182⟩,⟨(R Z1494 u95 95),(R u61 Z3182 61),(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z2059 u103 103) u112 112),Z3863,(R u1 Z206 1)⟩,⟨(R u109 Z664 109),(R u48 Z2341 48),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R Z1234 u84 84) u86 86),(R (R Z2881 u55 55) u64 64),(R (R Z1234 u84 84) u86 86),(R (R Z1234 u84 84) u86 86)⟩,⟨(R u90 Z1539 90),Z3328,(R u90 Z1539 90),(R u90 Z1539 90)⟩⟩,⟨⟨(R u39 Z310 39),(R u98 Z2154 98),Z3938,(R u39 Z310 39)⟩,⟨Z917,(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z917,Z917⟩,⟨(R u90 (R u82 Z1323 82) 90),(R (R Z2959 u123 123) u125 125),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨(R u98 Z1735 98),Z3561,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R u65 Z437 65),(R u48 Z2228 48),Z4035,(R u65 Z437 65)⟩,⟨(R u18 Z1081 18),Z2679,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z1400,Z3071,Z1400,Z1400⟩,⟨(R u98 Z1836 98),Z3670,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3791,(R u1 Z99 1)⟩,⟨(R Z559 u79 79),(R u109 Z2309 109),Z4157,(R Z559 u79 79)⟩,⟨Z1189,(R u117 Z2781 117),Z1189,Z1189⟩,⟨(R Z1498 u125 125),(R u61 Z3186 61),(R Z1498 u125 125),(R Z1498 u125 125)⟩⟩,⟨⟨(R u65 Z227 65),(R u109 Z2091 109),Z3881,(R u65 Z227 65)⟩,⟨Z718,(R u48 Z2345 48),Z718,Z718⟩,⟨(R u90 Z1264 90),(R Z2906 u128 128),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R (R Z1628 u31 31) u64 64),Z3399,(R (R Z1628 u31 31) u64 64),(R (R Z1628 u31 31) u64 64)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z2191 u47 47) u59 59),Z3957,(R Z377 u16 16)⟩,⟨Z962,(R (R Z2616 u55 55) u59 59),Z962,Z962⟩,⟨(R u90 (R u82 Z1332 82) 90),Z2965,(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨Z1746,Z3579,Z1746,Z1746⟩⟩,⟨⟨(R u65 Z449 65),(R u48 Z2236 48),Z4050,(R u65 Z449 65)⟩,⟨Z1135,(R (R Z2696 u84 84) u114 114),Z1135,Z1135⟩,⟨(R u90 Z1421 90),(R (R Z3096 u59 59) u64 64),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z1850,Z3706,Z1850,Z1850⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u48 (R u39 Z2013 39) 48),Z3829,(R u65 Z126 65)⟩,⟨Z598,(R u109 Z2317 109),Z4167,Z598⟩,⟨Z1200,(R (R Z2805 u86 86) u114 114),Z1200,Z1200⟩,⟨Z1504,(R (R Z3224 u125 125) u128 128),Z1504,Z1504⟩⟩,⟨⟨(R u65 Z237 65),Z2106,Z3917,(R u65 Z237 65)⟩,⟨Z814,(R u109 Z2365 109),Z814,Z814⟩,⟨(R u90 Z1271 90),Z2912,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z1643,Z3496,Z1643,Z1643⟩⟩,⟨⟨Z400,Z2197,(R (R Z3965 u15 15) u79 79),Z400⟩,⟨(R u18 Z973 18),(R Z2641 u123 123),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R (R Z1366 u31 31) u59 59),Z2992,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩,⟨Z1782,Z3617,Z1782,Z1782⟩⟩,⟨⟨(R Z507 u66 66),(R u48 Z2242 48),Z4062,(R Z507 u66 66)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u117 Z2730 117),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨Z1430,(R (R Z3120 u123 123) u128 128),Z1430,Z1430⟩,⟨(R u117 (R u109 Z1898 109) 117),Z3724,(R u117 (R u109 Z1898 109) 117),(R u117 (R u109 Z1898 109) 117)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u39 Z2021 39),Z3854,(R u65 Z130 65)⟩,⟨Z652,(R (R u109 Z2326 109) u125 125),Z652,Z652⟩,⟨Z1228,(R u127 (R u117 Z2843 117) 127),Z1228,Z1228⟩,⟨Z1530,(R u127 Z3260 127),Z1530,Z1530⟩⟩,⟨⟨(R Z272 u2 2),(R u34 Z2122 34),Z3929,(R Z272 u2 2)⟩,⟨(R (R Z825 u79 79) u112 112),(R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64),(R (R Z825 u79 79) u112 112),(R (R Z825 u79 79) u112 112)⟩,⟨Z1280,Z2922,Z1280,Z1280⟩,⟨(R (R Z1656 u95 95) u128 128),Z3540,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩⟩,⟨⟨(R u1 Z414 1),(R Z2221 u123 123),(R (R Z3977 u15 15) u79 79),(R u1 Z414 1)⟩,⟨(R u117 Z1064 117),Z2647,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u90 Z3001 90),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R (R Z1798 u97 97) u103 103),Z3632,(R (R Z1798 u97 97) u103 103),(R (R Z1798 u97 97) u103 103)⟩⟩,⟨⟨Z532,Z2258,Z4075,Z532⟩,⟨(R Z1177 u95 95),(R u117 Z2742 117),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z1439,(R u63 (R u61 Z3128 61) 63),Z1439,Z1439⟩,⟨(R u98 Z1936 98),Z3761,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1948 98),Z3773,(R u65 Z24 65)⟩,⟨Z548,(R u109 Z2303 109),Z4122,Z548⟩,⟨Z1184,(R (R u117 Z2751 117) u125 125),Z1184,Z1184⟩,⟨(R (R Z1495 u95 95) u125 125),(R u61 Z3183 61),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u1 Z207 1),Z2064,Z3864,(R u1 Z207 1)⟩,⟨Z671,(R u48 Z2342 48),Z671,Z671⟩,⟨Z1235,(R (R Z2883 u55 55) u64 64),Z1235,Z1235⟩,⟨Z1542,Z3335,Z1542,Z1542⟩⟩,⟨⟨(R u39 Z316 39),(R u98 Z2157 98),Z3939,(R u39 Z316 39)⟩,⟨Z935,(R u117 Z2525 117),Z935,Z935⟩,⟨(R u90 (R u82 Z1325 82) 90),(R (R Z2960 u123 123) u125 125),(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨(R u98 Z1736 98),Z3572,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R u65 Z443 65),(R u48 Z2229 48),Z4044,(R u65 Z443 65)⟩,⟨(R u18 Z1082 18),Z2681,(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z1401,(R (R Z3092 u59 59) u64 64),Z1401,Z1401⟩,⟨(R u98 Z1837 98),Z3680,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3792,(R u65 Z116 65)⟩,⟨(R Z560 u79 79),(R u109 Z2311 109),Z4162,(R Z560 u79 79)⟩,⟨Z1190,(R u117 Z2782 117),Z1190,Z1190⟩,⟨(R (R Z1499 u95 95) u125 125),(R u61 Z3187 61),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z231 65),(R u109 Z2096 109),(R (R Z3897 u15 15) u79 79),(R u65 Z231 65)⟩,⟨Z720,(R u109 Z2361 109),Z720,Z720⟩,⟨(R u90 Z1265 90),(R Z2907 u128 128),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),Z3439,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z2193 u47 47) u59 59),Z3960,(R Z378 u16 16)⟩,⟨(R (R Z964 u81 81) u84 84),(R (R Z2619 u55 55) u59 59),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u90 Z1337 90),Z2966,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u39 Z1751 39),Z3613,(R u39 Z1751 39),(R u39 Z1751 39)⟩⟩,⟨⟨(R u65 Z450 65),Z2239,Z4054,(R u65 Z450 65)⟩,⟨(R Z1150 u31 31),(R (R Z2697 u84 84) u114 114),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨(R u90 Z1423 90),Z3111,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z1852,Z3716,Z1852,Z1852⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u48 (R u39 Z2016 39) 48),Z3831,(R u65 Z127 65)⟩,⟨Z612,(R u109 Z2320 109),Z612,Z612⟩,⟨Z1216,(R u127 (R u117 Z2834 117) 127),Z1216,Z1216⟩,⟨Z1516,(R (R Z3225 u125 125) u128 128),Z1516,Z1516⟩⟩,⟨⟨(R u65 Z238 65),(R u109 Z2109 109),(R (R Z3919 u15 15) u79 79),(R u65 Z238 65)⟩,⟨Z815,Z2375,Z815,Z815⟩,⟨Z1273,(R u61 Z2917 61),Z1273,Z1273⟩,⟨Z1646,Z3517,Z1646,Z1646⟩⟩,⟨⟨Z401,Z2203,(R (R Z3966 u15 15) u79 79),Z401⟩,⟨Z1023,(R Z2642 u123 123),Z1023,Z1023⟩,⟨(R (R Z1367 u31 31) u59 59),(R u90 Z2995 90),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,⟨Z1792,Z3618,Z1792,Z1792⟩⟩,⟨⟨Z512,Z2252,Z4063,Z512⟩,⟨(R (R Z1155 u31 31) u55 55),(R u117 Z2733 117),(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩,⟨(R u90 Z1432 90),(R (R Z3122 u123 123) u128 128),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u34 Z1910 34),Z3756,(R u34 Z1910 34),(R u34 Z1910 34)⟩⟩⟩,⟨⟨⟨Z174,(R u48 Z2031 48),Z3858,Z174⟩,⟨(R u109 Z653 109),(R (R u109 Z2327 109) u125 125),(R u109 Z653 109),(R u109 Z653 109)⟩,⟨(R (R Z1229 u84 84) u86 86),(R u127 (R u117 Z2847 117) 127),(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨(R u90 Z1532 90),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u90 Z1532 90),(R u90 Z1532 90)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u34 Z2137 34),Z3934,(R (R Z296 u66 66) u86 86)⟩,⟨(R (R Z826 u79 79) u112 112),(R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64),(R (R Z826 u79 79) u112 112),(R (R Z826 u79 79) u112 112)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R u61 Z2930 61),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R (R Z1657 u95 95) u128 128),Z3542,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩⟩,⟨⟨(R u1 Z420 1),(R Z2222 u123 123),(R (R Z3978 u15 15) u79 79),(R u1 Z420 1)⟩,⟨(R u117 Z1065 117),Z2652,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3003,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u98 Z1826 98),Z3639,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨Z541,Z2265,Z4077,Z541⟩,⟨(R Z1179 u95 95),(R u117 Z2745 117),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z1447,(R u63 (R u61 Z3137 61) 63),Z1447,Z1447⟩,⟨(R u98 Z1937 98),Z3762,(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1949 98),Z3774,(R u65 Z25 65)⟩,⟨Z554,(R u109 Z2304 109),Z4123,Z554⟩,⟨Z1186,(R (R u117 Z2752 117) u125 125),Z1186,Z1186⟩,⟨(R (R Z1496 u95 95) u125 125),(R u61 Z3184 61),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u1 Z213 1),Z2068,Z3866,(R u1 Z213 1)⟩,⟨Z701,(R u48 Z2343 48),Z701,Z701⟩,⟨(R (R Z1260 u17 17) u26 26),(R (R Z2884 u55 55) u64 64),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨(R u90 Z1545 90),Z3339,(R u90 Z1545 90),(R u90 Z1545 90)⟩⟩,⟨⟨Z329,(R u98 Z2161 98),(R (R Z3940 u15 15) u79 79),Z329⟩,⟨Z960,(R (R (R Z2538 u81 81) u97 97) u114 114),Z960,Z960⟩,⟨(R u90 (R u82 Z1329 82) 90),(R (R Z2961 u123 123) u125 125),(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨(R u98 Z1739 98),Z3575,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R u65 Z446 65),(R u48 Z2230 48),Z4048,(R u65 Z446 65)⟩,⟨(R u18 Z1083 18),Z2690,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z1404,(R (R Z3093 u59 59) u64 64),Z1404,Z1404⟩,⟨(R u98 Z1839 98),Z3686,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3826,(R u65 Z117 65)⟩,⟨(R Z588 u16 16),(R u109 Z2313 109),Z4164,(R Z588 u16 16)⟩,⟨Z1191,(R u117 Z2787 117),Z1191,Z1191⟩,⟨Z1500,Z3220,Z1500,Z1500⟩⟩,⟨⟨(R u65 Z232 65),(R u109 Z2102 109),Z3902,(R u65 Z232 65)⟩,⟨Z722,(R u109 Z2363 109),Z722,Z722⟩,⟨(R u90 Z1267 90),(R Z2909 u128 128),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R (R (R Z1630 u16 16) u31 31) u64 64),Z3488,(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R (R Z1630 u16 16) u31 31) u64 64)⟩⟩,⟨⟨Z391,(R (R Z2195 u47 47) u59 59),(R (R Z3963 u15 15) u79 79),Z391⟩,⟨(R (R Z966 u81 81) u84 84),(R (R Z2620 u55 55) u59 59),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R (R Z1363 u31 31) u59 59),Z2977,(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩,⟨(R u39 Z1763 39),Z3614,(R u39 Z1763 39),(R u39 Z1763 39)⟩⟩,⟨⟨(R u65 Z452 65),(R u48 Z2240 48),Z4059,(R u65 Z452 65)⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2699 u84 84) u114 114),(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨(R u90 Z1424 90),(R (R Z3118 u123 123) u128 128),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R (R Z1877 u33 33) u45 45) u53 53),Z3719,(R (R (R Z1877 u33 33) u45 45) u53 53),(R (R (R Z1877 u33 33) u45 45) u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u48 (R u39 Z2019 39) 48),Z3848,(R u65 Z128 65)⟩,⟨Z615,(R (R u109 Z2323 109) u125 125),Z615,Z615⟩,⟨Z1217,(R u127 Z2837 127),Z1217,Z1217⟩,⟨(R u90 Z1527 90),(R (R Z3226 u125 125) u128 128),(R u90 Z1527 90),(R u90 Z1527 90)⟩⟩,⟨⟨(R u65 Z239 65),(R Z2114 u97 97),Z3923,(R u65 Z239 65)⟩,⟨Z817,(R u127 (R u109 Z2420 109) 127),Z817,Z817⟩,⟨Z1274,(R u61 Z2918 61),Z1274,Z1274⟩,⟨(R (R Z1654 u95 95) u128 128),Z3536,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨Z402,(R Z2217 u123 123),(R (R Z3970 u15 15) u79 79),Z402⟩,⟨(R (R Z1048 u17 17) u53 53),(R Z2645 u123 123),(R (R Z1048 u17 17) u53 53),(R (R Z1048 u17 17) u53 53)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2997,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R (R Z1794 u97 97) u103 103),Z3619,(R (R Z1794 u97 97) u103 103),(R (R Z1794 u97 97) u103 103)⟩⟩,⟨⟨Z522,Z2253,Z4064,Z522⟩,⟨Z1156,(R u117 Z2736 117),Z1156,Z1156⟩,⟨(R u90 Z1433 90),(R Z3123 u128 128),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u34 Z1912 34),Z3758,(R u34 Z1912 34),(R u34 Z1912 34)⟩⟩⟩,⟨⟨⟨Z176,Z2053,Z3860,Z176⟩,⟨(R u109 Z654 109),(R (R u109 Z2328 109) u125 125),(R u109 Z654 109),(R u109 Z654 109)⟩,⟨(R (R Z1230 u84 84) u86 86),(R u127 Z2850 127),(R (R Z1230 u84 84) u86 86),(R (R Z1230 u84 84) u86 86)⟩,⟨(R u90 Z1533 90),Z3325,(R u90 Z1533 90),(R u90 Z1533 90)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u98 Z2145 98),Z3936,(R (R Z298 u66 66) u86 86)⟩,⟨(R (R Z827 u79 79) u112 112),(R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64),(R (R Z827 u79 79) u112 112),(R (R Z827 u79 79) u112 112)⟩,⟨(R u90 (R u82 Z1319 82) 90),Z2946,(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨(R u34 Z1723 34),Z3543,(R u34 Z1723 34),(R u34 Z1723 34)⟩⟩,⟨⟨(R u1 Z421 1),Z2223,(R (R Z3979 u15 15) u79 79),(R u1 Z421 1)⟩,⟨(R u117 Z1069 117),Z2665,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1394,(R u90 Z3004 90),Z1394,Z1394⟩,⟨(R u98 Z1827 98),Z3641,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨Z542,Z2269,Z4078,Z542⟩,⟨(R Z1180 u95 95),(R (R u117 Z2747 117) u125 125),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z1481,(R u61 (R (R Z3149 u45 45) u53 53) 61),Z1481,Z1481⟩,⟨(R u98 Z1938 98),Z3763,(R u98 Z1938 98),(R u98 Z1938 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u98 Z1950 98),Z3784,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z558,(R u109 Z2306 109),Z4154,Z558⟩,⟨Z1187,Z2753,Z1187,Z1187⟩,⟨(R (R Z1497 u95 95) u125 125),(R u61 Z3185 61),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z2089 u33 33) u45 45),Z3869,(R u65 Z225 65)⟩,⟨Z710,(R u48 Z2344 48),Z710,Z710⟩,⟨(R u90 Z1262 90),Z2898,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z1606,Z3378,Z1606,Z1606⟩⟩,⟨⟨Z332,Z2170,Z3950,Z332⟩,⟨Z961,(R (R Z2615 u55 55) u59 59),Z961,Z961⟩,⟨(R u90 (R u82 Z1331 82) 90),(R (R Z2964 u123 123) u125 125),(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3577,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨(R u65 Z447 65),Z2233,Z4049,(R u65 Z447 65)⟩,⟨Z1129,(R (R Z2695 u84 84) u114 114),Z1129,Z1129⟩,⟨Z1413,(R (R Z3094 u59 59) u64 64),Z1413,Z1413⟩,⟨(R u98 Z1841 98),Z3688,(R u98 Z1841 98),(R u98 Z1841 98)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2011,Z3828,(R u65 Z125 65)⟩,⟨Z592,(R u109 Z2315 109),Z4166,Z592⟩,⟨Z1192,Z2793,Z1192,Z1192⟩,⟨Z1503,Z3223,Z1503,Z1503⟩⟩,⟨⟨(R u65 Z233 65),(R u109 Z2103 109),Z3907,(R u65 Z233 65)⟩,⟨Z723,(R u109 Z2364 109),Z723,Z723⟩,⟨(R u90 Z1268 90),(R Z2910 u128 128),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R (R (R Z1631 u16 16) u31 31) u64 64),Z3495,(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R (R Z1631 u16 16) u31 31) u64 64)⟩⟩,⟨⟨Z395,(R (R Z2196 u47 47) u59 59),(R (R Z3964 u15 15) u79 79),Z395⟩,⟨(R (R Z967 u81 81) u84 84),Z2633,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z2990 u26 26) u50 50),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,⟨Z1781,Z3616,Z1781,Z1781⟩⟩,⟨⟨(R u90 Z497 90),(R u48 Z2241 48),Z4061,(R u90 Z497 90)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u117 Z2729 117),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨Z1426,(R (R Z3119 u123 123) u128 128),Z1426,Z1426⟩,⟨(R u117 (R u109 Z1886 109) 117),Z3722,(R u117 (R u109 Z1886 109) 117),(R u117 (R u109 Z1886 109) 117)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u48 (R u39 Z2020 39) 48),Z3849,(R u65 Z129 65)⟩,⟨Z617,(R (R u109 Z2325 109) u125 125),Z617,Z617⟩,⟨Z1218,(R u127 Z2841 127),Z1218,Z1218⟩,⟨Z1529,(R (R Z3227 u125 125) u128 128),Z1529,Z1529⟩⟩,⟨⟨Z244,Z2117,Z3925,Z244⟩,⟨Z820,(R (R u48 (R Z2456 u47 47) 48) u64 64),Z820,Z820⟩,⟨Z1277,(R u61 Z2919 61),Z1277,Z1277⟩,⟨(R (R Z1655 u95 95) u128 128),Z3539,(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩⟩,⟨⟨Z403,(R Z2219 u123 123),(R (R Z3975 u15 15) u79 79),Z403⟩,⟨Z1063,(R Z2646 u123 123),Z1063,Z1063⟩,⟨(R (R Z1390 u95 95) u123 123),(R u90 Z2998 90),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R (R Z1795 u97 97) u103 103),Z3620,(R (R Z1795 u97 97) u103 103),(R (R Z1795 u97 97) u103 103)⟩⟩,⟨⟨Z528,Z2257,Z4073,Z528⟩,⟨Z1158,(R u117 Z2739 117),Z1158,Z1158⟩,⟨(R u90 Z1436 90),(R u63 (R u61 Z3125 61) 63),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u98 Z1932 98),Z3760,(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩⟩,⟨⟨⟨Z185,Z2056,Z3861,Z185⟩,⟨(R u109 Z663 109),Z2329,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R Z1231 u84 84) u86 86),(R (R Z2880 u55 55) u64 64),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨Z1536,Z3327,Z1536,Z1536⟩⟩,⟨⟨Z300,(R u98 Z2151 98),Z3937,Z300⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50),Z2488,(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z2947,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3560,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨(R u65 Z434 65),(R u48 Z2224 48),(R (R Z3980 u15 15) u79 79),(R u65 Z434 65)⟩,⟨(R (R Z1070 u81 81) u86 86),Z2678,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z1399,(R u90 Z3007 90),Z1399,Z1399⟩,⟨(R u98 Z1828 98),Z3661,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨Z546,(R Z2271 u112 112),Z4120,Z546⟩,⟨(R Z1181 u95 95),(R (R u117 Z2748 117) u125 125),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z1490,Z3177,Z1490,Z1490⟩,⟨(R u98 Z1942 98),Z3764,(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2569631 ok2569631)
