import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s2559980 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 97318524510375) (lf 999917328870719638) (lf 1245208)) (node (lf 14027071629) (lf 30239925518358) (lf 1859683) (lf 14027071629)) (node (lf 1946378259) (lf 127008023060679) (lf 7584194605) (lf 1946378259)) (node (lf 100617059360903) (lf 7583965257) (lf 1153058410180837560) (lf 100617059360903))) (node (node (lf 13355835527) (lf 16174686383) (lf 119311441764505) (lf 133051376877596)) (node (lf 10134659219) (lf 136901614297269) (lf 127008828350631) (lf 10134659219)) (node (lf 120409073868947) (lf 15638077641) (lf 141303419314353) (lf 120409073868947)) (node (lf 11342766217) (lf 133605092925651) (lf 3227907) (lf 11342766217))) (node (node (lf 5033385995) (lf 102816485367955) (lf 122610245066955) (lf 131953878499386)) (node (lf 1677910035) (lf 32989308600346) (lf 132506789404873) (lf 1677910035)) (node (lf 8117288054694580748428) (lf 129207314768011) (lf 133605898215603) (lf 8117288054694580748428)) (node (lf 10994736881380184383498) (lf 6241853525) (lf 3277107) (lf 10994736881380184383498))) (node (node (lf 112711552966797) (lf 12148170901) (lf 761941) (lf 128657491050586)) (node (lf 118209782145159) (lf 103916399599773) (lf 59380809351210) (lf 118209782145159)) (node (lf 12081004712) (lf 15906611405) (lf 134706416484532) (lf 12081004712)) (node (lf 7315234859) (lf 48384350765126) (lf 3162467) (lf 7315234859)))) (node (node (node (lf 9799024774) (lf 792729753094504590) (lf 5973401673) (lf 128653061865496)) (node (lf 936845489046913160) (lf 100617327796375) (lf 15705358563) (lf 936845489046913160)) (node (lf 50031738724379) (lf 126457260597382) (lf 130307900154029) (lf 50031738724379)) (node (lf 819750800968704134) (lf 1728595) (lf 7315628093) (lf 819750800968704134))) (node (node (lf 7305658333200028598407) (lf 1466419) (lf 136903762026649) (lf 1490998)) (node (lf 10403111059) (lf 136901614280857) (lf 127008761233574) (lf 10403111059)) (node (lf 981886983818403986) (lf 8560262142083443769480) (lf 1085497268139327664) (lf 981886983818403986)) (node (lf 15637815465) (lf 133605361377491) (lf 3350935) (lf 15637815465))) (node (node (lf 10403045515) (lf 133603213631667) (lf 999920078253867162) (lf 1884262)) (node (lf 3691175955) (lf 102816351084699) (lf 136905372803273) (lf 3691175955)) (node (lf 8117414157133615890572) (lf 1679437) (lf 133605831098546) (lf 8117414157133615890572)) (node (lf 102815948431499) (lf 14832804051) (lf 3195205) (lf 102815948431499))) (node (node (lf 122891) (lf 16443187381) (lf 121510733389981) (lf 131956831289446)) (node (lf 396347555212083220) (lf 1679561) (lf 129207851638955) (lf 396347555212083220)) (node (lf 56628540153895) (lf 5436432455) (lf 66528238960728) (lf 56628540153895)) (node (lf 12684992683) (lf 122610110882003) (lf 3309929) (lf 12684992683)))) (node (node (node (lf 4764852231) (lf 96218677297294) (lf 66526426882073) (lf 100066027552796)) (node (lf 1204243) (lf 101167352037526) (lf 57731273482311) (lf 1204243)) (node (lf 6107127819) (lf 5973352521) (lf 1974385) (lf 6107127819)) (node (lf 1384489) (lf 63228026216531) (lf 7248511036) (lf 1384489))) (node (node (lf 13490135177) (lf 63225878470707) (lf 1794139) (lf 128655075131446)) (node (lf 14161240211) (lf 1116994424628740248) (lf 62129454243881) (lf 14161240211)) (node (lf 121506840682651) (lf 7181393995) (lf 1990771) (lf 121506840682651)) (node (lf 8560118009301034123400) (lf 981902380739747986) (lf 3178789) (lf 8560118009301034123400))) (node (node (lf 13624369291) (lf 1089971177462849682) (lf 1810525) (lf 2031736)) (node (lf 5838921751) (lf 102816283967642) (lf 1080992019110232232) (lf 5838921751)) (node (lf 180238) (lf 7315628109) (lf 66528306159669) (lf 180238)) (node (lf 129205167055019) (lf 16443449557) (lf 3211591) (lf 129205167055019))) (node (node (lf 11745222795) (lf 9002857885867424759956) (lf 121510263619740) (lf 133056611369066)) (node (lf 119309428007049) (lf 1630279) (lf 1062978719843958954) (lf 119309428007049)) (node (lf 10847144907794660253702) (lf 5369315398) (lf 141303956283609) (lf 10847144907794660253702)) (node (lf 15906250925) (lf 122609976631495) (lf 3285391) (lf 15906250925)))) (node (node (node (lf 11208302727) (lf 11879702701) (lf 5973286937) (lf 119857237147676)) (node (lf 5570224147) (lf 66524279136297) (lf 56631426072614) (lf 5570224147)) (node (lf 120407060603027) (lf 14564270279) (lf 62129655382064) (lf 120407060603027)) (node (lf 7046832169) (lf 12470404365078758055954) (lf 17249009904) (lf 7046832169))) (node (node (lf 1812062219) (lf 11289920815357093109778) (lf 50583642456090) (lf 117660227125306)) (node (lf 117108525703317) (lf 33539064487963) (lf 13282160193960348811304) (lf 117108525703317)) (node (lf 121508719763613) (lf 12175328519691929477130) (lf 63228495937586) (lf 121508719763613)) (node (lf 58827026554891) (lf 1744981) (lf 3326247) (lf 58827026554891))) (node (node (lf 112711552835723) (lf 4094074931) (lf 6241869853) (lf 131955757547606)) (node (lf 100615582834823) (lf 33539064438813) (lf 59930565173291) (lf 100615582834823)) (node (lf 160532187676712) (lf 13758980237) (lf 136905641320661) (lf 160532187676712)) (node (lf 1053937981860438154) (lf 16443416725) (lf 3162451) (lf 1053937981860438154))) (node (node (lf 10805698697) (lf 30239992635415) (lf 6174736464) (lf 10805698697)) (node (lf 7969822186296669536392) (lf 6912925767) (lf 62129722712141) (lf 7969822186296669536392)) (node (lf 127005338443943) (lf 1712209) (lf 136905641107641) (lf 127005338443943)) (node (lf 1433647) (lf 999917878962176198) (lf 3219847) (lf 1433647))))) (node (node (node (node (lf 1138823) (lf 97318524510351) (lf 1777753) (lf 117657945423896)) (node (lf 11879587977) (lf 101717107957927) (lf 63229100089443) (lf 11879587977)) (node (lf 1946378251) (lf 118210990497927) (lf 13429734148749316948012) (lf 1946378251)) (node (lf 127005875364007) (lf 16174948557) (lf 1121530463204868280) (lf 127005875364007))) (node (node (lf 11208417415) (lf 16174686381) (lf 136903762043081) (lf 136349911810076)) (node (lf 10403094675) (lf 101717107875993) (lf 127558852821190) (lf 10403094675)) (node (lf 120409073868939) (lf 14027399305) (lf 132506789224625) (lf 120409073868939)) (node (lf 15637749927) (lf 118211795902611) (lf 3260675) (lf 15637749927))) (node (node (lf 10403029131) (lf 133603213615283) (lf 122610245066907) (lf 136351925076026)) (node (lf 1677910023) (lf 32438948806682) (lf 132506789404841) (lf 1677910023)) (node (lf 8117414157133615939732) (lf 119860459298954) (lf 134156727894226) (lf 8117414157133615939732)) (node (lf 102816082665643) (lf 7852466261) (lf 3309875) (lf 102816082665643))) (node (node (lf 918828892453707914) (lf 16443154611) (lf 761933) (lf 131956025983066)) (node (lf 819738705199775878) (lf 103916332548268) (lf 59380809154602) (lf 819738705199775878)) (node (lf 1368103) (lf 14832738445) (lf 136355885252788) (lf 1368103)) (node (lf 4094042157) (lf 48384350765078) (lf 3309923) (lf 4094042157)))) (node (node (node (lf 1105927) (lf 96768768688294) (lf 8120901719) (lf 131951596797976)) (node (lf 936845490254889100) (lf 828762948696850582) (lf 16242229475) (lf 936845490254889100)) (node (lf 3959644179) (lf 5436416071) (lf 132507057627309) (lf 3959644179)) (node (lf 1035927981531660455) (lf 50033618231379) (lf 7785513052) (lf 1035927981531660455))) (node (node (lf 10268778631) (lf 32439284441139) (lf 136903761928345) (lf 117659958689846)) (node (lf 12013723795) (lf 136901614182553) (lf 1908841) (lf 12013723795)) (node (lf 981886983818403978) (lf 1663051) (lf 1153054011597390000) (lf 981886983818403978)) (node (lf 12416524425) (lf 120410953375891) (lf 3326231) (lf 12416524425))) (node (node (lf 11476787339) (lf 133602945163411) (lf 999920078253801626) (lf 1917034)) (node (lf 5838659603) (lf 103366643826858) (lf 136905372803241) (lf 5838659603)) (node (lf 1812127759) (lf 5436448843) (lf 2007157) (lf 1812127759)) (node (lf 129205167038635) (lf 16443416787) (lf 3227973) (lf 129205167038635))) (node (node (lf 3154239495) (lf 12685058197) (lf 121510666338508) (lf 133056342933606)) (node (lf 396347555212083208) (lf 1745097) (lf 129758144512202) (lf 396347555212083208)) (node (lf 30239724199943) (lf 5436432399) (lf 66528238960696) (lf 30239724199943)) (node (lf 11611234445) (lf 119311441748119) (lf 3342697) (lf 11611234445)))) (node (node (node (lf 2617434119) (lf 1450033) (lf 8120901717) (lf 102265050841116)) (node (lf 1812111379) (lf 100617260679318) (lf 57181517660230) (lf 1812111379)) (node (lf 6107389979) (lf 5436416009) (lf 62129722695729) (lf 6107389979)) (node (lf 3288670247) (lf 50033618214931) (lf 2105567) (lf 3288670247))) (node (node (lf 13490266249) (lf 63225610002451) (lf 51133398212635) (lf 131953610063926)) (node (lf 14161436819) (lf 1116994424628641944) (lf 66527500755017) (lf 14161436819)) (node (lf 86322065875085) (lf 6107521035) (lf 63779392733266) (lf 86322065875085)) (node (lf 1400875) (lf 1089988771796639890) (lf 3309861) (lf 1400875))) (node (node (lf 13624500363) (lf 1089973376486105234) (lf 6241869909) (lf 119861129461846)) (node (lf 84023517546404981246148614) (lf 1548349) (lf 1117020816129196200) (lf 84023517546404981246148614)) (node (lf 1745010702) (lf 14027432139) (lf 8121131093) (lf 1745010702)) (node (lf 129204361715851) (lf 14564368533) (lf 3342663) (lf 129204361715851))) (node (node (lf 11745222791) (lf 1499191) (lf 14967070935) (lf 136355146301546)) (node (lf 6789122479188201341064) (lf 5839069255) (lf 129207784521898) (lf 6789122479188201341064)) (node (lf 10847144912192706764806) (lf 5369315342) (lf 141303956283577) (lf 10847144912192706764806)) (node (lf 12684992653) (lf 122609976631447) (lf 3309941) (lf 12684992653)))) (node (node (node (lf 13355786375) (lf 132503030849709) (lf 8120901657) (lf 126454307012636)) (node (lf 3422773267) (lf 66524279136281) (lf 128108608643271) (lf 3422773267)) (node (lf 102814874558603) (lf 15638012103) (lf 62129386946608) (lf 102814874558603)) (node (lf 7046897705) (lf 12470512451469814947858) (lf 3162371) (lf 7046897705))) (node (node (lf 2885804043) (lf 102816619602099) (lf 50583642390554) (lf 119859250413626)) (node (lf 954862087250813074) (lf 32439015923739) (lf 13282196222757367775272) (lf 954862087250813074)) (node (lf 121508719730837) (lf 129207314784459) (lf 134706483716307) (lf 121508719730837)) (node (lf 58827831861259) (lf 5973385299) (lf 3162411) (lf 58827831861259))) (node (node (lf 11611119757) (lf 7852236853) (lf 6241869909) (lf 133055269191766)) (node (lf 118207768879239) (lf 4094124077) (lf 59930564976683) (lf 118207768879239)) (node (lf 1417385) (lf 14832771277) (lf 136905641320629) (lf 1417385)) (node (lf 1053944578930204810) (lf 9003002018649834406036) (lf 3342675) (lf 1053944578930204810))) (node (node (lf 14026924169) (lf 30790016974886) (lf 753752) (lf 14026924169)) (node (lf 7969822190145161576584) (lf 5839052807) (lf 62129722712109) (lf 7969822190145161576584)) (node (lf 100616656707719) (lf 663629) (lf 136904835801273) (lf 100616656707719)) (node (lf 26391433527310) (lf 999917878962176150) (lf 85772107743256) (lf 26391433527310))))) (node (node (node (node (lf 1204359) (lf 97318524477583) (lf 5973401685) (lf 119856968712216)) (node (lf 792721504878035080) (lf 101717107957911) (lf 194620672491619) (lf 792721504878035080)) (node (lf 3959660571) (lf 127008023044231) (lf 132507057873101) (lf 3959660571)) (node (lf 127005338427527) (lf 16174948553) (lf 1153058409375531192) (lf 127005338427527))) (node (node (lf 13355901063) (lf 16174686377) (lf 119311441666201) (lf 1425454)) (node (lf 12013707411) (lf 136901614297257) (lf 127558852821158) (lf 12013707411)) (node (lf 837755303000948874) (lf 15638143177) (lf 1153054011597586640) (lf 837755303000948874)) (node (lf 12416589993) (lf 133605361361107) (lf 3293443) (lf 12416589993))) (node (node (lf 11476770955) (lf 133602810945683) (lf 122610245001371) (lf 1753174)) (node (lf 3691192343) (lf 103916399648939) (lf 136904835915977) (lf 3691192343)) (node (lf 8117414157133615939724) (lf 128656552321162) (lf 134156727894194) (lf 8117414157133615939724)) (node (lf 96218878664843) (lf 6241820693) (lf 3350935) (lf 96218878664843))) (node (node (lf 1171471) (lf 12685090997) (lf 761885) (lf 136354072559706)) (node (lf 963853893275631750) (lf 103915929829532) (lf 58830449360938) (lf 963853893275631750)) (node (lf 30239724216359) (lf 15906480269) (lf 2039929) (lf 30239724216359)) (node (lf 7315365933) (lf 48384350666774) (lf 3342691) (lf 7315365933)))) (node (node (node (lf 1543626759) (lf 96768768688270) (lf 5973401625) (lf 133051108442136)) (node (lf 936845490254889096) (lf 101167352135846) (lf 16242262243) (lf 936845490254889096)) (node (lf 6107127827) (lf 5973286983) (lf 130307833036972) (lf 6107127827)) (node (lf 1035923583082487942) (lf 63227757764691) (lf 7785513020) (lf 1035923583082487942))) (node (node (lf 13490004103) (lf 63225610018867) (lf 977398781112287384) (lf 119858981978166)) (node (lf 14161207443) (lf 833265998702641304) (lf 66528037642343) (lf 14161207443)) (node (lf 981886983751221386) (lf 6107537483) (lf 1153054011328954544) (lf 981886983751221386)) (node (lf 15637881001) (lf 133605092909203) (lf 3244315) (lf 15637881001))) (node (node (lf 13624270987) (lf 133603213598867) (lf 990912328639266970) (lf 1966192)) (node (lf 3691175943) (lf 103366643826842) (lf 132506789159081) (lf 3691175943)) (node (lf 213014) (lf 6241755211) (lf 8121131123) (lf 213014)) (node (lf 129204227498123) (lf 14295916693) (lf 3293509) (lf 129204227498123))) (node (node (lf 122887) (lf 16443220149) (lf 121510666338460) (lf 136354877866086)) (node (lf 119307817394327) (lf 1745101) (lf 129758144512170) (lf 119307817394327)) (node (lf 56628540203047) (lf 5436399631) (lf 66528238829624) (lf 56628540203047)) (node (lf 15906218155) (lf 122610110881991) (lf 3244397) (lf 15906218155)))) (node (node (node (lf 4764917767) (lf 62125695688749) (lf 5973385241) (lf 1277980)) (node (lf 1812127763) (lf 1515577) (lf 57181517660198) (lf 1812127763)) (node (lf 85232590957988797898440714) (lf 7047159881) (lf 62129655578704) (lf 85232590957988797898440714)) (node (lf 3825541159) (lf 63227757748243) (lf 2097374) (lf 3825541159))) (node (node (lf 900812294652502150) (lf 63225878437907) (lf 50033349713947) (lf 136351656640566)) (node (lf 86321931657363) (lf 1116994424494424216) (lf 66527500754985) (lf 86321931657363)) (node (lf 103914386186381) (lf 7181262859) (lf 63779392733234) (lf 103914386186381)) (node (lf 58827026571307) (lf 1089990970819895442) (lf 3326245) (lf 58827026571307))) (node (node (lf 7453250302387237781643) (lf 1482805) (lf 6241869901) (lf 126458199326806)) (node (lf 100615582834835) (lf 33539064504349) (lf 1117024664621220008) (lf 100615582834835)) (node (lf 10805813401) (lf 14832738507) (lf 8121131061) (lf 10805813401)) (node (lf 129205167022219) (lf 16443482325) (lf 3162443) (lf 129205167022219))) (node (node (lf 95667109314694) (lf 31339772796951) (lf 14967062742) (lf 133057014022256)) (node (lf 7969714099905612644488) (lf 6912811079) (lf 1941613) (lf 7969714099905612644488)) (node (lf 100617059377319) (lf 5369282574) (lf 136905641238745) (lf 100617059377319)) (node (lf 15906349229) (lf 118211661586583) (lf 3252619) (lf 15906349229)))) (node (node (node (lf 10134610055) (lf 11879702697) (lf 103972048106303450790821912) (lf 128653330300956)) (node (lf 5570256915) (lf 66524279021593) (lf 128108608643239) (lf 5570256915)) (node (lf 120407060603019) (lf 13490512009) (lf 132507057856689) (lf 120407060603019)) (node (lf 11879653543) (lf 12470512453668838203410) (lf 3187075) (lf 11879653543))) (node (node (lf 5033287691) (lf 100617462112403) (lf 50033282596890) (lf 126456320278586)) (node (lf 954862087519248530) (lf 32989308665898) (lf 13282196226605859799080) (lf 954862087519248530)) (node (lf 121508719730829) (lf 120410282221707) (lf 134706483716275) (lf 121508719730829)) (node (lf 10994520702001000833034) (lf 6241820755) (lf 3309867) (lf 10994520702001000833034))) (node (node (lf 13758603405) (lf 12416622771) (lf 6241869901) (lf 136353804124246)) (node (lf 118209782161559) (lf 4094124061) (lf 58830516477995) (lf 118209782161559)) (node (lf 1482921) (lf 15906513101) (lf 134706483601589) (lf 1482921)) (node (lf 1417261) (lf 1761367) (lf 3211609) (lf 1417261))) (node (node (lf 14027071631) (lf 30790016974870) (lf 753744) (lf 14027071631)) (node (lf 7969822190145161560200) (lf 6912794631) (lf 7315742797) (lf 7969822190145161560200)) (node (lf 127005875314855) (lf 663625) (lf 1153058410180968664) (lf 127005875314855)) (node (lf 26391433494542) (lf 972895731106496662) (lf 100065759117336) (lf 26391433494542))))) (node (node (node (node (lf 1204363) (lf 96218744414351) (lf 66526426882133) (lf 126454038577176)) (node (lf 936836692953890952) (lf 101717107859607) (lf 133606435250403) (lf 936836692953890952)) (node (lf 6107144219) (lf 117661167575174) (lf 132507057873069) (lf 6107144219)) (node (lf 127005875298439) (lf 131955422757064) (lf 7852630077) (lf 127005875298439))) (node (node (lf 13356032135) (lf 1080961229026328744) (lf 136903762043033) (lf 102266795671606)) (node (lf 14161191059) (lf 136901614297241) (lf 127558852591782) (lf 14161191059)) (node (lf 981870491076804746) (lf 15638012041) (lf 1153054011597586608) (lf 981870491076804746)) (node (lf 11879653513) (lf 120410819158163) (lf 3326211) (lf 11879653513))) (node (node (lf 13624254603) (lf 102816619585683) (lf 999920078253867210) (lf 1785946)) (node (lf 5838675991) (lf 103916399583387) (lf 136904835915945) (lf 5838675991)) (node (lf 8117414155484147122316) (lf 128657491845258) (lf 134156727763122) (lf 8117414155484147122316)) (node (lf 129204361732267) (lf 14564368595) (lf 3178821) (lf 129204361732267))) (node (node (lf 3154239499) (lf 12416622741) (lf 121510733455517) (lf 128658296356966)) (node (lf 1253401) (lf 178126521466952) (lf 130307900334251) (lf 1253401)) (node (lf 56628003282983) (lf 8707854109071898132620) (lf 66528306077785) (lf 56628003282983)) (node (lf 11879686315) (lf 47834259308566) (lf 3178857) (lf 11879686315)))) (node (node (node (lf 2617368583) (lf 96768768655502) (lf 66526426882121) (lf 136349643374616)) (node (lf 936845490254872712) (lf 101167352135830) (lf 1892455) (lf 936845490254872712)) (node (lf 3959644171) (lf 7047028807) (lf 131957301805228) (lf 3959644171)) (node (lf 1035927981128999046) (lf 63228026200147) (lf 7785381948) (lf 1035927981128999046))) (node (node (lf 11342651529) (lf 63225878454323) (lf 1117012018828214424) (lf 126456051843126)) (node (lf 12013756563) (lf 1116994424628740264) (lf 62129454243913) (lf 12013756563)) (node (lf 103914654638235) (lf 7181279307) (lf 9445818463007429755056) (lf 103914654638235)) (node (lf 15637749897) (lf 133605361344659) (lf 3326235) (lf 15637749897))) (node (node (lf 11476885643) (lf 837769598330101906) (lf 999919527894007962) (lf 1982578)) (node (lf 5838659591) (lf 103366643761306) (lf 136904835670185) (lf 5838659591)) (node (lf 213006) (lf 6241787981) (lf 66528306159701) (lf 213006)) (node (lf 102816082649227) (lf 14832836821) (lf 3342661) (lf 102816082649227))) (node (node (lf 385039) (lf 16443154581) (lf 121510666272924) (lf 131957099724906)) (node (lf 119307280490633) (lf 14228750536) (lf 129758144315562) (lf 119307280490633)) (node (lf 56628003266567) (lf 5033746447) (lf 66527433523256) (lf 56628003266567)) (node (lf 12685025453) (lf 122610110881943) (lf 3309933) (lf 12685025453)))) (node (node (node (lf 9597689991) (lf 1369155862660481064) (lf 8120901705) (lf 117658213859356)) (node (lf 3422740499) (lf 66524279136309) (lf 57181517430822) (lf 3422740499)) (node (lf 102814874558611) (lf 14027399367) (lf 62129655578672) (lf 102814874558611)) (node (lf 7046766631) (lf 63228026183699) (lf 17249018097) (lf 7046766631))) (node (node (lf 1138699) (lf 11289668611578937106450) (lf 50583642456138) (lf 1523770)) (node (lf 99516339658901) (lf 1531963) (lf 66528037642313) (lf 99516339658901)) (node (lf 103914654638221) (lf 58829979607051) (lf 63779392602162) (lf 103914654638221)) (node (lf 58827831894059) (lf 1089990970954113170) (lf 3309863) (lf 58827831894059))) (node (node (lf 10537246859) (lf 3825639475) (lf 761947) (lf 128657222615126)) (node (lf 118207768879251) (lf 4094124085) (lf 1925227) (lf 118207768879251)) (node (lf 10805805208) (lf 15906480331) (lf 13724918087124272185396) (lf 10805805208)) (node (lf 837765199746654346) (lf 14832803989) (lf 3342667) (lf 837765199746654346))) (node (node (lf 10805698701) (lf 31339772698647) (lf 6241853521) (lf 136355548954736)) (node (lf 7969822190145161576596) (lf 56630687899719) (lf 7584194667) (lf 7969822190145161576596)) (node (lf 96218610196615) (lf 4966629390) (lf 136905641238713) (lf 96218610196615)) (node (lf 15906218125) (lf 122609976533143) (lf 3187075) (lf 15906218125)))) (node (node (node (lf 11208351879) (lf 132503030849705) (lf 136903762043093) (lf 131951865233436)) (node (lf 5570453523) (lf 101717107974297) (lf 128108608413863) (lf 5570453523)) (node (lf 120409073885339) (lf 14564335817) (lf 141303419347121) (lf 120409073885339)) (node (lf 12416524455) (lf 120410953392339) (lf 3195139) (lf 12416524455))) (node (node (lf 2885902347) (lf 133602945179827) (lf 122610379350219) (lf 128655343566906)) (node (lf 1237015) (lf 32989308665882) (lf 136905372803303) (lf 1237015)) (node (lf 6936696433977169445004) (lf 129206375243915) (lf 134706483585203) (lf 6936696433977169445004)) (node (lf 10994736874783114616842) (lf 7852433491) (lf 3178801) (lf 10994736874783114616842))) (node (node (lf 13758734477) (lf 12685058227) (lf 6241869853) (lf 126458467762266)) (node (lf 118209782145171) (lf 103916399665309) (lf 59380809351242) (lf 118209782145171)) (node (lf 1482925) (lf 14027432077) (lf 136905641074869) (lf 1482925)) (node (lf 3288703019) (lf 48934106488855) (lf 3318163) (lf 3288703019))) (node (node (lf 11879587981) (lf 30790016876566) (lf 720976) (lf 11879587981)) (node (lf 1269787) (lf 12027736550504451858438) (lf 7315742765) (lf 1269787)) (node (lf 127004935774343) (lf 925777) (lf 1153058410180968632) (lf 127004935774343)) (node (lf 25841342136334) (lf 999917878962077846) (lf 102264782405656) (lf 25841342136334))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xbba33cc37f06e1 0x106c303467b863e 0x19dc20d860a8cfb 0x1a06089814c8cff) (w 0xb3233ec67d0cd9 0x121c251468381fe 0x1a1e21282ee8d0b 0x1a26149819f051d)) (q (w 0x1352345c295051d 0xd4c33d468d8346 0x1a461b382ee8d1f 0xa42349c1d10421) (w 0xa3a34ac0d90302 0x36c1ff469781aa 0x1a6e089814e8d33 0x11fa34ec1b703f5))) (q (q (w 0x614253469f8816 0x1a8e12680088d43 0x1632352c2690ac5 0xc222aac55505ae) (w 0x86c29346a7862e 0x13d427b86630d53 0x1a0e16986828d57 0x93a356c0c502a1)) (q (w 0x60c25246af84ba 0x1ace21385848d63 0x1ad608c811d0011 0x1ade08b811b0011) (w 0x16d417385a90b9d 0x1a1e21086868d73 0x4a235dc3a907f1 0xa4a094c12b000e)))) (q (q (q (w 0x102c31a412b8306 0x109c2c046bd8c56 0x1b060d181608d7f 0x16d2361c5c705cd) (w 0x8422d4c1590b52 0xa0c00485b58092 0x70c16782cb015e 0x16142ad86c08d8b)) (q (w 0x13c16546c18b02 0xeac1fd46c7859a 0x1b2e0e8820a8d93 0x22366c1d109dd) (w 0x121c27646cf815e 0x1b4e24385488da3 0x196632c84bf0ca9 0x1b560bc84c3094d))) (q (q (w 0x9ac1eb813b0179 0x9ae0c184a68277 0xb3a36bc1830421 0x2f22dac1cf0b6a) (w 0x11a40a046d984c2 0x1a9e353852c8db7 0x108436ec3a307f5 0x1b860d1852c8dbf)) (q (w 0x14ac293832109a5 0x354123828e8dc7 0xc7c192852c8dcb 0x7a40fa84ee8dcf) (w 0x1bae1ae850e8dd3 0xb0616e81b70581 0xac6159815d0561 0xace022804b0109))))) (q (q (q (q (w 0x1432376c4f50a4d 0x1bbe296852706ba 0x99416646f1835a 0x17dc2cd46f384ba) (w 0x56400085b10deb 0x15b237bc1b50372 0x6dc0ff46f98836 0x16742cd80008df7)) (q (w 0x16762a685368b37 0x7fa37ec1e703b5 0xa6c37c46ff82da 0x1c060b684988df3) (w 0x13ca381c4650b15 0x13ca382c04f00a2 0x1122383c04b009a 0x7bc10647098242))) (q (q (w 0x8c415f470b83d2 0x1c3e0db84e28e1b 0x9ea388c21d041d 0x17dc2ec471382da) (w 0x175238ac5c70bb3 0xc6c0d845d58bee 0x13dc2c84717863a 0xa6e14d86508e33)) (q (w 0x146238dc3a9089d 0x9c200471d89ee 0xf3c177471f8046 0x15342be86508e43) (w 0x6a426947238a96 0xa4a392c5250a56 0x56c15a47278452 0x161413485608e53)))) (q (q (q (w 0x120c325472b8afa 0x6b4268472d8c92 0x632397c57d0b02 0xa4c398c28f033e) (w 0x437a85c68e67 0x9b42b145c785ce 0x1cd612482928deb 0x56239bc24905a1)) (q (w 0xcc17746b98d72 0x1ce618c83068067 0x11b623682ed08dd 0x1a62237c3a907f5) (w 0xf542a1473b8d0e 0x15f40d685808e7b 0x100418c83fa8e7f 0x1d0e07080088e83))) (q (q (w 0x3fc0a6474581be 0x113c1aa84488e8f 0x1d2e12485488e93 0xa3a3a6c4a10915) (w 0x15342b6474f847a 0x1d4e22b84368ea3 0x171a3aac3910871 0x129a199c32d0666)) (q (w 0x150a3abc321062e 0x1441a24759890e 0x14323adc449088e 0xdfc1b9475d86c2) (w 0x1d8627b84de8ebf 0x1d8e00d831d0069 0x10ea3b2c4bf0a59 0xe2c2e347678226)))))) (q (q (q (q (q (w 0x41c21d438b8726 0x7c43ae47698662 0x13923b5c52d0a4a 0x7140b0476d8662) (w 0x6140bc876f8012 0x98c13682ca8ee3 0x1dd6082814c8ee7 0x12b6256841b0add)) (q (w 0x1dde177839f0685 0x23c04580170069 0x1de622b843a802f 0x53a3bdc2950ad9) (w 0x9242a2477d80de 0x12bc1c085148eff 0x12be1bf847c8703 0x158a3c0c37f0a29))) (q (q (w 0x1e0e2a1854904c6 0x152c3c2c4570b15 0x1e2606883e48f0f 0x1cda3c5c0d10299) (w 0xdf423f478d83aa 0x1e4622b847a8f1f 0x11ea3c9c2f907c9 0x7b40eb479588ca)) (q (w 0x1e6618483fc8f2f 0x13ca2e7c5cf05cd 0x31413e479b8902 0x1e7e03281508f3b) (w 0x12ba3d0c37908f9 0x165c2ca47a388ae 0x1e9e0ea86a28f4b 0xfea3d4c30907f1)))) (q (q (q (w 0x1ea43d5c3f9004a 0x1eb6011818c8f53 0xb0a3d7c28d051e 0x5743d647b18226) (w 0xf823d6c28d051e 0x69414847b385f2 0x1ede056828e8f6b 0x131c252819f0b09)) (q (w 0x1eee0be84a48f73 0x8fc2a247bd898e 0x172c17347bf8ab6 0x1f0615481608b97) (w 0x16523e1c37f08f1 0x9c18345998b32 0x1f1e25187c5894a 0x1a36251868d0951))) (q (q (w 0x1f2625f85970af9 0x11f23e5c579051d 0xfbc36047cd88ae 0x1f4622884ae8f9f) (w 0x151a3e9c1a309a1 0xce23eac55b047e 0x173417347d7807a 0x1f6e24085428fb3)) (q (w 0x124c24c81970979 0x1f7e201847a8fbb 0xb9a3f0c22302c1 0x48c22747158e2a) (w 0x19e617c86788fc7 0xd0a3f2c0d104f9 0x1f9e27684eb00a6 0x1fa628181e50b1d))))) (q (q (q (q (w 0xb9c2e685df0bde 0x114423c45cd86f6 0xb140f481d68fd7 0x1fbe05580088fdb) (w 0x12fc29247f187f6 0xa3c011828c8fe7 0x1fde02883428feb 0x1c6a36cc0a50db1)) (q (w 0xf5437a471b88e6 0x1b7e06b86de8ff3 0x22d2c5a50001 0x167c00045a78b4e) (w 0x16862d080008b3f 0x562000c5a30001 0x16cc0ac45a38b62 0xb9e2e482e682b3))) (q (q (w 0x16ea2d8c5f70bc1 0x17e42cf45b38bee 0xb9e2fc82e68b3f 0x172a2d0c5f50b41) (w 0x17c400045bb8bea 0x16962ef85a48003 0x16aa2e4c5df0fb1 0x17142d745ab8b8a)) (q (w 0x16e62e285b88b5f 0xdda2d3c5c50b4d 0x171621e83e70296 0x7c40ad84d30a59) (w 0x1aba2e5c7250a1a 0xd8429545df850a 0x12cc25a86b88bc3 0xb340f481d88be3)))) (q (q (q (w 0x76600380b105a2 0x17d62c786830871 0x1cf22e1c5a50b85 0xf2c2a445f78792) (w 0x7c428645f98a8a 0x169a341c5250a5a 0x1cf60a880cf0196 0x1f6616e845f0b21)) (q (w 0x171a3fdc5590f91 0x1da23fec2fb05e6 0xe243ed47ff88be 0x200605683b08fb7) (w 0x151a401c0b30761 0x169c2ed48058ac6 0x202625f876a900f 0xcca405c3050801))) (q (q (w 0xcc421b480d872e 0x204627a84ea901f 0x13cc409c1ed0a1d 0x205e00f8008902b) (w 0x17aa40cc5c90bd1 0x17242f7481b8b4e 0x2a400445038a06 0x207605f814c8bdf)) (q (w 0x145240fc4f70b19 0xe241fd451589ee 0x208e01084009043 0xe6a2e8c5d105fd) (w 0x1b42e348258e2a 0x15a40cd84b8904f 0x15342c548298ada 0x20b627b858a9057))))))) (q (q (q (q (q (q (w 0x17b42a687e90b15 0x11f42ddc37b0b76 0xc0426084a28bdb 0x20be03685a68fd3) (w 0x1fa2418c3010945 0xe0c17747e9890e 0x1a6618286989067 0xdda41ac4870f05)) (q (w 0x20de17d83e5001a 0xffa41cc48709d5 0x5f4148483b81ba 0xd3c1a68370907b) (w 0xf400685a6907f 0xe7201ec37506e2 0x21061f083e50132 0x2641ce803d0bb5))) (q (q (w 0x2102421c3e107ca 0xdfc23f47158e2a 0x141419d84ea9083 0xdd43eb8370908b) (w 0x202e070880a8faf 0x137a423c3ab0011 0x1652424c351069a 0x17dc3c1484b88e6)) (q (w 0x213e03485a6909b 0x2146254831b0949 0x1eb62b186a50f59 0x121c41c83550fcd) (w 0x215618283fe90a7 0xb44167825f04a1 0x216608d82ce90af 0x216e06d80d70011)))) (q (q (q (w 0x217622580b10765 0x217e25582f10945 0x762430c38907c1 0x72c28741d98166) (w 0x1a0a431c4f309d6 0x2082341c2e90982 0xe2429b4865817e 0x112a434c22910cf)) (q (w 0x924146486b868a 0x1bb610986ec90db 0x21be234846705dd 0x13ac27983611025) (w 0x1f5c2ea86c29027 0x206425d45d5869a 0x2066232847c8977 0x129425180270311))) (q (q (w 0xa4412e825290e3 0x165c40448738526 0xe5406583e69013 0x21de26482ee90eb) (w 0x21e6211841f05dd 0x75a43dc40308fd 0x13ac2798509009e 0x20c6262883090fb)) (q (w 0x21fe230840508f1 0x220625183190f8d 0x10a6215842905dd 0x19ea441c46308f9) (w 0x1caa33dc3cf06b6 0x22162cb82eb0992 0x112242ec85d088d 0x1a42cd48878232))))) (q (q (q (q (w 0x222e2d285b69113 0x10142e485e90fb9 0x2bc12847dd8812 0x175a446c2cb059e) (w 0x1a4036888f8b4e 0xbe443a83750fae 0x224e24185329123 0xa4a408c32b1021)) (q (w 0x127c1fe4895848e 0x16142c082910796 0x160244bc2a701ba 0xe241fe48998542) (w 0xb7c11d82cc9137 0x227e1528584913b 0x1582450c02f01f5 0x1452451c4d102ba))) (q (q (w 0xe3c40648a586fe 0x20361bc852c871f 0x128a39cc0250e71 0xe443d948a787da) (w 0x1f2e3e585449153 0x2262455c3790a55 0x88c29548998ab6 0xb2a457c379115b)) (q (w 0x21c2458c2490396 0xebc2a448b38f72 0x22de112852c916b 0x14be28582230a5d) (w 0x111a45cc0c50299 0xb3245dc36106ae 0x90c2a348bd8492 0x21fc42148bf8ab6)))) (q (q (q (w 0x11ec23087149087 0x1c56421837d06f6 0x1512421c88f0671 0x1eba401c5431006) (w 0x1414177487f8492 0x23062af8580911f 0x230e26584bf0319 0x22ca456c5071159)) (q (w 0x1cf2459c585054e 0xb32462c14f0206 0x232613188c784da 0x163a465c86f0895) (w 0x5a424a48cd8a9a 0x3440a84169896a 0x233e1788492896b 0x155e2e485f30aad))) (q (q (w 0x155a2f9c3550e41 0x150a12dc25b0786 0x23461d083c38ab2 0x96e2c8825b0b15) (w 0x234e1d78121089d 0x14b246ac3a50a85 0x97c12748d7834a 0x236e12682d091b3)) (q (w 0x8da122c2450a8d 0x12fc45942378b82 0x6ec27245c18b26 0x23761d788868377) (w 0x161246fc3c70769 0x622470c4c70556 0xe441f148e3833a 0x239e1c883e091cb)))))) (q (q (q (q (q (w 0xa32474c6a30599 0xf442b048eb8452 0x8c056800891db 0x83c0c2848891df) (w 0x147c10648f183a2 0x6cc0fd48f389de 0x23de0e882d091eb 0x13ca47cc41b0f21)) (q (w 0x43c2d348fb890e 0x4442d248fd8216 0x97c16848ff821a 0x8144714901859e) (w 0x8842954205803e 0xf441e3854291c7 0x24160d1820a9207 0x832483c073041d))) (q (q (w 0x74416749098442 0x243624389029217 0x243e24e8523041d 0x1d32488c21b0419) (w 0x1bf4108474d8a62 0x2c422346fd841e 0x165c3f949138896 0x245606381508fe7)) (q (w 0x200248bc1790949 0xd5c1a14801878e 0xb3248cc4f309da 0x28c0a4491b849a) (w 0xc9c00b40a3828a 0x63a48ec08f035e 0x121c40a491f8346 0xc9417748159072)))) (q (q (q (w 0x2435188b49243 0x90c2ad85449247 0x159e2b3858a924b 0x82a3edc7db0ec1) (w 0x2bc165492782f2 0x41c0a74929859e 0x1cac451872e9257 0xfe447783fe9147)) (q (w 0x56c10d86e2925b 0xbbc1e78448925f 0x24ce12f82e49263 0x237c1ff493583de) (w 0x150c131824e926f 0x13fc2c649398a92 0x24ee18c830889ff 0xeac49ec40107f6))) (q (q (w 0x25061d48548927f 0xea42a182630a91 0x250c12785489287 0x73c42b49458752) (w 0x24c63a48930928f 0x149a4a4c1830521 0x68c0c4494b83da 0x143a4a6c4a30952)) (q (w 0x1e5c275494f86c2 0xc04177479789e6 0x254e118827a92a3 0x10041fd80211275) (w 0x25560fa850e9277 0x255e00f80210951 0x10041fd83011261 0x256618083fe9263))))) (q (q (q (q (w 0x151a475c16311d5 0xb5c15e495b815a 0x1b9c447422b8456 0x1c9e0b18726911f) (w 0x14d24aec49f0319 0x24842bf495f8906 0x11042ca49218d5e 0x13b41ab84f292c3)) (q (w 0x16541f4880292c7 0x240c2a1833b12cb 0x18cc37f866892cf 0x189404480650f02) (w 0x12ac27584f506ca 0x6a40d7890305de 0x146a4b4c32509a2 0xbe41ba496b86fe))) (q (q (w 0x7444b3896892db 0x93c48182ef0366 0x2cc19284d102ba 0x198a4b3c5450a86) (w 0x1bc0a849698f22 0x25c63c8864692df 0xbba4b4c84112d1 0x25ce481832512c6)) (q (w 0x25ca4bac0d107c5 0x72c278496792ce 0x10b415581610a12 0x13c612e82e90676) (w 0xdfc4b9c06f06e9 0x13c44b0886292ef 0x15fc35789030752 0x15142a180b312ce)))) (q (q (q (w 0x13c6481854312ca 0x12ac3c089750cb1 0x19643c086328cb3 0x20e444084f50956) (w 0x16541f488030882 0x100c2a18389091e 0xd741c346599206 0xfa4401844109d6)) (q (w 0x165418f89030a86 0x15fa278c65909e2 0xbbc26786e7034a 0x13cc49281cb02c2) (w 0x200c42284411242 0x240c27887a507d2 0x13c62a285430166 0xb3a32cc50709d9))) (q (q (w 0x7d427987f78fee 0x258c17783a509da 0x1cfc12e81610396 0x151405985810d5e) (w 0x200a431c54309e2 0x1fda401c54312c2 0x218c17588030752 0x258c27984ed03ea)) (q (w 0x9740b086af0396 0x2cc278873f0b02 0xdda278c5450a86 0x19404446af85f2) (w 0x13b44aa82ce8fef 0x16942de480392c6 0x205a490c1bd10c7 0x205e106820b0092)))))))) (q (q (q (q (q (q (q (w 0x70c494c2cf1252 0x25860e1816092ab 0x205a4b2c21b102d 0x36414949678432) (w 0x86410549758302 0x15142fc86a492f3 0x25f6198864692f7 0x25fe16881e90599)) (q (w 0x67c12e8283055d 0x260e42883069303 0x19124c2c4870951 0x12924c3c64905f2) (w 0x9941654989890e 0x6940cf820a9317 0x8440e386fc931b 0x70c38582ce931f))) (q (q (w 0x262e12e898a9323 0x188e311841b0bf5 0x264e332841b0c09 0x184a4cac25d0525) (w 0xcc41b8499788b2 0x266e19883729333 0xd124cec3ad1279 0xa4a1a2c44f0e92)) (q (w 0x119430c499f8302 0x120c31749a188ae 0x2341af80629347 0x13438d435f810a) (w 0x269e038820c934b 0x67c10749a9839e 0x26b60e889189357 0x26be48d80b10a8d)))) (q (q (q (w 0x26c64ab8185041d 0x224d9c177120d 0x1cc10449b580e2 0x26e610e8177136f) (w 0x26ee00e8023041d 0x26f6148828d0fde 0x1f4a4dfc1c70cb1 0x27062bf8581064a)) (q (w 0xf4417587d30b09 0x112a4e1c9c10ac2 0x13aa4e2c341023a 0xb324e3c4ed00a6) (w 0x98c1368773009e 0x7b40f8820a9393 0x83c02581da9397 0x67c0ad898d139b))) (q (q (w 0x12fc29349cf834a 0x496028812493a3 0x10ea4e9c3ef0521 0xe1417749d58662) (w 0x276619284d493af 0x1a124edc1b709c1 0x12924eec3250632 0x11cc49849df898e)) (q (w 0x27864bd828e9263 0x2224f1c1af0111 0xbba4f2c19d0342 0x12624f3c5050982) (w 0x103430749e98906 0x106c301460f8816 0x14fc059825293d7 0x27ac32e49ed84c6))))) (q (q (q (q (w 0x98c146460f8c1e 0xfe418d87a88cbb 0x27be025820a93d7 0xa4414680ab04a5) (w 0x27be4f7820e93e3 0x1bbc2bf83d1111d 0x68c10743d18b0a 0x132c377488f8352)) (q (w 0xb3c0e787ee93e7 0x11c03149f5859a 0x27e605f80fa93ef 0x27ee2e780670b4d) (w 0x10ba4fec05d05dd 0x20024ffc3d3016e 0x11cc35d43eb87d6 0x14be1c1852e8d77))) (q (q (w 0x267a400c1c71221 0x56c4f9499f81c2 0x225e20f889693e7 0x251a4d7c24d135d) (w 0x165c4f94947800e 0x17e42b1854493e7 0x208e00e88229403 0x1122501c18110e5)) (q (w 0x121c3e24a0588a2 0x120c24a47c58d0a 0x9c24f891e940f 0x27bc0f681da9413) (w 0xba42864a0b8416 0x283e2cb852a941b 0xa42508c30907fd 0x28342694a13803a)))) (q (q (q (w 0x8fc125876e941b 0x285627b84e08edf 0x135250bc04f102d 0x22428c4a510a2) (w 0x286e1258a1980e6 0x287625582f104d5 0x75a50fc5410915 0x288627684eb00a6)) (q (w 0xa3a511c1810011 0x143a512c57f04c6 0x12a2513c4ed12c6 0xcc421e49839306) (w 0x28ae0e889289453 0xb32516c1c70415 0x3741474a2f8152 0x28ce124897a9463))) (q (q (w 0x21b4500817d0911 0x6744364a358492 0x8ec0b04a3790fe 0x28ee1e585609473) (w 0x18d233ac54d0ce9 0xea42a14a3d8a9a 0x29061d487aa947f 0x290e08181010b4d)) (q (w 0x112a061c0c30b4d 0xb8451c4a45823e 0x842523c2d1059e 0x9241654a4980e6) (w 0x21b4011828e9497 0x28e41474a4d8492 0x1c82527c02302f6 0x1c861fd84010632)))))) (q (q (q (q (q (w 0x129a528c2190419 0x3e2529c489060a 0x7c5094a5581b2 0xc8418f85849427) (w 0x295e0388210863f 0x1586124823b0ac1 0x296616880490e15 0x269a52dc1810421)) (q (w 0x29641654a5d8442 0x297e0f789ee94b3 0x298651381f109d9 0x1bba531c221041d) (w 0x37c1474a0d941a 0x299e0c1828c94cb 0x205a502c3891409 0x8c413e4a698242))) (q (q (w 0x67c14382ac94d7 0x16143e484a704d2 0x12fc2cb83ef07ee 0x262c4c68160850f) (w 0xa84152816094db 0x231e463877e94df 0x1c6a538c473060d 0x1602539c04f00a6)) (q (w 0x3fc1614a75855a 0x5d41484a778896 0x8f41464a798546 0x29f6082861894f7) (w 0x21c253fc14f0d36 0x120c32f4a81897e 0x29f60898a7c9507 0x24542c18f13dd)))) (q (q (q (w 0x3440628602950f 0x7c0ed820c8c07 0x41c3094a898006 0x17f4063862a9517) (w 0x1c8422446038c06 0x18ae23983a90e92 0x1c8618d83250d75 0x17dc35d849b13d5)) (q (w 0x1c6c39082ef0be6 0xea423984490e92 0x27ae03783768e43 0x287c1684a8d85f2) (w 0x1f8c09181d509e6 0x13a43a54a1f8b26 0x48446983af05a2 0x1c7c34948d38b26))) (q (q (w 0x2a3e2c983a91046 0x147e276851f14c1 0x143a4adc7ef12b5 0x165c4e84a9186ca) (w 0x2724517800893a3 0xa34147802304da 0x276a517c26304d2 0x1c1274a9389ee)) (q (w 0x21c0d38226952b 0x9242a340878116 0x2cc05583fa834f 0x57c39442278b26) (w 0x2a5e0bb820e8e53 0x1a8a54cc4610b91 0x2a6e4f7820f00e6 0x173a38ec37f0e39))))) (q (q (q (q (w 0x13ca54ec46308c2 0x105c3c74a9f8682 0x2a662318a988f1f 0x2a860c380d90521) (w 0x245a551c53113e1 0x9041664aa58986 0x5c2554c117154f 0x223c4284aab8026)) (q (w 0x159c23c4aad894a 0xa6414b85a88acf 0x29660e78a588b53 0x2802557c1170011) (w 0xc343eb47738ee6 0x2ac60e9820c8faf 0x27bc4de4ab38e0e 0x1d7a55ac183137b))) (q (q (w 0x287a55bc7811022 0x6041074a1f8682 0x104c23d4ab99426 0x2af611089ee9577) (w 0x15fa55fc10f0b35 0x5e44ef4ac1897e 0x2b0e10d816093bf 0x100c4204ac5843e)) (q (w 0x141419d84ee958f 0x15242fc83b09593 0x2b2e0ce818e8763 0x822566c1630501) (w 0x3342cd4acf82c6 0xb7408282be95a3 0x247e00f891e85bb 0x14aa569c4290b09)))) (q (q (q (w 0x3340a84ad58f42 0x126418784bc95af 0x59413d4ad9892a 0x52c1404adb8532) (w 0x42c55f4add83fe 0x2b7e27b8516957f 0x594570cabf0b45 0x8ac56e82db02d6)) (q (w 0x2b42115c2c3057a 0x105c23c4ad18192 0x2b8e22b858e95bb 0x1212572c1b70579) (w 0x7f22d8c5a30b62 0x2cc1274ae78426 0x2bae243898295d3 0xb9e17385dd0839))) (q (q (w 0x10760f381f109dd 0x14ac296850b10ed 0x21de1c189d68bbb 0x8943f045dd8bba) (w 0xbd41be83708fc3 0xbd62eb85cf0672 0x270a19cc4831429 0x1eea4ebc9c104c6)) (q (w 0x58c24b47bb835a 0x13041c2852c95db 0x1314215858495df 0x17ac56c4af1854e) (w 0x97c132828c8bd7 0x1c3e198870e84cb 0x149a56cc17513e1 0x170c11c43d187a2))))))) (q (q (q (q (q (q (w 0x170e22b86648473 0x28e2579c01901f1 0x216257aca470386 0x7a41724859839e) (w 0x1e5257bc2cd05a2 0x194457cc6150816 0x16842d6811495f7 0x16b603784b48b43)) (q (w 0x54257dc15515f5 0x3fc3be4afd817e 0x7d40f682ce95ff 0x2c0e3ca86149603) (w 0x2c160b084cb0c65 0x8e2583c20f0c49 0x132c296409b8136 0x2c2624389628473))) (q (q (w 0x1c02284c50909dd 0x132c1e8470185f2 0x1f7c2c043d1844a 0x2c364c886249617) (w 0x1a4a524c1d11491 0x10241f24b0f82c6 0x24244eb4b1185e6 0xb92589c5930306)) (q (w 0xac52a4b158476 0x16042b083d90012 0x295615386e50b26 0xa3c13680ed0b01) (w 0xa9c2c98af7059a 0x73c589821081db 0x88c2ee4b1380e2 0x14260e585088bbb)))) (q (q (q (w 0x171a58bc96f0c49 0x1b458cc37b080a 0x11f423d81030202 0x1194588814d02a2) (w 0x18a40aa80d10c2a 0x40e3ef8a548203 0x33c065837d1631 0x2c4c58b847d08f6)) (q (w 0xa9c1248103006e 0x40e0aa861508ca 0xa3c07680bf0e8d 0x4040aa82a70206) (w 0x136429a40ed95f6 0x40e4e481608203 0x11fc0a883df06e9 0xcac0d9879a89b3))) (q (q (w 0xbe454681ff0932 0x131c253479b82da 0x4e409882cc9393 0xf3c192842c94ab) (w 0x294257dc5810afe 0x1a8c4764b138386 0x223c54b85850afe 0x2a5e5898161043a)) (q (w 0x84448481851381 0x14ac4eb49098b26 0x1fc04089b1041e 0x7440a3848d0a1a) (w 0xbb400489090592 0x15fc57d8325085a 0x98413182410b02 0x164c42c8a970486))))) (q (q (q (q (w 0x27f40a3407f9626 0x10b4451824d0176 0x180c4b74081823e 0x1222216c625064b) (w 0xe942a1844d09d2 0xf7421648a38ab2 0x24264208632885b 0x51a216c0ed0859)) (q (w 0x275e130826315f6 0x20405288a304a1 0x47c4eb82cf028e 0x133c263886f0b26) (w 0x1dc0e189d702c2 0x164c076807f059e 0x2061ee8475023e 0xb140b0821d1209))) (q (q (w 0x582267c2df05c2 0x1dc0e184cb13ae 0x133c03f82cf0102 0x11d408f859301da) (w 0x286403f407787ba 0x269c004407f90b2 0xb140b089b9043a 0x23b4126807f05c2)) (q (w 0x1dc2c2857f04c6 0x3b42c983dd085a 0x1fe1ee832480ef 0x19448a87e50bf9) (w 0x69403f8625041e 0xa5412e82ad033e 0x1de11480ed00ee 0x180a03fc29b0c01)))) (q (q (q (w 0x18a403f827d07ba 0x55c11480ed00ee 0x72c32c407781da 0xa6e0638b168103) (w 0x1802192c0c712dd 0x5d4107442d8536 0x27bc50c44cf843a 0x8740ba84cf0bfb)) (q (w 0x11d408f824715ea 0x1dc21683dd02ae 0x1ed4107407781da 0x5b40fe442d82ea) (w 0xd2c03589fa8c07 0x10ec49583970776 0x11f423d83110872 0x18741cbc10708b2))) (q (q (w 0xa7c0b046718ce2 0x228e14782a30fcb 0x164c26582250a4d 0x2036255880c920b) (w 0x19324d3c7cd0c8d 0xcc43bc49b9895e 0x27ee57f862493af 0x18524fec3d90db1)) (q (w 0x191c0378a979256 0x187c083866295eb 0x19142398af495f7 0x3b607681550c4a) (w 0x2bd615482ab02c1 0x63258cc37b0b8d 0x109c44b80b915e6 0x1acc06e82910346)))))) (q (q (q (q (q (w 0x278244bc2a70b26 0xa42579c249090e 0x164c15182250dc2 0x228e51c88a28dc3) (w 0x185458dc105029d 0x18940378155163b 0x191a076c0ed0c6e 0x161258fc06f0d36)) (q (w 0x3443164b21897e 0x4342e34b238ca6 0x17362e6858a964b 0x161421587c511d9) (w 0x1f1625f85931582 0x49a476c1c9059d 0x196a593c003000a 0x185e3298617072e))) (q (q (w 0x3ec07983d30db1 0xf4e01580d90fea 0x4fa32dc379011d 0x2ca617082cf03d6) (w 0x53a476c2e111d9 0x140964b2b81fe 0x13242c24b2d8006 0x2cbe2c9842905de)) (q (w 0x1a5a598c4cb0b09 0x2e40a04697815e 0xa8c45040b988ce 0x70437f82fe9143) (w 0x23fc2d385bd0ba6 0xff2599c10d0222 0x27b40d1801912ba 0x28c42c0829101f6)))) (q (q (q (w 0x164c21382a70d66 0x8fc518495d81ba 0xa8c41e49ed853e 0x1b1c3fa8008907b) (w 0x22b62c988ac8feb 0x7fa3d7c29f0f5d 0x23ae0db8ae511d6 0x28c259ac3830d0d)) (q (w 0x225c2c085618ac2 0x225e2c98427054e 0x225c14883d31185 0x3742c982a70d66) (w 0x228459a86e087a7 0x22042e048c381ba 0xdf456e4b35897e 0x10ec1c7843895bb))) (q (q (w 0x3dc4fe8a30871f 0x109c15388970b02 0x2cc244bc0dd0b26 0x1602598c5930556) (w 0x2b5259bc2a90ab6 0x164c1e84b3989ea 0x1f1425f8a2487a3 0x115422985ce9677)) (q (w 0x2cfe22b8660967b 0x7ce17181f30281 0x2ba62a18ae90a89 0x22325a0c5930d7d) (w 0x7d42764b438396 0x11e41bd838a968b 0x7fa1c5cadd101e 0x5b40db8b4780de))))) (q (q (q (q (w 0x1c0426e81fe9693 0x192c0b6806f151a 0xefc57144dd8c4a 0x166c16786c305a6) (w 0x6e404e80ff06f6 0xdcc18582fd0366 0xddc0ff87530ef2 0x11cc03786470662)) (q (w 0x2d2431b84dd0c8a 0x1924325862502da 0x18a4037879a89bb 0xbf459947018c92) (w 0xdcc1bb876706fa 0x96a3cdc4570ef2 0xc3c1b484790ace 0x13d424a84990a62))) (q (q (w 0x13cc27784810916 0x115c3cd832b065a 0x180c0ff81b303be 0x1914239806f0c8e) (w 0x18a4324816d0e02 0x18a431284dd09ae 0xc3e2c988ae84b7 0x640b18ae70119)) (q (w 0xde44a684a912ae 0x229432644dd85e2 0x109c45985c10956 0x159e2c9843108ea) (w 0xdfc28a885f06e9 0x191c2398b350c9a 0x1894037825b0ace 0xddc26e83728acf)))) (q (q (q (w 0x1fac22644dd8c4a 0xf8c07f83690712 0x34420581530f12 0xcc432384730c8a) (w 0x159c32884dd0656 0x1bc12d862901da 0x130c0b043698c4a 0xb44292830f0486)) (q (w 0x3fc31b84f50366 0x137c272864d06f2 0x1d7c1b987790ece 0x1bc2c9833108ae) (w 0x114422645678902 0x1c061b984790656 0x11cc32280d1162d 0xda424685670c8e))) (q (q (w 0x1894325825b0c52 0x1374408878086d3 0x1704255864d0acf 0x10c423a84271166) (w 0xda412d80ed0b26 0x22ca3cdc62500de 0x159a3f5c5931102 0x2cd432687eb0956)) (q (w 0x3b43cd864708e6 0x1894037836904b6 0x5845a186368f37 0x14d415482d30462) (w 0x164c39186b315c6 0x1c8e21386290c9e 0x5ac1c781131665 0x140427781b303fe))))))))) (q (q (q (q (q (q (q (q (w 0xdd4195830d09ea 0xdfc3af87c30f02 0x1c8c25584bf0c9a 0xf7421388e108ae) (w 0x135c2c9843108ea 0x193c240862500de 0xda412d879b090e 0xe24226416b8c52)) (q (w 0x1e6e25a86448e47 0x5ac3e1c64708e6 0x5ae314862500de 0x115c32788d50c8d) (w 0x16342c8854b0a9a 0x172412a815903c6 0x279c26183b902c2 0xdd4326837b06fa))) (q (q (w 0x12a425582f10ace 0x7fc0b18165094a 0x6cc27a81ed03f6 0x137419584f309d6) (w 0xe3a0fdc6290c4a 0xb3407f8153019a 0x115c5718add05a6 0x8c431b87c30a9a)) (q (w 0x193c2a685350452 0x18a40fd8481090e 0x7ee328862500de 0x7ea1c7c7a712c5) (w 0xda412d80ed02d6 0x2cd421385c082d7 0x65c40d84bc83f7 0x124c19a837d02de)))) (q (q (q (w 0x2a344b6887513d2 0x257212dc48305f2 0x144412d864507a6 0x5ac037856501da) (w 0x11cc323425b8c4a 0x25b4198864506d3 0x96c326837f0ebe 0x189212dc62500de)) (q (w 0x2afc0a943b980de 0x85c14885bf017e 0x78c0b1816f02ce 0x6dc475869d03fe) (w 0x28dc4f9887e82cf 0xdfc32681670c6e 0x1894324864b12da 0x25742b08b4083c7))) (q (q (w 0x191210bc2a711a2 0x193c1dc821703c6 0x5ac07682a704b6 0x78e244864b0c92) (w 0x5bc10bc38d0b8d 0xf8419a832f06fa 0x2a344b6887513d2 0x228a12dc2f90816)) (q (w 0x13d431b830f1186 0x139426f864d036e 0x191c198899b0ebe 0x96c322847301ba) (w 0x96e312848300de 0x18dc2a5877b02cd 0xdfc1c4874b0a86 0x102c17c837507c2))))) (q (q (q (q (w 0x122412d864f0772 0x78c32880ed02d6 0x59e32486250c96 0x7b43878a4b0c6d) (w 0x58418784f503ea 0xdcc3af864d1186 0x11cc4f686470662 0xee431281670c8a)) (q (w 0x78c328825b0c9e 0x3b40b586490c96 0x2cbc460816082cf 0x141c28283d10852) (w 0xcac1bf84eb0c9a 0xbe42c98a8d06ea 0x5ac31282a703c7 0xcbe44b895c84b7))) (q (q (w 0xee412d83d18c8a 0x59c324816b01da 0xdc3cb425b8916 0x141c37085a71146) (w 0xe34275864d0b9e 0xdec1be80bf019e 0xf84195837906fe 0x2a341ba887507ca)) (q (w 0x102c03782f90c4a 0x122c32786490c4a 0x15343c243b98ca2 0x12f627684f507a7) (w 0x5840e587b10c6d 0xa4411482a3053e 0x6cc0ff81630526 0x3740378647097a)))) (q (q (q (w 0x19441dc864508e6 0x5ac327848b04b6 0x15fa12dc1670c4a 0x58c255828d0a7a) (w 0x78c24084990926 0xf4417c82a70b26 0x5ac31280ed00de 0x58411f87ae83c7)) (q (w 0x2fc32688ad0dc2 0x25b41f2837906fe 0x1944205864905f2 0x59c12d81e300de) (w 0xee6312816b0c92 0x209427a85530b15 0xcac196809909de 0x115c3bc8add0872))) (q (q (w 0x7fc08981b302a6 0xa4412481630c6e 0x191c06e85311462 0x15b21e8c64508e6) (w 0x26441283bb0aa6 0x1de456e8439065a 0x14c4089815308ae 0x137632284730c8e)) (q (w 0x1ccc1708b2705a1 0x18dc12488b10396 0xa54151816109ba 0x374239862507a2) (w 0x1bc1dc864513da 0x189412d81e30ca2 0x59e0b3864902d6 0x11d20f1c1b70f61)))))) (q (q (q (q (q (w 0x96e0b580ed065e 0x1e040ff84db0ebd 0x260c32684ab02c6 0x189424681fb0fd6) (w 0x14bc0b043b98c96 0x129c2ad842902fa 0x164c25f8ac10b0a 0xf460b582a702ce)) (q (w 0x11cc3f584ab0a29 0x72408144dd86fe 0x1274091857f05a2 0x1b94436800902fa) (w 0x120454986370492 0xee41e8864d09ba 0x96c2398a7100de 0x2a842c98af10c4a))) (q (q (w 0x192c0b58167054e 0xa9c2c98b3a8207 0x19342558ab684b7 0x7fa0fdc1fb0fd6) (w 0x14d431b81530576 0x152c51780bf02c6 0x2b043e2825b094e 0x2bc41838625097e)) (q (w 0x96e1538aa10b26 0x193415dc37f09b1 0x193c0fd848104b6 0x96e312806f0c8a) (w 0x1bc12d848703f5 0x3b419781030c4a 0x1bda081c16b02ce 0x33c0ff81fd0332)))) (q (q (q (w 0xf941f0839500de 0x1294251816305e2 0x15b42a8856f0956 0x7ee325864f091a) (w 0x151425582830949 0xa542b6854b0ade 0xc744fc83e484b7 0x22043e384a305e2)) (q (w 0x12342a685690956 0x2802197c6450c9e 0x18dc124877f145e 0x260c0b181ff036e) (w 0x2fc58b43b98c4a 0x136611f828f07a3 0xb5c16d82fb15c1 0x8a457283e502a6))) (q (q (w 0xa441468637017e 0x192c0c8817d146a 0x1624187847889bb 0x2a4c4ed864d09ea) (w 0x48c168447991d6 0x1b943fa800903d2 0x58423c86370492 0xee424084d909ba)) (q (w 0x2a8423a806f065e 0x102c0b3816b01da 0x40c31286510c8a 0x6e41c5432f8c96) (w 0xcc422b883709ca 0x1bb4326438b8816 0x164c549869d13b6 0x69c221897e8773))))) (q (q (q (q (w 0x1bc1dc86370492 0x12ac240838b0c8e 0x15bc0b0825b0a96 0xa8c14f81fb0ada) (w 0x1914205832f052a 0x40c328816702d6 0x7fa0fdc64b0c4a 0x193c2a6858b0202)) (q (w 0x78c31b41018ca2 0x8a40b181010492 0x191c06e8a310522 0x100c44d410188e6) (w 0xddc3a8875305e2 0x78a197c6510c9e 0x28cc4bd86370452 0xb2c0fa852683c7))) (q (q (w 0x7fc0fe81b30426 0x1d7c326438b8b26 0x1cd40b1849d0716 0x78c3b386370492) (w 0xa8c14f8161065e 0xcc422b8101052a 0x11cc06e806f0c8e 0x40c0b3816b03f6)) (q (w 0x10f2080c64b0c4a 0x1c020f1c111066e 0xbcc07f803f1632 0xe241ca838d05f6) (w 0xf8c1f2815303fe 0xa3c14680bf02c6 0xa2418e80fa83f7 0x260c25187c71102)))) (q (q (q (w 0x7ec11485350902 0x3b42a685690956 0x1944322840b0c9e 0x189423a806f0206) (w 0x3b60b581671542 0x102c07682950ea1 0x40c32786510c8a 0x12042a6853481db)) (q (w 0x58c0ff81b3097a 0x37451882910452 0x193c23986470ca2 0x13bc28988f483f7) (w 0xcac19684f50a06 0x2b74209856b0b16 0x115c3a8854d065e 0xa8c14f816103ba))) (q (q (w 0x1bc32381fb052a 0x193c076847301ba 0x40c328816b0c4a 0x22076c10109ae) (w 0x11041a085490496 0x1bc0ff81b311f6 0x260c0b1862508ea 0x3b4243816b1542)) (q (w 0x102c12d81670202 0x40c328816b0c8a 0x4040b380ed090e 0x23ec195877883bb) (w 0x96e0d982c283f7 0x18dc114811303f6 0x3743238af313c2 0x3b424381dd08e6))))))) (q (q (q (q (q (q (w 0x404081816702d6 0x4060f3816081db 0x5b450341038352 0x5ae21a853882cf) (w 0x77620582f90f11 0x12ba0fdc18910a1 0x1b1c093432d88ca 0x229c3dc432f859a)) (q (w 0xbe433443378b26 0xee620d86428717 0x191c21ac69b0c6d 0x3fc239889d0883) (w 0x11e6192814f0c8a 0x12f647d81ed1071 0x17fa26cc9a108f5 0x11cc4c943b98772))) (q (q (w 0x119430f44dd8c1e 0x144e05f896e8a07 0x11ec23e837f0cfd 0x11cc14d86448a5f) (w 0xa6e0fc80ed0c02 0x11cc58f455192e2 0x18042a8840d0c8a 0x15460fc80ed0c6e)) (q (w 0x191c0378479152d 0x7e407686010536 0x1dc0f581448537 0x47c32282cd059e) (w 0x191c30a847305c2 0x1de228845708ca 0x19341878b2b1601 0x1dc037847d095e)))) (q (q (q (w 0x1de2a8829b02c2 0x7e407683250c01 0x227c26589b88537 0x25c4201841b0ca2) (w 0x1914239864708ae 0x3b430085930536 0x1cd203bc07703f2 0x240c3c1429b803a)) (q (w 0xc964d0852e861f 0x11e61dc87750c45 0x140a2a8c35b08d5 0xdd2281c47f06fe) (w 0xbc44bb455386fe 0x159e42086768ac3 0x13ca2c4caff059d 0x265c31d45bf83aa))) (q (q (w 0x183e26186ee8b83 0x188e30981070c75 0x186233fc0d50e9d 0x1292370c7750d02) (w 0x1c060be86ed8352 0xbb419d881310b9 0x1d3e0ea80088e1f 0xd23bdc7190cc5)) (q (w 0xc8e042808b0646 0x29023c0c1f71521 0xb7c554478988e6 0x1ebe2cb8ac08f4f) (w 0xcda3d8c11b11d9 0xa845124337898e 0x1f0e11d88c68f73 0x256a3e2c24d11a5))))) (q (q (q (q (w 0x56c54347eb800a 0x1c3e422870e9023 0xecc1e482ed10d5 0x8449b43b3868a) (w 0x7b40b0481b9046 0x111c1258124906f 0x289a092c5490892 0x91c004485d83ea)) (q (w 0x21ae0c1885090bf 0x8da31cc40b0c71 0x283437140018002 0x225e0e3820c846f) (w 0x111a44dc15d15b1 0x100c410489d8752 0xea442681249043 0x21364e6820a824b))) (q (q (w 0xbc429c87270931 0x12661fd83ff0712 0x27d2393c24714c9 0x120c24c48a78152) (w 0x22c60ba89ee915f 0x2692459c24b14c9 0x2306539820d102e 0x1b22461c0711561)) (q (w 0x152c2b648c781be 0x22402b815691a7 0x4dc04448d5811a 0x1f0c5004137811a) (w 0x9243c688eb8912 0x92439887348f1b 0x91c06f87328e63 0xfec434873291db)))) (q (q (q (w 0x193c322854d01ba 0x22ba434c40b0806 0x2cc43948af81ba 0x115c38c48f58526) (w 0x18141cb860c8e33 0xe5c33548fb8bf6 0x1b221cbc61b0cbe 0x106c322860101ba)) (q (w 0x3ca335c4030816 0x1912079c0b502aa 0x1b26201840b07f6 0x11e605f80dd08f1) (w 0x3741dc86811325 0x74c54f43b9817e 0x4fe0aa813e926f 0x256e0e8824705a1))) (q (q (w 0x51a4aec02f01e5 0x92c45a497784c2 0x11ec4108438916b 0x25ee0a680bf1043) (w 0x28424c9c4af0ced 0xf1e1da82eb078e 0xb4416786591629 0xbdc59e465983aa)) (q (w 0x32c473847b0b4e 0x191420588e5019e 0x1e3401b86490c9e 0x18663ca861885ef) (w 0x188217bc2f70c8d 0x106c08388fb115e 0x268423d897b0806 0xe5e31283970ce2)))))) (q (q (q (q (q (w 0x186c31088af0c39 0x100c20d81070bf6 0x19644d0847b12f6 0x188617b85990916) (w 0x126232cc8690c01 0x126620184830a26 0x144424c8b3f0bd9 0x51a24cc4170826)) (q (w 0xed41e682e10792 0x1ccc1fd88a11472 0x17b602b80dd02aa 0x19f2306c0070c1a) (w 0x106c30684990bda 0x166431287910806 0xbde31082f7000e 0x166424cc1cf14b9))) (q (q (w 0x106c32c42f785ee 0x834306c7910bdb 0x1c1c0ea85950a3e 0x191c3c682f70916) (w 0x1886476800885ef 0x191232cc95b0011 0x1cce3c886718816 0x192432789e90c95)) (q (w 0x1e4420183ff05e2 0x2406f889502c6 0xbdc30686590e66 0xb440e888ea8c1b) (w 0x152c57148698492 0x21a439880090fd6 0x183412482cd05a6 0x1e4217bc64705ee)))) (q (q (q (w 0xf1c49e460d8816 0x1fae00383d1078f 0x20821e3c3b9078d 0x1e4422b83b90226) (w 0xbdc31b860d0c8a 0x183610f88b085ef 0x147e0e9851f1565 0x21a610f81750415)) (q (w 0x191a44ac507125d 0x224c32542f785ee 0x211c32248938c92 0x124432583e10682) (w 0x112c1c485330906 0x11ec2b484510892 0x193c2f684918a9a 0xd0400445ed8c92))) (q (q (w 0x102c32288c7089e 0x17b417b48a18806 0x124624886488bdb 0xe24449851f0b29) (w 0x180400480dd0d92 0x102c20d866b0c8a 0x122c327854d0922 0x147e0aa80f68923)) (q (w 0x17b2335c0b30f6d 0x3e2248c2f70922 0x2218cc319063a 0x261c1f045ed8f1a) (w 0xe241d486450816 0x1e3617b84910892 0xb341d787f9034d 0x1e0a2f6c2490bda))))) (q (q (q (q (w 0x228423c848908ce 0x102c32283a907f6 0x12442f6847b0806 0xbde3c6845105ee) (w 0xce26680330651 0x102c30b881d07f5 0x2684312847b0806 0x136223cc0ff0236)) (q (w 0x18843388009022e 0xe5c323449185ee 0x1c08d8479076e 0x19121cbc2f70922) (w 0xede20586c90772 0xedc32280b1078d 0xbdc1cb89710816 0xbdc0278a5c872f))) (q (q (w 0x191a1cbc599072e 0x2c436443b78e66 0xe5c4b880090bde 0x48c004439785ee) (w 0x185223cc121078f 0x2974312446588ca 0x136608e8b028923 0x17b600481191605)) (q (w 0xb0430a461789b2 0x3fc24886370c96 0x231c004811d009e 0x185c201840b0c8a) (w 0xbdc2cc839708f2 0xe5e205847a8583 0xeda23cc1210011 0x16640278a5d0fd6)))) (q (q (q (w 0x24f41db461785ee 0x185c00480b10152 0x1c142f6461785ee 0x231c00445ed8916) (w 0x17b4201840b0c8a 0xbdc16086170e0a 0x13c3b942c18916 0x1d2c3bf80b10012)) (q (w 0x122416082f70492 0xee422b88208bdb 0xedc17b83b981fe 0x17b64b885ed0c8e) (w 0x185e05780b10a91 0x22092c11d0249 0x185c322840b09b2 0x17b416082f70912))) (q (q (w 0x1364092800889b3 0x12242f68617078e 0x21fa092c2c105ee 0x1ba4172815d1316) (w 0x144027811b0d8e 0x15b21e3c2490012 0x152c05486c90d16 0x136605780b10a8e)) (q (w 0x1e421e3c8ed078d 0xedc1e386470772 0xede17b82c1024a 0x144024804f11e5) (w 0x71c1a184ee8773 0x5d417681610a0e 0xa4c2a382690d4a 0x2bc05480b1051e)))))))) (q (q (q (q (q (q (q (w 0xedc2ca83b90012 0xb04092859905ee 0x111c4c38860876f 0x1914205847b08a2) (w 0x17b61e787a8878f 0xea4223847105d6 0x4742778505078e 0xbdc0048051009e)) (q (w 0xedc16081250b32 0x14616082f709b2 0x20ca092c5f708d5 0xacc05c808b0062) (w 0x88452e805700e2 0x85e1ca82168173 0x83c10881a512c1 0xbde01383fe8583))) (q (q (w 0xb421cac0051035 0xeb42a443b7839e 0x111a26cc24b078f 0x37c49f433d867a) (w 0x1a2e18d83088ce3 0x1aea19ec33d0eb5 0x6744f946a592a2 0x1cce54084bf094a)) (q (w 0x275203fc07f0c51 0x191c30a864b0212 0x1dec33041098c6e 0x1f623bdc4390ee7) (w 0x1854323864b09ee 0x23e4300478d8c9a 0xbac23547b78ca2 0x156c3e447d985d2)))) (q (q (q (w 0x121c1b081248fd7 0xdac3b3412590a6 0x11443e687678d36 0x17861ad85e09037) (w 0x154240dc81b0c8d 0x1c922a8c8090ff6 0x1782392c35b06c2 0x1e6240ec355083a)) (q (w 0x227a410c0050156 0x2ac2ef48338996 0x214e1538a308bbf 0x21862be849b0a85) (w 0x198a449c0c50d01 0xcc43b048a186fe 0x1cee181873a915f 0x3d2458c22115dd))) (q (q (w 0x1f6a473c0b501ae 0xcc4416880f0a96 0x1cd417b87308fb7 0x20b608388b885ef) (w 0x1bfa45cc7ff0cdd 0x1bfc31448eb80de 0x18ca476c06f0c92 0x10ba479c60b0d5a)) (q (w 0x20263ec83cf1012 0xb3c47cc24312c1 0x4c6098813914aa 0x2152307c15b0c1d) (w 0x216447448fb9376 0x24f6062896e91d3 0xdec412810d13a9 0x11f44078413082e))))) (q (q (q (q (w 0x178443c493f8f22 0x24fc32185970aa2 0x14c422883dd0442 0xb3249fc81b0c7e) (w 0x241a47cc2cf11f2 0xeb42a34907830a 0x249c4f782c50012 0xb7c3fc816102f2)) (q (w 0x274435b88e905c2 0x1adc47482e10eba 0x11b449f8221120e 0xe2421b475d8c8e) (w 0x2fc20187f987f6 0x2c5c076833108f6 0x1d7422887b70c96 0x24fe0d580848ebb))) (q (q (w 0x109c235835b1011 0x191c3ae8551079e 0x1d76407863e8aa3 0x1e0c1c4880f0c95) (w 0x12242fb84510912 0x8842f048098aa2 0x154424485f708d6 0x18da4adc8090b2e)) (q (w 0x180c314497b9036 0x14ac109806f0c92 0x11ac1b0835b0b2e 0x154424485f71012) (w 0x1f2a4cbc95b0c4a 0x165c41943eb87d6 0x21fc2bb876a8f97 0x1d2c3bf83eb0f96)))) (q (q (q (w 0x11ac1ad89970492 0x20242cb895b12f6 0x191c2a884890bee 0x216455788e887d7) (w 0x192c3ed864c8aa3 0x19ba1f5c3eb08a2 0xc14350476b86fe 0xb7c17081608d43)) (q (w 0x20260bc89c88fb7 0x20ce18281850951 0xddc1ba83310ed5 0x1ec63d881608ed7) (w 0x2166319893d0c15 0x221f5c3eb0c8d 0x14fc397487f839e 0x4e404748e98f52))) (q (q (w 0x1f463e8864092b7 0x1b322ffc6ad0bfd 0x26d2366c36106aa 0x87c105820d02ee) (w 0x164c4dc889502c2 0x151c3d48243049a 0x11ac1e483d5079e 0x7443ec81250d9a)) (q (w 0xf3e4bd83eb08a2 0x23b22f6c3c90bd9 0xd5427788ed8366 0x17b44cbc46b06c2) (w 0x4941e786250fb2 0x1fc38949a587d6 0x151c11486490c52 0x1c9423583c907aa)))))) (q (q (q (q (q (w 0x18944d2859301da 0xfac09287d9079e 0x1c4c22889b88e27 0x5ec4f681608e27) (w 0x1d1417b8735085e 0x142427781d50c42 0x17b4235836106aa 0xbde1f581250fb2)) (q (w 0x10be1e483d5034d 0x1cc439a801f010d 0x2954392850907e6 0x1f6423682f70b26) (w 0x11ac1aa836306b6 0x49421787ad034e 0xf3c389824907d6 0x12bc32042f792f6))) (q (q (w 0x11442ca859706b7 0x17d21b1c2f71036 0x1cbc47483890a96 0x1e9422887df0f52) (w 0x1f64092836305ee 0x23ac31943cf87d6 0x6cc31284af0cd2 0x165c27784510beb)) (q (w 0xbdc1b186cd079e 0x17b4235835506c2 0xd8e3ec83eb024a 0x4c40b089651651) (w 0x22fc2a3873f049a 0x21e41e483d707aa 0x164c0e886cd08d6 0x22fc39f8a748263)))) (q (q (q (w 0xf3e4cb83c907aa 0xd8445f890502c1 0x17cc43c83e90a12 0x4c40768625079e) (w 0x164c31b87d908da 0xfac17b812506c6 0xf5439741319036 0xf3e3ec846b10f2)) (q (w 0xd5436685f509dd 0x18dc09883cf06c2 0x49417b881b08a2 0x4c61b1859307d6) (w 0x2b521b1c7a505ed 0xc240018343083a 0x16042a3828507fa 0x207423583c907aa))) (q (q (w 0x22643e581610a0e 0x5821e4c7d908a2 0x207429287d50996 0x21e433d83e906c2) (w 0x49417b83630792 0x11441ad813107d6 0x1c9c3a7435b9036 0xd8e2848a6f149a)) (q (w 0x11ac1b0835509de 0xfac17b835b085e 0x206c3e8435b8262 0xd8c1ad82f70b2e) (w 0x11ac1b0835509de 0xbdc1ad85930bda 0x4c41f581250fb2 0x27bc35141258c8e))))) (q (q (q (q (w 0xbde54b86468263 0xa4c4cf80df0011 0x28e44c5828e86ab 0x2634148435b82c2) (w 0x296a1adc35b02ea 0x297c2da4361803a 0xf26106862486c7 0xf9a1e7c5590e7d)) (q (w 0x24ac30943d785f2 0x7c0c743eb8c76 0x10be032896c883b 0x11ae105891f0419) (w 0x11b60a686811515 0x2c821cac01d0729 0x9a451d45ed8b2e 0x173a2f9c7c90bda))) (q (q (w 0xab220ac4150832 0x19742c0441984d2 0x8f453245f58542 0x19a606f86dc8c43) (w 0x55a33dc1eb0111 0x11f2366c08900b6 0xe1a36ec37b08aa 0x7dc0a3471386a6)) (q (w 0x19c623986708e4b 0x226a393c11f148d 0x19743d7472f834a 0x1c072465d8542) (w 0x2742e340e58006 0x24c2e34731877a 0x165c3b24093878a 0x1b36366808c878b)))) (q (q (q (w 0x1d3e3f981f10789 0x88c3b2c50713a1 0x1ea60038a168447 0x3be0a080ef011d) (w 0x191a3d7c15d09a9 0x1c458947cb91ca 0xd8c1418a588fa3 0x48405683448fab)) (q (w 0x1fce02886508fb3 0x15ce2a385730b29 0x12a240dc2a5051d 0xa7c147481d8306) (w 0x23a6090847491cb 0x19ca475c4291661 0x20040b049058906 0x86c4a589109003))) (q (q (w 0x252e1c883e6923f 0x1b86370846d0c75 0x259627583530fcd 0x26f24bdc21b12a9) (w 0xc5c251498d82ea 0x71c0b047c78f8e 0xb6016808e932f 0x116c21e81e31649)) (q (w 0x203c17d82f308ba 0x151a0f1c3310b8a 0x2d12179c26d04be 0xe440f142fb838e) (w 0x54c1b783e683c7 0x1ce42c2445d887a 0x127410545c58522 0xac04645238a46))))))) (q (q (q (q (q (q (w 0x130c296408d80e6 0x2d605a81408e73 0x269645f80b10011 0x10662be84190b09) (w 0x27260fa81f11455 0x1bb60bc86ed124d 0x1076106841d0415 0x138a128c0b304a1)) (q (w 0x88420e49cd8662 0x2786032814e93b7 0xe4451449f9841e 0x173a503c62d0c62) (w 0x402506c4050812 0x121c48c4a11834a 0x28960f78160942f 0x1b5a517c1cf14ad))) (q (q (w 0x8c41614a3592ae 0x28ee10f8926946f 0x1c09081d90689 0x2906037875e83b3) (w 0x744106819d0d25 0x249c24589ac948f 0x291c0e8821d00e2 0x3e403c80f6924f)) (q (w 0x21a4561820a94ab 0x133c0804a5b8476 0x284c11d8ab906c2 0x259252fc28510be) (w 0x22e433146eb8dd6 0x297e52f83d09173 0x281623d8a0507c5 0x2cfa532c5a71419)))) (q (q (q (w 0xbe44a54a718a2a 0x27de1ac89f69297 0x1f2e32787cb0c89 0x12a21e5c3cb0769) (w 0x162253ac98307ee 0xf2c2c045898392 0xcfc27743cb91be 0x297c1448a2e9503)) (q (w 0xc843894a2f87a2 0x297e4d0847c8e27 0x46e091811b1341 0x200e0ea87051005) (w 0x1264543c0770c49 0x1f540c189c28933 0x9240e7835b06c6 0x12645438a2f0476))) (q (q (w 0x12660e884ec86b7 0x1f562c9884b0249 0x187a425c25f11c9 0x864312461f9172) (w 0x1bc58986249173 0x1bcc0b049c380ca 0x255c4c74a8b833e 0x2a360c189830006)) (q (w 0x2a460b081751099 0xa6a549ca2f0521 0x10442b7429b803e 0x1cdc0f48a8a952f) (w 0x9241478293117a 0x19244af864e917b 0xb1c534495f8c96 0x2a7e10e81009517))))) (q (q (q (q (w 0xa94549ca930519 0x299c076417b82f6 0x231e23988c69553 0x19fa44ec4731139) (w 0x14338467f853e 0x17762cb85dc8ce3 0x1f6239dc2e90e75 0x272424c47d9800e)) (q (w 0x208605988208933 0x2e2019c2eb0065 0x74410640b982aa 0x1462b280509393) (w 0xca460c0071181 0x47405c4033870a 0x47621387888173 0x1c421c2c1f50a19))) (q (q (w 0x48c1db450d80ca 0xf5e06883d6876f 0x52410e80b70201 0x3d2042c155010a) (w 0x4cc388c05d0d0e 0xac16582cd010a 0x194037862502aa 0x13fa099c0db029e)) (q (w 0x225c31244ff85b6 0x218244bc06500de 0x29fc1f548618ab2 0x291a557c47307d7) (w 0x279c5304ab18e0e 0x74c38386d1041a 0xe8441986850012 0x1d6424383ad07e2)))) (q (q (q (w 0x2ac655889ac956f 0x74c36889e7144d 0xeb41f880090d0a 0x20cc0af855d106a) (w 0x2a940b04ab9890e 0x2a545004ac1937e 0x21ac0e38499142e 0x21ae2438ac102c2)) (q (w 0x2a562c9821f0c1d 0x1f9a56ac8031359 0x29841064ad98a1e 0x1492570c70715bb) (w 0x14144b2852b0206 0xde44b94ae592c6 0x674178873915cf 0x58426189890d0a))) (q (q (w 0x164c56085070c4a 0x2b0617684730fce 0x21ac07687630d99 0xd0c0ad81f10e0e) (w 0x1a3440a850f070e 0x1f9c46882eb1582 0x1b32346c2ed08e6 0x8340768763806a)) (q (w 0x7b448c80030e0e 0x143c1c3815b03e2 0xbac17684730fce 0xa1401083fc902b) (w 0x183410789bd0012 0x1dc312821f02ea 0x17e434688210742 0x141c0b0890305d6)))))) (q (q (q (q (q (w 0x11cc17687e7102a 0x1814062862c90d7 0x13d44b78785137b 0x584558862501da) (w 0x21ac49c87e70a0e 0x11cc3468821102a 0x17e448182ed05d6 0x1a361d085430a96)) (q (w 0x181433286f90c59 0x1be62c5866588ae 0x8401382c101f1 0x6e06d83fd0036) (w 0x73c2da8acb1251 0xb4c57186468f0b 0x3b400d80090f0a 0x163a00dc4731042))) (q (q (w 0x172a3c2c2d30cca 0x172e23e852f06f2 0x164c49c801b0cca 0xf642a588d105da) (w 0x11cc34683a10a86 0x240c17585f91042 0x205622b86468037 0x1bf22e5c5930b96)) (q (w 0xc2401080270006 0x172c07680dd07fa 0xbb4175801b0492 0xe842fc88d11206) (w 0x214200dc4730d1a 0x2441e89ef1586 0x234426c80dd0306 0x172e00d80ed1066)))) (q (q (q (w 0x1bf452a81ad055d 0x268408442af894a 0xabc4c080f702aa 0x172c49c80070156) (w 0x23442fc890301da 0x1a341d0854307b2 0x1be2157c01b08e6 0x19942c987e11672)) (q (w 0x152c46886650a5e 0xabc23983a10a86 0x4a402181488b97 0x1bc5574043825a) (w 0xad237cc6250253 0x1ac44a48071111e 0x20cc0c1800914ea 0x7ce0f981428fc3))) (q (q (w 0x136403b87e10c49 0x6c46882af0b96 0x8145898160855f 0x8162da892902f2) (w 0x73c1248ae305a6 0x92410245b58d46 0x2a543d84205839e 0x207c2c786631342)) (q (w 0x16d4330820505a6 0x150c2a588330d46 0x6c239868d0742 0x1e12102c5f9055e) (w 0x8c1fe458f8492 0x183a2dac3050952 0x16222e5c189033a 0x129426181610b1e))))) (q (q (q (q (w 0x16d4351852f0b96 0x81407686250cca 0x1a3400d82af0492 0x17e446885430a96) (w 0x11cc2c983a11206 0x268452e852e8037 0x25340bc87710f62 0x1e0c35183f10952)) (q (w 0x924126801b08e6 0x245c0d48130840b 0x15d41fe413182f2 0x14fc2c042af8a86) (w 0x128c15682af07d2 0x92407183370b26 0x26842574589849a 0x106425f861f0b1f))) (q (q (w 0x1ec41c7858907da 0xcdc41886a305de 0x6c2398593040a 0x1f4435142058492) (w 0x4c4102816101da 0x51a098c20501da 0x3fc102c05b05c2 0x270c495814f0c22)) (q (w 0x1f54239893d0c5a 0x2cac0a3438f8492 0x17ea2c4c2e100b6 0x181403785891256) (w 0x6c05d87d5071e 0x12a40bf8161049a 0x20cc0768625060a 0x28a2098c4730262)))) (q (q (q (w 0x198a0bfc97f01fe 0x5fe255817f114a 0x5fc3308b3f0871 0x11cc1c4897f01fe) (w 0x15241f884a3097e 0x1c140e58a1682ff 0x5844bf856302fe 0xfc425184a90346)) (q (w 0x11cc09885490a8a 0x7144b341318036 0x5fe596812d129a 0x1521c7c04d14a1) (w 0x1644a6838f00e2 0x128c0d181610006 0x26f40a840558952 0x44c22b875c80b3))) (q (q (w 0xe3e3be806f00b2 0x20cc3b880550011 0x15142bb828f02fe 0x6c41882ef07e6) (w 0x12a425181a302c2 0x4c42a483ad07e2 0xe3c312405588e6 0xa3c1c4805501da)) (q (w 0x128c1f985450aee 0x11cc098854907e2 0x255c00c86cc80ab 0x71c0f3800901da) (w 0x12f45848353067e 0x6c41882ef00aa 0x12a425181a302c2 0x28042a483ad07e2)))))))))) (q (q (q (q (w 0x12a40c18a8680ab 0x1541f883ad049e 0xfdc148417f8262 0xd4e25284a90aee) (w 0x164c1f6849f0b09 0x128e15784a2871f 0xd4c1448283071e 0x15400d85630a86)) (q (w 0x184a141c17f0a86 0x1e3431d863f0ed2 0x7ca2c4c9a106a7 0x11cc156858902aa) (w 0x71c50b41f38faa 0x7cc28586a88b13 0x62424f838f0b12 0xbda0c4c4730b26))) (q (q (w 0x17c1b3807d0282 0x1f544e586fd00ca 0x4da0f9c473068e 0x1840a381ef15ce) (w 0x189403a80350252 0xd63ea81f301da 0x79c07680750ec5 0x12f450b85890e26)) (q (w 0x62425284bf006a 0x58417784a305e2 0x2ac3c183371062 0x140038617014a) (w 0x1540bf82831272 0xd600d84730262 0x20dc48c870711a9 0xc7c19387e703e2)))) (q (w 0x164c0ad84d105d2 0xd94275405581da 0x247415989f700c6 0x3b40d481af02ae) (w 0x1540b08a270dd6 0xd42c984f10aee 0x6188e6 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,17531416866987303042629638),(11,62871522110316105037971596),(13,8966135555948604465332),(22,7674750854956036751495),(25,8892303533211192443049),(26,8966158075596545646772),(30,1842016232757452818),(33,544759510679549847462451773586),(40,1035949972367917177),(42,2776769487340105429186406978638863372607930541),(44,981884784526180366),(48,2776773571559316550060388498738649612005261468),(59,14966775855),(63,136351656902713),(64,1085496717980688557),(66,4462595631154952898014256080978056),(67,72543223806133317556879500),(70,7674638264415596781703),(73,28110329535413350150782982),(77,34456525915544701768908806),(81,8117414157133615882380),(90,66496823744058005826723980),(92,8892317028064202793099),(97,1841985993033531402),(114,117657945956491),(118,14966702233),(119,4462667441651053942844626727805068),(121,6789108968389319221384),(128,98967926169768),(129,128105185681579),(132,1053962172055650396),(141,102814740209757),(142,9187573043827760636039),(146,133605495619799),(149,1040432131183337622),(153,4462662483846673612684796093325338),(157,121508719665298),(159,6936682921528952782988),(172,222104838832168),(179,4243233079294842822703),(180,544992186337779753),(181,4243192539749491818523),(189,1121499123834757255),(211,1099011913835569335),(221,481939041164943371),(236,8634076146022420430995),(238,66527366406199),(241,63229099991127),(253,614090803558139169737283010694),(258,8117409660680814149780),(267,34759827421229969580310534),(273,1121528814138876077),(275,1157543865919889555),(277,265742617940451370),(283,633900262407315420053641724072),(284,9445854494551616913577),(290,1099011913835520147),(296,1089987120515678387),(301,94012204007450),(306,103916131229862),(309,1044962120432017583),(323,75264524642108318028071063),(333,1094477526070321287),(343,616567590404861635698158518422),(344,136351858475160),(349,7584014350),(352,6899915548466227757198),(366,3959832605),(371,36271058496239748084465688),(377,133604757184693),(378,123314344774356047525150730),(379,14631010318),(381,1058470169931014317),(391,1117026313419038930),(396,7416487435122425118868),(401,53198934889711962890010758),(402,1117024663614226584),(406,925725),(407,8043627195683594010770),(409,3357685765020355543046),(412,517976086736068650),(414,8634076146574324023435),(418,8634076146023963771018),(425,8855491117552640426076),(426,7932924208295196278922),(429,77380439938290508061106315),(431,53199082463666751589662856),(432,824254950485975175),(433,842269349196906635),(436,14967038042),(448,62129655570505),(450,130307833036989),(453,1080990361923018823),(458,8929224050653896237191),(459,8120926295),(472,8966135553199758000274),(473,599233709365912283561411625098),(475,986391134678147211),(476,9482711950601267404939),(481,1121529913046376658),(482,1121528813870252208),(483,1094498968694833299),(484,96768432914478),(485,77380440023875945290465426),(487,9445854495651665715369),(488,1425559),(489,66528171884635),(491,56630687973431),(501,119859250954254),(522,224306345377817),(524,77380439978838847558844568),(526,8486322025807343861928),(532,136903761952921),(534,824254950418858126),(535,78621994311760),(538,12482994190),(544,14631256078),(558,409875400349663254),(562,1278045),(565,8597218666330316988586),(566,102265051111446),(567,8966117539351138853014),(572,986391133134340230),(584,132502560792622),(588,1058470169796796589),(598,544997684231471129),(599,925788),(602,5838921742),(605,36271648864107700828045352),(615,100617059377294),(620,1094498968694874259),(622,1117015313335664729),(632,77380440032896890051510454),(639,63778855542829),(641,131951865077848),(644,1058458625931436205),(646,96218610188303),(649,1237039),(650,62129588469840),(655,7969822188495894134932),(657,72846377854976078946623658),(663,136355549216860),(680,8965964399368870273158),(681,7583875086),(682,66527701721141),(683,36272091640008665385730100),(688,13355589679),(691,136355548954712),(697,9187573045476692795570),(711,14631010417),(716,16644964574),(717,213856219643910),(718,66528171671602),(719,216055242899462),(720,27202970889757340920266758),(721,213308745809960),(722,222652312666118),(723,224851335921670),(724,1842038771873669164),(725,3350807),(726,5838921775),(727,3350811),(728,3911169165217732329512),(729,3186987),(732,3350823),(733,299616250256924051768974385224),(735,1058470170803527819),(736,981886983817895994),(737,136354072559709),(738,633900564306638841349722792102),(739,3099395317538511470598),(740,222656742391880),(742,35062981316928900679999560),(743,224306009833544),(744,14462706768234112671750),(746,262471399174598938028843532358),(748,3187027),(750,136905372631213),(751,102266997989527),(752,1153054010590732464),(757,123314861323729655803740198),(758,1121528813870317752),(759,85222285721734),(760,36573880323514957748928556),(761,9187568552323835429075),(762,9445854480806043885734),(763,133605831188693),(764,133605831123122),(766,792729752825905295),(767,837753097467387918),(769,463901001410535438),(774,1085468127255666827),(775,9445818461907850756265),(779,133605830647955),(780,119857237147736),(783,1080992568060379248),(784,968375087236817043),(785,981886983817609243),(789,1094495120403939478),(796,963872582959571002),(812,71031291808897980798419078),(813,792721504743784529),(814,9187564043223428407462),(820,8191327264458348617875),(821,116010826260627),(824,1035948325248360595),(826,1090003059340124272),(828,62129319895114),(829,7674638263316823261320),(830,1117019161626460249),(831,100617461899411),(832,6107389974),(833,9445818461907851018441),(834,1094503917638443206),(835,119311441690777),(836,100617260703894),(837,128108541304966),(839,119311240405195),(840,71334740879533037279838348),(841,1058448728514674830),(842,828762948495417479),(843,828762947153240211),(844,8523395679932774555783),(845,6107389966),(846,481917598943272974),(847,8120885328),(848,1044962121572802695),(849,1094477525801844870),(850,73450766923757856256327884),(851,77380144830941365928329350),(853,633895425855220990427710447706),(854,3691192334),(855,56630687907854),(856,1044962122311065775),(857,9445854489604284416153),(858,120407060603014),(859,102814874558598),(860,3099395317540793450536),(861,1094495120471548102),(862,1117010367546597430),(863,9445854496201354182809),(864,77380440028378443594170535),(865,213310893555784),(866,56826413437437686706446470),(867,103366643826827),(868,999914576064487513),(869,1058448728581857446),(871,98416693690502),(872,1094504467595583658),(873,1094503917571162290),(874,1085494517078286505),(875,1040432130981970062),(876,116560246309013),(877,66196252509633430609363084),(878,745549),(879,999917329071677587),(880,119859250954262),(881,77380403125894095123644584),(882,842274297670213779),(883,1153054010322264240),(884,129206173802669),(885,8855495625552462225580),(886,1040455770481967273),(887,9445818461907917865132),(888,77380144839923824627908777),(889,102816753819802),(890,136355885252797),(891,32340684347767820887670790),(892,1004420926887280796),(893,481917598876090382),(894,8633913992245169733770),(895,463901001343385614),(896,1040455771018895529),(897,7785512989),(898,129207784136843),(899,129207784038539),(900,8191345281055680061587),(901,103915594293390),(902,517946946456313882),(903,73148683074335284833992909),(904,532362579718464875734703906952),(906,513459841449779270),(907,7416487435123968778406),(908,62129588363324),(909,1094495120404332698),(910,7584178224),(911,999917328870465671),(912,1094502817254269082),(913,990912328102002771),(914,71636972226331059042861204),(915,8080516178031825715357),(916,136351858401432),(917,9445854495102983667924),(918,128658296430691),(919,8929061901823307538601),(920,28110587807869520008265734),(921,75264524655623515695136942),(922,1094477526070509718),(923,1094477526070542490),(924,9445818460257039810729),(925,999917328266371207),(926,224855966466058),(927,1153058410180837545),(928,999917328870744214),(929,968374535333232778),(930,118209782145162),(931,1269782),(932,999919527894032538),(933,1094498968359362743),(934,124807925784691),(935,1121528813870252205),(936,66528171720760),(937,6107578442),(938,517964540790104090),(939,127007620407462),(940,1099011915513651410),(941,8634076146574324023500),(943,7583907854),(944,62129588420682),(946,9187564045425672847533),(947,50583642447931),(949,1080992559536848910),(950,58830449500202),(951,73448995856160252103032966),(953,8855491117546331652156),(954,3959660566),(955,7933050323380293140618),(956,6107512858),(957,72544183234939548357591066),(958,385050),(959,1099011914909311159),(960,16108069005),(961,1117026313418997970),(963,16442556507),(964,1094495120471548039),(965,5838921754),(967,991305),(968,745560),(969,56630755123222),(970,720925),(971,8670987639222433071242),(972,69521204589670402100478086),(973,14361747470),(974,30790016974873),(975,1171478),(976,1712220),(977,925787),(978,16712081630),(979,102816485187731),(980,96768768565387),(981,999917878962176135),(982,74962440756647601322213550),(983,1117024664621220021),(984,842272097640358027),(985,56630755123282),(986,824256049930616982),(987,16644243547),(988,9445854489602136907926),(989,1040455771153162409),(990,1121523315976364201),(991,1121529913046130869),(992,1121498023584923801),(993,8966135536155247419546),(994,77682450086326068823122067),(995,1044962122311319761),(996,1121530463808970968),(997,1089990970953105430),(998,745552),(999,5192913426124863505728079415009431),(1000,102816082665611),(1001,1080992019110232231),(1002,133605629862103),(1003,99740291233323433438314569),(1004,8634076146022420242579),(1005,103916399558813),(1006,297139463151911156474438058054),(1007,1777756),(1009,8191340772507713495179),(1010,833266547921584281),(1011,1062978719844090060),(1012,8966203116541158547657),(1013,9187573055923462799541),(1014,851278747542053002),(1015,98416425255046),(1016,67103352950441142341681286),(1017,1117019166324744326),(1018,6936818046012461826194),(1019,936845488912662543),(1020,67103352950408151153991754),(1021,9187573055923462799573),(1022,3210111812980367835146),(1023,7181393949),(1024,8892389088408227872910),(1025,1080993118353318027),(1026,9150679551831715512498),(1027,186368428949510),(1028,1121523314097250473),(1029,8523395679382683443335),(1030,1153054007570014289),(1031,58830046847058),(1032,69519950035413761118060678),(1033,1080993118353596618),(1034,1785949),(1035,792729753094414482),(1036,655389),(1037,1121496924475957398),(1038,1040455772025577647),(1039,63779258589244),(1040,8486475169636828995731),(1041,999917328870269063),(1042,34457559077345613054541842),(1043,3099395317538511511562),(1044,108807788399861599707005000),(1045,66528171884636),(1046,50031470288921),(1047,224851335962634),(1048,1121523315976626377),(1049,1040455773166362759),(1050,9150679564477508780242),(1051,130304208887976),(1052,1094504467595583690),(1053,8191327264457341984921),(1055,6241755206),(1056,925784),(1057,32039854976035745423245318),(1058,1085496717980950733),(1059,986406530055225478),(1060,58830449516621),(1061,851280947034923158),(1062,8633913992795529773222),(1063,224851335962630),(1064,9150666051479267508390),(1065,1121514516997619865),(1066,8523395679932774531207),(1067,8929066404872709161106),(1068,1080963976328511535),(1069,118207768879242),(1070,8855504637700055998634),(1071,842273747645841542),(1072,633900564712543781512793440455),(1073,164378196393990),(1074,999917878961135639),(1075,116006262300722),(1076,1085468127255675049),(1078,1094477526137757862),(1079,121510733349021),(1080,8560329705972183711912),(1081,8929061901822569136274),(1082,63227757641747),(1083,16174973137),(1084,136903762043084),(1085,1777744),(1086,71032730754029767500349595),(1087,842269349062525062),(1088,1044962122311344342),(1089,655437),(1090,1121529364297220297),(1091,8191345281055679815827),(1092,213856219684870),(1093,162179173138438),(1094,8929070911221921120426),(1095,128104850071694),(1096,34760528487584460679282764),(1097,50031738937369),(1098,77380403125893545367822509),(1099,129204428840975),(1100,9445854495651665469621),(1101,8929061902373466005673),(1102,1094495670428688586),(1103,9445854489604351516841),(1104,131956025802833),(1105,6899906536868456636566),(1106,7584178280),(1107,6936818041062511763590),(1108,517970588104065111),(1109,1153054011597127761),(1110,1085496717779533997),(1111,62129588420699),(1112,1153054011261788335),(1113,1094492919300546707),(1114,1094498968963309715),(1115,1153054011328954537),(1116,11879686190),(1117,1067475172176052429),(1118,1094477526070411414),(1119,1121529911972421813),(1120,8966104026350548803723),(1121,129204428857483),(1122,224855966588942),(1123,986407080079843475),(1124,134702725243034),(1125,8191340768109532520602),(1126,66528171753532),(1127,109408387129442),(1129,134698295296056),(1131,9445818460806795698345),(1132,851282596369686674),(1133,1094477525197996179),(1134,8966117539901095518355),(1135,1089990971155439762),(1136,9445854489054595588249),(1137,1153054011597389999),(1138,824258249557745814),(1139,65289927079803932852248712),(1140,1004420377198420115),(1141,9187564038826791084185),(1142,126456052408367),(1143,116009685147786),(1144,68613440138143526198296711),(1145,1080963976328511502),(1146,8929174493463661822102),(1147,1058448728716075162),(1148,8965964399368870363290),(1149,69823657410009290704806023),(1150,224854087524358),(1151,222657211752454),(1152,102816485294234),(1153,133605831155925),(1154,9150638968851158327395),(1155,127005405601927),(1156,131953609867318),(1157,1058449279075868826),(1158,1094503917571219669),(1159,72846377854976078946623630),(1160,1085463729074946190),(1161,999920078253801619),(1162,5838675982),(1164,1058470171877130378),(1165,1094478076094660755),(1167,9445818460804581007502),(1168,17531121683048928624328710),(1169,8966135553747701547142),(1170,1121529913046163637),(1171,8929282597447173267625),(1172,846779546095444138),(1173,6107144206),(1174,8191327264457341853834),(1175,77380403125894095123636397),(1176,8523382168583801094294),(1177,103915862720668),(1178,103915862761628),(1179,1058470171944280203),(1180,8966135548799832473746),(1181,8486502191235264069775),(1182,3691372569),(1183,6826088033726422433932),(1184,1094498968963571890),(1185,1094498968963571893),(1186,73450582456316567458594962),(1187,8929066404873044705419),(1188,1040432681274695830),(1189,517970588104056854),(1191,131957301944492),(1192,1040449725651321031),(1193,517946396499173414),(1194,846779546095444141),(1195,127008760782983),(1196,8523395679932774949014),(1197,66800826230520022209495176),(1198,6789163013784072274067),(1199,1089999768120098866),(1200,842272098110234792),(1201,129207784546474),(1202,1062978719844090065),(1204,16107913304),(1205,7584153648),(1206,56630687957006),(1207,385046),(1208,1785944),(1209,5369282607),(1210,824256600088977543),(1211,66497856869826268782346380),(1212,96218878656678),(1213,1085470876840091821),(1214,14630608971),(1215,102816283992218),(1216,136351858450599),(1217,1040455773099180166),(1218,1094503917571063974),(1219,15436791879),(1220,1094503917638443174),(1221,102816753819818),(1222,828762948562706601),(1223,6862977020473640075402),(1224,842269349196808334),(1225,136355548954716),(1226,833266548525547670),(1227,1058444880224018600),(1228,58829979648070),(1229,58829979648014),(1230,73450730043779953600913542),(1231,968374537145409671),(1232,14631010397),(1233,8486321992267675230262),(1234,75264598230903135491145862),(1235,1785936),(1236,102816149790859),(1237,833262699832221838),(1238,8670987648018593210506),(1239,1099011912359174291),(1240,1040455770549117063),(1241,96768768680071),(1242,96217066496134),(1243,792729753094504583),(1244,1966172),(1245,96768768532615),(1246,981884784526180375),(1247,1085496717980590253),(1248,77380440032895240448180391),(1249,12550774799),(1250,8670969634721742692491),(1251,129758144512139),(1252,1058448728581857422),(1253,130303873360038),(1254,59380809293866),(1255,1053944579802652841),(1256,1121528814205984944),(1257,8228225256203448934566),(1258,58830046847002),(1259,7181393946),(1260,1117024664621359272),(1261,8892366571509602664616),(1262,1094503917571219657),(1263,1121523315976298665),(1264,1171482),(1265,8597119583839509921932),(1266,936841642433953932),(1267,8892398125847945208020),(1268,517972787932479526),(1269,4966629423),(1270,1094492919233421465),(1271,96768768655499),(1272,8929061902373466046630),(1273,1121528814071316649),(1274,6936818041062713122950),(1275,111611974221965),(1276,96768768655386),(1277,1425563),(1278,134702188167317),(1279,9150562451642387767445),(1280,1117026313418735794),(1281,73146875099735434166681735),(1282,8191340741713736687638),(1283,70730204047590304023756826),(1284,128106460790951),(1285,8744810635517526139046),(1286,224306345467980),(1287,1121528814205796528),(1288,101716906614955),(1289,101167351849095),(1290,62129588420650),(1292,96217066496138),(1293,8965941876972686794890),(1294,1040432130981437511),(1295,9482684926257677164683),(1296,8707921672960638042284),(1297,824254950284607626),(1298,103915929870504),(1299,1080993118353195178),(1301,1058449279075877039),(1302,1058442681200779430),(1303,102816619585687),(1304,968375087236792473),(1305,9150679559526753444023),(1306,8523413676186657964167),(1307,517946396431958042),(1308,842273747646120104),(1309,1085494515534741673),(1310,1116992770998689846),(1311,1099011914909573335),(1312,7583907887),(1313,224852074258438),(1314,8191345281055143190685),(1315,1058448728514699406),(1316,1058448728514674823),(1317,1094478076094898346),(1318,1094477526137757831),(1319,6899911046515666509959),(1321,8634121186418619629703),(1322,7969822186296669536399),(1323,96218677297291),(1324,842270998598623371),(1325,72844680538322124993282214),(1326,132502896590987),(1327,14631010384),(1328,1080993118353236138),(1329,132502896558222),(1330,3283912300070531317766),(1331,1040432681274720431),(1332,8080516174183870578843),(1333,517946396499173398),(1334,842274846889312426),(1335,136901614297260),(1336,8634058073344223977552),(1337,1094495120404078731),(1338,8523413698176286384262),(1339,67103500542403724427280426),(1340,824254950418882710),(1341,828762948898177171),(1342,119857236893723),(1343,119857236893710),(1344,1062978718434410635),(1345,8486484121854260568154),(1346,69519950035413760782459014),(1347,14966775982),(1348,70729023428980979902242951),(1349,8080525187430506422427),(1350,69823804974938738677637293),(1351,636374631107183171192447426695),(1352,70729023460508926341406892),(1353,102816686727334),(1355,544992735355404313),(1356,27179851848),(1357,8965959891371263647910),(1358,27381178440),(1359,98967926202539),(1360,1040432681274515591),(1361,6863017558368784269427),(1362,1085494518957334697),(1363,846779546430816403),(1364,8523400165938068603033),(1365,10847144907794660253719),(1366,74962256293718159898493070),(1367,1004420926887133198),(1368,8670987648018593210537),(1369,1058470169058599051),(1370,1040432681274704047),(1371,73753441172585123491274927),(1372,5030644245775778653231108641431727),(1373,8120926293),(1374,132502896558219),(1375,213858971246598),(1378,132503232192687),(1379,1777777),(1380,1085496717511073962),(1382,91812912316438),(1383,792729753094307879),(1384,213858702778378),(1385,9445854489603546218649),(1386,8855495625552462045359),(1387,3691102215),(1388,8855495625552462184620),(1389,544965794837422121),(1390,8855495625549576224910),(1391,62129588469808),(1392,8855495625549576224907),(1394,77380144844449967062491316),(1396,9003105606937009897652),(1397,8966176092743229816966),(1398,91816201084998),(1400,9445854489053589069977),(1402,136901614207129),(1403,842272098311438490),(1404,10469974103),(1405,1080983767806246939),(1406,1237006),(1407,1269807),(1408,130304678666394),(1410,75264229273503114548084790),(1411,96768164479022),(1413,1153058410180575324),(1414,842268248410013742),(1415,1058448728514478119),(1416,5839069206),(1417,102816082665614),(1421,3959660558),(1422,10469466126),(1425,981902378725490711),(1427,119857237680263),(1428,6899861494274374975636),(1429,1269774),(1432,9187564038827596390553),(1435,9445854495651665453209),(1439,128657491050589),(1440,9187577549626411516057),(1443,3154460710)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2559980,get4 s2559980 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2559980 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f9a03ac4af11e5 0x224094c05d0f02 0x115c4de413180ca 0x1d40bfc151026f) (w 0x6bc0d480610262 0x3b402a86eb02c2 0x13c42bb803508e6 0x224c30540558b26)) (q (w 0x18631986630c82 0x11cc03ac17f095e 0x5840e3841c8263 0x62654f8a6082ff) (w 0x4c62398ad50261 0x2f2081c10314c1 0x190205ec9fd078e 0x2f20f9c6630d36))) (q (q (w 0x216c07c80fb02aa 0x164c278801b0262 0x6bc44789ef00ca 0x154081817f0346) (w 0x13c401a85750aee 0xd6427540558b26 0x284453040bd86ca 0x40c4d5817e8207)) (q (w 0x11fc1bf80608207 0x164c2c286b30806 0x1522098c47315aa 0xba450c83ad1042) (w 0x4c42bc810315b2 0x5fc0ad8a2703a6 0x13c401a84730312 0x23b451341038b26)))) (q (q (q (w 0x40c312803502b6 0x11cc52080608263 0x1e5c195862501da 0x6260b081cb039a) (w 0x6244b188790831 0x15408180ed0262 0x51c19240558b26 0xb2405d8ad9017a)) (q (w 0x24643f680ed0396 0x2ba41d6880315aa 0x15450085630f06 0x15600d87d508e6) (w 0x72c081c17b02c1 0x1dfc48c80090f5a 0x21a098c8030492 0x1c14383814702ae))) (q (q (w 0x2b640eb82e3017a 0x3b405d87d50dd6 0xd402a84d90262 0x5a043c4730036) (w 0x25943f3815705d2 0x7ac0f6812d028e 0x56c0f381e9039a 0x3b405d87d5010e)) (q (w 0xd402a84d90262 0xc8a00bc4730036 0x11c0fa814702ae 0x56c00187050e0e) (w 0x246427984ed14c2 0x3b405d8017144e 0x136400d87d508e6 0x71c56e401780aa))))) (q (q (q (q (w 0x2fc032842d02c2 0x2b5402a86e107d6 0x4b2023c473002e 0xbec17140878e0a) (w 0x11c0948146817b 0x21c00d87d50176 0x11cc56a80bd09b2 0x2462023c055002e)) (q (w 0x29e40b081c715c2 0x15400b804701ba 0xc0c019401788e6 0x58400d82ef10f2) (w 0x164c57287e70a0e 0x1522023c473002e 0xca02ac3ad049a 0xbbc3c1830307d2))) (q (q (w 0x75c02a8009008e 0x141c0b0801b1232 0x11cc2c98ae50fce 0xfc40194047802e) (w 0x21e444f403387d2 0xbbc26680330f06 0x1f9c28381610036 0x5c239859315ca)) (q (w 0x6c01982ee810f 0x2b943f3850702c2 0xce00b84730b26 0x16141fe81a50d4d) (w 0x38c019878310f2 0x1c17784cd010e 0x6c07680470006 0x1f9c2838161006a)))) (q (q (q (w 0x11cc00b859315ca 0x158c43b82388067 0x2ac410f801b15d2 0x1f9c28381610066) (w 0x11cc00b859315ca 0x183426c8a18808f 0x87c0238175041e 0x1f9c28381610066)) (q (w 0x5c239859315ca 0xce0ce87b4802f 0x21b41488a9107a1 0x2a1a023c01702b6) (w 0xa9451980879522 0x5d454340bd82b6 0x16140d480468253 0xfcc2a48783050a))) (q (q (w 0x4a400d859307de 0xcc05e8290808f 0x11e00b8129008e 0x2f64f78a19041d) (w 0x1a42094c4d9150e 0x86454341318652 0x626024812c82f7 0x11c094817b02c1)) (q (w 0x1bf40e282108253 0xa241f9854883af 0x71448883528473 0x58437c81810012) (w 0x2684094804709b2 0x5c557806508e6 0xa1610c81608507 0x1a6c31f42b3841a)))))) (q (q (q (q (q (w 0x1c415943038cc2 0x13642a280090ede 0x4a40768181008e 0x14fc34583fc8567) (w 0xa9c42984270d66 0x3b40c082b30ac6 0x8e401a801b0b26 0x71409642b38252)) (q (w 0x864385820d028e 0x2a1c0c089b500b6 0x11c3ea847302c2 0xacc05d82830252) (w 0x1892096c4d90036 0x292c0c081b3168e 0x58c3d882e10012 0x29640c6428382c2))) (q (q (w 0x5841418127164e 0x8e40968249117a 0x11cc26c80470252 0x21452f4047806a) (w 0x7b40f5813106f2 0x1c2c0ad8219083a 0x4a62c9891e810b 0x164c0ad80850831)) (q (w 0x1072042c4730faa 0x2143e983210cf6 0x158c002893907d2 0xc1a38b1315d2) (w 0x6400f802708e6 0x11c0ad818b031e 0x86400d8035002e 0x56c01a80470316)))) (q (q (q (w 0x2c4c57485630bba 0x6c0c5818f003e 0x660ad8047006a 0x21603085150c11) (w 0x204442d83ad055d 0x75c10c807100e6 0x134418d808501da 0x56c00b803508e6)) (q (w 0x11c57485630032 0x1892042c4ab0036 0x1774042412d83ae 0x6c0238ae90ac6) (w 0x184538847c810b 0x11cc04280e70bba 0x11c5748563002e 0x622042c4ab0036))) (q (q (w 0x1bc09641318c2e 0x5c23983eb00ca 0x2942a4412d8032 0x26d40f483ad028e) (w 0x86402d80730416 0x75c23981310faa 0x660968019002e 0x2ee05d80a5078d)) (q (w 0xdfc042887b0831 0x6407685dd00c2 0x11cc2c98ae90ac6 0x660ad80470036) (w 0x643ea820502ad 0xbba030c01b0176 0x11f41bc8367005a 0x7ac0e48009068e))))) (q (q (q (q (w 0xb64d082cf03ce 0x14ac042c37f0c3d 0x24d4096c47d06f2 0x18459489a1005a) (w 0x1f542c9897f1602 0x6402a8473002e 0x53a016c01b0176 0x6401680ff1386)) (q (w 0x70c10c841c805b 0x56c00c802d01da 0x2f200cc047006a 0x584076802d843a) (w 0x1e0a030c0550032 0x1d7c1c4860b13e6 0x181430483310ea6 0x11cc30182130d5a))) (q (q (w 0x26e12b809a8177 0x181a05dc06f0175 0x27ca05dc0bb127a 0x18cc3c180bd844a) (w 0xcc43a9875f0712 0x2ec316863100de 0x6c016862508e6 0x64030816100aa)) (q (w 0xb601a8017008e 0x2092030c815095d 0x10ec188809d0776 0x115c3c887cd0ea6) (w 0x19bc33183310dba 0x68c0ce86ef00c2 0xb40b085930a62 0x6400b847307ba)))) (q (q (q (w 0x1ae41c0865e805b 0x207c31d82db05ae 0x115c230846309ee 0x1860c884af167e) (w 0x19bc331811313ad 0x58403080bb8c82 0x2f40b0406188e6 0x2ba42a5856300c2)) (q (w 0x5c0238019005a 0x29e200bc0350036 0x180200cc0ed01ba 0x193200dc6290f3a) (w 0x19243288601095a 0xd610c8954805b 0x58401a89fb059d 0x11fc3e684dc806b))) (q (q (w 0x27442958379008f 0x1e8c4de40618b26 0x2f6239896f10b2 0x1224076862500c2) (w 0x72c0e181ed0202 0x5c1248161006a 0x14bc2c98b0a806b 0x18623989a1055a)) (q (w 0x82c00f87d10011 0x93403080ed0e16 0x14f449a82c50492 0x5c0b0803505c2) (w 0x3b403f801a80c3 0x274429585270a46 0x924114848900c2 0x164c0fa8935058a))))))) (q (q (q (q (q (q (w 0x5c0b0803505c2 0x186371852e8037 0x108c347852b09a1 0x1842c0857f083e) (w 0x1ba40bf80ed055a 0x7d44d0801b090e 0x92401a82e1126a 0x58423985930a7a)) (q (w 0x27ec4bf401b802e 0x1c2a01ac1610036 0xd40e182cb13c2 0x58400d897f01fe) (w 0xfa421088048037 0x186243817e806b 0x189a098c9bd12dd 0x220bfc69b0bfe))) (q (q (w 0x16c05181450f52 0x864096418982aa 0x122448381891342 0x6241f5412d8432) (w 0x86409689cb030a 0x12242c984730faa 0x20dc106806501da 0x8643ea8593025a)) (q (w 0x5c0b0801b01da 0x20542c8412d88e6 0x7cc45786aa8313 0x127429381890606) (w 0x7d4385820b00ca 0x86409682d303d2 0x120423985930912 0x3b400d801702c2)))) (q (q (q (w 0x4b410c8060825b 0x4b600b816101da 0x2840c4cac707f9 0x62e23981f3075a) (w 0x62c0a380a90311 0x28c03e852d03e6 0x7d43ea859307d6 0x272c250849d03ee)) (q (w 0x20dc10689b5075a 0x18424489070036 0x11cc00b81610432 0x2403e80a28313) (w 0x148c48789ef03d2 0x149c295805b093a 0x864244890707d6 0x1f542c9818900ea))) (q (q (w 0x864030812d0036 0x1d6239801702c2 0x180203ec7a30c75 0x1f431486471126) (w 0x83c24e81290176 0x6c096807500ca 0x58410c80610912 0x4c2030c01708e6)) (q (w 0x184312806f02fe 0x186096801b08e6 0x12bc1bc88ad0c81 0x5ec44b407588fa) (w 0x115c03a40bb8d36 0x122423986470176 0x60c10c89f880eb 0x1dc32386250226))))) (q (q (q (q (w 0x177420f87fa8177 0x2ee23980ba825b 0x190c03e812d0c81 0x2ad203ec4730176) (w 0x15943948a870432 0x17f203ac07500fa 0x4ac0eb824b0432 0x37407684870306)) (q (w 0xd4175879880fb 0x92c2a388530ac6 0x1d403e80dd075a 0x5c0b0801b00c2) (w 0x4b610c88c28177 0x8640968a230415 0x1f424481c70496 0x1840b0807501da))) (q (q (w 0x22098c01b002e 0x4c44cf80bb025a 0x1d403e848901da 0x5c0b0801b00c2) (w 0x1d1450d82928037 0x18600d8175099e 0x3ca03ac21d1365 0x28ac1f5407d81ae)) (q (w 0x1adc46d40bb85ca 0x1a6c02c412d83a2 0x1640bf863a80b3 0x174343405988e6) (w 0xbc0aa80a311ce 0x2ec09682e300b2 0x1840ad87d508e6 0x87446180750012)))) (q (q (q (w 0x1fc01640598036 0x164c03e8ac70d82 0x6c0d0819f02b6 0xc243ef83fc805b) (w 0x1f623989a105d2 0x2241fe8317070d 0x35c03e80630d0e 0x684016835f02ae)) (q (w 0x56c02c8065041e 0x241d68061090e 0x874461801700ea 0x554473402d8036) (w 0xb6016864c80b3 0x14ac29684e708d5 0x11cc4d340638b26 0x22620f83ce80fb))) (q (q (w 0xb4031837900f9 0x230c0308017090e 0x11a016c01b043a 0x6a030c02d01da) (w 0x21dc2964063844a 0x6c04484cb00c6 0x2a1a030c0610b26 0x6a42924063805a)) (q (w 0xff2044c5930a56 0x1e44201867d119e 0xe844b780bf137a 0x12ac26584cd05de) (w 0x1894243848108e6 0x141400b802d01da 0x1841bc808900c6 0x1841bc88b70036)))))) (q (q (q (q (q (w 0x1892030c01b0b26 0x18401680ed017a 0x1cfc4e089d280c7 0x1f3c14640898b26) (w 0x29bc044853d1036 0x6c0ad80170b26 0x1a2401683d08113 0x11a051c0630036)) (q (w 0x92403781f306fe 0x18403180890146 0x121c01680ed0c4a 0x21a016c01708e6) (w 0x5f40ad80330e6a 0x6c00b802d0912 0x6a44f78a86808f 0x11c1fb8745094e))) (q (q (w 0xb4244801b02fa 0x224c31b4047802e 0x18631486470c02 0x131c40483ed0b09) (w 0x11cc03040638b26 0x143434d4061808e 0x3b40bc86470c6e 0x122400d847300c2)) (q (w 0xff2030c017005a 0x6c41d6849b006a 0x241c0178a9b0012 0x5e44f7885b00c2) (w 0x5c01684890036 0x1802017c01b043a 0xd60a88629018a 0x5e410e820f00ca)))) (q (q (q (w 0x5c00d802d0912 0xbda017c047005e 0x1941f6800900b2 0xb044f784a714a6) (w 0x6940d681ab0562 0x1840238473005e 0xb4244801b02f2 0x2cac57b402f802e)) (q (w 0x5e403182c100ca 0xfb439f853d00c2 0x6c01684891012 0x16600b802f0b26) (w 0x191c32587190c99 0x11cc02c855105a6 0xbc2638a5300c2 0xb4244801b02f2))) (q (q (w 0x3b401a402f802e 0x18940378047005e 0x894307402f805e 0x5c244802f0b26) (w 0x1c4200bc01b005a 0xb7c2a881490056 0x5c05b80ed0faa 0xdac3bc401b82aa)) (q (w 0x11f437083eb0296 0xfa41f980f8805b 0x8844d089b8805f 0x11f201ac0ed08e6) (w 0x27bc24e86ef010a 0x57c24489070012 0xb445040479342 0x74427386e308fa))))) (q (q (q (q (w 0x5742c98ab7083a 0x268401a80ed002e 0xeb4122402d88e6 0xb40234059802e) (w 0x3b400b84730b26 0x422016c059006a 0xbc01580091186 0x150c121826104ba)) (q (w 0x3b400b802d0a8a 0x16423989a1006a 0xb41548b40805b 0x1284107402d802e) (w 0x35c24483fd14aa 0x42419783ad00aa 0x9bc1348263006a 0x268423d840304da))) (q (q (w 0x5c016847301da 0xac0c7820e805f 0x230c42d80f914aa 0x11ec201802f1572) (w 0x156c134826f1342 0x11cc0768035005a 0x1852015c01702ba 0x18a43238601105a)) (q (w 0x50a015c4730056 0x554021402d82aa 0x115c3b3402d805a 0x5c1218637134e) (w 0xbe239864708e6 0xdac3bc81331379 0xd60a6847d029e 0x53405f801b026d)))) (q (q (q (w 0x45c3638009006a 0xbc16f82cd01fe 0x11cc3ea80170056 0x11f43b386368037) (w 0x6e00d836908ae 0x27b423987b70c8d 0x5c00d83e91132 0x1d1c0a3402b8b26)) (q (w 0x2fc3a286e100ae 0x9bc459828f0fea 0xac179854704d2 0x1f5400b801b047e) (w 0x20dc279401788e6 0x165c3f9401b89d6 0x19fc34a80088057 0x87c0d8402f853e))) (q (q (w 0x344317403582f2 0x11e1bf864c8087 0x1662ad87bf09e1 0xd041fd85ef0891) (w 0x5c44e83a90f56 0x18e2558aec80c3 0x10a042c5d506e1 0x21e1f183e105f2)) (q (w 0x2a72044c1d314ad 0x28e23d847f06fa 0x3d205dc21f1319 0x188a05ec0fb04ce) (w 0x1bc1e440f594fa 0xbc44b940fb80ca 0x4b644786248213 0x4c60a8896f00ca)))))))) (q (q (q (q (q (q (q (w 0x582099c2a71541 0x49209bc70b1096 0x5c4ce41258e36 0x29e44514147800a) (w 0x5fe298888482f7 0x6264e8835d0789 0x62e12580a90255 0x1fc20c6c4870c2d)) (q (w 0xe8400b85f91206 0x67e4228ae48323 0x6ae31f84830c79 0x3b20e4c9a30c61) (w 0x2c3c31b41d7883a 0x1ab413f8a6b00ca 0x180403f8629018a 0x19c189809283d3))) (q (q (w 0x3ac074827f001e 0x11ec1a786ad029a 0x1894062841b08fe 0x18a4328860103d2) (w 0x261c1bb400f80fe 0x1fe2de81c080cf 0x77c08888ff0226 0x24e37f860302a6)) (q (w 0x18a408987350c6d 0x10d2049c09302a6 0x24c06886290e6a 0x2c26b80650c4a) (w 0x19243228647003a 0x1cc00f8021130a 0xffc20189708127 0x840498017003a)))) (q (q (q (w 0x11cc1d488228127 0x3ae50687b281d3 0x23f4075837b12d9 0x12d431487350c6e) (w 0x113c195837681d7 0x1cc07641538712 0x3ac0a989150c02 0x2c03289e101fe)) (q (w 0x261c3248645003a 0x844c2809301d2 0x1a8c47b401f803e 0x18a405f88bc8127) (w 0x210a075c4b502a2 0x25b40a9c0410696 0x54406580cf029e 0x10c426b806500ce))) (q (q (w 0x2b32033c48f07ba 0x18a44c1822901a2 0x241d788b50a92 0x19c32484870e0e) (w 0x18aa033c01f07ba 0x250400480ab031a 0x191400f84870e0e 0x2bf4315418d80ce)) (q (w 0x7a6033864500ca 0x12400480a91275 0xea4239801f03d2 0x7e0c680670c8a) (w 0x19e48689dd05dd 0x164c1d3886f110d 0x7a634f8650831b 0xa4414981ad1471))))) (q (q (q (q (w 0x7de0028a0283e7 0xec405880ad1179 0x82a102c2490e96 0x8960c081c30436) (w 0x8e647b89331215 0x1292122c9bb0c49 0x6144ab820f0a42 0x98e18787aa84af)) (q (w 0x99e4ab81851559 0xa0e25281ad10a1 0xab619381af09a9 0x13b2157c0d903ed) (w 0x15c43ac42b390ba 0x235c2c242d78b2a 0x25da171c5970996 0xfe217bc24f11b2))) (q (q (w 0x5c43c82ef10c2 0xacc5308a2a8607 0x61452442b383a2 0x114c1be85ce861f) (w 0x1b7420a847b08fe 0x53404c843c8623 0x5540774313821a 0x8c00e869281df)) (q (w 0x164c1548ad2863f 0x56c0d1884c8643 0xe4c065845c8347 0x5441b683e4864b) (w 0x31e063832988fe 0x1c92197c25d0255 0x60c028433787b2 0x7bc536434b8302)))) (q (q (q (w 0xd6628e846a86a7 0x82c53383530595 0x86451c43538306 0x7440c1820b034a) (w 0xd7c50989b486bf 0xd4c0c18693048e 0x1e7c36b435383a2 0xe5a1afc12b017e)) (q (w 0x13a4328844d08a2 0x71c533898314de 0x2b40c183550c8a 0xd7c0e980090152) (w 0x103432243658256 0xda436987ca86d3 0x60c1aa80bf06ca 0x2406a8601015a))) (q (q (w 0xd7e095835f03a6 0x12ac5378a970ca1 0x263c25386010c8a 0x9400e80d9133e) (w 0x299c14a835f0006 0x761a981830256 0x145c15e81e50b45 0x88432682c3157e)) (q (w 0x6cc255856f053a 0x941b08213094e 0x2412a800b1376 0x18dc0c1825310e6) (w 0x7961a9801d0452 0xcc10780651229 0x8f405589f1056a 0x39c00e83530306)))))) (q (q (q (q (q (w 0x21cc07281e4853b 0x19141a98183053a 0x25e2072c56501ce 0x27c41528161038e) (w 0xd4c00e8183047a 0x14d2073c0e50ca2 0x120428b82bd0b0e 0x129c25481b30956)) (q (w 0x84c004802506c2 0x197455a864d0112 0x39c12988730542 0x18dc0c180e50ca2) (w 0xd4c327801d0452 0xa12072c645081a 0xd4c397801d047a 0x22400440e78c4a))) (q (q (w 0x1804157818301ce 0x39e312835301ca 0x82c12e82a3132d 0x39430080e7156a) (w 0x396312801d0306 0x82c4d881ad0edd 0x1b42073c183156a 0x6a4080816103e2)) (q (w 0x2624243823f01ce 0x1fba073c01d0306 0x9744398a130112 0x740c18161047a) (w 0x1b5c10c835301ce 0x2261a980e70e5e 0x40411e874310e5 0x60c397808903a6)))) (q (q (q (w 0x226073801d06a6 0x191c161816b06ed 0x1204135893105e2 0x58405787bb035a) (w 0x71c03288f510e6 0x83c2ef825d0366 0x3940448ab50416 0x7411480e70c9e)) (q (w 0x18940c183530c6e 0xdd411388aa803b 0xa0c4c1856f0806 0x1ac425581830ca2) (w 0x255c032881d05e2 0x2ad414a801d091a 0x231c4be40898c4a 0x192c0c1898306ee))) (q (q (w 0x189440e82f1003a 0x19435880890af6 0x2ad400e848d12ae 0x255c50580090c4a) (w 0x12340c182030096 0x191a044c625003a 0x29d41fa844f0d02 0x2fc40e81831306)) (q (w 0xc312801d091a 0x1c027805310e6 0x60c31b80890dfa 0x26ea044c625003a) (w 0x28e40f989f50e02 0x2240e182c50592 0x7424686b10306 0x99445340898c4a))))) (q (q (q (q (w 0x2be0e789610012 0x76c00480d50e51 0x2bc1418abd01cb 0x4ac53380250f76) (w 0x74246881d0112 0x260a057c6250306 0xa8408089ef06aa 0x207409580250306)) (q (w 0x12340448a670f76 0x960578625003a 0x26d40c180df1305 0x1b5c00e848d146a) (w 0xa12044c625004a 0x2244a4812b04ba 0x1234012820b0dda 0x9600e86250306))) (q (q (w 0x1f92044ca1d07c9 0x1db432340af834a 0x1c436b81b314e6 0x4ac00e864b0e8a) (w 0xa840c182830902 0x584012823f14ce 0x18941108219043a 0x1044044856e81cf)) (q (w 0x180432880e70c8a 0x2fc14a80af0542 0x58411f812b14ce 0x943128219043a) (w 0x39437982b48113 0x274450a864c815f 0x192c05782a1106e 0x740c581b3156a)))) (q (q (q (w 0x260c240812b01aa 0x94004824b06aa 0x241c0c1820b13de 0x234a057c6250112) (w 0x273c32881a70822 0x191430080af054a 0x4ac1aa80ad01aa 0x241c14a80090496)) (q (w 0x940448ab513de 0x2263128183003a 0x22ba056c1a30a59 0x261432740af8906) (w 0x114c22a86c281cb 0x5ae0db822a81cf 0x11a423388790d49 0x68e4a0864e8317))) (q (q (w 0x193a0d3c06700c1 0x8bc15f41a98a92 0x26440b041b785aa 0x7444808a4703cb) (w 0x51e0a3864e83e7 0x80e3a787eb02c1 0x33c065884f029d 0x11ec0a6837b141a)) (q (w 0x1b4521422788fa 0x11ec1bd8a0d01d6 0x3fc082863708fa 0x2c4c45140eb844e) (w 0x185423280ea844f 0xc92075c0170c8a 0x15743ac422b821a 0x86c516423d906a))))))) (q (q (q (q (q (q (w 0x2ee15180ba84bb 0x193a02cc48700b1 0x14c412942658752 0x8fe11f864e84a7) (w 0x193a121c2430c9d 0x1514327426b8ab6 0xa162a3864e8507 0x193a14ec4870c9d)) (q (w 0x14c424642af8d46 0xaf62a0864e856b 0xed215fc53b0c9d 0xe8432742d58a62) (w 0xd4e1d2864e864b 0x193a1aac3af0c9d 0x924327435f875a 0xd862ac864e8493))) (q (q (w 0x193a126c24d0c9d 0x14c4245424b8496 0xe1e298872a86cb 0x193a1c7c74b0c9d) (w 0x1fec3274393906a 0xe963f4864e8743 0x193a1d4c6850c9d 0x20e432743ad8bee)) (q (w 0xec635d864e875f 0x193a1dac8dd0c9d 0x250c32743c7928a 0xf46278864e879f) (w 0x251a1ecc9250c9d 0x248c32743e18a62 0xfb648d864e87d3 0x193a1f8c9af0c9d)))) (q (q (q (w 0x1e2432743f39402 0xfde51f864e87eb 0x193a206c5310ce9 0x292c3274411949a) (w 0x107e45f864e882b 0x193a210c9390c9d 0x2a3c327442d94e6 0x114e3e1864e886b)) (q (w 0x193a22ac7210c9d 0x1f14327445d8c56 0x121e3df864e88d3 0x1c3a245cae90c9d) (w 0x14c444d448d8a62 0x128e45a864e893f 0x193a1cac5310729 0x185c32744ad9182))) (q (q (w 0x132e2a8864e897b 0x193a266c8f90c9d 0x14c42f944cf8d4a 0x135639b864e89a3) (w 0x22321d9c5310765 0x15cc32744d98a62 0x139e4d2864e89bb 0x193a278c531124d)) (q (w 0xbcc32744f39312 0xf2e29883ca85e7 0x193a283c53112bd 0x14c442b450d917a) (w 0x148e29888de8a3b 0x193a08ec11d0c9d 0xf0c327429b8536 0x186030864e8787))))) (q (q (q (q (w 0x193a092c1250c9d 0x1543274017802e 0x19e033864e80ab 0x193a00fc01f0c9d) (w 0x14c40fb43038606 0x24e049864e83ef 0x193a0c8c1910c9d 0x14c4128446f88de)) (q (w 0x98e131864e84a3 0x193a102c2050c9d 0x3a432742d785ae 0x96298802481d3) (w 0x193a292caeb0c9d 0x69c327418b8316 0x80e101864e834f 0x193a293cb370c9d))) (q (q (w 0x8f432740eb81d6 0x16602c864e847b 0x1bc2297c1550db5 0x21fc167453182b6) (w 0x117c4ea453b87da 0x14fe13283448a7b 0x15060e8851d0125 0x13864e68a8309c1)) (q (w 0x4ae05f812b1645 0x150e31482310a0d 0x192432581670c51 0x151614e82b282cf) (w 0x10722a3c47307f1 0x9ea2a4c15b0386 0x117213ec27d1556 0xf1c0d184bd0156)))) (q (q (q (w 0x15462f48828878f 0x156631a8a99147a 0xdfc31982210311 0x15c004418988fe) (w 0x15e110808d0116 0xad22adc88f02c1 0x1576004898303a6 0x58203bc0770111)) (q (w 0x86c2f687c904d2 0x117c4664573843e 0x7da22fc6470c2a 0x3d421c40e181c2) (w 0x14c411b45759342 0x274403839c8a63 0xbe43c983e70776 0x5440a6803900da))) (q (q (w 0xd541798142813b 0x293c54941438232 0x10e21cec15f0542 0xf540d34577820e) (w 0xe9442283f705de 0x87c10741a7853a 0x24dc23c8658874b 0xe7408143d58302)) (q (w 0x57411f88708207 0x5f4127439d853a 0xa74279839d0036 0x11c6238875a873b) (w 0x4460348111029d 0x20ba060c0c10185 0x3040a68151021a 0x2a9a061c3110222)))))) (q (q (q (q (q (w 0x5e41d2431185be 0x11e600b8474874b 0xa6c20881a5127d 0xb7c17086b702c2) (w 0x4be20a812f026a 0xbba09ac219136d 0x130425341a58abe 0xc1442a88ef0eee)) (q (w 0x291c0c744118f56 0x1cec17745798d26 0x15fe1af80088af7 0x129a2c3c4c709e5) (w 0x164c152817d0b8a 0x19c4ac44a7898e 0x15fa2c4c01705de 0x15fe00b83fb10aa))) (q (q (w 0x100c200826512e1 0x164600b8855060a 0x11ec23f84591141 0xd7c0c883928b6b) (w 0xe720c8c29d000e 0x7ea127c24f0f5e 0x74c12783f302ba 0x1624174896306ae)) (q (w 0x2414e8421064a 0xfea0fdc5910322 0x5c0338589064a 0xd5c2df81fa849f) (w 0x93c14e85050012 0x278a0fdc5910322 0xfcc0b0839d0e02 0x2d1a192c29d0e0e)))) (q (q (q (w 0xc940ae885102c6 0x114312850503f6 0x7340ea83af06ba 0x644004805303a6) (w 0x93c4b181b30b22 0x121c0b04191853a 0x161a0fdc29d0f7a 0xa74383816113ca)) (q (w 0x29fc21c863a864b 0xbdc4d080f500de 0xe24192826b0506 0x18941ae81fb0842) (w 0x7340ea812509d6 0x1c14022833f03a6 0xa741278963000e 0xd7c16b40458322))) (q (q (w 0x64402280090afe 0x68a022c591002e 0x114216845d0d9e 0xa742c8824f12c6) (w 0x124c1868568808b 0x20fc2e341918966 0xddc21b843d0072 0xe4420784070666)) (q (w 0x1924068809c839b 0x74e00b86450c52 0xdf40888ad101cd 0xf820fdc47f08f6) (w 0x2662127c9ad0e0a 0xa0e23b80e7061a 0x203c1be83bb0d85 0x444568828308fa))))) (q (q (q (q (w 0x93c33381fb0dba 0x5c076865f06ca 0x18bc021864508e6 0x167c1be85d0802f) (w 0x544066837306ee 0x19407f81f285af 0x39217bc4b50f16 0x8e2c88023060a)) (q (w 0x39617081cb09b1 0x11fa192c4730a7d 0x11f2199c3e506da 0x5c41bd82f9107e) (w 0x16942d385b7141a 0x544087806d0666 0xfea0b8c96f029a 0x4bc26a433381ae))) (q (q (w 0xcfe239846e825f 0x3921abc59306b5 0x2a2442640e582be 0x4042ae823e86b7) (w 0x252455a8aa901aa 0x1b5c0c184a70266 0x4060768473054e 0x1b940048357076d)) (q (w 0xd5e07682a70d2a 0xd761108b310839 0xf1a1c9c2650891 0x784490405580aa) (w 0x786198876d09be 0xe7601e883f1419 0x14640cd84f90975 0x1cc531419b8a36)))) (q (q (q (w 0x6ee19a81ba875f 0x1932203c88901cd 0x10a407e440f8442 0xd431240fd8556) (w 0x93c24e86ca806b 0x108611086248557 0x169a197c32f1291 0x30c323442d821a)) (q (w 0x2a8c1f785f48187 0x30e23980c287df 0x11f221bc9950521 0xd361bd8373069a) (w 0x582224c37b1105 0x1d3c14387b90066 0xce2c983c5097e 0x60c4a48a9307dd))) (q (q (w 0xa9c23984790b26 0x1e84019428781da 0x181422b87a30c16 0xce0618473050e) (w 0xa1e03682fd06ed 0x1a2c1fe866b0795 0xa9c34a86b3084e 0xcc30080ed01ba)) (q (w 0x30c23984790b26 0x3d412d81aa8067 0x554113820d1186 0x3dc07c80790106) (w 0x14e416a8009079a 0x20e34a83890cd6 0x98400487b104a5 0xbac18c80a50db2))))))))) (q (q (q (q (q (q (q (q (w 0x8a404183fd0612 0x11cc23c8a310d2a 0x20e00c80dd01da 0x2963b588a106e9) (w 0x86429680fb1566 0x164c0b08009038a 0x29207bc29f05e2 0x164c10c852d01f6)) (q (w 0x1fdc05240f985e2 0x3e40f381eb0a5a 0x1c0b083430036 0xba418b831d01ee) (w 0x3b42c9868b0612 0x296178829f06ca 0x7dc0c080210581 0x29614f80ed014a))) (q (q (w 0x8a424c872d0a71 0x3b44cf81f702c2 0x11e41b2801901ba 0x117c32840f788e6) (w 0x1b1416987db01f3 0x44c31b41ab9146 0x4fc2ba41138c8e 0x2405880a70c8e)) (q (w 0x3ec09b81eb038a 0x8641c4844100ca 0x3dc0d580ed02c2 0xa7c05283fd0712) (w 0xcc23984790106 0x1dc00c80dd01da 0x3c434b80088067 0x23c077808d00e2)))) (q (q (q (w 0x55402d82190116 0x58422880ed1342 0x98401689a08107 0x19fc472823b04be) (w 0x11ec1bc84510106 0x64019840308fe 0x30c300847301ba 0xc342cd80e68033)) (q (w 0x10cc1b883730022 0x1afa016c111021a 0x18b458282a90f0e 0x14ac27a852d08e6) (w 0x18d2019c6330b26 0x13d4316803307a6 0x180407682210a56 0xde423984790186))) (q (q (w 0x1f41bf86330b26 0x1a6c31340338032 0x7b40fa84d901f6 0x884295803302be) (w 0x3b42c9862d0c66 0x11e406180190c02 0x1f41bf837908e6 0x1a6c1e986428067)) (q (w 0x7c426c80fb0107 0x13d40af81ed03ea 0x164c39c8160811b 0xde4076864d0442) (w 0x240798614811f 0x14b40d781ad00ea 0x24ac1bc8593043e 0x11ac032804b017e))))) (q (q (q (q (w 0x87c296855b0262 0x19340b083790b26 0xdfc04680ed011e 0xd941278236811f) (w 0x164c0ae847308f2 0x15d2052c0ed0442 0x2f41fe81550712 0x2a1442d40a788e6)) (q (w 0xc9c05280a701b6 0x164c26986e70636 0x296076822102ba 0x11b4032815500ad) (w 0x3b405f80d702a2 0x1f41bc80c30c02 0x240388056814f 0xe8c1fe405782aa))) (q (q (w 0x282402e89e70d0e 0x3ec531808b03b6 0x15c003808300ca 0x29448384f502aa) (w 0x23c1bc85930a5a 0x3b4110807d011a 0x11e406180190c02 0x1702003c0a708e6)) (q (w 0x3ec21d81b3146e 0x15e07a83eb06d6 0x1f40768221000e 0x11e406186010066) (w 0xc4430e400788e6 0x53c16b80ff0662 0x20e04881111256 0x19cc2038abb0d85)))) (q (q (q (w 0x3ec2cd81b3139a 0x24048808300da 0x241c00382ab1352 0x88429680a5091e) (w 0xdf41bc80ed0b26 0x23427a811106f6 0x180403e8033011e 0x11e400c83dd0186)) (q (w 0xf4c33b400788e6 0xdfc239847909ea 0x1b0a003c00700fa 0x44456881fb0826) (w 0x101c55d85ce8107 0x534036810d0b4e 0xdfc33b808302a2 0x238c088837b06fa))) (q (q (w 0x18040768593000e 0xcc03e83790186 0x180411080ec800f 0x147c02b408b8186) (w 0xaa435f826f014e 0xd642138b31106e 0x6430080ed078a 0x14ac003852d0186)) (q (w 0xcc2c983790116 0xce239807d08f2 0xcc1278b3f0b15 0x138415486bf0a96) (w 0xd941ac81b3106e 0x14ac29683c509ea 0x3b42c98b310116 0x1c213807d06f2)))))) (q (q (q (q (q (w 0x11e406180190c02 0x1f41bf864d08e6 0x12a2003c4730c8e 0xf6a00cc187060a) (w 0xce22889a1073e 0x15e56d85b10a69 0x1f61078a110421 0x20ea045c0070801)) (q (w 0x824312408d800e 0x5344328438811f 0x2b6c0df40a5800e 0x2b442d285a30b7a) (w 0x1c340db803b05b2 0x41406680c9146e 0x29e11887751636 0x2f634086dd0105))) (q (q (w 0x11fa061c32d0c39 0x2a7450683e50616 0x1b447e40d788c6 0x376132826281b7) (w 0x39e01f804109c9 0x164c2be855f070d 0x3c6118828081df 0x3ce06583df0079)) (q (w 0x189207ac00708e9 0x70c31240f78436 0x416003864481f7 0xda2086c2250c49) (w 0x1602098c601000e 0x4de2c986f31192 0x4da09fc8090c49 0x31c082415d81fe)))) (q (q (q (w 0xbdc31240c78262 0x61e0f986248263 0x1892063c0c70c01 0xd4c1e141ab8a8a) (w 0xabc0f782ca835b 0x6be0e183630416 0x1aba0dbc0630f71 0x85c034814f0082)) (q (w 0x33c41f837d0f66 0xbe43c9847b08fe 0x7162058650837f 0x14442ac41e7820a) (w 0x34431a89090f1e 0x1dc247832908f6 0x20020f5c10503ce 0x7c63e485ed04d2))) (q (q (w 0x12bc03688fd01ad 0x23840f8864d0c6e 0x1940a680c70b26 0x35e003864502a2) (w 0x12fc2b987c70789 0x64c0b841f1800e 0x42c53582810336 0x18a431b864d0462)) (q (w 0x159424780470c96 0x7c40038645029a 0x79206bc0d7056a 0x19406b8137826e) (w 0x23840a6815101fe 0x1f0206bc0c70b26 0x23842b985ed0eca 0x12ba0b8c0c70b26))))) (q (q (q (q (w 0x5c4319837f010a 0xe74257408589ae 0xad40f8863306fe 0xf7c06880cb010a) (w 0x1914202840901ae 0x11d42188403000e 0x7ac003807701da 0xca43224085818e)) (q (w 0x18a2042c085000e 0x191404280d781a2 0x6fa03bc00700ee 0x12d402180858d7a) (w 0x18e40df404382a2 0x1c082863d0c86 0x2ac4c0895c82e3 0x23dc11c8541083a))) (q (q (w 0x1b2c534807307aa 0x24dc06381d11392 0x66e2c988950442 0x31c01780bb02c1) (w 0x344078402f926e 0x2ec042862e8177 0x10c0328a6302c6 0x1dc00380c701da)) (q (w 0xbc021c171020a 0x11d42c988950336 0x3b403b8365000e 0x2104326402f818e) (w 0x1914042c6510816 0x2242017c007005e 0x12bc1bf82f9107e 0x160426481a48177)))) (q (q (q (w 0x10a40b08af50642 0x2114063859311d6 0x31c076802f137e 0x1dc1b2800708ea) (w 0x101420485d4805f 0x19e417c84af06fe 0x192405d864c81e3 0x135c00380770c8a)) (q (w 0x1c23a802f0862 0x31c151849e805f 0x194420581be820b 0x1dc32480070c8a) (w 0x161403185f482e3 0x18e06382a70b26 0xca405f81b7086d 0xbe42c980630806))) (q (q (w 0x19140b881610c92 0x1c06380ed020a 0x1dc324406380ee 0x25b44068496820b) (w 0x4140b8c59305f2 0x7b40b1891100ca 0x19142c9892f1396 0x18c10d8077000e)) (q (w 0x4a20cdc0c701da 0x5c424b80650956 0x414094c21b05f2 0x66c1538aa302c6) (w 0x31c076806302be 0x169a031c0070c8a 0xedc0044105819e 0x35406c8475145e))))))) (q (q (q (q (q (q (w 0x1c06380ed02f6 0x7d41ab892e81b3 0x3d4063859312f6 0x18c06380ed01b2) (w 0x1dc021806380ee 0x2cc40c78a628087 0x31c07684030086 0x12c001806300ee)) (q (w 0x36622887228097 0x14c025847b010e 0x1dc0318645009e 0x3b452e80f5000e) (w 0xd74021404b818e 0x1dc06380ed0806 0xbc02581db00c6 0x164c10f80ac8087))) (q (q (w 0x10c23f837913b6 0x31c076804b03b6 0x10e017807700c6 0x4a40b1842f041d) (w 0x283c1bc86450c92 0x86c0eb81ed125e 0x3b4021859302b6 0x18c0038077018e)) (q (w 0x5840ae878a8087 0x12e00386450c5e 0x54407f8065026d 0x12ac077404f829a) (w 0x3440e481610926 0x1c322804f07be 0x1944598804b0806 0x31c07684030816)))) (q (q (q (w 0x5a025c0070c8a 0x1c3228329037e 0x10c0318077018e 0x18c01780770096) (w 0x86c2a440178086 0x31c0768017005f 0x5e03b804300c6 0x21d419a882712d9)) (q (w 0x19e41bf80bb107e 0x1934021c4af05f2 0x10c40df84050812 0x1dc00b864901ea) (w 0x18b200bc0070c8a 0x2422025c63103c6 0x1e2c503404f8d7a 0xa7c11f828c80a7))) (q (q (w 0x18e00b80c70306 0x26c203bc07d1291 0xd5400482670442 0x5c14e823d126e) (w 0x2b607a80c701da 0x2132075c01701d5 0x5e410e80750a4a 0x3b400b800702b6)) (q (w 0x50c0044075818e 0x22c4110886f06b6 0x3d42c981550172 0x3b407580b702be) (w 0x155a077c017018e 0x207c205840508c6 0xae442084af1622 0x3443c582810c6e))))) (q (q (q (q (w 0x1c74109884d02c6 0x3b400b864d0c96 0x1c322804f018e 0x9540af80ad01de) (w 0x18e06380ed00c6 0x14bc0a4844305e5 0x10a4437815500ba 0x164c03185270856)) (q (w 0x31c07580b701ea 0xcdc2b14063802e 0xbec2768445087e 0x6c0e38a8d0916) (w 0x3b400b8007053a 0x6e07a8161018e 0x21bc23e83790d05 0x46405a40ad88a2))) (q (q (w 0x2e448380ad0012 0x3ac2c9815500b6 0x31c076821b01ea 0x5840038645010a) (w 0x6e07580630036 0xaf435a804d0899 0x2aa4437824b0012 0x4cc5788a8d0202)) (q (w 0x5c0038593054e 0x21607a80c701da 0x21bc23e80310cb5 0x512018c15508a2) (w 0x12d407f80650e16 0x86431480310f16 0x1c322815500b6 0x3ac04280c701da)))) (q (q (q (w 0x3d400d806302c2 0xc6324801b80ea 0x10c417c81e70e29 0xc400380f50c8a) (w 0x100c38a405b802e 0x58c24b84ab0b0a 0xbe404e80bf0522 0x191421885930062)) (q (w 0x5c06382a7000e 0x74a018c05b01ea 0xc402dc431002e 0x143200dc01b01ea) (w 0x25d400480d511d2 0x5c0038249076e 0xc607a80c701da 0x1c32281c50651))) (q (q (w 0x6bc179816080c7 0x12741aa88e907da 0x241c29683e90012 0xde411089a90e72) (w 0x34435e804f08fe 0x3b400b859300c6 0x1c32280f5018e 0x25fa031c01b0062)) (q (w 0x8640398a69055e 0x5c0e187d11626 0x1d607a80c701da 0x164c29388e102c1) (w 0x100c00bc017018e 0x1c32280750652 0x10a2042c0630036 0x1d400b84030312)))))) (q (q (q (q (q (w 0x31c076808501a2 0x6c00380310c8a 0x16c07a400780c6 0x1e00d8031000e) (w 0x1da00bc0d10651 0x10ea00dc183065e 0x6a018c47d06d6 0x5340a780bf00ca)) (q (w 0x16e3c780828037 0x6e3be801b0c49 0x18a405e841703f5 0x44c32386810036) (w 0x1662031c6510c6e 0x2a642a84075800e 0x23f42248a0c80ef 0x544194814d00da))) (q (q (w 0x13cc3828454810b 0x8c0d182890fde 0x16ea011c29d008a 0x114423d847d0826) (w 0x1df407f844b0f1e 0x116003865109ae 0x109418088670a8d 0x153416e861510de)) (q (w 0x27631b86290462 0x2714564857b0011 0xb7453b86150366 0x2744898447073e) (w 0x18a4118865100c6 0x5a04ec0070c6e 0x27400bc6450816 0x1140128629001e)))) (q (q (q (w 0x116288865100c6 0xbfc2a7838d0a65 0x17942e985cf090a 0x1e3c4f5801511fa) (w 0x1bc3be896f069a 0x104442383fa813b 0x5c003868710b6 0x2740128629001e)) (q (w 0x114195833b0682 0x18dc26b8063091e 0x11843fe400f8ca2 0x11ec38a810f0216) (w 0x116037877d069a 0x11404480d70651 0x3c0d386450816 0x194431b80630862))) (q (q (w 0x94084808c801f 0xfec42a8846813b 0x29c30a89c510b6 0x1914300809d0c52) (w 0x7a4201841b08a2 0x135c031884108fa 0x193402386510c6e 0x191204ec007001e)) (q (w 0x18c01180a783d2 0x8e04e800f008e 0xa7401183c7014d 0x18c0078047013a) (w 0x8e0688084801f 0x5ca042c3971325 0x1bec0c980131116 0x25bc087810b0d3a))))) (q (q (q (q (w 0x9cc012801b00de 0x104c051401b891e 0x96224878f0b9e 0x15ac4a9819704f9) (w 0x5ac01285b90b52 0x18a4118854d09fe 0x18dc328864b0036 0x2200dc48f001e)) (q (w 0x1c1da809d867a 0x21bc28987408147 0x1c132880b0146 0x29e00385948147) (w 0x1c0a680ff1409 0x6c0518b1c815b 0x1bc007863700c6 0x102c02240a38112))) (q (q (w 0x18c21880a30c8a 0x22432886370036 0x54406d814c808b 0x33406485a68147) (w 0x2de01280b58146 0x18dc1e384810376 0x18a400b86290c96 0x3c32880630036)) (q (w 0x2b3c3124017808a 0x1e3c20985cc8037 0x153422b87cd0f22 0x2c3f98628808b) (w 0x42c01285a7016a 0x5c3288637021e 0xbc40464063800e 0x16a40ca8629092e)))) (q (q (q (w 0x2a6454e860102b2 0x102c20b841b0c8a 0x17c42b585690806 0x1554231846105b6) (w 0x153431b882b0b1a 0x1a411a85a6811b 0x13b40d982c3004a 0x53c006808d09ea)) (q (w 0x18dc1b28063029a 0x18e00b86510c92 0x43c15c87311199 0x15a423085f08173) (w 0x53405f86c908f6 0x14427e800b0172 0x153427f8649011a 0x1c1c48637045e))) (q (q (w 0x19240c8864b0a86 0x18c283872d0a66 0x5c31b86510a9a 0xb601684ae80c7) (w 0x236003834b0521 0x1c046834b00f9 0x1f411f829280fb 0x13a03ec0070696)) (q (w 0x201c1cd404f8f16 0x276003809c811b 0x12bc201845100c1 0x2c2d340619082) (w 0x2e60038051004a 0x232039c0730c49 0x2754189843d08b6 0x53c00680690662)))))))) (q (q (q (q (q (q (w 0x100c052408d829a 0xdda05ec4570f22 0x31e067896d02a6 0x18dc22b80310d35) (w 0x18a2018c1130c8e 0x42c01280b9016a 0x18a205cc637021e 0x1894034807d016e)) (q (w 0x5343be814f017e 0x5c32886370172 0x1f60188063003e 0x32c3f980dd0c89) (w 0x9405a85a70c52 0x5340a7806d00d2 0xc432886370172 0x5c03e848900c6))) (q (q (w 0x33c0e64017800e 0x22a417c822b1296 0x1f6171820280c7 0x1882036c06d15ad) (w 0x1c3d240b78542 0x33e06f81468173 0x133a06ac8130895 0x36e17482eb0846)) (q (w 0x6fa06ec42302fd 0xfd404e40df941a 0x12bc030840308a2 0x28a04ec2651082) (w 0x2542060c2e70182 0x1c1fd83ff073e 0x352076c68701d7 0xefc1cc40d5800e)))) (q (q (q (w 0x197a077c5390a6a 0x8b437b40f5817a 0x544140806b0466 0xa0404d827e8203) (w 0x1ae01c816d00d6 0xfc0ef85a500fd 0x3340a586ff0c06 0x1043af407f8192)) (q (w 0x542020c069029e 0x1f2034c14d00d6 0x102c4b4406b86f2 0xcca04dc0850b86) (w 0x1a62084c0070756 0x3c4322410b800e 0x1c1ff406180c2 0x44e00383f8821f))) (q (q (w 0x113a08cc0070895 0x1c1fd4129800e 0x4de00386de8267 0x1d220a1c0070e3d) (w 0x1c45d4145800e 0x5260038708828f 0x1f8a0a5c0071225 0x1c4964153800e)) (q (w 0x576003834482ab 0x232a0afc0071045 0x1c2464163800e 0x146003805082d7) (w 0xcf20b8c0070729 0x1c3fc4173800e 0x5fe00388fa82f7 0xeca0c1c0071489))))) (q (q (q (q (w 0x1c26e4189800e 0x64e00387d8831f 0x7620cac0070cd1 0x1c0154197800e) (w 0x66e00382628057 0x11c20d2c0070695 0x1c1c941a7800e 0x5d60ba8624800f)) (q (w 0x18920d7c1d10c49 0x61431241818302 0x5de0bb8624830b 0x18920dbc20b0c49) (w 0x84431241bb843e 0x7160e786248387 0x18920e3c2070c49 0x5e4312407180e2))) (q (q (w 0x73610e862482f3 0x18920e7c2010c49 0x7e443e41d18e16 0x75e36a862483a7) (w 0x18920ecc8f10c49 0x24a431241db87c2 0x79e40b862483cb 0x18920f4c9ad0c49)) (q (w 0x1a4c31241eb937e 0x7c64cf862483db 0x18920f9c4350c49 0x29a431241f5954a) (w 0x7ee0fc8a2083ef 0x1892100c9a90c49 0x12b4312420390d2 0x8261dc8624840f)))) (q (q (q (w 0x1cca105c9370c49 0x132c312420d83f2 0x8462668624841f 0x189210bc9df0c49) (w 0x5fc31242199066 0x86e350862482ff 0x189210ec90b0c49 0x7e40cb421f91ee)) (q (w 0x7e651d8624832f 0x1892110c3b70c49 0x296c31242259516 0x8be5628624844f) (w 0x189211ac9b30c49 0x26c4312423b8dda 0x24e0498624847b 0x189211fc2b30c49))) (q (q (w 0x95c31242398472 0x93e18f86248497 0x1892129c30f0c49 0x694312425584ba) (w 0x95e43f8624834b 0x1892095c12b0c49 0x14ec312402f805e 0x9761ea862484b7)) (q (w 0x189212fc3a50c49 0x15e43124135826a 0x98e278862484c3 0x1892133c3af0c49) (w 0x3843124269881e 0x9be14a856e81c3 0xbd213ec7550c89 0x1043e68461016a)))))) (q (q (q (q (q (w 0x19340238449095e 0x9fe31b84d70c92 0x269a144c33f0c89 0x2e413f428d808e) (w 0x3e007827f802e 0x19340c68033095d 0x3ac004855f0142 0x20c443c821905de)) (q (w 0x191401186368067 0x85c0b080330047 0x2e428781fb138e 0xce13f800f014e) (w 0x1c140e982190011 0x5ac06a88130296 0x9fc01988450676 0x3fc1c481288067))) (q (q (w 0x3561188a370a72 0xe242c1849b0225 0x14d429c82950a96 0x18dc240823114d6) (w 0x21e407580bf0066 0x352075c27f001e 0x35624081b309d2 0x18da011c0eb0045)) (q (w 0xcec01984ef01aa 0x8c431b40d58046 0x3540a383890a72 0x8e01180330902) (w 0x13440994033851a 0x584154841881ab 0xde420182e30bda 0x165c32387cd0f22)))) (q (q (q (w 0x3c13f8273097e 0x173a011c0330046 0x2d2019c5d70fae 0xf0423180330082) (w 0x1934023884108fa 0xa3431b843109ae 0x9fc00782230067 0xc5c03e40238046)) (q (w 0x67c1b0806705de 0x12fc02c83d10752 0x8c14e80330b2e 0x3e139827f001e) (w 0x362011c4270211 0x1d8425785390656 0xce326864b0e5a 0x16620182f1021d))) (q (q (w 0x10405a83151539 0x18dc42084af114a 0x3e007864b0c9a 0x19e328854d0a0d) (w 0x3e00b80b9001d 0x37443c819505dd 0x3e0078628816b 0x191446380e10011)) (q (w 0x10c423f80bb0806 0xd9432480310416 0x135c00e864d008e 0x18442040bb801e) (w 0x1924326843109ae 0xa3405d800f003a 0xbc40878644803b 0x25cc15d80bf0806))))) (q (q (q (q (w 0x186037896f1082 0x7405dc64d008e 0x10c0608a9c803b 0x10427b87cd0702) (w 0x11fc23e88490782 0x193404486490e5a 0x5c2b280470c96 0x3c326804700c2)) (q (w 0x28a021c01d0c6e 0x27454e864501e6 0xc428a84a3062a 0x193431b884108fa) (w 0x7424480470c96 0x3c0448043001e 0x694133400f8176 0x2e4007401d80a2))) (q (q (w 0x5e15b800f802e 0xc60078365047d 0x1912021c465095d 0x98407f81f30f16) (w 0x3c00f8629030e 0x2200fc031014e 0x11a411281ef0206 0x8fc1b2841509aa)) (q (w 0x1d400f80a7143e 0x186a00fc00f035e 0x572018c339065a 0x240416881db04a2) (w 0x9040074051801e 0x276121800e80c3 0x3a051c2df001d 0x75400740bb8396)))) (w 0x183 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17531416866987303042629638),(3,990912328974418034),(7,186),(11,59),(12,1040455773166428295),(13,792727002435403815),(14,1085493966315397166),(15,1080993118622015534),(17,1121516718168154259),(18,3342457),(21,1157557610821902470),(22,508956791645274139),(23,8892366574258851520558),(24,8486204898677766316074),(25,72544183289052567706689586),(26,72846340961464289342849070),(30,1842016232757452818),(32,925707),(33,1278065),(34,544998784347488347),(35,1966161),(37,8634058111278113284150),(39,9150666042130465218586),(40,70730240941108692509417518),(41,8634058111278113284122),(42,8338914727844826472562),(43,20106926480519125504680028174729732140),(44,118207567044679),(45,544985587791618071),(48,12148170899),(49,544998783743385687),(51,1117021365884313650),(52,4206321551456925507606),(53,9187564043225642451025),(54,450567),(56,9597706286),(57,9597673518),(58,2031856),(59,36574286192426872751194184),(62,9187564043225643221106),(63,32040334510305875408936983),(64,1085496717980688557),(65,4464521935190076350487),(66,136355548725335),(67,1035927975759634514),(68,15503646766),(69,118211594469526),(70,513469187499933722),(71,792727004046802990),(73,71031291678273249297186862),(77,136355549757527),(78,12148170866),(81,12685058205),(82,972895723186774042),(83,256),(86,120402429534230),(87,517976086736068699),(90,75264524570040276482154611),(91,1121514516997644435),(92,2040049),(93,15772000427),(94,14429151258),(96,15771984011),(97,128653330358378),(99,2150190460839210843339838615339022),(103,1035946124077326450),(106,75264524642104469737357427),(107,12214525975),(109,9187519000632232583282),(111,1837531876798685260),(114,8670811987840976789619),(115,58830448975883),(116,986406525491798130),(118,8523382168583398432918),(119,102158474949975365736874002),(120,4169441598849749295191),(122,1035947775491883034),(123,132503030833198),(124,1117012564825235516),(125,102815948431406),(126,75263159303789047847223432),(128,284758549830665695489943715862),(129,1121499123834781831),(130,1842020077893992458),(133,1040450275608043655),(134,8892172917275247042606),(135,118761685827734),(136,745483),(140,120960977551514),(141,102814740209757),(142,9187464955233519591538),(146,995413728706117746),(148,120410617757850),(149,69823509827029155036119063),(150,128104447197230),(151,842273747042017394),(152,1058448722608185390),(153,118761685926038),(154,779216205164634158),(155,118211795427475),(157,121508719665298),(159,1121523314097201198),(161,118211594215559),(162,120410617782426),(164,990912328639144083),(169,986403780672577675),(170,972895730300936330),(172,222104838832168),(174,1053962723422060682),(175,118211594018951),(177,986399382491603098),(179,8634112154473641869359),(180,544992186337779753),(184,981902925864427635),(185,1053963273782313099),(186,100616656707630),(187,92919940833326),(188,127004935774254),(189,7969961796231957798986),(191,8523368657782637125678),(192,100616522227758),(193,990912328102273181),(194,127004801294382),(195,1058448727105191982),(196,70730241085215083955568755),(197,75264155662188648540119154),(199,1121511768352768114),(200,544999333499256905),(201,1053962721878532243),(203,1053962721878499375),(205,9150602992287317287026),(209,1017933926738837618),(210,100616522113070),(211,8634062631376791371932),(212,124258908258418),(213,8855495628299160141870),(214,1121520566727778418),(215,129205167022126),(219,96768433111086),(221,132503030800430),(223,63228831531095),(225,93469629595694),(226,102815813951534),(227,94019452526638),(228,8634112154473641828406),(230,11879653422),(231,97318256042030),(232,103915459821614),(235,1085494517078237230),(236,68613440138141325228826670),(237,6899902023371278147630),(238,66527366406199),(240,264948790447220592726694248454),(241,63229099991127),(242,846779546095403054),(243,792727003308638254),(244,8670987648018592907310),(245,1085496717980573742),(246,1058448727910498350),(248,968374537145081902),(250,1085494518957285422),(251,8080516174183534911534),(252,1085494515199189038),(256,102816149495854),(257,1085468126920122414),(258,8338910223695779127410),(259,8080642274971020574766),(260,9482711950599925096494),(262,75264524655623515695136815),(263,6936818031165765992494),(264,6936818037214422122542),(267,1121523315976249390),(268,1040455773166034990),(269,1044962121572474926),(270,1058449279075696686),(271,1058448728715903022),(272,986391134677852206),(274,8080525187430506258478),(275,72844680538322124657705006),(277,6107619347),(279,132503232192558),(282,96768365748270),(283,633900262407315420053641724072),(284,8670811982342277775406),(285,1040455770146414638),(286,1040455770548789294),(287,1080993118353317934),(290,96767157788718),(292,102816619585650),(293,9482711948405666537518),(294,102816350888050),(295,1058448726903808046),(296,950359589014364275),(297,1058472918575538222),(298,1085496714423746606),(299,842267148361449518),(301,6936818029516498550830),(302,71032730817071915744944174),(303,1085494515131858990),(305,8670951602177935564846),(306,120410953375858),(307,132502292324398),(308,11879186478),(309,136905640812658),(311,101712946593880),(318,963833548350644250),(321,1747455485533708377),(322,134154512908402),(323,6912819207),(324,986407075717202006),(326,1966298),(333,842273745229897842),(342,136355549880457),(343,842271545871089778),(344,136351858475160),(346,15705333875),(349,7584014350),(351,134705409843314),(385,633900564269749862850587328626),(393,6107512851),(401,53198934889711962890010758),(402,8634062633022300176498),(404,5906292758),(406,925725),(412,517976086736068650),(422,630798),(426,120410684416114),(431,118211661160562),(432,136905641074802),(434,15436898419),(448,62129655570505),(450,130307833036989),(453,1080990361923018823),(455,1017928977057505394),(459,8120926295),(464,9187564043225643262066),(470,124259646742642),(472,986407080079966322),(484,96768432914478),(487,1017933926738862194),(491,56630687973431),(492,1121520564580032626),(504,1098981675721973874),(505,1117016964482875506),(506,986407080079450226),(507,1099002568590942322),(518,1080930438875078768),(522,846779546565165170),(527,1121511768487010418),(528,16174686254),(534,1842022277185617926),(548,77),(553,8338770595064497520754),(558,986406526230118514),(562,1278045),(579,1121520564311597170),(584,132502560792622),(593,1017933924591100018),(599,925788),(602,5838921742),(606,124255217016946),(618,842273747041992818),(627,75262532168530987465097330),(641,131951865077848),(644,1058458625931436205),(646,842273745968218226),(654,6899902032168378056819),(657,981904029939548275),(664,633900262407315420054245736620),(670,58829979230234),(681,7583875086),(688,13355589679),(691,136355548954712),(699,50583642456093),(711,14631010417),(717,213856219643910),(718,66528171671602),(720,27202970889757340920266758),(722,222652312666118),(723,224851335921670),(725,3350807),(726,5838921775),(727,3350811),(729,3186987),(730,131956025786397),(740,222656742391880),(748,3187027),(752,1153054010590732464),(757,123314861323729655803740198),(769,463901001410535438),(780,119857237147736),(821,116010826260627),(824,1035948325248360595),(831,100617461899411),(859,102814874558598),(862,1117010367546597430),(865,213310893555784),(878,745549),(889,102816753819802),(890,136355885252797),(891,32340684347767820887670790),(895,463901001343385614),(897,7785512989),(898,129207784136843),(907,7416487435123968778406),(910,7584178224),(915,8080516178031825715357),(918,128658296430691),(920,28110587807869520008265734),(926,224855966466058),(934,124807925784691),(936,66528171720760),(938,517964540790104090),(939,127007620407462),(949,1080992559536848910),(953,8855491117546331652156),(957,72544183234939548357591066),(958,385050),(965,5838921754),(967,991305),(970,720925),(973,14361747470),(979,102816485187731),(998,745552),(1005,103916399558813),(1006,297139463151911156474438058054),(1007,1777756),(1015,98416425255046),(1023,7181393949),(1036,655389),(1045,66528171884636),(1056,925784),(1071,842273747645841542),(1073,164378196393990),(1083,16174973137),(1084,136903762043084),(1088,1044962122311344342),(1104,131956025802833),(1116,11879686190),(1122,224855966588942),(1126,66528171753532),(1151,222657211752454),(1152,102816485294234),(1154,9150638968851158327395),(1156,131953609867318),(1168,17531121683048928624328710),(1176,8523382168583801094294),(1178,103915862761628),(1182,3691372569),(1189,517970588104056854),(1191,131957301944492),(1197,66800826230520022209495176),(1205,7584153648),(1207,385046),(1208,1785944),(1209,5369282607),(1219,15436791879),(1221,102816753819818),(1228,58829979648070),(1229,58829979648014),(1232,14631010397),(1246,981884784526180375),(1260,1117024664621359272),(1268,517972787932479526),(1269,4966629423),(1275,111611974221965),(1279,9150562451642387767445),(1286,224306345467980),(1290,62129588420650),(1295,9482684926257677164683),(1298,103915929870504),(1308,842273747646120104),(1319,6899911046515666509959),(1330,3283912300070531317766),(1341,828762948898177171),(1344,1062978718434410635),(1353,102816686727334),(1379,1777777),(1391,62129588469808),(1402,136901614207129),(1404,10469974103),(1405,1080983767806246939),(1407,1269807),(1411,96768164479022),(1414,842268248410013742),(1425,981902378725490711),(1439,128657491050589)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2559980 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x3a06cc1af001d 0x48c00740dd855e 0x3ae090800e81c3 0x3a079c11f001d) (w 0x45c00741098592 0x45e165800e8227 0x3a08fc2cf001d 0xb440074121859a)) (q (w 0x51e00b81c08247 0x4520a5c0170379 0x9240074115802e 0x3ee07d800e82d7) (w 0x3a0c6c1c5001d 0x91c0074195849a 0x6be162800e833f 0x3a0dec2e1001d))) (q (q (w 0xe3c00741c1858e 0x72e0ec800e838b 0x3a0a4c149001d 0xf64007415382a6) (w 0x7560ed800e83a7 0x3a0ecc0171241 0x7a400741db83ca 0x7a61f8800e83cb)) (q (w 0x3a0f6c1ed001d 0x1bcc00741f3961a 0x82e4c5800e83f7 0x3a111ca39001d) (w 0x10540074231949e 0x90e20f800e8483 0x3a123ca1f001d 0x1e9c007424988a6)))) (q (q (q (w 0x7de0fb800e849b 0x3a100c201001d 0x5c2d042618a12 0x83e107800e84ff) (w 0x3a14ec6b7001d 0x60c00742118422 0xa7e26a800e8307 0x3a10ec21d001d)) (q (w 0x64c007421f843e 0xa8e393800e8327 0x3a153c4e7001d 0x65c00742a98fb6) (w 0x886110800e832f 0x3a112c225001d 0x89c00742ab9526 0xabe286800e844f))) (q (q (w 0x3a159c51d001d 0x204007411b8236 0xa6e14d800e8103 0x2049c093001d) (w 0x8fc0074001802e 0x8e611c800e847f 0x3a102c205001d 0x93c007410d821a)) (q (w 0x94e129800e849f 0x3a15bc901001d 0xbc007425784ae 0x96e12d800e805f) (w 0x3a0d5c1ab001d 0x217c007425d84ba 0x40e081800e8573 0x3a097c12f001d))))) (q (q (q (q (w 0x4c40074187830e 0x396072800e8263 0x782007c263001d 0x5c03f41e1802e) (w 0x5e00b806880ff 0x60a034c01f0c95 0x138c257832b08a2 0x1934018c03109ee)) (q (w 0x1462034c1b300d2 0x11e27d81df008e 0x25c04c81c90a71 0x11c0ec41838192) (w 0x3cc06180310076 0x5340c1814f001a 0x1a4326805101fe 0x424192400d803e))) (q (q (w 0x73411a40318346 0x11e07886668077 0x11c27b836f09c5 0x5741c483e70716) (w 0x1e2c25a832901fe 0x6cc314843101a2 0x12240c680310c8a 0x22018c00d003e)) (q (w 0x11e13280550336 0x5ca00dc0650035 0x9940238563075a 0x3f2023c3cf07ee) (w 0x4e41d88161063a 0x69c43c82ef037a 0x51400180e30276 0x47c192845d000e)))) (q (q (q (w 0x2b1c1fa406984ca 0x6b403480e101ba 0x1540d183cf008e 0x3400f84890c9a) (w 0x6c140400d8062 0x193200dc0d1096a 0x11e109864b0e3a 0x8a4023801b0c51)) (q (w 0x1e2c314401b8246 0x191400d80ff008f 0x3600f8031001a 0x6e15281750555) (w 0x71c09489f70645 0x29ec3358157039e 0x584150824d0cfe 0x3ec081825701d6))) (q (q (w 0xc600680750036 0x40c02ac1810269 0x48c11080eb0012 0x1a600680750062) (w 0xae2019c2290065 0x7c01980e100aa 0x6c03482230062 0x23a019c00d00ea)) (q (w 0x240f781810536 0x904243822105ca 0xa8c019816b0946 0x122403a801b0062) (w 0x19b2006c00d003e 0x21c35e840b07ae 0xec0b0401f8c8a 0x5741d580090146)))))) (q (q (q (q (q (w 0xbc090818d01b2 0x194423288cc8063 0xe2400f803105a6 0x634006812102ba) (w 0xdac23e403181b2 0x192c23284e5029e 0x3fc07981b30e5a 0x7a018c03101b2)) (q (w 0x68c0d4801f8712 0xc606c84890062 0x1534019c9050cd9 0x5741c485370a72) (w 0x424114818d01b2 0xec10840558062 0x4240d7805501ba 0x892018c18d0062))) (q (q (w 0x15608b81230842 0x1a6172813d12b5 0x1a443b84670471 0x5840a481b70342) (w 0xacc15b80b3045e 0x10840fb4069843a 0xbc02a8069010f 0x29a034c031001a)) (q (w 0x79c0bb8093048e 0x6541178161036e 0xbc0348055013a 0x14202ac031001a) (w 0x154018800d010e 0x11e023864480d3 0x122409181a301fe 0x13400f8152810f)))) (q (q (q (w 0xf240bb8009040e 0x6541178161036e 0x1540348087013a 0x7e006802f0062) (w 0x7e00f80b90019 0xa7c113836504b9 0xa2a017c0d9043e 0x82c004824f0302)) (q (w 0x3dc111811705ca 0xbc07080eb03ee 0xbe06c82030546 0x19c412b818104cd) (w 0x14c40ba828a8063 0x67c0c9802b046e 0x6340188189000a 0xc605c802f01f6))) (q (q (w 0xc432881a5036d 0x9241f940318172 0xc2026c0b902d6 0xbc244804d0842) (w 0xa4a017c01f001a 0x42412b8181048a 0x7c01780eb03ce 0x50a006c00d0842)) (q (w 0x2c1c01381550a46 0x79200fc00502e2 0xb442040278e0a 0x16cc0a5402d86fe) (w 0x11841c081df0d86 0x10419c84f70e3a 0x197c3308449095e 0x34146402f8cc6))))) (q (q (q (q (w 0x3fc03281868063 0xdec041814d02a2 0x19444b887cd082e 0x2e400686290c8e) (w 0x774324404d8062 0x169a02ac6510c52 0x9403681110466 0x1944314864700ce)) (q (w 0x10b2033c04d001a 0x94046806d0222 0x18a4323864b00aa 0x13400680670ca2) (w 0x22a018c0310172 0x12ba026c10f0a46 0x6ec1114055967e 0x43400181f1003e))) (q (q (w 0x1d400e8650803f 0x2e411f401d8062 0x3ec081825680cf 0x37c115803c80d3) (w 0xdfc36e82f91296 0xf633386610cae 0x15602a80af005d 0xbc02a802d01e9)) (q (w 0xc4c008859a80ab 0x444257899b0506 0xdfc42083311332 0x193402a803d005e) (w 0x741b28067001a 0x17c2f08366805f 0x2d40b083830a16 0x8041a38009016e)))) (q (q (q (w 0x7c2cb801b0842 0x120c14381e08037 0x19c00d401f8662 0x1f740df401b86ca) (w 0x194c241844905f2 0x37a01ec65f0cc2 0x195c4a5822b020a 0x195202ac1110cce)) (q (w 0xcc4189801f03c6 0xf408886dd00aa 0xd9403385650036 0x74006802f0a22) (w 0x4bc2c7401b8062 0x7e05c864d01b2 0x3fc16989a10ef5 0x1a414f8241025e))) (q (q (w 0x8140e280cf0712 0x2e4006801f0912 0x36018801d0036 0x57200dc4590ea9) (w 0x7606c82570756 0xf240e1819d02c1 0x185200fc2b703e6 0xbe32586470a7a)) (q (w 0x572018ca150c95 0x41c323403d86aa 0x184435e879480ab 0x19e4d0839680bf) (w 0x3412b82190311 0x1a606c82b5031a 0x20640a8836d07cd 0x28c02f861501a2))))))) (q (q (q (q (q (q (w 0x36415a81f502c2 0x1a41d5864501f6 0x1d4006815d0712 0x3e202fc0d9031a) (w 0x484169805f0146 0x36415a81f502c2 0x17e07d800d00ea 0x15630a8055005d)) (q (w 0x18c431687ff0c21 0x192c0f1864680db 0x95c0c282668107 0x7d40b08061010f) (w 0x3ec0068075056a 0x191202fc0d900be 0x7ac250808b15f2 0x2ac0b080e504aa))) (q (q (w 0x87c15b82b30166 0x3403a81f90ca2 0x19c322408d80be 0x5840de80f880cf) (w 0x7e408f82b705a6 0x234006805f00a2 0x840eb405180ea 0xf4043405f84be)) (q (w 0x3640c68075001a 0xd7c043408d80a2 0x23e006826d050a 0xac4294807b0069) (w 0x1bd41768137070a 0x17c12b835f050a 0x58412f84c30376 0x3ec03a800d011e)))) (q (q (q (w 0xd606c80510242 0xba43ab83850a51 0x6ec0eb805f060e 0x28c0b081790986) (w 0x484046803500aa 0x3ec06c8075001a 0x37402f8210806b 0xd40c6800d035e)) (q (w 0x37201ac07500a2 0x8bc0db81850922 0x14401a82b70246 0x18d201ac00d00ea) (w 0x13c32240518f16 0x3407582570432 0x36401a82b501fe 0x4cc20185b4809f))) (q (q (w 0x44c02ac0b10c2a 0x3410c82570152 0x13c06c82b5006a 0x14e029864480f7) (w 0xd407f804f00f6 0x3ac043404f81b2 0x13c01a800d00f7 0x4ac00d8610809f)) (q (w 0x6e322814d01a2 0x2c44d087df0265 0x86412b80a90226 0x36415a8035001a) (w 0x3fc0278053009e 0x2762027c0d9006a 0xfd4074821b025a 0x53c032802880a7))))) (q (q (q (q (w 0x95a014c14d017e 0x14e00680eb00a6 0x86c18282ad0051 0x2a402a4029830a) (w 0x14c0148257041e 0x3401a81c101fe 0x102c2814029809e 0x191402880f3010a)) (q (w 0x26c01a802901fe 0xd2014c0290c8a 0x146006802900f6 0x57c15f826f04e1) (w 0x72c20189ff0ca2 0x12ac260852102fe 0x92c02f821b02c2 0x4240e080fb041e))) (q (q (w 0x13c0538029006a 0xd407f802f001a 0x3fc023805101b2 0x2c40454029806a) (w 0x1cc0e1404f8152 0x3840048051830a 0xa401a800d01d6 0x1d3421081b680a7)) (q (w 0x29c1048127009e 0x1942013c027053a 0x14c013829d00ce 0x94c01a802900ea) (w 0x3fc0174027801a 0xa401a81e70226 0x1d42108053004e 0x191425a8628804f)))) (q (q (q (w 0x2a405884a10116 0xf240f38065097a 0xa4013800d036e 0x22403a8421006a) (w 0x1dac4de4027801a 0x2422014c0d902a2 0xbe46284b5141a 0x534008803914c9)) (q (w 0xbc06b83e707c6 0x3426282ef0692 0x22042c14011804e 0xe241d386450022) (w 0x2440c6815d003a 0x9b4126861503f6 0x58412b80610242 0x3401382b5042e))) (q (q (w 0x292008c0d901f6 0x16d44508403020e 0x41c450401d88fa 0x268400e801b08fa) (w 0x18412686150022 0xad410b816104ae 0x3ec006802701b2 0x84c4b582688023)) (q (w 0x198456f8662805f 0x12c06883e70722 0x191410984ab05e2 0x8f425284a900d2) (w 0x3400281850432 0x1600880d9056a 0x3ac12b8219008d 0x1407f80d9056a)))))) (q (q (q (q (q (w 0x12ac0174011801a 0xad40c2823d094a 0x7400d402f81b2 0xbc14e86151342) (w 0x1408480ff0022 0x4c43144005801a 0x944498864502ba 0xacc09181d50156)) (q (w 0x46002800d056e 0x4c431683910aed 0x39400781608037 0x8ec154811e801f) (w 0x14006800f056a 0x6c322400f8022 0x26840db874d0116 0x9443f78615126a))) (q (q (w 0x8fc10f821d03aa 0x6e0078011000a 0x53c3b9802d15f5 0xb4c0b081d100ca) (w 0x3c08f801d9342 0x1400682b50476 0x1415b80110036 0x460708008801f)) (q (w 0x13c026401b81d6 0x53c03281ed0e9a 0xbe07f814d017e 0x534017827d1645) (w 0xbe4d0823f01fe 0x268423e80bd1141 0x1b43c5864501fe 0x6c14e802f01fe)))) (q (q (q (w 0x340028051001e 0x2c1c03c8140800b 0x2840e6805d0362 0x15c41b0813305de) (w 0xd7c1808285031e 0x5e409f80a7024a 0x3e0068027098e 0x2c1c57a80650051)) (q (w 0x5840e680fb0362 0x3c183831d01f6 0x374172803d068e 0x140d5825704b6) (w 0xbc42638179031a 0x9c07d8161027e 0x3ec0b0803b001a 0x48c03880dc801f))) (q (q (w 0xa6002800f003e 0x840db813f1449 0x47c00f8029030a 0x3e0068027001e) (w 0x4cc18381cd0e2d 0x2c40f4818f0ae2 0x70405382570152 0x5e4013813f0212)) (q (w 0x58401d8005001a 0x70a00fc00f01f6 0x3740b0804902f2 0x8600682e5022e) (w 0x22e40fb801d03b5 0x6ac14e802102b6 0x1400f800f001a 0x3e006801f00a2))))) (q (q (q (q (w 0x6cc0d580310c99 0x74c240800d056e 0x760028027001e 0x160c20184390c31) (w 0x46c10581c3093a 0xa7412b801b0092 0x9ac0e9800d054e 0x90c05880ff0712)) (q (w 0x74079828c8037 0x49c1328046803f 0x2c400d8003003e 0x3c121801d01fe) (w 0x9c05c8005004e 0xc044800c8007 0x1603f814e8007 0x25bc03786490c52))) (q (q (w 0x3e001800d89ae 0x3ba002c00502a1 0x169c057822d0bb6 0x60c06680d10dee) (w 0xce425881b90202 0x192c0b3872d02da 0x193400686290c92 0xa5c13d400d8006)) (q (w 0x5a40ac401b845a 0x6e40da84830b4a 0x1bfc0028183019a 0x1bc0b6801b02a2) (w 0x169c2f5401d8006 0x60c06681990372 0x12540a886030dfe 0x19cc037801f82da)))) (q (q (q (w 0xc288801d0066 0x176447f8398803b 0xc5425c85e70bd2 0x1d442b585370776) (w 0x15340b2827704f2 0x6642b54021819a 0x7f40ff86f70532 0x33400dc0210036)) (q (w 0x54425a814f0306 0x19b4037854d0cce 0x762888003003a 0x23342c683510e61) (w 0x604f800104b2 0x40b7801513d1 0x14d40a8814f01ce 0x120c00f40018322))) (q (q (w 0x1594288806f000a 0xef41a785c8800b 0x145c41585e3096e 0x85428084850a32) (w 0x15342ce80570a6a 0xfc4318146803f 0x34002801c804f 0x18a40018649001e)) (q (w 0x253c0608a80800b 0xcec13080090232 0x109c08580ed0046 0x3143be860101fe) (w 0x1e6c0018151017e 0x58c021400d851a 0x180407682e90676 0x9d400f400f8c9a)))))))) (q (q (q (q (q (w 0x3a00ec751052e 0x2fc062814f01fe 0x3e002879b02a2 0x7e08782f10aa5) (w 0x7c201801d0acd 0x760a880bf09ae 0x7433b80450cc5 0x3c0a880d10c8a)) (q (w 0x3400184d7091e 0x109c06a400d800a 0x180405f80d10c8a 0x3e001893d02a2) (w 0x7f40ff81df004d 0x25406880cd0042 0xc328877d12de 0x3c28884d7091e))) (q (q (w 0xc0378005001a 0x109c2b0810e801b 0x1914001864d0c02 0x54405f80c5096a) (w 0x9fa007c00300de 0x324196802d0082 0x760a78151019a 0x19bc33b840d0035)) (q (w 0x334064848f003a 0xc0a784b502a2 0x34002800f00de 0x153400d400f8006) (w 0x33406486510c96 0x76201817a8037 0x834288848f0035 0x12d40a88003029e)))) (q (q (q (w 0x14007806f056a 0x16314800d0006 0x21044b980bf00b1 0xaea006c37f12de) (w 0x1914326800300de 0x5f405d8160801f 0xa3c149812303f6 0xc006864c8037)) (q (w 0xa42007c00f001b 0x32c063401f8462 0x25bc4c3877d00c6 0x192403786510c8a) (w 0x600085328043 0x24c2013c0b9001d 0x6c114859d0712 0x102c03b83968037))) (q (q (w 0x191c3c7801b0c8a 0x1df402280bf01fe 0x123c328854d12de 0x6e001851109ae) (w 0x25c419884570039 0x136c0ff401d8c8e 0x54009870313d6 0x2401b85a7022a)) (q (w 0x6400e8431032e 0x25bc3be8095017e 0x262d7864b00de 0x1cf40cb80370311) (w 0x153400486450106 0x3fc15a8651004a 0x9c00d806f0efa 0x260018005001e))))) (q (q (q (q (w 0x4e04b80990a6d 0x16ac2b6841b01a5 0x2c00f8025052a 0x841ee80a70056) (w 0xd9413984d70102 0x2fc328854d0026 0x1cb4000400b92de 0x19442a6800b0c96)) (q (w 0x14139806f0c92 0x9c0048003001e 0x180449e86288003 0x2fc07f82ae800b) (w 0x4001896f029e 0xa004c00300de 0x14001400b92de 0x1fc05e40058012))) (q (q (w 0x4e1a6805a801f 0x5600080170005 0x36c13281450605 0x34400540178002) (w 0x10c326400b8c8a 0x192406880148033 0x16b4322401b8c52 0x19140078014803f)) (q (w 0x18a432486470036 0x4400b400f8006 0x4002811d0046 0x100c03540118b2e) (w 0x191406880ad08fa 0x400c84650022 0x40c580068023 0xc008801f01e6)))) (q (q (q (w 0x2fc0688288800f 0x18543ca80150806 0x1912008c6490002 0x5e05f80d108ba) (w 0x192400880f3002a 0x1e3148001000e 0x36001800d003d 0x109c1d0887700f9)) (q (w 0x3400f8001000a 0x2fc00e40058006 0x140078649002a 0x16314800b000e) (w 0x1e037801312dd 0x44b78aff002d 0x191a000c6290006 0x140018651000e))) (w 0x486290002 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h16 h31 h32 h39 h48 h55 h59 h61 h62 h72 h79 h95 h96 h97 h103 h112 h119 h123 h125 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u62 (R u48 Z3267 48) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3966 u32 32) u79 79) u96 96)
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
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
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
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
  have good : Claims4 f s2559980 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1156,(R Z2222 u123 123),(R (R Z3925 u32 32) u96 96)⟩,⟨(R u72 Z394 72),(R (R (R Z1367 u31 31) u59 59) u155 155),Z2488,(R u72 Z394 72)⟩,⟨(R u15 Z619 15),Z1780,(R u62 Z2768 62),(R u15 Z619 15)⟩,⟨Z960,(R u48 Z2028 48),(R Z3120 u123 123),Z960⟩⟩,⟨⟨(R u65 Z127 65),(R u72 Z1218 72),Z2253,Z3958⟩,⟨(R u65 Z434 65),Z1424,Z2636,(R u65 Z434 65)⟩,⟨Z663,(R u98 Z1837 98),Z2903,Z663⟩,⟨(R u82 Z999 82),Z2093,Z3321,(R u82 Z999 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1267,Z2313,Z4061⟩,⟨(R u15 Z513 15),(R (R (R Z1471 u31 31) u61 61) u157 157),Z2679,(R u15 Z513 15)⟩,⟨Z719,Z1898,Z2958,Z719⟩,⟨(R Z1048 u17 17),(R u34 Z2128 34),Z3559,(R Z1048 u17 17)⟩⟩,⟨⟨Z293,(R u82 Z1322 82),(R u62 (R u48 Z2341 48) 62),Z4128⟩,⟨Z558,Z1534,(R (R (R Z2722 u55 55) u61 61) u181 181),Z558⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1948 98),(R (R Z3016 u114 114) u126 126),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u18 Z1083 18),(R (R (R Z2191 u47 47) u59 59) u171 171),Z3765,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1176 u95 95),(R u48 Z2228 48),Z3935⟩,⟨(R u72 Z402 72),Z1381,(R (R (R Z2537 u81 81) u97 97) u114 114),(R u72 Z402 72)⟩,⟨Z628,(R (R Z1795 u97 97) u103 103),Z2789,Z628⟩,⟨(R Z964 u81 81),Z2064,(R u62 Z3197 62),(R Z964 u81 81)⟩⟩,⟨⟨Z139,Z1235,Z2265,(R (R Z4035 u32 32) u96 96)⟩,⟨(R u65 Z443 65),Z1436,(R (R Z2646 u119 119) u123 123),(R u65 Z443 65)⟩,⟨(R Z667 u79 79),Z1850,(R Z2908 u119 119),(R Z667 u79 79)⟩,⟨(R u82 Z1009 82),Z2102,Z3328,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1274,(R Z2325 u125 125),(R (R Z4073 u32 32) u96 96)⟩,⟨(R u15 Z524 15),Z1490,Z2690,(R u15 Z524 15)⟩,⟨Z723,Z1905,(R (R Z2964 u123 123) u125 125),Z723⟩,⟨Z1057,(R u98 Z2148 98),Z3633,Z1057⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R u82 Z1329 82),Z2364,Z4154⟩,⟨(R (R Z588 u16 16) u140 140),(R u98 Z1735 98),Z2745,(R (R Z588 u16 16) u140 140)⟩,⟨Z926,(R u39 Z1959 39),(R (R (R Z3092 u59 59) u64 64) u188 188),Z926⟩,⟨(R u82 Z1107 82),Z2197,Z3799,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1181 u95 95) u119 119),Z2233,Z3944⟩,⟨Z406,(R (R Z1392 u95 95) u123 123),Z2597,Z406⟩,⟨(R u15 Z633 15),(R u34 Z1810 34),Z2859,(R u15 Z633 15)⟩,⟨Z970,Z2076,(R (R (R u62 (R Z3201 u61 61) 62) u64 64) u190 190),Z970⟩⟩,⟨⟨(R u72 Z185 72),Z1248,Z2276,Z4045⟩,⟨(R u65 Z450 65),(R Z1443 u96 96),Z2654,(R u65 Z450 65)⟩,⟨Z701,(R u39 Z1866 39),Z2912,Z701⟩,⟨Z1021,(R Z2112 u97 97),Z3488,Z1021⟩⟩,⟨⟨(R u65 Z238 65),(R Z1285 u81 81),Z2329,(R (R Z4077 u32 32) u96 96)⟩,⟨(R u15 Z531 15),(R (R Z1499 u95 95) u125 125),(R Z2696 u114 114),(R u15 Z531 15)⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),(R u34 Z1922 34),Z2969,(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1064,(R u98 Z2157 98),Z3644,Z1064⟩⟩,⟨⟨(R u72 Z329 72),Z1337,(R (R Z2381 u112 112) u126 126),Z4159⟩,⟨Z611,Z1746,(R Z2751 u125 125),Z611⟩,⟨(R Z940 u17 17),(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),Z3109,(R Z940 u17 17)⟩,⟨(R u82 Z1115 82),Z2207,Z3823,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u72 Z1211 72),(R u48 Z2241 48),Z3951⟩,⟨(R u1 Z421 1),Z1403,(R (R (R Z2620 u55 55) u59 59) u179 179),(R u1 Z421 1)⟩,⟨Z651,(R u98 Z1827 98),(R (R (R Z2883 u55 55) u64 64) u184 184),Z651⟩,⟨(R u18 Z983 18),(R Z2086 u33 33),(R (R (R Z3316 u96 96) u112 112) u126 126),(R u18 Z983 18)⟩⟩,⟨⟨(R u1 Z205 1),(R Z1260 u17 17),(R (R (R Z2299 u47 47) u61 61) u173 173),Z4054⟩,⟨Z498,Z1453,(R Z2670 u50 50),Z498⟩,⟨Z713,(R Z1877 u33 33),(R (R (R Z2938 u59 59) u61 61) u185 185),Z713⟩,⟨Z1039,Z2117,Z3506,Z1039⟩⟩,⟨⟨Z283,(R u18 Z1293 18),(R u48 Z2333 48),Z4120⟩,⟨Z546,Z1508,Z2707,Z546⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1938 98),Z2994,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R Z1072 u81 81),(R u98 Z2163 98),Z3697,(R Z1072 u81 81)⟩⟩,⟨⟨(R u72 Z384 72),Z1355,(R (R (R u48 (R Z2456 u47 47) 48) u64 64) u176 176),(R u72 Z384 72)⟩,⟨Z615,(R u39 Z1763 39),Z2756,Z615⟩,⟨Z950,Z2011,Z3113,Z950⟩,⟨Z1129,(R Z2217 u123 123),Z3868,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1158,Z2223,Z3929⟩,⟨(R u72 Z396 72),Z1369,Z2499,(R u72 Z396 72)⟩,⟨(R u15 Z620 15),Z1781,(R Z2776 u50 50),(R u15 Z620 15)⟩,⟨Z961,(R u72 Z2053 72),(R Z3121 u123 123),Z961⟩⟩,⟨⟨(R u65 Z128 65),(R u72 Z1224 72),Z2257,Z3959⟩,⟨(R u65 Z437 65),Z1428,(R (R Z2641 u119 119) u123 123),(R u65 Z437 65)⟩,⟨Z664,(R u98 Z1838 98),Z2904,Z664⟩,⟨(R u82 Z1000 82),Z2094,Z3323,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1268,Z2315,Z4063⟩,⟨(R u15 Z517 15),(R (R (R Z1473 u31 31) u61 61) u157 157),Z2680,(R u15 Z517 15)⟩,⟨Z720,(R (R Z1900 u97 97) u103 103),(R (R Z2959 u123 123) u125 125),Z720⟩,⟨Z1051,(R u34 Z2131 34),Z3560,Z1051⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1323 82),(R u62 (R u48 Z2343 48) 62),Z4129⟩,⟨(R Z559 u79 79),(R (R Z1548 u96 96) u126 126),(R (R (R Z2724 u55 55) u61 61) u181 181),(R Z559 u79 79)⟩,⟨Z917,(R u98 Z1949 98),(R (R Z3017 u114 114) u126 126),Z917⟩,⟨(R u18 Z1087 18),(R (R (R Z2193 u47 47) u59 59) u171 171),Z3773,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1177 u95 95) u119 119),(R u48 Z2229 48),Z3936⟩,⟨(R u72 Z403 72),(R Z1388 u95 95),(R (R (R Z2538 u81 81) u97 97) u114 114),(R u72 Z403 72)⟩,⟨(R u15 Z630 15),(R u34 Z1800 34),Z2795,(R u15 Z630 15)⟩,⟨(R Z965 u81 81),Z2065,(R (R (R u62 (R Z3198 u61 61) 62) u64 64) u190 190),(R Z965 u81 81)⟩⟩,⟨⟨(R u72 Z172 72),Z1236,Z2269,Z4039⟩,⟨(R u65 Z446 65),Z1440,Z2647,(R u65 Z446 65)⟩,⟨(R Z668 u79 79),Z1852,(R Z2909 u119 119),(R Z668 u79 79)⟩,⟨(R u82 Z1010 82),Z2103,Z3430,(R u82 Z1010 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1277,(R Z2326 u125 125),(R (R Z4074 u32 32) u96 96)⟩,⟨(R u15 Z525 15),(R (R Z1495 u95 95) u125 125),Z2691,(R u15 Z525 15)⟩,⟨(R u15 Z735 15),(R u34 Z1906 34),Z2965,(R u15 Z735 15)⟩,⟨Z1058,(R u98 Z2151 98),Z3635,Z1058⟩⟩,⟨⟨(R u15 Z317 15),(R u82 Z1331 82),(R (R Z2376 u112 112) u126 126),Z4155⟩,⟨(R (R Z590 u16 16) u140 140),(R u98 Z1736 98),(R (R Z2747 u119 119) u125 125),(R (R Z590 u16 16) u140 140)⟩,⟨Z934,(R u39 Z1962 39),(R (R (R Z3093 u59 59) u64 64) u188 188),Z934⟩,⟨(R u82 Z1108 82),Z2200,Z3800,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1182,(R u48 Z2235 48),Z3945⟩,⟨(R u1 Z411 1),(R (R Z1393 u95 95) u123 123),(R (R (R Z2615 u55 55) u59 59) u179 179),(R u1 Z411 1)⟩,⟨(R u15 Z634 15),(R u34 Z1812 34),Z2872,(R u15 Z634 15)⟩,⟨(R u18 Z971 18),Z2077,(R u127 Z3251 127),(R u18 Z971 18)⟩⟩,⟨⟨(R u72 Z186 72),Z1251,Z2285,Z4046⟩,⟨(R u65 Z452 65),(R Z1445 u96 96),Z2655,(R u65 Z452 65)⟩,⟨Z702,(R u39 Z1867 39),(R (R (R Z2933 u59 59) u61 61) u185 185),Z702⟩,⟨Z1023,(R Z2114 u97 97),Z3495,Z1023⟩⟩,⟨⟨(R u65 Z239 65),(R Z1286 u81 81),(R u48 Z2330 48),Z4114⟩,⟨Z536,Z1500,(R Z2697 u114 114),Z536⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R u98 Z1932 98),(R u62 Z2977 62),(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,⟨Z1065,(R u98 Z2158 98),Z3651,Z1065⟩⟩,⟨⟨(R u72 Z332 72),Z1341,(R u127 Z2420 127),Z4160⟩,⟨Z612,(R u39 Z1751 39),(R (R Z2752 u119 119) u125 125),Z612⟩,⟨(R Z941 u17 17),(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),Z3110,(R Z941 u17 17)⟩,⟨(R u82 Z1119 82),Z2209,Z3848,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1212,(R u48 Z2242 48),Z3955⟩,⟨(R u1 Z423 1),Z1404,Z2623,(R u1 Z423 1)⟩,⟨Z652,(R u98 Z1828 98),(R (R (R Z2884 u55 55) u64 64) u184 184),Z652⟩,⟨(R u18 Z985 18),(R Z2088 u33 33),Z3317,(R u18 Z985 18)⟩⟩,⟨⟨(R u1 Z206 1),Z1262,(R (R (R Z2300 u47 47) u61 61) u173 173),Z4055⟩,⟨(R Z509 u66 66),Z1464,(R Z2671 u50 50),(R Z509 u66 66)⟩,⟨Z716,Z1886,Z2946,Z716⟩,⟨Z1043,(R u34 Z2119 34),Z3517,Z1043⟩⟩,⟨⟨(R u72 Z287 72),(R u18 Z1306 18),(R u62 Z2335 62),Z4121⟩,⟨Z547,(R u62 Z1509 62),Z2710,Z547⟩,⟨(R u82 Z906 82),(R u98 Z1942 98),Z2995,(R u82 Z906 82)⟩,⟨(R Z1074 u81 81),Z2166,Z3706,(R Z1074 u81 81)⟩⟩,⟨⟨(R u72 Z386 72),(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64) u176 176),(R u72 Z386 72)⟩,⟨Z616,(R u39 Z1764 39),Z2757,Z616⟩,⟨Z951,(R u48 (R u39 Z2013 39) 48),Z3117,Z951⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),(R Z2219 u123 123),Z3918,(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1161,(R u48 Z2224 48),Z3930⟩,⟨(R u72 Z400 72),Z1370,(R (R (R Z2511 u17 17) u33 33) u50 50),(R u72 Z400 72)⟩,⟨(R u15 Z621 15),Z1792,Z2782,(R u15 Z621 15)⟩,⟨Z962,(R u72 Z2056 72),(R Z3122 u123 123),Z962⟩⟩,⟨⟨(R u65 Z129 65),(R u72 Z1227 72),Z2258,(R (R Z4019 u32 32) u96 96)⟩,⟨(R u65 Z440 65),Z1429,(R (R Z2642 u119 119) u123 123),(R u65 Z440 65)⟩,⟨(R Z665 u79 79),(R u98 Z1839 98),(R Z2906 u119 119),(R Z665 u79 79)⟩,⟨(R u82 Z1007 82),Z2096,Z3325,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1271,Z2317,(R (R Z4068 u32 32) u96 96)⟩,⟨(R u15 Z518 15),Z1478,Z2681,(R u15 Z518 15)⟩,⟨Z721,(R (R Z1901 u97 97) u103 103),(R (R Z2960 u123 123) u125 125),Z721⟩,⟨Z1052,(R u34 Z2135 34),Z3613,Z1052⟩⟩,⟨⟨Z300,(R u82 Z1325 82),(R u62 (R u48 Z2345 48) 62),Z4131⟩,⟨(R Z560 u79 79),(R (R Z1552 u96 96) u126 126),(R (R (R Z2726 u55 55) u61 61) u181 181),(R Z560 u79 79)⟩,⟨Z922,(R u98 Z1950 98),Z3071,Z922⟩,⟨(R u18 Z1094 18),(R (R (R Z2195 u47 47) u59 59) u171 171),Z3774,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1179 u95 95) u119 119),(R u48 Z2230 48),Z3937⟩,⟨(R u72 Z404 72),(R (R Z1389 u95 95) u123 123),(R (R (R Z2539 u81 81) u97 97) u114 114),(R u72 Z404 72)⟩,⟨(R u15 Z631 15),(R u34 Z1801 34),(R (R Z2804 u114 114) u126 126),(R u15 Z631 15)⟩,⟨(R Z966 u81 81),Z2067,(R (R (R u62 (R Z3199 u61 61) 62) u64 64) u190 190),(R Z966 u81 81)⟩⟩,⟨⟨(R u72 Z174 72),Z1239,(R Z2271 u112 112),Z4040⟩,⟨(R u65 Z447 65),(R Z1441 u96 96),Z2652,(R u65 Z447 65)⟩,⟨(R Z670 u79 79),(R u39 Z1854 39),(R Z2910 u119 119),(R Z670 u79 79)⟩,⟨(R u82 Z1011 82),Z2106,Z3445,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1280,(R Z2327 u125 125),(R (R Z4075 u32 32) u96 96)⟩,⟨(R u15 Z529 15),(R (R Z1496 u95 95) u125 125),Z2692,(R u15 Z529 15)⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),(R u34 Z1910 34),(R u62 Z2966 62),(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1059,(R u98 Z2152 98),Z3639,Z1059⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R u82 Z1332 82),(R (R Z2378 u112 112) u126 126),Z4156⟩,⟨Z598,(R u98 Z1739 98),(R (R Z2748 u119 119) u125 125),Z598⟩,⟨Z935,(R u39 Z1965 39),(R (R (R Z3094 u59 59) u64 64) u188 188),Z935⟩,⟨(R u82 Z1109 82),Z2201,Z3813,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1186,(R u48 Z2236 48),(R (R Z3946 u32 32) u96 96)⟩,⟨(R u1 Z417 1),Z1394,(R (R (R Z2616 u55 55) u59 59) u179 179),(R u1 Z417 1)⟩,⟨Z643,(R u34 Z1813 34),(R (R (R Z2880 u55 55) u64 64) u184 184),Z643⟩,⟨(R u18 Z972 18),Z2080,(R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127),(R u18 Z972 18)⟩⟩,⟨⟨(R Z191 u66 66),Z1254,Z2294,Z4048⟩,⟨Z486,(R Z1446 u96 96),Z2656,Z486⟩,⟨Z705,(R u39 Z1868 39),(R (R (R Z2934 u59 59) u61 61) u185 185),Z705⟩,⟨Z1027,(R Z2115 u97 97),Z3496,Z1027⟩⟩,⟨⟨Z244,Z1288,(R u48 Z2331 48),Z4118⟩,⟨Z541,Z1506,(R Z2699 u114 114),Z541⟩,⟨(R u72 Z814 72),(R u98 Z1936 98),(R u62 Z2978 62),(R u72 Z814 72)⟩,⟨Z1069,(R u98 Z2160 98),Z3661,Z1069⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z1344,(R (R (R Z2430 u79 79) u103 103) u112 112),Z4162⟩,⟨Z613,(R u39 Z1752 39),Z2753,Z613⟩,⟨Z948,(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),Z3111,Z948⟩,⟨(R u82 Z1120 82),Z2211,Z3854,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u72 Z1214 72),Z2247,Z3956⟩,⟨(R u1 Z424 1),Z1414,Z2624,(R u1 Z424 1)⟩,⟨Z653,(R u98 Z1829 98),Z2898,Z653⟩,⟨(R u82 Z997 82),(R Z2089 u33 33),Z3318,(R u82 Z997 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1264,(R (R (R Z2302 u47 47) u61 61) u173 173),Z4059⟩,⟨(R Z510 u66 66),(R (R (R Z1469 u31 31) u61 61) u157 157),(R Z2673 u50 50),(R Z510 u66 66)⟩,⟨Z717,Z1887,Z2947,Z717⟩,⟨(R Z1044 u17 17),(R u34 Z2122 34),Z3524,(R Z1044 u17 17)⟩⟩,⟨⟨(R u72 Z288 72),(R u82 Z1316 82),(R u62 Z2337 62),Z4122⟩,⟨Z548,(R u62 Z1510 62),Z2719,Z548⟩,⟨(R u82 Z907 82),(R u98 Z1943 98),Z3001,(R u82 Z907 82)⟩,⟨Z1076,Z2170,Z3726,Z1076⟩⟩,⟨⟨(R u72 Z388 72),(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64) u176 176),(R u72 Z388 72)⟩,⟨Z617,(R u39 Z1765 39),(R u62 Z2761 62),Z617⟩,⟨Z952,(R u48 (R u39 Z2016 39) 48),(R Z3118 u123 123),Z952⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),(R Z2220 u123 123),Z3923,(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1167,Z2226,Z3934⟩,⟨(R u72 Z401 72),Z1375,Z2525,(R u72 Z401 72)⟩,⟨(R u15 Z622 15),(R (R Z1794 u97 97) u103 103),Z2783,(R u15 Z622 15)⟩,⟨Z963,(R (R Z2058 u103 103) u112 112),(R u62 Z3195 62),Z963⟩⟩,⟨⟨(R u65 Z130 65),(R Z1230 u96 96),Z2259,Z4034⟩,⟨(R u65 Z441 65),Z1430,(R (R Z2645 u119 119) u123 123),(R u65 Z441 65)⟩,⟨(R Z666 u79 79),(R u98 Z1841 98),(R Z2907 u119 119),(R Z666 u79 79)⟩,⟨(R u82 Z1008 82),Z2097,Z3327,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1273,(R Z2323 u125 125),(R (R Z4069 u32 32) u96 96)⟩,⟨(R u15 Z519 15),Z1481,Z2682,(R u15 Z519 15)⟩,⟨Z722,(R (R Z1904 u97 97) u103 103),(R (R Z2961 u123 123) u125 125),Z722⟩,⟨Z1053,(R u98 Z2145 98),Z3632,Z1053⟩⟩,⟨⟨(R u15 Z314 15),(R u82 Z1328 82),Z2362,Z4153⟩,⟨Z565,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2733,Z565⟩,⟨Z924,Z1955,Z3085,Z924⟩,⟨(R u82 Z1103 82),(R (R (R Z2196 u47 47) u59 59) u171 171),Z3793,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1180 u95 95) u119 119),Z2231,Z3938⟩,⟨(R u72 Z405 72),(R (R Z1390 u95 95) u123 123),Z2594,(R u72 Z405 72)⟩,⟨(R u15 Z632 15),(R u34 Z1802 34),(R (R Z2805 u114 114) u126 126),(R u15 Z632 15)⟩,⟨(R Z967 u81 81),Z2070,(R (R (R u62 (R Z3200 u61 61) 62) u64 64) u190 190),(R Z967 u81 81)⟩⟩,⟨⟨(R u72 Z184 72),Z1242,(R Z2275 u112 112),Z4044⟩,⟨(R u65 Z449 65),(R Z1442 u96 96),Z2653,(R u65 Z449 65)⟩,⟨Z700,(R u39 Z1855 39),Z2911,Z700⟩,⟨(R u82 Z1012 82),Z2109,Z3449,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1282 u81 81),(R Z2328 u125 125),(R (R Z4076 u32 32) u96 96)⟩,⟨(R u15 Z530 15),(R (R Z1497 u95 95) u125 125),Z2693,(R u15 Z530 15)⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),(R u34 Z1916 34),Z2968,(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1063,(R u98 Z2154 98),Z3641,Z1063⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R u82 Z1334 82),(R (R Z2379 u112 112) u126 126),Z4158⟩,⟨Z606,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2750 u119 119) u125 125),Z606⟩,⟨Z936,(R u39 Z1971 39),(R (R (R Z3096 u59 59) u64 64) u188 188),Z936⟩,⟨(R u82 Z1113 82),Z2203,Z3816,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1208 u8 8) u32 32),(R u48 Z2240 48),Z3950⟩,⟨(R u1 Z420 1),Z1398,(R (R (R Z2619 u55 55) u59 59) u179 179),(R u1 Z420 1)⟩,⟨Z650,(R u98 Z1826 98),(R (R (R Z2881 u55 55) u64 64) u184 184),Z650⟩,⟨(R u18 Z974 18),Z2083,(R u127 Z3295 127),(R u18 Z974 18)⟩⟩,⟨⟨Z194,(R Z1256 u17 17),(R (R (R Z2297 u47 47) u61 61) u173 173),(R (R Z4050 u32 32) u96 96)⟩,⟨Z497,Z1447,Z2664,Z497⟩,⟨Z711,Z1872,(R (R (R Z2935 u59 59) u61 61) u185 185),Z711⟩,⟨Z1038,(R Z2116 u97 97),Z3505,Z1038⟩⟩,⟨⟨(R u72 Z275 72),(R u18 Z1290 18),(R u62 (R u48 Z2332 48) 62),Z4119⟩,⟨Z542,(R u62 Z1507 62),Z2700,Z542⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),(R u98 Z1937 98),(R Z2989 u50 50),(R (R (R Z826 u79 79) u96 96) u112 112)⟩,⟨(R Z1070 u81 81),(R u98 Z2161 98),Z3670,(R Z1070 u81 81)⟩⟩,⟨⟨(R u72 Z381 72),Z1349,(R u48 Z2446 48),Z4163⟩,⟨Z614,Z1754,(R u62 Z2755 62),Z614⟩,⟨Z949,(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z3112,Z949⟩,⟨(R u82 Z1121 82),Z2214,Z3866,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1215,Z2252,Z3957⟩,⟨(R u1 Z426 1),Z1423,Z2630,(R u1 Z426 1)⟩,⟨Z654,(R u98 Z1836 98),Z2900,Z654⟩,⟨(R u82 Z998 82),Z2091,Z3319,(R u82 Z998 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1265,Z2304,Z4060⟩,⟨Z512,(R (R (R Z1470 u31 31) u61 61) u157 157),Z2678,Z512⟩,⟨Z718,Z1888,Z2948,Z718⟩,⟨(R Z1046 u17 17),(R u34 Z2125 34),Z3545,(R Z1046 u17 17)⟩⟩,⟨⟨(R u72 Z289 72),(R u82 Z1319 82),(R u62 Z2339 62),Z4127⟩,⟨Z554,Z1532,(R (R (R Z2721 u55 55) u61 61) u181 181),Z554⟩,⟨(R u82 Z910 82),(R u98 Z1944 98),Z3007,(R u82 Z910 82)⟩,⟨(R u18 Z1077 18),Z2179,Z3756,(R u18 Z1077 18)⟩⟩,⟨⟨(R u72 Z393 72),(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64) u176 176),(R u72 Z393 72)⟩,⟨Z618,(R Z1770 u33 33),(R u62 Z2762 62),Z618⟩,⟨Z953,(R u48 (R u39 Z2019 39) 48),(R Z3119 u123 123),Z953⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),(R Z2221 u123 123),Z3924,(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
