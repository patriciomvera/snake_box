import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2521673 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 4228341807) (lf 1941613) (lf 113261912113206)) (node (lf 114910844559503) (lf 1695823) (lf 1121530463204868280) (lf 114910844559503)) (node (lf 1228942) (lf 12617996333166656798742) (lf 3162419) (lf 1228942)) (node (lf 131953275027600) (lf 106390194929471084095537184) (lf 3375481) (lf 131953275027600))) (node (node (lf 13355901063) (lf 47834057990151) (lf 138554371817676) (lf 138550948364346)) (node (lf 46731190542357) (lf 53331750412305) (lf 1139548161054703836) (lf 46731190542357)) (node (lf 127005338427527) (lf 66526426882073) (lf 3547567) (lf 127005338427527)) (node (lf 1499191) (lf 1612345848116297798) (lf 3408255) (lf 1499191))) (node (node (lf 13624270987) (lf 5973352521) (lf 7852548179) (lf 1884262)) (node (lf 14429905047) (lf 123709085556881) (lf 8657969249) (lf 14429905047)) (node (lf 58827026554891) (lf 123709622493337) (lf 3490135) (lf 58827026554891)) (node (lf 66524279021593) (lf 62129454243881) (lf 136349106503696) (lf 66524279021593))) (node (node (lf 9731956871) (lf 113263389532298) (lf 16577781943) (lf 138554169589866)) (node (lf 10537361547) (lf 7852499029) (lf 3277079) (lf 10537361547)) (node (lf 11142112670088899674126) (lf 123709890928797) (lf 3391851) (lf 11142112670088899674126)) (node (lf 846779546229620890) (lf 1630362445917470794) (lf 102265050841116) (lf 846779546229620890)))) (node (node (node (lf 9799024774) (lf 1540280) (lf 68726792478765) (lf 128655075131446)) (node (lf 1812111379) (lf 12322848423588720590862) (lf 138555311341754) (lf 1812111379)) (node (lf 53328528777233) (lf 135804116066455) (lf 3424567) (lf 53328528777233)) (node (lf 3691405331) (lf 123709890961617) (lf 3473785) (lf 3691405331))) (node (node (lf 22541666230281) (lf 113812943986823) (lf 13577380161132188991568) (lf 126457662455886)) (node (lf 30238247673863) (lf 62128917192777) (lf 1139544861982818492) (lf 30238247673863)) (node (lf 126455515504774) (lf 66526963769369) (lf 3293509) (lf 126455515504774)) (node (lf 11437260579666835849238) (lf 128108608643239) (lf 3539327) (lf 11437260579666835849238))) (node (node (lf 15944059559947) (lf 13490512009) (lf 203417436438578) (lf 2064508)) (node (lf 31338296188951) (lf 8855378520966094717072) (lf 3219847) (lf 31338296188951)) (node (lf 129205167022219) (lf 136904298930329) (lf 3440993) (lf 129205167022219)) (node (lf 16711622839) (lf 13282196222757367775272) (lf 100065759117336) (lf 16711622839))) (node (node (lf 11745222795) (lf 7315497035) (lf 66528306077753) (lf 11745222795)) (node (lf 837755303000948874) (lf 16443449557) (lf 3178789) (lf 837755303000948874)) (node (lf 97318524510351) (lf 139103053717661) (lf 3309933) (lf 97318524510351)) (node (lf 1126002723126591642) (lf 138004616012003) (lf 123155772080156) (lf 1126002723126591642)))) (node (node (node (lf 9597689991) (lf 178126521466952) (lf 13429734148749316948012) (lf 113262180548666)) (node (lf 10403094675) (lf 113813078204559) (lf 14020102025498824900668) (lf 10403094675)) (node (lf 1368103) (lf 1108004270018969750) (lf 3309881) (lf 1368103)) (node (lf 1515699) (lf 15101264080) (lf 3219847) (lf 1515699))) (node (node (lf 109961364504713) (lf 127008023109831) (lf 132507057856721) (lf 138552290541646)) (node (lf 10268893331) (lf 132505178595533) (lf 210015311609918) (lf 10268893331)) (node (lf 7046897705) (lf 119311441764505) (lf 3260743) (lf 7046897705)) (node (lf 828762948696850582) (lf 1108013067185963206) (lf 102264245534736) (lf 828762948696850582))) (node (node (lf 112159850864778) (lf 15638143177) (lf 8121131093) (lf 136354475212896)) (node (lf 84628054252200188107194376) (lf 5839151123) (lf 3350935) (lf 84628054252200188107194376)) (node (lf 4094009387) (lf 1810525) (lf 3342691) (lf 4094009387)) (node (lf 1531963) (lf 136904835915977) (lf 1245208) (lf 1531963))) (node (node (lf 13892706439) (lf 14027432139) (lf 13872528070709319761976) (lf 13892706439)) (node (lf 990878240020267148) (lf 9003002018649834406036) (lf 3326245) (lf 990878240020267148)) (node (lf 96768768688270) (lf 1135030266232406172) (lf 3441009) (lf 96768768688270)) (node (lf 1423171021246398492) (lf 138004481728683) (lf 136349911810076) (lf 1423171021246398492)))) (node (node (node (lf 10134610055) (lf 14228750536) (lf 132507057873101) (lf 126456320278586)) (node (lf 12013756563) (lf 114363102445710) (lf 139105067180253) (lf 12013756563)) (node (lf 56628540203047) (lf 53332287348809) (lf 3473723) (lf 56628540203047)) (node (lf 1515669) (lf 1884387) (lf 3441021) (lf 1515669))) (node (node (lf 9597722763) (lf 963883583378350214) (lf 132506990739664) (lf 131955757547606)) (node (lf 12282159251) (lf 114912858284177) (lf 8658067569) (lf 12282159251)) (node (lf 58827026571307) (lf 136903762043081) (lf 3211601) (lf 58827026571307)) (node (lf 1107986125593821334) (lf 1108012517094375590) (lf 123154966773776) (lf 1107986125593821334))) (node (node (lf 25839664226311) (lf 1486246156249423882) (lf 16712130791) (lf 136354877866086)) (node (lf 972878684850667656) (lf 1744981) (lf 3547567) (lf 972878684850667656)) (node (lf 26941189349415) (lf 68725987057693) (lf 3178857) (lf 26941189349415)) (node (lf 11584834533905444192282) (lf 136355080093896) (lf 131951596797976) (lf 11584834533905444192282))) (node (node (lf 1187857) (lf 15906513101) (lf 1121531563521933528) (lf 1187857)) (node (lf 10403111055) (lf 48934106488855) (lf 3440943) (lf 10403111055)) (node (lf 62125695688721) (lf 6376054863) (lf 3359091) (lf 62125695688721)) (node (lf 1548445) (lf 1126029664987136170) (lf 1425454) (lf 1548445))))) (node (node (node (node (lf 1138823) (lf 4228309039) (lf 68727060930667) (lf 117659958689846)) (node (lf 114910844559497) (lf 43435743043599) (lf 16980599019) (lf 114910844559497)) (node (lf 10335993998) (lf 135804250415303) (lf 3277107) (lf 10335993998)) (node (lf 1466419) (lf 106390194929471084095471648) (lf 3408249) (lf 1466419))) (node (node (lf 13356032135) (lf 12027664488512367419398) (lf 138554573168844) (lf 117661569302606)) (node (lf 10537312403) (lf 62127843434513) (lf 1139548161054703804) (lf 10537312403)) (node (lf 127005875298439) (lf 66526963769429) (lf 3178821) (lf 127005875298439)) (node (lf 34638441930803) (lf 1612345848116297766) (lf 3441023) (lf 34638441930803))) (node (node (lf 11476885643) (lf 14027399367) (lf 7852417075) (lf 1917034)) (node (lf 118209782145159) (lf 132506252353737) (lf 3162371) (lf 118209782145159)) (node (lf 102816082649227) (lf 136903762026649) (lf 3318163) (lf 102816082649227)) (node (lf 1405154423445192728) (lf 66528037642313) (lf 138548129792016) (lf 1405154423445192728))) (node (node (lf 11745239183) (lf 128656552321162) (lf 16577650871) (lf 136355548954736)) (node (lf 12550643867) (lf 14564368595) (lf 3375385) (lf 12550643867)) (node (lf 11142112670088899641358) (lf 139103322218701) (lf 3457387) (lf 11142112670088899641358)) (node (lf 1126003273486450858) (lf 1630362445917470762) (lf 113260167282716) (lf 1126003273486450858)))) (node (node (node (lf 1105927) (lf 1540272) (lf 68727060930637) (lf 131953610063926)) (node (lf 5570207763) (lf 114912858300615) (lf 2072701) (lf 5570207763)) (node (lf 53328528744465) (lf 1108004270019068102) (lf 3473719) (lf 53328528744465)) (node (lf 1378133375436873746) (lf 123709823844560) (lf 3506553) (lf 1378133375436873746))) (node (node (lf 40133852274697) (lf 127008023060679) (lf 13577380161132188991536) (lf 128656685744206)) (node (lf 47832447000599) (lf 62128917192721) (lf 1056863) (lf 47832447000599)) (node (lf 126456052375686) (lf 66526426767385) (lf 3342661) (lf 126456052375686)) (node (lf 11437260579116744491030) (lf 135805324288199) (lf 83572547584016) (lf 11437260579116744491030))) (node (node (lf 24740957921293) (lf 14564335817) (lf 203416228479026) (lf 126458870415456)) (node (lf 48930482233367) (lf 8855446076609772716176) (lf 3285391) (lf 48930482233367)) (node (lf 102266259726474) (lf 136903761928345) (lf 3490145) (lf 102266259726474)) (node (lf 1515673) (lf 13282196226605859799080) (lf 102264782405656) (lf 1515673))) (node (node (lf 13892706443) (lf 6241787981) (lf 13872528070710125199448) (lf 13892706443)) (node (lf 51129237020685) (lf 14564368533) (lf 3227941) (lf 51129237020685)) (node (lf 97318524477583) (lf 139103053652125) (lf 3285391) (lf 97318524477583)) (node (lf 1548349) (lf 130307900334283) (lf 126454307012636) (lf 1548349)))) (node (node (node (lf 10134560903) (lf 1679561) (lf 13429788191944845393964) (lf 117660227125306)) (node (lf 10403111059) (lf 114363102478534) (lf 14020102025498824769596) (lf 10403111059)) (node (lf 30239724216359) (lf 1108003719927611542) (lf 3359035) (lf 30239724216359)) (node (lf 1548467) (lf 1859683) (lf 3375485) (lf 1548467))) (node (node (lf 1138699) (lf 118211393151111) (lf 132507057856689) (lf 1753174)) (node (lf 10268893319) (lf 114912858316945) (lf 2056439) (lf 10268893319)) (node (lf 7046766601) (lf 123709622509769) (lf 3162443) (lf 7046766601)) (node (lf 1107986675685277862) (lf 1108013067185963174) (lf 113259361976336) (lf 1107986675685277862))) (node (node (lf 112160656171146) (lf 14564270217) (lf 8389566549) (lf 138553498501216)) (node (lf 828746454143238280) (lf 118211795902611) (lf 3416479) (lf 828746454143238280)) (node (lf 4094042157) (lf 68725987057749) (lf 3359079) (lf 4094042157)) (node (lf 11584834534455804051498) (lf 136905372803273) (lf 123155503644696) (lf 11584834534455804051498))) (node (node (lf 113811198697607) (lf 14832738507) (lf 136905775456473) (lf 113811198697607)) (node (lf 990895282651873428) (lf 1761367) (lf 3211559) (lf 990895282651873428)) (node (lf 96768768655502) (lf 1135028616360984732) (lf 3457393) (lf 96768768655502)) (node (lf 1548475) (lf 129207851638955) (lf 138548935098396) (lf 1548475)))) (node (node (node (lf 11208351879) (lf 1630279) (lf 139104127639757) (lf 128655343566906)) (node (lf 14161240211) (lf 113813011087502) (lf 139105067180221) (lf 14161240211)) (node (lf 10847144912192706764806) (lf 66526963769431) (lf 3522875) (lf 10847144912192706764806)) (node (lf 2007225) (lf 1917155) (lf 3539325) (lf 2007225))) (node (node (lf 10403029131) (lf 1035941177416278150) (lf 132506990739632) (lf 136353804124246)) (node (lf 14429642899) (lf 132506252353743) (lf 8658067553) (lf 14429642899)) (node (lf 58827831877675) (lf 119311441666201) (lf 3359063) (lf 58827831877675)) (node (lf 1515577) (lf 1908841) (lf 126453501706256) (lf 1515577))) (node (node (lf 43433863553039) (lf 129206509478091) (lf 16712130775) (lf 138553901154406)) (node (lf 972878684850651272) (lf 7852433491) (lf 3383707) (lf 972878684850651272)) (node (lf 26941189349391) (lf 68725718556701) (lf 3309929) (lf 26941189349391)) (node (lf 103916399583387) (lf 136355549880520) (lf 136349643374616) (lf 103916399583387))) (node (node (lf 82209907429036952849072140) (lf 15906611405) (lf 1121531563521933496) (lf 82209907429036952849072140)) (node (lf 10335993998) (lf 52232641470535) (lf 3457327) (lf 10335993998)) (node (lf 11879702673) (lf 1843297) (lf 3391859) (lf 11879702673)) (node (lf 2072765) (lf 1062978719843958954) (lf 123156980039726) (lf 2072765))))) (node (node (node (node (lf 1204359) (lf 12685090993) (lf 62129722712141) (lf 1490998)) (node (lf 936828446616682632) (lf 12322848423588720623686) (lf 16980598971) (lf 936828446616682632)) (node (lf 18143888220177) (lf 119311441649815) (lf 3359031) (lf 18143888220177)) (node (lf 32439284424723) (lf 106390194929471083827036192) (lf 3424633) (lf 32439284424723))) (node (node (lf 7305658333200028598407) (lf 118211393167559) (lf 1974385) (lf 1687630)) (node (lf 1237015) (lf 62128917192781) (lf 1139548161054572732) (lf 1237015)) (node (lf 100067236438150) (lf 53332287332377) (lf 3195205) (lf 100067236438150)) (node (lf 11437260579666835947558) (lf 1612345848116068390) (lf 3473791) (lf 11437260579666835947558))) (node (node (lf 13624369291) (lf 14564270279) (lf 203417436569682) (lf 1966192)) (node (lf 7896026202252887867526) (lf 123709085524113) (lf 3187075) (lf 7896026202252887867526)) (node (lf 129205167055019) (lf 136904298930377) (lf 3375457) (lf 129205167055019)) (node (lf 1515703) (lf 66528037642281) (lf 85772107743256) (lf 1515703))) (node (node (lf 13892722831) (lf 1679437) (lf 1117028512710705334) (lf 138554572243056)) (node (lf 12550627475) (lf 14832804051) (lf 3490073) (lf 12550627475)) (node (lf 11142112669538808283150) (lf 123709890863261) (lf 3178861) (lf 11142112669538808283150)) (node (lf 1126003273486450842) (lf 1630362445917274154) (lf 117658213859356) (lf 1126003273486450842)))) (node (node (node (lf 1543626759) (lf 1507504) (lf 68727060930605) (lf 136351656640566)) (node (lf 5570453523) (lf 114912858300559) (lf 68727329366109) (lf 5570453523)) (node (lf 368681) (lf 972895731106496662) (lf 3506487) (lf 368681)) (node (lf 12282388627) (lf 15101296856) (lf 3539321) (lf 12282388627))) (node (node (lf 109960827576454) (lf 118210990497927) (lf 13577380161132188794928) (lf 131955220676686)) (node (lf 47832446984211) (lf 101553901350691461298487368) (lf 1056831) (lf 47832446984211)) (node (lf 7046766631) (lf 123709622509781) (lf 3162439) (lf 7046766631)) (node (lf 101717107859607) (lf 127008828350631) (lf 85771570872336) (lf 101717107859607))) (node (node (lf 112709673787531) (lf 15638077641) (lf 2007157) (lf 128657893703776)) (node (lf 84628054252200188107210772) (lf 1728595) (lf 3293443) (lf 84628054252200188107210772)) (node (lf 128654538793098) (lf 8265118743802991411352) (lf 3514795) (lf 128654538793098)) (node (lf 2039993) (lf 136905372803303) (lf 113259898847256) (lf 2039993))) (node (node (lf 113811198697611) (lf 7315529805) (lf 13872528070710125199416) (lf 113811198697611)) (node (lf 121508719730843) (lf 16443482325) (lf 3260709) (lf 121508719730843)) (node (lf 792729753094504590) (lf 1008927826794610844) (lf 3375473) (lf 792729753094504590)) (node (lf 68723570860061) (lf 130307900334251) (lf 128653330300956) (lf 68723570860061)))) (node (node (node (lf 11208302727) (lf 1745097) (lf 13429788193594314162220) (lf 1523770)) (node (lf 12013723795) (lf 936862535504150670) (lf 14020102025498287898684) (lf 12013723795)) (node (lf 56628540153895) (lf 1777753) (lf 3391803) (lf 56628540153895)) (node (lf 2007219) (lf 7181492323) (lf 3391869) (lf 2007219))) (node (node (lf 5033287691) (lf 127007486173319) (lf 132507057660081) (lf 123159664394326)) (node (lf 12282175639) (lf 123709085573321) (lf 2048246) (lf 12282175639)) (node (lf 1400875) (lf 136904298930391) (lf 3457359) (lf 1400875)) (node (lf 1107986675685277846) (lf 1044962122311188646) (lf 117657408552976) (lf 1107986675685277846))) (node (node (lf 1171471) (lf 15638012041) (lf 68727597867093) (lf 128658296356966)) (node (lf 972861642219094152) (lf 14228807826) (lf 3449251) (lf 972861642219094152)) (node (lf 7315365933) (lf 53332555767837) (lf 3424615) (lf 7315365933)) (node (lf 11584834534455804051482) (lf 136355549880550) (lf 126454038577176) (lf 11584834534455804051482))) (node (node (lf 13892968591) (lf 15906480331) (lf 136905775325369) (lf 13892968591)) (node (lf 990895282651873420) (lf 52232775721043) (lf 3359023) (lf 990895282651873420)) (node (lf 96218677297294) (lf 6510338135) (lf 3482023) (lf 96218677297294)) (node (lf 12685107357) (lf 138004481532075) (lf 100067235512366) (lf 12685107357)))) (node (node (node (lf 13355835527) (lf 47834058006599) (lf 139104396091597) (lf 131953878499386)) (node (lf 14161436819) (lf 1712209) (lf 139105067049149) (lf 14161436819)) (node (lf 100617059360903) (lf 53332287348761) (lf 3178813) (lf 100617059360903)) (node (lf 1548437) (lf 1892455) (lf 3359103) (lf 1548437))) (node (node (lf 10403045515) (lf 1035945575462789254) (lf 132506990543024) (lf 138552827412566)) (node (lf 12282159239) (lf 123709085573265) (lf 8658034801) (lf 12282159239)) (node (lf 32438747488267) (lf 136903762043033) (lf 3424599) (lf 32438747488267)) (node (lf 66524279136297) (lf 66528037642343) (lf 128652524994576) (lf 66524279136297))) (node (node (lf 9731956875) (lf 113813212455051) (lf 16712130743) (lf 131957099724906)) (node (lf 1269787) (lf 5704933397) (lf 3490065) (lf 1269787)) (node (lf 25841409253391) (lf 68725718491165) (lf 3342697) (lf 25841409253391)) (node (lf 138001394393259) (lf 1925227) (lf 138548666662936) (lf 138001394393259))) (node (node (lf 97316511015049) (lf 14832738445) (lf 1121531563521802424) (lf 97316511015049)) (node (lf 1261718) (lf 52232641470487) (lf 3506479) (lf 1261718)) (node (lf 16174686383) (lf 53332555735073) (lf 3424627) (lf 16174686383)) (node (lf 16980091037) (lf 1126029664986939562) (lf 136351119769646) (lf 16980091037))))) (node (node (node (node (lf 1204363) (lf 12617973936) (lf 62129722712109) (lf 123157516910646)) (node (lf 1204243) (lf 12322848423588720623630) (lf 16846250171) (lf 1204243)) (node (lf 53328528777241) (lf 118211661586583) (lf 3408183) (lf 53328528777241)) (node (lf 3959873587) (lf 106390194929469984315408416) (lf 3449251) (lf 3959873587))) (node (node (lf 13745036271623) (lf 127007486189767) (lf 62129722695761) (lf 123159127523406)) (node (lf 30238247673875) (lf 62127843418129) (lf 1139548160517701820) (lf 30238247673875)) (node (lf 126456052433063) (lf 66526426865689) (lf 3227973) (lf 126456052433063)) (node (lf 11437260579666835947542) (lf 1612345298024710182) (lf 3506559) (lf 11437260579666835947542))) (node (node (lf 13624500363) (lf 15638012103) (lf 203417436569650) (lf 2031736)) (node (lf 1253401) (lf 132506252353681) (lf 3195139) (lf 1253401)) (node (lf 129204361715851) (lf 123709622395033) (lf 3408225) (lf 129204361715851)) (node (lf 12416639129) (lf 13282160193960348811304) (lf 95667712540696) (lf 12416639129))) (node (node (lf 113811198713999) (lf 6241755211) (lf 2039929) (lf 138555109113976)) (node (lf 12550627467) (lf 14832836821) (lf 3522841) (lf 12550627467)) (node (lf 97318524510375) (lf 139103322218653) (lf 3244397) (lf 97318524510375)) (node (lf 1126003273486385306) (lf 1630361895557480490) (lf 1277980) (lf 1126003273486385306)))) (node (node (node (lf 4764917767) (lf 630857) (lf 62129722466349) (lf 138550679928886)) (node (lf 10134659219) (lf 114912858267791) (lf 14020102025498824900700) (lf 10134659219)) (node (lf 19596148776) (lf 1108004270019068054) (lf 3522871) (lf 19596148776)) (node (lf 12550824083) (lf 15101296848) (lf 3187075) (lf 12550824083))) (node (node (lf 109961364447366) (lf 127007083520135) (lf 13577380161131920359472) (lf 136353267253326)) (node (lf 10256777027746147745798) (lf 123709085573325) (lf 778303) (lf 10256777027746147745798)) (node (lf 7046832169) (lf 136903762043093) (lf 3211591) (lf 7046832169)) (node (lf 135801968320663) (lf 135805189808295) (lf 100065222246416) (lf 135801968320663))) (node (node (lf 112710479093899) (lf 14027399305) (lf 8389599349) (lf 131956428636256)) (node (lf 84628054252200188107210760) (lf 5704933395) (lf 3326211) (lf 84628054252200188107210760)) (node (lf 128655344099466) (lf 9150562459341049888920) (lf 3309923) (lf 128655344099466)) (node (lf 16711622809) (lf 132506789404873) (lf 117657945423896) (lf 16711622809))) (node (node (lf 11745222791) (lf 7315628109) (lf 13872528070710125068344) (lf 11745222791)) (node (lf 846763051944411276) (lf 14832803989) (lf 3309861) (lf 846763051944411276)) (node (lf 96768768688294) (lf 1135030266232471708) (lf 3408241) (lf 96768768688294)) (node (lf 68723570745373) (lf 138004481728715) (lf 131951865233436) (lf 68723570745373)))) (node (node (node (lf 13355786375) (lf 1745101) (lf 139104396091627) (lf 123157785346106)) (node (lf 14161207443) (lf 114363102478478) (lf 139105067245789) (lf 14161207443)) (node (lf 30239724199943) (lf 53332287348821) (lf 3440955) (lf 30239724199943)) (node (lf 1548473) (lf 194620672491619) (lf 3416479) (lf 1548473))) (node (node (lf 5033517067) (lf 127008023044231) (lf 132506789224625) (lf 126458199326806)) (node (lf 14429659287) (lf 132505178595529) (lf 8658067577) (lf 14429659287)) (node (lf 32438747504683) (lf 123709622509721) (lf 3490127) (lf 32438747504683)) (node (lf 1107986675685179542) (lf 1108013067185733798) (lf 1179664) (lf 1107986675685179542))) (node (node (lf 25839664226315) (lf 58829040082955) (lf 16712114389) (lf 131956831289446)) (node (lf 972878684850667668) (lf 14363025554) (lf 3482023) (lf 972878684850667668)) (node (lf 1433647) (lf 68725987057741) (lf 3457383) (lf 1433647)) (node (lf 11584834534455803985946) (lf 131957033582792) (lf 128653061865496) (lf 11584834534455803985946))) (node (node (lf 7600842263877932630150) (lf 14832771277) (lf 136904835801273) (lf 7600842263877932630150)) (node (lf 990895282651824268) (lf 52232775720983) (lf 3408175) (lf 990895282651824268)) (node (lf 1450033) (lf 6510338127) (lf 3539313) (lf 1450033)) (node (lf 16980091067) (lf 1126029664987136202) (lf 117659421818926) (lf 16980091067)))) (node (node (node (lf 11208417415) (lf 56630687948871) (lf 131957302051020) (lf 136351925076026)) (node (lf 15944596496403) (lf 62128917192783) (lf 139104127525053) (lf 15944596496403)) (node (lf 127005875364007) (lf 48934106505241) (lf 3350935) (lf 127005875364007)) (node (lf 2007229) (lf 57731273252903) (lf 3383707) (lf 2007229))) (node (node (lf 11476787339) (lf 7047028807) (lf 132506722107568) (lf 1835104)) (node (lf 14429642887) (lf 132506252353741) (lf 8658034785) (lf 14429642887)) (node (lf 58827831894059) (lf 136904298930389) (lf 3473751) (lf 58827831894059)) (node (lf 66524279136281) (lf 62129454243913) (lf 131951059927056) (lf 66524279136281))) (node (node (lf 113809185431691) (lf 129206509461643) (lf 16577781975) (lf 136355146301546)) (node (lf 10537361555) (lf 6241853525) (lf 3522833) (lf 10537361555)) (node (lf 11142112670088899674150) (lf 139103322218709) (lf 3359083) (lf 11142112670088899674150)) (node (lf 138001260044443) (lf 59930565173291) (lf 95667980976156) (lf 138001260044443))) (node (node (lf 114908697059465) (lf 15906480269) (lf 1121531562716496056) (lf 114908697059465)) (node (lf 1261710) (lf 12617996333166656897046) (lf 3522863) (lf 1261710)) (node (lf 16174686353) (lf 106390194929471084095537232) (lf 3252619) (lf 16174686353)) (node (lf 4228341815) (lf 1126029114627145898) (lf 102266795671606) (lf 4228341815))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19a62dc81790bf5 0xa5a335c24b0431 0x154a336c29b0486 0x161c27c466f8b3e) (w 0x1942339c5550ce3 0x175233ac64b077a 0xca42ec46778652 0x192a33cc6630c9e)) (q (w 0x161233bc6590cee 0x161c2b8467b8b0e 0x11b4217867d8b0a 0x1a0619d82188cff) (w 0x1522341c59f09e9 0x11aa342c5850b0e 0x16742584687877a 0x167c2c0468989b6))) (q (q (w 0x13542c2846e8d17 0x1a3e2cf85448d1b 0x1514348c59f0b39 0x1a561c286938962) (w 0x16ea34bc59f0a25 0x155a34cc6570556 0x1a761d3869b89ae 0x12c4348c6910b01)) (q (w 0x1a2e34585048d3f 0x19aa350c0190531 0x167c2b646a384e2 0x862353c59d0d4b) (w 0x862159c2b30572 0x15fc2b342b984ba 0x104e10884130a4e 0x5d226ec54d09b9)))) (q (q (q (w 0x4640af4527828a 0x57c341856c8d53 0x169e2d384b08d07 0x18ca355c0b30201) (w 0x582356c63f06ea 0x163c28046af827e 0x1ac606081028a03 0x1ace121824b0621)) (q (w 0x10aa2a9c6a50aa5 0x100c1de84710cfa 0x105c21c46b5896e 0x1ae617186a28d6f) (w 0x151a35dc3470721 0xe4235ec5950b2e 0x117c25a46bf8576 0x1b0e05b80fc8d83))) (q (q (w 0x3fa362c0b70201 0x2dc06a46c780ea 0x136c2c940d5866e 0x152e2a6854a8d93) (w 0x169429ac5750a69 0x1b3616183908d97 0x13f429bc54d0a6d 0x1b4626a85088d9f)) (q (w 0x1b4e1b381fd01ed 0x1ab236ac5970a29 0x38400446d78d86 0x134429546d981be) (w 0x86236dc4f10422 0xe441b1835f056a 0x8c414946dd871a 0x168e2d184b08dbf))))) (q (q (q (q (w 0xd8c370c2af071d 0x1b741a383410432 0xd8c1af82188dc7 0xcc619886808dcb) (w 0x1a062fc80750c49 0x1892373c3790c65 0x13ea374c00900d6 0x1ac31346eb89ae)) (q (w 0x1ac00446ed8012 0x1bb41ba86230ddf 0xddc1bc86348de3 0x3f405880b70de2) (w 0xabc10c46f181fe 0x1bd62cf85048de7 0x14f237bc68b0351 0x167c29d453d8b0e))) (q (q (w 0x10bc26c85768a77 0x13ec2ba85a48df3 0x34a27dc1630962 0x13fa37dc1c7016a) (w 0x1bfe0b186fd89b2 0x181c301831b0c19 0x1c0e2cb85948e03 0x39c382c06b01fd)) (q (w 0x1c2629182108e0f 0x13c2385c1af02e9 0x12d2268c10f09a2 0x1a407f44f1890a) (w 0x1c3e05880fc8e1b 0x7dc0f2471181ca 0x1c5607280088e27 0x5141fe471781ce)))) (q (q (q (w 0x1d40814719890e 0x75436a85068e37 0x61c0ea471d8356 0x1c8616186e48e3f) (w 0x1c8e25d84b70ca1 0xc041d2869b0a7d 0x19c633885088a7f 0x11f2392c1bb08f9)) (q (w 0x9cc1c74727833e 0x1ca603a82af052e 0x8241a4845d0e4d 0x9cc10c4727838e) (w 0x6ca395c38f0526 0xabc395472d8326 0x1cc60ce80da8e5f 0x1bea396c11f0e59))) (q (q (w 0x1bee0e38209033a 0x11c399c11f02e9 0x1b414c8297047a 0x154e2a9842e8e6b) (w 0x10fa39bc3950c99 0x15ca39cc24b04a2 0x9e4211457389ae 0x85410b82ca8e77)) (q (w 0x1614227846e8597 0x157a2c2c57109aa 0x19f4238473d8b3e 0x8d414c467d8852) (w 0x7b409f81d68e7f 0x1d0e17986ac8e83 0x10822bec5870af9 0x1d1621f843b04f2)))))) (q (q (q (q (q (w 0x11b41dd86750c9e 0x111c2bc84db0b02 0x193432583950956 0x1d1e3288653089e) (w 0xa6c3a4c27104c5 0x5f42fd474b8532 0x69433a81190c9e 0x134c2c0850708da)) (q (w 0x1d1c2bc857b09b6 0xe5425784ab088e 0x194c227864d0c96 0x1a942af474d8ca2) (w 0x100c33a83e30856 0x10c0a6817d0c9e 0x8140f281e3026a 0x193425584b302ee))) (q (q (w 0x1a960cb820a8abf 0x193432583950abe 0x61c30b81830ca6 0x181c0dd845f0e9a) (w 0x157e3a1863508c6 0x124a2cfc59f0af1 0x140744743889e 0x1d3e11980248e9b)) (q (w 0x18143a8c1190c81 0xcc6198830c8ea7 0x1b242bc47558522 0x7b422386c98926) (w 0x1ba23abc4ab030e 0x1d66038855f06ee 0x1d5c30a80e501f9 0x179c227839506b2)))) (q (q (q (w 0x157c32186050c82 0x1d6405d845f08c6 0x1d7606f80fc8eb7 0x1d663ac80bb0eb6) (w 0x16023adc58108e1 0x1d64356475f8d2e 0x1d662af83770c4a 0x223b0c3770c49)) (q (w 0x1d9605f87638176 0x12ac20183bd0cf9 0x6440cb81e48cfb 0x123c38185828ecf) (w 0x2fc38b476988da 0x18543b5c10101fe 0x136c2bc8447030e 0x1db6194846f0b02))) (q (q (w 0xe5422786c50ba2 0x118c22f86050c82 0x12ac3ac86ad0c86 0x191c324855f0376) (w 0x59433881a48abf 0x1d662578187027e 0x155c22582fb074d 0x142c26984d70af6)) (q (w 0xbee25781a50a0e 0x1ab23b7c14d03d1 0x1dba2afc55f08b6 0x12cc03580710e2e) (w 0x1dce2c784c28ee3 0x1dd6087800109d2 0x11ba09cc1390282 0x101c1e5445188a2))))) (q (q (q (q (w 0x41c0f84407821e 0x124c22282dd01a2 0xf0420a835308a6 0x1144203810d0266) (w 0xf9c12b8211064a 0x4057814107c6 0x15642b284c709c2 0x132c274851d0a46)) (q (w 0x14bc29884c50992 0x8fc00782230a5a 0x15540d483a3074e 0x164c2b0857b0a12) (w 0x134c26a84e30b02 0x13d427b84f909b6 0xdd41bb84af0956 0x5dc106400f872a))) (q (q (w 0x1d640c4800f02c6 0x18fc02a855f095e 0x18ac3b8861a801f 0x3c3268377030e) (w 0x11ba007c18302ae 0xbec31a40af8652 0xe743a3839508b6 0x13e40b181770c9a)) (q (w 0x3c0d2850909aa 0x79a068c4af00aa 0x4ce0f4810d8326 0x12cc03881418e2e) (w 0x3441bb81350c4a 0x142426a84f902ca 0x154257800f034a 0x594321813f0c2a)))) (q (q (q (w 0x69428484d509f2 0x3e02a84af001e 0x1a02068c5970af5 0x3c0c4c63f06ee) (w 0x3c08c8188801f 0x11bc17b81a6801f 0x136c26985810a0e 0x12bc25585790af6)) (q (w 0x69c345846e83e3 0x7c422482fd05ea 0x19020f8c4af0956 0x3e00786ad08be) (w 0x3c111c4630c09 0x95e09f8164801f 0xb2007c00f0d59 0x34c06b82dd84a6))) (q (q (w 0xbde004809105eb 0x174407c807100ca 0xddc2af803d0c4a 0xbee00781bf0c7e) (w 0x3f217ec6f10ba1 0xbec17e83258032 0x191a007c00f037e 0x3e00786ad08b6)) (q (w 0x3c111c2230d59 0x13142618000801f 0xbf6121823c85f7 0x15ba1e0c68d0b31) (w 0x8414c44078e06 0xa6c17e8296882b 0x14542cb84f685fb 0x114e0a7817488a3))))))) (q (q (q (q (q (q (w 0xc2261c187034d 0x49e093874f049e 0x131630f813f0bf9 0x1db2264c7610c7d) (w 0x12ac36285d1037e 0x191c22784630c0a 0x190c320839508b6 0x7ac10444cb88be)) (q (w 0x1924265863e89c3 0x862007c6ad001e 0x61c0ec44cb856e 0x4640b2451d895e) (w 0x136626c851a8a5b 0x12ac1ac81ed0925 0x14be05f81008a37 0x179c06f85318012))) (q (q (w 0x116c323844f0a36 0x136c2c986ad0c92 0x1742289c0430a26 0x116c05b8647037e) (w 0x40c05281a70d5a 0x141c0c384af0a26 0x1902289c51509a6 0x15425786810a5a)) (q (w 0x4d41bb845f0ab3 0x144c28a84d309ee 0x2be0df80ae8a27 0x1d8a289c5130d59) (w 0x3fc07e803f00e2 0x147406e86ad0992 0x1daa289c1350a26 0x40a2afc71700e2)))) (q (q (q (w 0x15640d48565814a 0x160426d84f50a0a 0x1b5c2e881bf015e 0x5142fc81190abe) (w 0x191c3208615089e 0x116c22f86490992 0x12bc25585130d5a 0x88c09a8377001e)) (q (w 0x144e34b859289eb 0xb342e887550d89 0x15e42c18449015e 0x164c2ca84db09a6) (w 0x116c323844f0956 0x11262af8615030e 0x242acc0710201 0x112428d85e701be))) (q (q (w 0x191c227855f0c2a 0x1d9407e876508b6 0xfe41ff827504be 0x1324111845f0732) (w 0x12cc27a86ad0c92 0x1141ff400f801e 0x13d625984498086 0xffa007c00f0c7d)) (q (w 0x7c228dc03f0082 0x15e60c3855f889e 0x15ee1558179085d 0xfe22ccc3bd08e1) (w 0x19a409a864f082e 0x135427c816302ca 0x17ec08c81a50a12 0x18ae00784af0966))))) (q (q (q (q (w 0x60c0c387130c29 0x10fc32246698966 0x58c1dd83bd02ee 0x13542c084f908e2) (w 0x1a36282850909b6 0x132412f876501f9 0x145428e46d78d5a 0x1c5c0c386168a2b)) (q (w 0x1d403280710c56 0x181c1cc810100aa 0x1d9422f864b08c6 0x132435686d7008a) (w 0x1bc60fd82088c57 0x18ae007862b0376 0x6fc04d83310ba1 0xa4411186470012))) (q (q (w 0x1ab422d825b00e2 0x40426486d7008a 0x1b5c02286ad0eca 0x69418a868c8663) (w 0x185404d8187061a 0x1a0438b80090232 0xa4411186470c82 0x12bc2558071051a)) (q (w 0x154198845f08b6 0x18ac1bb87650202 0x132435686d7008a 0x18ae20b84a08663) (w 0x180a12ac2550901 0x3fa346c45d08b6 0x1d1e02186d7807e 0xe623a7c4590731)))) (q (q (q (w 0x1c5c0a5475588c2 0x1d94080807100ea 0x1ac3b247598086 0x13243ac80ff01fa) (w 0x1ab422f839907fe 0x14b2198c3310966 0x15d42b1452d895e 0x129c0cf84a08ac7)) (q (w 0x5d400f812a8aeb 0x1d8602181748eb3 0xc24080476d88a6 0x9cc13a85748ee3) (w 0xcc400784b304c6 0x1582007c0ff008a 0x1dde28385618b2e 0x1dc4007829b0991))) (q (q (w 0x1dc621a841e801f 0x10e2007c00f0d59 0x2ec07e4779879e 0x18523bec6ad0ef7) (w 0x1dfe002877d0e2e 0x132414080710dd1 0x1dfe3bf800f0f03 0x1dfa3c1c0e50c29)) (q (w 0xcc61988643027e 0x14b427b84d30a29 0x1df406e86410446 0x1ab422f800f00aa) (w 0x3c3c0877f0662 0x14ca007c00f0312 0x113c31841898b1e 0xcc615d838a8447)))))) (q (q (q (q (q (w 0x1292269c0710d55 0x12ac2cc451583ee 0x14ce20184948a5b 0xc3c112832d0431) (w 0x91411d458f8626 0xc422ccc313061e 0x12a23bec333044a 0x100c216477f8336)) (q (w 0x15562c385548f0b 0xc4a2c3c2310535 0x8623c3c01f0046 0x1acc187878985ce) (w 0x1d414b46b384ee 0x1ae635c83108f17 0x57c1d183df0855 0x1e361ec843887bf))) (q (q (w 0x1e3e19683330431 0x57a3c8c2330625 0x8623c9c1a90ce2 0x91410c4795868a) (w 0x1e663c783908f2f 0x11fa3cdc2e50431 0x16323cec4790336 0x26407e46ff8dfe)) (q (w 0x155c1ef479f8372 0x135426b856d09f2 0x1414284850b09b6 0x12ac0df83bd0352) (w 0xb521efc119095e 0xf5c23c44d585ca 0x136e0bc83de89af 0x1bca282c14702e9)))) (q (q (q (w 0x19414a4509856a 0x1d414d4557857a 0x46437f852c8de7 0x1be427f46ff895e) (w 0x6e609481b889ff 0x1a9410646f98132 0x17401780848f43 0x43b985228f47)) (q (w 0xac01385238422 0x33406780a1013e 0x6143ba40a1820a 0x4642a983a2830b) (w 0x8622a9c4ab077a 0x17407f47738586 0x1e9e17182d48f4b 0x743d4c3130622))) (q (q (w 0x1405f81010f57 0xe4413b838c8f5b 0x84c10b834f0f5f 0x1ece37386248f63) (w 0x40214ac23d0529 0x1ede07f87b58126 0x14b236dc6db021d 0x92c1c6475f8ebe)) (q (w 0xba425047b9871e 0x1eee12683908943 0x191432183df0c8d 0xf7e2fc85d10c82) (w 0xdbe1b7821706e1 0xe621b8c2ab0709 0x6340da43ad875a 0x1ef6160838e831b))))) (q (q (q (q (w 0x1a46258869108dd 0x1a4c1c047bf889e 0xa40e080ce8f83 0x1f0e22f83988053) (w 0x10823e2c335061d 0xc1417847c784f6 0x92401742f1860e 0xf3421f4017802e)) (q (w 0x92622c847a805f 0x1f261a383410431 0x1dca3cac33f0f29 0x1f1c21c4773857e) (w 0x86413c83fa8f97 0xc4a3e6c24b0d46 0xf414b47cf8462 0x106c1fb47d1808a))) (q (q (w 0x19408047d384b6 0x1f5e19483808fab 0x12c23ecc1fd0411 0x165c2d047db8b42) (w 0x123c2cac4b10b2a 0x14ae29582108b2f 0x16762ce868f06fd 0x16a22a0c54d0a81)) (q (w 0x12c40ec85a189b2 0x143e290850e83b3 0x1a3e25881a70b52 0xc3a3eec0ab037e) (w 0xa4a3efc30b0042 0x8323f0c297003a 0xa741c747e38376 0x1f7c11d830a8fcb)))) (q (q (q (w 0xa4c3f0823c8fcf 0x1fae19a84d68fd3 0x4a234fc69f0d0d 0x1fb60d981b5003e) (w 0xe82353c6a70961 0x101c24747ef877a 0xee23f9c4290fe3 0xf6c1d847f5846a)) (q (w 0x1fe61e684788fef 0x8423fdc25b0fd1 0xcd43f345298a52 0x16762ce84b08ffb) (w 0x9822d0c5a10961 0x1ffe1fc83f7008e 0xe422d0c5a103a9 0xc2a400c38f05ce))) (q (q (w 0xf3421c48038462 0x3f401e8100900b 0x1b2e36584b0900f 0x1fe2404c1c908f9) (w 0x117c3e747f988b2 0x1a1e25e86868f9f 0x1412057c4bf015d 0x13041b8450580d2)) (q (w 0x1cb6102872c86e3 0x1c72405c3610719 0x84c397471d83fe 0x133626680008e5f) (w 0x2267c4cf0001 0x13a40874001898e 0x13a6275810e898f 0x43a275c4ed021d)))))))) (q (q (q (q (q (q (q (w 0x1494108410f89de 0x13b62d484b08423 0x1392258c5a50961 0x148426f44e58a9a) (w 0x139e29084e689bf 0x842000c5910001 0x15fc27442118b22 0x13ae2b584ea89d3)) (q (w 0x14a2266c5430999 0x147c26744ef8a86 0x147e13c8770899f 0x1d02290c4610e59) (w 0xc39a45258402 0x150e00c80c48a53 0x10b22a6c0430299 0x38c079456b8d4e))) (q (q (w 0x143c0d3457f83ea 0x10413145918aee 0x10e22d2c2990526 0x8408044218842) (w 0x3fc01c80f08b53 0x67407a472d81c2 0xd943de40f181e2 0x1cd60e5820881eb)) (q (w 0x82a2b5c4030ad5 0x82a3a0c17703d6 0x12540f587718302 0x203e22c84b4901b) (w 0x12d23f5c45b0fd5 0x5dc3f1481188b6 0x2f405c80088fc7 0x205600d80089027)))) (q (q (q (w 0x156a40bc0a50201 0x118425a455b89de 0x104427785689033 0x184080415582aa) (w 0x103420586da8ad3 0x8340bb842e881b 0x832234c1bb08d2 0x11a4238481b8302)) (q (w 0x1604235856d0b02 0x37405280fc88d3 0x207e3538428903b 0xc4a410c19f094d) (w 0x8842914823803a 0x167614f859c8443 0xc3a1e3c131078d 0xb9c2504825816e))) (q (q (w 0x209e0fe84a88943 0xb52414c403091d 0xc44185882b812e 0x1cd2417c22b105b) (w 0x159c208483183d6 0x159e22f878c8823 0x82a419c4870969 0x90c21c483582fe)) (q (w 0x99c1424837848e 0x34267426b84d6 0x361448285006a 0xd623583c708dd) (w 0x832142c4610369 0x99c1f043c782fe 0x83c01a426784de 0x124c35e8380806b))))) (q (q (q (q (w 0xf862278828841f 0x133e1dc82470765 0x1ade12582510d6d 0x82235ec773071d) (w 0x102c21447318e62 0x1af4196838c9053 0x854121882c9073 0x85422f882e9077)) (q (w 0x84c1e78420905f 0x20f635b86cc879f 0x20fe1fb827b0845 0xe0a420c0bf0621) (w 0x8c09248438d26 0x862422c3b30762 0xdfa19cc339065e 0x862423c353062e))) (q (q (w 0x8321a1c34b0686 0x11643ce434b839e 0x9dc3354849879a 0xf4c3ce466b85ce) (w 0x213620c84389097 0x11fa427c1cf0411 0xeec1d24851839e 0x2156241880e90a7)) (q (w 0xb5242bc6e50719 0x120c25a409d813a 0x21363b9884c90b3 0x37442dc06501fd) (w 0x217e20c821890bb 0x218614982450fd1 0x11f23aec0bb0eb9 0x1a84188445788ae)))) (q (q (q (w 0x4241c146a18466 0x1a141c048638556 0xb3616683128d0b 0x1bc21b6c21506d9) (w 0x86c1d048658396 0x21a600d812490cf 0x1e22435c1c90411 0x97c14b478984e6)) (q (w 0x21be13a843890db 0x21c615883cd0dbe 0x132a439c25b0525 0x84c3fd42b18562) (w 0x1adc25082188997 0x11407f47fb882e 0x108243bc29b10eb 0xc6c1c2442190de))) (q (q (w 0x21e603e802c90df 0x117c18880971005 0x24c3e7487b8462 0x9443fb487d8136) (w 0x19414b487f8762 0x107620e85749103 0xa62441c1bb0fb1 0x2e407e42298452)) (q (w 0x221e372838e910b 0x9142d24889868a 0x91435b85a49117 0xbb410c46b78426) (w 0x22264448390911b 0x10e2447c4d903ad 0x2182448c21904f6 0x1b943704893900a)))))) (q (q (q (q (q (w 0x1c72370c3450f2a 0xf341d84895830e 0x22661578794912f 0x82244dc19b0411) (w 0x227e23e889d833e 0x1222450c19b0945 0x9441ed48a387f6 0x83e1ac820e914b)) (q (w 0x111c16781a30315 0x15442808397088a 0x68e20684d1098e 0x68a167c4550819) (w 0x7bc0f683c50786 0x123c237846b0d0e 0x12b4227849307c2 0x151c38185450b3e))) (q (q (w 0x11fa0d1c5490cf6 0x25c004450188ba 0x51c1fe4551803e 0x22a609a8160914f) (w 0x22455c0b70b91 0x7c00448ad8086 0xca445548af8086 0x1c061bd860d0e02)) (q (w 0x1252455c17b02e5 0xf1420648b183da 0x5240f448b38786 0xd941b08218916b) (w 0x6c0b58124916f 0x22ee0be816e9173 0x1e5245ec12b02e9 0x11aa45fc33f109a)))) (q (q (q (w 0x38c07f48c18cf6 0x231603a82989187 0x982463c0750201 0x12cc1ff83f904ea) (w 0x232e15e838e9193 0x1e5a466c1f90e69 0x1e5e14b829904e6 0x212467c1f90411)) (q (w 0x1a343064017802e 0xf62346c329063a 0xeac12387e908b6 0x8418480c48757) (w 0x234613d878c8fd3 0x14ca469c1eb03ad 0x144e0f685250a26 0x149608c86f70a59))) (q (q (w 0x10b2296c5550745 0x154418846f78802 0x6400445518616 0x11dc1ec48d5812a) (w 0x236637e816091af 0x12bc25584ff02c5 0x236e03a84c889ff 0x2228ec1350a39)) (q (w 0x2fc35648dd812a 0x10c095845291bf 0x1d2414c48e1917a 0x1ae414c47498de6) (w 0x1ae611987910de6 0x22f23c8c8db0201 0x11402186f30462 0x30405d800901fe))))) (q (q (q (q (w 0x1324356879111be 0x47c0db479191b6 0x1d405f86b891b7 0x21de03588768d73) (w 0x40407e887d0f01 0x132411888770eca 0x4941dc48df8d5a 0x23960c381a491c7)) (q (w 0x3f43c080710df1 0x1e4400780c10202 0x1be646f86ad0992 0x58c27b86d50e3d) (w 0x834104817703d6 0x239e2fc84af0232 0x2a402483550a45 0x1ec1c385d104ca))) (q (q (w 0x152c19e83390352 0x13f432386d109ba 0x58c37f83bf09f2 0x12ac155817909fe) (w 0xc540848119095e 0x6ec36888e4867b 0x5dc46b843e86ab 0x19141aa84f902c6)) (q (w 0xa3c47381bb067a 0x179c189830f044a 0x3743c180df0136 0x1d9404385b701fa) (w 0x154035878100ca 0x1ab4264800f095e 0x1e442fc81190c7e 0x1be430288df0c82)))) (q (q (q (w 0x58c0bb86a4867b 0x6ec0d4850b0dd6 0x4642578101014a 0x56c469820a86ab) (w 0x1a920adc4af02ee 0xfec241873b086a 0x56c0af813f0c86 0xe4c30a84af096a)) (q (w 0x1f4443b821b074e 0x1bac34d86d506aa 0x6ec0d4850b0a0e 0x2942fc8119095e) (w 0x11402180dd0202 0x7ac44a415b81fe 0x1c5c30a815b0412 0x29405f876501ba))) (q (q (w 0x46419e810101fe 0x237c32086f90c0a 0x13243c8800f0bf2 0x19d4327400f8d5a) (w 0xcf6257879282b7 0xd560b0845103a5 0x8621c3c251076d 0x8c4471422b8456)) (q (w 0x11460bc85b0887f 0x57c0b180590271 0xe641fd4059895e 0x13760bc85528993) (w 0xee227cc6fd02bd 0xd5227ec01b003a 0x22a40f44355895e 0xc00380c489ff))))))) (q (q (q (q (q (q (w 0x154e40981028a47 0x4dc352c13d0ee9 0x75404480270d5b 0x33401480cf03a6) (w 0x143428384e50daa 0x2f446e4089834e 0x192a37cc1b70366 0xf341d946ff8232)) (q (w 0xe441b085088f03 0x2cc0044791871a 0xd941c747938162 0x22a61a087c90a12) (w 0x40246bc0550201 0x2246fc0650f26 0x3fc14c80210126 0x602473c7b30202))) (q (q (w 0x191a474c20d100a 0x8f447488eb8e86 0x1941c88157048a 0x10043d988e700e2) (w 0x127432481eb092a 0xd442558209096a 0x23aa476c00f071e 0x1c0c476872f0f2a)) (q (w 0x239c02a816309ee 0xd44173849d0c92 0x12bc2558391071e 0x8240f584b50f66) (w 0x1276007820d02ee 0x6fc23486f50351 0x191c2e883bd0156 0x12ac18a88990f92)))) (q (q (q (w 0x1914157829d095e 0x13de3d9800f0576 0x23ae15d82bd1035 0x55c3d9800f093a) (w 0x1ecc475800e893b 0x23b61f7826291d7 0x23a2475c15711d5 0xe3c032879504f6)) (q (w 0x6fc32388e70722 0x34a477c7b3001e 0xd1c07e8091005a 0x3f21a3c00f000a) (w 0x237c1a380d70122 0x1ecc47785d10f26 0xd1e038873e8123 0xe4446fc789071d))) (q (q (w 0x3c14b8299044e 0x18542bc864691df 0x55c04887110692 0x46432083470012) (w 0x1b9432487b3093a 0x24600788eb071e 0x143409e84e50141 0x7b40c381a706aa)) (q (w 0xd3a1aac179095e 0x86413d809111d2 0x1904477806502ae 0xb9c3d9849d0232) (w 0x246475800f071e 0x4440488227070d 0x1ecc24e81190c82 0x24600788eb0722))))) (q (q (q (q (w 0x103410885390559 0x3ac015805700f6 0xd6c06680cf0142 0x1034322402b86ba) (w 0xac18a831f0662 0x1ecc373800f06f6 0x632015c35b06a2 0x7c08040578172)) (q (w 0x15c004807101d7 0x1ecc04886050df2 0xe4440087968123 0x19415e88cb031b) (w 0x3f2156c00f0423 0xab43c984d305ee 0x224c3d842f78f66 0x20041b9827304f6))) (q (q (w 0x60415d8391071e 0xc7e3d982ad001e 0x24074807101fd 0xd7637086dc8663) (w 0x61c0444387801e 0xe1c32381bf093b 0x185418f86dd062a 0x7ac0ab800f095e)) (q (w 0x16dc2f385d1020a 0x149218fc7b3055a 0x7cc18f4525895e 0x233c17b85d10156) (w 0xbde3028209041a 0x2e404c81290361 0x1b9c03886e9110a 0x204c08081570f66)))) (q (q (q (w 0x24604882f708c2 0x113c32442f7838a 0x1b9229cc483063f 0x61c30a46e1844e) (w 0x239a465c8331127 0x1ecc0078065057a 0x46427b880a91d3 0xee441986410662)) (q (w 0x8414d88ed04c6 0xabc2848009003e 0x40407f88e70126 0x12d417b86050f66) (w 0x157c32444f7801e 0xe6c405c4831196 0x2ac29286410fee 0xd0444c85d10c8e))) (q (q (w 0x12d430281bb062a 0xaec32282b50a12 0x4e2475c7b3001e 0x58c0b081170226) (w 0x12ac3c285770dfa 0x16442174139895e 0x11e42e883bb0156 0x232c4058647039e)) (q (w 0x192417681390c86 0x5e447586dd071a 0xaec284828f0c8a 0x6ec25784ab053a) (w 0x15400784b50c0a 0x1c437386e9010e 0xd5432241398f66 0xd9442680ab0bce)))))) (q (q (q (q (q (w 0x1e5423b85d104ca 0x192430a86470692 0x3c24188331016 0xb9c18a84b50376) (w 0x11dc1cd884484cb 0x374289435582ae 0x1e4c38880fd0c2a 0x1cbc11e83550f62)) (q (w 0x12ac2f383730426 0x1ecc03886e70dd2 0x99432182e706a2 0x15409c8391071e) (w 0x3c47485b709ee 0x192404882f70c0a 0x29411383de86ab 0x1f243ca82190b4a))) (q (q (w 0xd5406f836501fa 0x1ba40ab842502f2 0xb9c3d980710dce 0x4e41c8838f04ca) (w 0x23a42db84f700aa 0x24417b8605001e 0x9440e5834e844f 0x89c32287cb08ee)) (q (w 0xe441c7826505ce 0x16dc27b80550272 0xbdc302800f11d2 0x222c37242278122) (w 0x994113836306ab 0x15409c8391071e 0x3c47485b709ee 0xbdc30280910f66)))) (q (q (q (w 0x3c33583548273 0x142420f84a0844f 0x1ec4113838f0576 0x3c37186dd070e) (w 0x16143c242278f66 0xaec323864502f2 0xe3c18a8475053a 0x6ec00784ab071a)) (q (w 0x9963d982ad0b6e 0x12ac22783c107c1 0x1cac13983aa86ab 0x19143e582510432) (w 0x19ac173864706aa 0x6ec007831508ea 0x192413283510f66 0x1c0c40643558c86))) (q (q (w 0x5e420187850ade 0xe4414e82bb0c8a 0x1924132835106aa 0x3c2558643044e) (w 0xab42db84b302ae 0x22cc21742278f66 0x1c0c2b9848f04cb 0xd5625585830b12)) (q (w 0x11b445987f10859 0xd56255844f06aa 0x4d42b986f707f1 0x2940d4833d0a16) (w 0x190414681190202 0x191c3a78459107e 0x191416c817906aa 0x12ac14e82bb0a12))))) (q (q (q (q (w 0x16dc259800f095e 0xd4432487b3055a 0x1c5c37e84fe867b 0x60c23786150b1a) (w 0xeae2af844f0af2 0x12cc25784ab02f2 0x12bc25583aa8783 0x217a1d5c3150966)) (q (w 0xeac0bb843d0e72 0x15403883c10c8a 0xc5423a87970c8e 0x3c19e83911002) (w 0x1ecc15685b70376 0x44c015433d8c92 0x179c0d4842d020a 0x137c273850f0ae6))) (q (q (w 0x18542c685890afe 0x2ac227857908de 0xbac0bc85d106aa 0x191c32287c905b2) (w 0xa7415d82af0a12 0xe341c7831508ea 0x12bc2558649067a 0x16dc30281bb001e)) (q (w 0x1272015c7b3055a 0x7dc2f38615020a 0xbac25286d303d6 0x12bc284838905d2) (w 0xcf618a87b3001e 0x7ac0fb80890c29 0x4441da83eb0946 0x113428586eb02c6)))) (q (q (q (w 0x2ac25781f1034e 0x1e0c3344089820a 0x9441498089030e 0x15437485e7048a) (w 0x239c1a383670dca 0x1494320833d071e 0x1fec028864502f2 0x1ec418a86470156)) (q (w 0x1b8c36e83870ba2 0xab42db82270056 0xbdc30281390966 0x6ec3d986e7001e) (w 0x22641c7402b8122 0x131a044c00f071a 0x27c21682fb081e 0x33c06682a7004e))) (q (q (w 0x8f2048c4ab0142 0x3c14b829b056a 0x4e6001825f0143 0x1e541a2825d0529) (w 0x1ecc0358003001e 0x89e123823c83e3 0x190c23c84590271 0x10bc3c282ed0776)) (q (w 0x2241c8829d0a12 0xc8436e86470c92 0x1ac00784ab062a 0x11fa09cc7b30056) (w 0x12a2123c1c91132 0x192409f835f11a6 0x14e422682cf0c86 0x91c323846f0786))))))))) (q (q (q (q (q (q (q (q (w 0x10b425a83bb0802 0x142430a8461085e 0x1f4438b80a1053a 0x3fc29180dd008a) (w 0x139434b858b0202 0x12ac09c809109c6 0xcc001800f095e 0xac0358817018e)) (q (w 0x2460bc81050f66 0x16400084f30235 0x33c321809f004e 0xc842378539019a) (w 0x11f2000c1050956 0x724013c89905da 0x12d400086470112 0x284284839d08c2))) (q (q (w 0x148c02287d10342 0x139c33d810101fe 0x2442bb85710dfa 0x31c0198003001e) (w 0x1ecc015806b102e 0x9c284400182f2 0xa5c12e8794804f 0x22422c80270722)) (q (w 0x7c41c84027801e 0x8f443b4059801e 0x3c0138059056a 0x9e3d9806b0006) (w 0x109400081bb1035 0xae2000c07902ae 0xe3c14b82e7048a 0x3c15d82990722)))) (q (q (q (w 0x13942c5847080b3 0x191c1908029078a 0x206c25581bb0392 0x41400081010a46) (w 0x164322815700f2 0xac0358817018e 0x5c2ab40018f66 0xec00085b7057a)) (q (w 0x3c06380ff008a 0x63d9802b00d6 0x1ecc00bc06b10e9 0x6ec01386468077) (w 0x1b442c981a70e86 0x61c0ea85170d2e 0x1c5c302861503da 0x3fc05280b501ba))) (q (q (w 0x12ac1c683510202 0x1b8c3248003095e 0x3c15787c900d6 0x174401d82970f66) (w 0x1ecc015806b0002 0x9e07080fe8003 0xac03580010bce 0x232c24440018f66)) (q (w 0xebc0f6871d096a 0x5d42f386150222 0x3840738605047a 0x2d432488770086) (w 0x29437187930166 0x1a0407f80dd0202 0xad400085f90dce 0x8f2015c7b3001e))))) (q (q (q (q (w 0x21dc02185230e66 0xee07f81010006 0x7ac320875f03ad 0x191c07b83b5037e) (w 0x22418a82eb114a 0xcc40288361071a 0x4d40a283f30c2a 0x840ba86f30e92)) (q (w 0x204c0048605003e 0x12bc01585d10076 0x40407f809301ba 0x1b9c00086810bf2) (w 0xad428482af057a 0x1ecc00782bb0c8a 0x1f4401080088057 0x3fc049802b0532))) (q (q (w 0x437386810202 0x12c3ba40018f66 0xe54223402b8092 0x12e1e984388093) (w 0x1661fc827507fd 0x10ba03cc21f0511 0x1bfc30340898546 0x16421183f88123)) (q (w 0x2cc037810080b3 0x2860ff8604813f 0xf440a40c78c2a 0x22067c17102de) (w 0x11ba08dc06900de 0x133c11c41398d0a 0x7c60cb81e283af 0xc4411d821505a9)))) (q (q (q (w 0x7c60c881f0848f 0x9d615082ab0c59 0x171a14ac0e70011 0x91a153c5df020e) (w 0xca42e242478f4e 0xca42e842ad8be2 0x71406342b98c8e 0x5bc037812a818f)) (q (w 0x1db407f42f782e2 0xcc6021875885f7 0x3fc05d80bf0012 0x22943dd433d8202) (w 0x1dac063435587b6 0xeae072877a870f 0x31c1d5811b070d 0xebe0c881e0870f))) (q (q (w 0x22169c2d30431 0x18121e0c05d00c2 0xf7e2fc83d38406 0xfae2f383590c91) (w 0x4e2207c44f0b85 0x79a09cc4af095a 0x11d607380ff007e 0xe1c25a846307bd)) (q (w 0xe1c25987a8870f 0xeac05f8101003a 0x1ebc1b94387818e 0x65c1d7449d871a) (w 0x2407380ff007e 0xe1e06383ab070e 0x11d407f88d503c9 0x131e0f9820888eb)))))) (q (q (q (q (q (w 0x5d2271c1db0415 0x1742272c4b503be 0x107a279c3df013e 0x128c0a284f784f6) (w 0x13fe0cd81f1094a 0x24292c0e701fd 0x39405880fa8a73 0x157e08d83de8aaf)) (q (w 0x15e60f9818f03c1 0x2407287a102d2 0x161627983df00d2 0x14e22c5c0e501fd) (w 0x16142c5858509e6 0x3cc13e805089e7 0x5a40f340f381de 0x46c07f45398416))) (q (q (w 0x3fa2c2c3df01c6 0x7c293455f8abe 0x1646004806f0202 0x190a2efc06f02e9) (w 0x157c07383df0b22 0x100c25186488b23 0xa0c03d46698802 0xbfc1f2808b0056)) (q (w 0x1cf406680290602 0x15b426f84e70a76 0xc84334842d0aee 0x18cc31281050546) (w 0x179c2db86450c8e 0xae1cd83b48053 0x177c09a81df0051 0x294010801f0e92)))) (q (q (q (w 0x13cc25784ad0202 0xf742af80e70b0a 0x5dc037800b0b22 0xe1c0dd817d02f6) (w 0x7cc104819b039a 0x138c067400b87be 0x241ef855f0016 0x162c005c55f01ce)) (q (w 0x84c10a83728053 0x22e0b4820a80f7 0x18fa066c0e50a71 0x1ec3dc40cf87d6) (w 0xa40f980cc8507 0x15e2066c3df0016 0x22a005c00b01ca 0xa4066800b03ba))) (q (q (w 0x13dc252400b87be 0x822014c19b0946 0x3360f9848509fe 0x8620eec12102e5) (w 0x5ca1c3c2c1058a 0xf5a1f2c019003e 0x137e23d847d04a2 0x53a271c29f0705)) (q (w 0xf3a0a7c173007e 0x18aa1e7c2150ee6 0x128a273c4171042 0xbb424e44f3882e) (w 0x1411d44f7871a 0x207a27fc2d5105a 0xf8a29cc4b90806 0x1b3c0b1455f827e))))) (q (q (q (q (w 0x194c25f86668aef 0x1a7425845798e46 0x72c06b4585872a 0x187c19085ca8b23) (w 0x17f419085f68bbf 0x17d42e3845d08c6 0x174419086468b8f 0x172423185ce8bef)) (q (w 0x18ae23186328bfb 0x7e416481fb0505 0x83403a806302fa 0x1ebc1c8833d0412) (w 0x1a3422f80c70c0e 0xc542fe862b0c06 0x183419085c8867b 0x171c2fb833c8bfb))) (q (q (w 0xcf60ff81d10402 0x18122e3c1f901d1 0xcf60ff833d08ba 0x18ae18a80c7113d) (w 0x154600180230aa1 0xf6a315c1d10c55 0x2ec4564669849a 0x163c40180ff117a)) (q (w 0xb2417286b900ea 0x7e40fd807b0432 0x824106817d02f6 0x31c3d78391071a) (w 0x17f419486030c0e 0x17d42e4862b0c1a 0x7fc10081d1062a 0x5ac10640c7867a)))) (q (q (q (w 0x3040e28101036e 0x8340d6816c8bfb 0x5f40bd82c882db 0x220b6c04302da) (w 0x3b407446038076 0x2e405e860302da 0x1ebc1c8810101fe 0x832076c315071a)) (q (w 0x18c164817d032e 0x1ebc1c880ed00ea 0x2f400440ed862a 0x180e409810082db) (w 0x5ec16480750076 0x17f4076820b02fa 0xe44063833d03a2 0x1ea01dc3150f5e))) (q (q (w 0x71410481f903f6 0x14060e4850081db 0xc541c680ed0075 0x72444f403b818e) (w 0xc6c19085d28c57 0x176c18e86508d03 0x17f431d46818d02 0x18d419485ce8d0b)) (q (w 0x1a0434285fd0b9f 0xcf418a803b0c56 0x2e43cf403b818e 0xe34126888c818f) (w 0x5c219ec3910f5e 0x1a1612683d7086e 0x1a3610a82170591 0x173e34085cf0c75))))))) (q (q (q (q (q (q (w 0x188e2e6831d0c45 0x17e234bc09b061d 0x82201dc2010076 0x17d405a8591033a) (w 0xb22fac1cb062a 0x164406d870104aa 0xc54303819d033e 0x6742c840db8396)) (q (w 0x5ec04f80db016a 0xc542fa8209041a 0xec0e581ff0402 0x5ec127802c81b7) (w 0x27c1c8820d0e62 0xc5406d85f90396 0x1b3201dc03b0402 0xa6206dc2130f92))) (q (q (w 0x19b20ffc2270d0a 0x40a113c21304c6 0x87c320425581ce 0x1c5407d45918602) (w 0x130436540fb84aa 0x1bac01b816084ab 0x1c240c484b104b2 0x10b42058693108e)) (q (w 0xa2410e86a70982 0x13041bb8255050e 0xcb42844037853e 0x60210ec38f0313) (w 0x212ac773070e 0x26c26a400185e6 0xa1e25c878484b3 0x1d0a025c2b70095)))) (q (q (q (w 0x12e429942b7896e 0x102e22e880885e7 0x139a26ac0b30ad1 0x92c41d44e78906) (w 0x17d612586b68a67 0x1cba271c4c109c5 0x116c3fe466d842e 0x159e22d85668d0b)) (q (w 0x6e234ec4830ff5 0x12e428941b988c6 0x1a9e17387968a27 0x1e8a34fc4bd0d3d) (w 0x12dc3df46b78006 0x1b2e25c87f28d73 0x11a22cec4c10b39 0x117c4014469897a))) (q (q (w 0x138e1bb84e28d9f 0x10fa1f0c4bd07c1 0xddc2ce443f88be 0x167603a874886ef) (w 0x87c150805b0511 0x6441146d386ea 0x1ba60be87a08dcf 0x3ca37bc1cd0419)) (q (w 0x1c0fc80a301be 0x28e4508208800f 0x1d32079c3950745 0xa842e146ff8006) (w 0xa842f147018c62 0x1e5420547098b5a 0x1c763ca83908e2b 0x2821d2c21f0749))))) (q (q (q (q (w 0x1cbe1068723838a 0xa160c982850251 0x1cf600c81930361 0x83e25784ad041d) (w 0x137a3a1c0df1109 0x14fa3a6c45d023e 0xfc41cd453f895e 0xecc26783da87e3)) (q (w 0x1d661a887e48e9f 0x1d7e32d83bd0ccd 0x223b5c069004d 0x18c0804775807a) (w 0x1e0e1a882b68ef7 0xfe41fb80470295 0x13860dd84e087f3 0x7ec3c2c1c50411))) (q (q (w 0x80610085f88f2f 0xa1c2b7870307c1 0x15be24484b487c3 0x5b23cfc1c5119d) (w 0x11607f8101008a 0x47637c811d0011 0x11c38d81ad02e9 0x1c6a0b6c78b0fa2)) (q (w 0x1d43e880470e16 0x1d405086030f16 0x15c02241ad8402 0x5ec2d980750142) (w 0x180a022c2010e5e 0x1e2c0d6804502da 0xa7c0bd85b300ea 0x80439780a10556)))) (q (q (q (w 0x5ac0634045853a 0x2208dc6030236 0x15c08e416d818e 0x1cbc08d80a0823b) (w 0x67c23d411b8402 0x8241eb834f035b 0x1ccc17381c501da 0x17f407f80b50086)) (q (w 0x2840808391071e 0x46c034829d084a 0x140433a40ed8402 0x192c08882450a7e) (w 0x29431a852903fe 0x1c6c358873302ea 0x1e2c3e8821b008e 0x16e41518627118a))) (q (q (w 0xc034817b01da 0x1cbc050803b0236 0x116022829d0402 0x3b62dc82a30c4d) (w 0x40407f81af0ec1 0x11410080a100d2 0x2640e281b0808b 0x5ac00480b9110a)) (q (w 0x114050860300de 0x6d2022c72f0402 0x46e22e847b032a 0xada0ffc46111b5) (w 0x23042b8452983da 0x5a40a386028a7f 0x1663aa84b300b2 0x6be08081af05f5)))))) (q (q (q (q (q (w 0x1a40b588130361 0x15c402c81ae8ae3 0x74410481fb0326 0x28421282010e5e) (w 0x6be04c81b080b3 0xec256853f085d 0x746022872f02ee 0x16605081c500b1)) (q (w 0xbf20ebc1d70771 0x11ea29fc00304be 0x14841044571913a 0x164397857107ae) (w 0x28410084250e46 0x82412881ac8a43 0x16405085210c56 0x822290c6470e46))) (q (q (w 0x1a408045fd8326 0x71408e46038402 0x80402c80a10c06 0x44422083a2823b) (w 0x15b429d82ff0cde 0xec257811d014a 0x47c320852103a2 0x190201dc0a10402)) (q (w 0x148401d81d1877a 0xee0508201023e 0x12b401d81d1085d 0x47c290804502ee) (w 0x18cc05082010e5e 0xee050811d0182 0x6ca022c44f0c79 0x16408ec1c50bfa)))) (q (q (q (w 0xd3201dc0a10076 0x102c3c588990596 0xe6c267874f03ae 0x6cc35880b5032a) (w 0x714023804303fe 0xc034850502ea 0x1be202cc11f08c2 0x5ec0be8059038a)) (q (w 0x191202cc11f08c2 0xec100872f02fa 0xca41ac81388077 0x7461b2878e8143) (w 0x15cc2498759085d 0x1a1c2c185890e06 0x806227866483ff 0x218a165c3950fdd))) (q (q (w 0xa1a220c4af095a 0xa2203c2f3080e 0x12b43eb40298966 0x640db44cf895e) (w 0x92c23f45218036 0x165415b424b849a 0x12cc44b453b896e 0x180e24287128bfb)) (q (w 0xe42315c87b0011 0xe440074675866a 0x3fc3db88ae8d63 0x1c2e0b881730202) (w 0x180631481190c01 0x1902389c3cd1089 0x80c2ff4723872a 0x1ddc0d2472f8076))))) (q (q (q (q (w 0x80c1ca81190abe 0xb6c2ad455f830e 0x8fc09783cb04d2 0xe9c1f3844b088e) (w 0x4fc2af815f0746 0x158c34d86eb072a 0x69428380d10a16 0x3461018119030e)) (q (w 0x5ba097c1cd0de1 0x1f7a0d2c111026a 0x34432c42698f36 0x197c0e288450c1a) (w 0x6ec1cd84250c3e 0x19042af860481a3 0x71442286430c2a 0xb6e2fc81bb0736))) (q (q (w 0xe8e08481070b55 0xb6e200817d05b5 0x15421d3c03b11c9 0xb6c10543cb8966) (w 0x121424184b30efe 0x81424d843a85b7 0xca425f837e840b 0x175408c83a687cf)) (q (w 0x152c1f385cb0b92 0x12fc27685a70a1e 0x3c2fc872f01a2 0xe9a068c1bb06f6) (w 0x4fc08c815f0ce2 0x181c30b864d0c96 0x34439085fb0e5e 0xa740e288450396)))) (q (q (q (w 0x10ec21c817702fa 0x81416d83510932 0x1214259812f0376 0x34637884830736) (w 0x19620afc4f909d9 0x1682102c60d0232 0xcf423f42db8076 0xf9e259834908fa)) (q (w 0x1fe127807f0059 0x182421cc1190ca9 0x13da21dc1630d5e 0x82a24bc38d092e) (w 0x9141c8449b82f6 0x1c411444f7918a 0xd4c27742298a12 0x13e6227869e86a7))) (q (q (w 0x38c23ac47501f9 0xa9615288288aa3 0x1fd21a9c35706a5 0x37c38743578242) (w 0x157e03180fe81bf 0x75a209c26f0825 0x3843d244fd89fa 0x15460fa85508ac7)) (q (w 0x1042124c3cd0491 0x223c276441189d2 0x168615e839089d3 0x17261c68361070d) (w 0x18d415583591085 0x233a306c4b9001e 0xabc3e44635839a 0x34c00a82dc8cb3)))))))) (q (q (q (q (q (q (q (w 0x560cb819d01ae 0xe3216ec03b0d11 0x3da338c6bd067e 0xec38f42eb85d6) (w 0xe3c1a083868e3f 0x61c16d472f871a 0x1d562e787c08e67 0x20123b0c1cd0411)) (q (w 0x9ec10c4777853a 0xe3c21ec43d0e72 0x44c0c247399002 0x61609b813d022e) (w 0xe3c1c883650f29 0xaec39c86be8eff 0x1e6e0bb87a08e73 0x1e8e07f87b701d1))) (q (q (w 0xe3a3d3c1770415 0xb9c21e47bb858e 0x1efe09f81d2887b 0x128e0cd81970945) (w 0x6ce0c981970365 0x3d43bf87950b91 0xb043ca838c8f97 0xb1437242c1871e)) (q (w 0xd843b9877e8faf 0x1f9616286ba8fbf 0x560c980150361 0x7241e6817d0fd9) (w 0xa8431747f188ba 0x1fce1c083830636 0x1fd634980cf0701 0x5d20eec07303b9)))) (q (q (q (w 0xc6c2e047fb80e6 0x21ba3f9c7f30702 0x21ba384c5f10e12 0x1c241ac86670e02) (w 0xa7c2df47018fe6 0x110213ac2750b66 0x191a0d1c3590346 0xa8431244418636)) (q (w 0x13ea384c3850b67 0x87c2c244fb8232 0xa7c34a47f38232 0x236046818a8ffb) (w 0x62e08c857700f1 0x5522bbc3cd08fd 0x556247849304da 0xe92136c4c50cbd))) (q (q (w 0x100c36543a58232 0x1b2e08c80f2898b 0x1972369c6d30b61 0x1872401c61d027e) (w 0x18342da445188a2 0x16d631c85e50c7a 0x18362e683290c5d 0x16aa404c3290c3d)) (q (w 0x183415085c10652 0x16b2405c3810706 0xe8e1d185c50216 0x1fd22d6c6931015) (w 0x20242e5469386f6 0x19941ac85ee8feb 0x183414f86789013 0x18361bd83810706))))) (q (q (q (q (w 0x178a3aac0cf0ea9 0x17422f1c5cd020e 0x17ba406c5b70216 0xddc40ac5d9020e) (w 0x11424943778bc6 0x11aa022c63d0c76 0x168c33d8597084e 0x18ee20b83f8884f)) (q (w 0x1c262db82b90e11 0x199208dc1c90235 0x20bc3fb481f8d72 0xb323fbc23110fe) (w 0x1a1a166c0a50436 0x170434c85bf081e 0x208611883108d33 0xef43adc6890eb5))) (q (q (w 0x152c213837e9047 0x14ec2f844278b4e 0x20b60cf886a9053 0xf141a985110385) (w 0x109c2c0846b0786 0x176c22786b90d12 0x10b20e1c5dd0bb2 0xf34280426584ca)) (q (w 0xf0e1de857a86a7 0x1a5434c82ab1011 0x109e34485810f82 0xdec213831b0b69) (w 0xdec3aa442788ce 0x148407485528a03 0xfa42fe45118006 0xd3412582450ef2)))) (q (q (q (w 0x92408d82e90182 0x46e2308353079a 0x9161bd88190eaa 0x1f3c18882e30139) (w 0x3040da85ad0462 0x233c06783a3048a 0xdec40c811b08c2 0x10442ae8034813b)) (q (w 0x7040f7848f09a2 0x28410787030cf6 0x133c22785470a92 0x18842f0861f0fea) (w 0x46c04e803b0b96 0xf7446783a3019e 0x20641ce842506f6 0x185201ac8190912))) (q (q (w 0xc54349809d8076 0x233c0ca83a30816 0x28601a81570fda 0x6dc09480570a21) (w 0x274280411b8182 0x28446783a30236 0x1402050c03502ae 0x10041fc411b8746)) (q (w 0x133c2a38703091e 0x178430f8359089e 0x46c01d85cb0c42 0x118c22e88cf0746) (w 0xe640ab80a10966 0x140c0464195806a 0x167c2758447088a 0x83c2a281c103de)))))) (q (q (q (q (q (w 0xd6422784cf0272 0x18642f0861f072a 0xec2e586210c36 0x173c46783a30236) (w 0x654050846308ba 0xd61bd81a1006a 0x2362ec831d0c71 0x52a050c0e10e09)) (q (w 0x55c40d411b8e8e 0x2201ac0350273 0x48c37c414b8a42 0x17443a41958012) (w 0x6de05e8568836b 0x1d0c0db85630011 0x6d445141c1806a 0x12d410b80090846))) (q (q (w 0x3041e883a9069a 0xa143f6847d08f6 0x46c0c981b3033e 0x6dc435820d02fe) (w 0x20a42f941ef80ae 0x173c0e187c1020e 0x30404e837b019e 0x7ac0bf81b3050a)) (q (w 0x6dc0d08209041a 0xdec01a81c103de 0xddc3e041a182ae 0x33c17e809d0387) (w 0x2e4004805d036a 0x4a40bf81930362 0x1184104820d0b9e 0x7040d0846308ba)))) (q (q (q (w 0xdec0ab8035036e 0x2d400a8208806b 0xf402b80088343 0x220dac0fd0202) (w 0x6d42308129035e 0x40401e81a109aa 0x55c01a80b501fa 0x1dc43e8008806b)) (q (w 0xf40744129807a 0x3f40948100835f 0x71401a41298182 0x6d60358102806b) (w 0x75203fc01100fd 0xec0e941b78076 0x74e01d86ae8383 0xa203cc37900f1))) (q (q (w 0x6c39e4029832e 0x75625c82a48037 0xf0a0f7c4830c75 0x12143b7420f897a) (w 0x9260cb8284848b 0x52125c4590e25 0x80c27d4015832e 0x76601d81d8850b)) (q (w 0x13a2152c03b0875 0xde43f942e38076 0x8a610a822885fb 0x1c02188c4bb0f81) (w 0x12dc132434d86ea 0xd4e01d84c284cb 0x15aa1bac03b0f7d 0x80c17e43778972))))) (q (q (q (q (w 0x62e101818a85fb 0xd41bcc1c5098d 0x18a41118686806b 0x1bc401a42238c5a) (w 0x16c408585ca806b 0xd60e2803486f7 0x16dc323820f0c89 0x15c0a543a98c82)) (q (w 0x3f4080803d08c6 0x22cc248414b8182 0x19ec381835b08d6 0x7b42d187db0a76) (w 0x16f21adc44f0076 0xf0e09f880302f2 0x6520d0c1c70341 0x18fa0cac46100ae))) (q (q (w 0x20041a743f9806a 0x1ec416484118722 0x27604e853a8877 0x184a222c1c50271) (w 0xc842e844c38bbe 0x40403e820c898f 0x1f605a81c70df6 0x12c42b982650c89)) (q (w 0x192432386150076 0x104414e821905b2 0xde43d888cf0506 0x8340bb844500fa) (w 0xb2132c1c507f2 0x1bec080801100fa 0x1da03ec0b501b6 0xb441104445807a)))) (q (q (q (w 0xcc11f826f0c4a 0x11ac24882ff0602 0x16042c9853d0012 0xd3c34485a305b2) (w 0xd4430a838d0076 0x113c05280b9013a 0x9240d84033898e 0xcc324409d8326)) (q (w 0x191c0f5809d0506 0x2f400d81008067 0x18cc0ab80328037 0x233c14184110576) (w 0xde43c2801b00fa 0x6e0e283f904ca 0xce3ad86b90ebd 0x1f61b082eb0719))) (q (q (w 0x1af204ec7c90721 0x1ada05cc38d0682 0x2438a8387009a 0x117423e833f0e4e) (w 0x48c1fc80570392 0x67c23d81b307a2 0x21ac40d81930fda 0x6c22e81570392)) (q (w 0x67c3f8847a809b 0x15e0e4845d0326 0x724435820d009a 0x111407e401b8036) (w 0x1e5c00d404d8202 0x2f615180788037 0x192a019c033103d 0x48e329864f09f2))))))) (q (q (q (q (q (q (w 0x6c6309831b0c2d 0x6ce31b83210ba9 0x8862e285290bb9 0x18f42f281ed0089) (w 0xe2c1a882210642 0x15b42c9842f053a 0xc5401d83bd0d12 0x16c40d185e08443)) (q (w 0xec310861d0c2e 0x48c1d184268347 0x173c0bd86470346 0x5605a80148247) (w 0x5ec02c81a10245 0x17e41bc879f0f42 0x13dc20840b58036 0x11a4044829d0446))) (q (q (w 0x48e2c0856d077a 0x8841c687830cc9 0xef40ff41a1862a 0x187430c85df089e) (w 0x68e01d86130c42 0x1a2434f8123081d 0x7ac0d1817b0c8a 0x1640e2820902ee)) (q (w 0xde405a801b0bf2 0x17ac1ad86188247 0x164091865b0cae 0x48e1bc801b0bf2) (w 0xd440d085df0089 0x6cc2ca8315071a 0x5dc05a81a30246 0x1640e2820903d6)))) (q (q (q (w 0x191c00d83790bf2 0x1160e2820903f2 0x71c104817b0029 0x1e84022801b0bf2) (w 0x11637485f8802b 0x10a200ac01b002a 0x15cc0f582f30eb2 0x160c2c4820b0e06)) (q (w 0x100c35a847102ee 0x52c00a401b877a 0x195c0bc85ba802b 0x2d6231856e80b3) (w 0x124413382e10db5 0x52091c1ed1162 0x70200ac797038a 0x5ba0a5c1eb026a))) (q (q (w 0xc6c327414f829e 0x187a0d0c6630c72 0x147c25341a38362 0xd9c0fe838f0416) (w 0x71603485248363 0x21b20e3c05f0a7d 0x120c1ff405f80be 0x886123859883ff)) (q (w 0x1562111c28d04c1 0x8fe3d980031026 0x91e11f80c30201 0x91c124c0050f55) (w 0x30e11f80c308c6 0x8fe3be82d30b1d 0x6e2123c0010c65 0x244428099118e))))) (q (q (q (q (w 0x26612380c10186 0x30404c806b0201 0x26c4424099848e 0x118c06085990442) (w 0x26606180990f66 0x1afa0dcc38f001d 0x122110c4cb0f2a 0x79c0c181eb0d92)) (q (w 0x21b2024c4ab03d2 0x46c1fd41e780d6 0x47c1d680b503d3 0xc4c00480c70756) (w 0xf43c486e504f6 0x404199878f04b2 0x30c007839101fa 0x26423082470182))) (q (q (w 0x26c3ba40b58372 0x99607e8101018f 0x99e3c782790ae9 0x1a0c143426f871a) (w 0x47c0b642d3895e 0x3f40808129007a 0x30c007832d070e 0x26423080c1016a)) (q (w 0xc3c0618264816b 0x30404c8461016a 0x6ec1a94099848e 0x96c3c740b5814a) (w 0x30e22f88588183 0x1da2094c68b06a5 0x2fc2b4416d8956 0x99604c860484b7)))) (q (q (q (w 0x92411b87870049 0xc140264025817e 0x5f4018802511c6 0x9ec04c878d106a) (w 0x124c0f5820b0f1e 0xc5423785830e06 0xd4419b85d1037e 0x191c372831f0c92)) (q (w 0x3c0dc84ab04ca 0x19142018642804b 0x1c0c24780250063 0x11bc1d5858305aa) (w 0x12ac18f839b0912 0x6fc1a8832d062a 0x192419b85d10c8e 0x6e4132800f0dca))) (q (q (w 0x2fc07e4025896a 0x124c0f6861485b3 0xc7c23785830e06 0x12ac25a8025090e) (w 0x191c0df8351062a 0x1b9432483370ba2 0x3c3c783650bce 0x190a012c1b904ca)) (q (w 0xfdc32086450036 0x12cc3e1845f0ace 0x1e3c324827b004a 0x191c3c481bf0dca) (w 0xcdc0dc85d104ca 0x6e00784ab062a 0x3f2012c0b70ef5 0x6c1c841b984b2)))))) (q (q (q (q (w 0xc842e6401b801e 0x6e00d87b284cb 0x1224170c3ab0011 0x1f84181806b096a) (w 0xe3c3c4872b052e 0x6c00783911002 0xbac443800e85d7 0xbce05f830c85d7)) (q (w 0x9ec0f443138466 0xe641818833071e 0x1e3c36f878b0526 0x1ac4007801b0182) (w 0x2ec11f401b85d6 0x6c12341e9801e 0x2411682f28037 0x1ecc199821505aa))) (q (q (w 0xccc1c84215801e 0x4319801b001e 0x14e02980848037 0x91a042c2331081) (w 0x3c00d8391066a 0x1c3407384888037 0x243f386e50d82 0x86417286b30176)) (q (w 0x3c1c487b304d2 0x1e82116c01b04ee 0x1f9c1cd8845086e 0x1ecc10c82e50132) (w 0x6c13b800f0712 0x144c30a423f845a 0x19143d280dd01ce 0xd44321823f0592)))) (q (q (q (w 0x22dc2f386e50c92 0xb9435980bb0012 0xe243d982690432 0x17e400d8277001e) (w 0x1ecc116c533045a 0x1fc06a423f8036 0x35600d800f0d8a 0x9a6080801d0619)) (q (w 0xfc02442eb817e 0xbac00480e701fe 0xb943ab86150756 0x864324831f0bce) (w 0x26430286e5116e 0x9dc007838906a2 0xe5425986470036 0x8fc22f86410c86))) (w 0x498f66 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,778327),(3,10537296016),(5,12550848575),(6,1012735900909727103666564030482),(7,1835103),(10,136351723815006),(11,13893197963),(13,1704031),(18,118209245290641),(19,10537255051),(20,1139546511518810297),(21,1053969871657287846),(23,1121528813870252208),(24,131957099831405),(25,41875712499087292425256904553784655928),(26,824229107063308335),(27,20771479608897131142595451676482985998),(29,516155),(34,1974318),(36,9150639024382603231327),(37,1121528814205788361),(38,927837190817448070),(41,62871669594184056575180936),(43,1121528811051475121),(44,8855473062466562695215),(47,1058460275534078091),(60,12322888959833724805134),(61,138553297805468),(62,1013427026764472460),(63,14026924169),(66,1108004270019043463),(68,111225898279992691517685777),(69,103365838463119),(70,8855401009271242760281),(72,8486511180284925698087),(76,1499231),(78,123709018439833),(79,11745304711),(80,13892821131),(81,139105000063164),(87,13872496542762679066649),(90,1396217599444344887),(92,132506252443801),(94,100949475365900790123339790),(96,8670983143871089336523),(97,139103993389271),(99,116008879775878),(102,139104328573103),(103,138553498763357),(104,139105067213032),(106,118207768854623),(109,132506252288153),(111,10537345171),(117,11208343687),(118,8265069165717538734161),(120,120956816408716),(121,1612347497450889254),(122,123708816728209),(125,102814404690054),(134,1126002723193700506),(135,27112341544),(141,12483674283),(142,16510279846),(145,4237634337858303416973382730701617024825884701),(147,313095504809186275352397138723650315337863),(148,1697889498870243350),(151,2072825),(153,137451504222362),(156,131953744543791),(160,137451504222342),(165,1414234198319259698),(167,1053944579198673062),(170,63140926257732844179407098236942032968),(173,9150666050929376960608),(175,38689094494803559316799526),(182,309521584107519482298668646456),(194,2176963526717933445159),(196,1013429227600093391),(197,2089320948200596116642836349575182),(198,1013431426153570446),(202,127005942538378),(208,9150666047630171045977),(209,9150593984536695742522),(210,96768767647783),(214,1121531562716274872),(215,837755303000948879),(216,1139548160383525021),(217,8486466127797655748697),(218,113809789468811),(219,1414163272303001626),(220,14832787606),(224,1414163272303001642),(225,39881018436209064592208930336062242878),(226,12550791307),(227,8671005660219421368459),(232,1013431426757615773),(233,11142315338119512449038),(234,13577366650333038387277),(235,74357461319992925412966534),(236,4722789853673566847002),(238,1040445325188653191),(243,129206576603275),(244,9076766471998128939103),(247,9335137998015013798062),(248,137451504345258),(255,1139539913509257386),(256,1135039055613829232),(258,9150620988537844391975),(263,111225640025575111036100625),(264,15101190289),(266,927852033955938399),(270,1013430877001801935),(272,616566986015756824574745510095),(273,941364485930737802),(275,1053956125748215946),(276,123708951306375),(277,1040449725651321031),(278,74357571977939919490891871),(287,1108014166026338399),(290,76473192009122789901680778),(291,1753183),(292,1108003715900629127),(293,9187564043226314096814),(298,1013426478418108590),(299,91277847263391892178780174),(300,14832787611),(301,14429593735),(306,7600743172038122463310),(307,76473782476093027077775569),(308,972895731106103431),(309,12322848430735546228806),(310,9150639005139001606187),(311,9335178524913699578065),(314,1080977169931051089),(321,138553566240924),(322,38689426680315922522431502),(323,13577366650333239574576),(330,102814740267142),(338,747786514375139103323181146126),(339,6420169582762187407393),(342,9150287705671201398812),(344,132505379938511),(345,116562259992721),(347,1711436585998450748),(348,136349643186265),(352,136904298954897),(357,13208413754460539248710),(358,1108003711403745303),(359,37783396502006285545832488),(361,2535581007247608215315230474190886),(364,14429667463),(365,4722789854223926706202),(366,227057741840443),(368,118210050474118),(369,4722789854223926640666),(373,118761685926023),(376,73752592532275843088703636),(378,6789090952341408055430),(379,1035927981665935530),(381,1053944579131490446),(382,38689574294818503111663663),(392,37782510954696409776373792),(393,972895731106570375),(399,16912425077),(402,10335936647),(408,69519950030899164897984651),(412,136903762043084),(414,134705812611288),(417,136903761952921),(419,127007553347719),(421,16711549081),(422,58491143595836943550005854831098126368),(425,1396148323836420118),(426,136355549880545),(427,9076838540037728886919),(430,139104932864207),(438,1008927826257715356),(439,138553499295900),(440,106389641527148872540094481),(442,11585037196439035723823),(443,37783101309054662612598832),(445,6862873421734660751393),(451,123709286916241),(465,702645114417979425),(466,108202698242195238399959087),(467,1396148323836420134),(468,111230326070596808081154095),(469,14429937811),(470,15235342503),(471,846779546699382938),(480,9799082127),(481,594281947880267333963476230187),(483,16174743697),(485,1130522268155568263),(487,9298244509318174744777),(489,12214329391),(495,12215238719),(496,37783396483988587360682032),(498,96768768532615),(499,1130540410768654489),(501,138548934877277),(504,16846184619),(515,37783101309053563100954672),(517,136905573990583),(518,4612194985114302218280),(519,1134986279055695888),(520,9150598488137800417432),(521,37480722275694266527842348),(522,936862532081139847),(526,1139548160853246157),(528,9298244509318241714379),(540,8634112112688173015079),(541,614090803336724210853124178064),(542,1085489020795486384),(543,69823804979453883109982342),(544,136345952133207),(548,1126029114626760843),(552,8855274904080005603375),(553,8633913992245169733770),(555,1121531561642729656),(564,15200662114420969373776),(570,137451571470490),(587,1130538211745661084),(589,12617900177),(590,1135030815652741276),(592,1139548160517677269),(593,139105000063161),(600,233105055793214),(609,9150548933144977547322),(610,37783212016547851070570576),(612,1062978720112394410),(613,8671005660219488985293),(614,222652312666118),(617,13892788359),(618,10268844167),(619,75264709168105197135397064),(620,3547451),(621,20106865613482366968483541180318138385),(622,2454451367624186462040841685164049),(623,9187586568372216447160),(624,499769),(625,12987016787981905813536),(626,9076640353613826449550),(627,139104396075228),(630,237503102304318),(631,222656742391880),(632,16980558011),(633,9335178535360469491900),(634,1112518315744649355),(638,74357461319992925412966543),(639,609136020532996766752719880392),(642,129204361674891),(644,123709286916303),(647,3547447),(650,1139548161054572731),(653,1126029114626662539),(654,11585325446056640962586),(655,130307833077937),(657,963870386017198219),(659,1058448728514674830),(661,224306009833544),(662,1896072624640639014),(663,14429569159),(664,118207299043466),(665,135254360334537),(666,3481935),(667,3514703),(668,37783101309060161110409278),(669,4612231005665520762940),(670,3449175),(671,8671005660219421343883),(672,3514711),(673,7896026202252887867535),(677,3514721),(678,128654538793115),(680,16778748061),(682,3449191),(683,102814606057614),(684,13892763783),(685,198467486580808),(687,11745312913),(688,3416427),(689,10537279627),(690,10335928343),(695,138554975797434),(696,136905708339384),(697,3481969),(699,9187586566722344911032),(700,138555109933185),(702,3449203),(703,120958829699220),(706,38689574294822350798438438),(707,1040449725315760270),(709,12550561934),(712,103371643502711450154688534),(715,38690238436163497690366014),(716,74357424376962983069401222),(718,1053956125547159690),(719,3383667),(720,123709555335313),(721,230906032537662),(722,1053956675907190982),(723,235304079048766),(724,13355827335),(729,113256207884305),(739,851282594557477002),(740,1013428677441200273),(743,1117015867252736089),(753,7600761203479598972961),(762,1139543211440201929),(763,136349643120727),(768,8486430115490425069607),(769,139100771729562),(774,58491062446391488167112047417361137696),(785,7896134288640320413774),(789,8523368657784717525126),(794,2039965),(812,1013429227197423769),(820,136355549880529),(821,14832836817),(822,123708951339206),(823,3383655),(824,136905372737756),(825,2941231),(826,136904298914000),(827,9150621011629736509529),(828,9150666047626010296409),(830,2535600816102068336287974356025400),(831,316949224343254281945193316400),(832,1117015863091470423),(834,75264118786712700272099528),(836,227057741840446),(838,1080981022584717456),(839,38689094494807957900247062),(840,38690090862203211029659704),(842,38689205319405182097276960),(843,9076770979992514510995),(845,3481959),(846,1139543212648243404),(848,9076770979996071747719),(849,119311240405195),(850,17833390031440734813569030),(851,995414828620832910),(852,91277699689437103546294314),(853,10268819591),(854,2176927493522398003206),(857,9076793497994342834326),(859,7674746338161263214731),(860,4612231005665252327480),(861,123709018415257),(862,132506252443860),(863,132506252411087),(864,16779108567),(865,14429667481),(866,14429659278),(867,13892968602),(869,13208350699117684908079),(870,132506252411081),(871,1040450275608510671),(872,3449143),(873,6774785364839402055363476773617711),(874,3416379),(875,11476877451),(876,10537361542),(878,139103322177743),(879,1040449725382910154),(880,9335092956520846581959),(881,139103322103961),(882,139103322218696),(883,1108003719927160967),(884,1974447),(885,3481903),(886,8264798949191549976654),(887,113809252540550),(889,113813011087535),(890,3383607),(891,2039984),(894,3547439),(895,102265051635847),(897,3416445),(899,13893066891),(900,7140022261010161706786314215211040),(901,11812593806),(902,11745312907),(903,10336018579),(904,12550611091),(907,12550627462),(908,1062978718233223343),(909,113811198787734),(910,136904298856652),(911,1414163272303042586),(912,1139543211977187537),(913,15435915363),(914,1121531563521802297),(915,136904298651801),(916,123708951339183),(918,120956816359563),(919,123709823328401),(920,118759605084296),(921,4722789854223926747162),(922,1540249),(923,1053965465020031072),(924,132506252337328),(925,138554573168849),(927,1040445877024571527),(928,499761),(930,1135039612953886896),(932,8634008580482332213386),(933,1053956125546889354),(934,75264635363083714307678375),(935,9150693078025170075814),(936,126447528566823),(937,126456051392551),(939,309520072286103623964014600221),(941,38690090808160015501213752),(942,14429692051),(944,2039996),(945,118207634555014),(946,14429642890),(947,137451504345242),(949,11745337483),(950,8633913992245169840270),(951,75566497644411818020651146),(952,131954013225104),(953,132506252378321),(955,1121528814205984849),(957,11745280145),(959,136904298856605),(960,9187586566722344992934),(964,121510599155912),(965,114363102478511),(966,9150670557827942711496),(967,123709622509772),(968,123709555335325),(969,10268893322),(970,136904298930380),(971,2072759),(972,123709488234700),(973,49),(974,136905708339416),(976,176),(977,102265051529354),(978,10335953035),(979,1540145),(980,1108003719121911954),(982,16510541959),(983,15101264077),(984,1117016417008984216),(985,14362984543),(986,10403078286),(987,1204366),(988,15101296841),(989,132506252443793),(990,123709823754385),(992,38689205319407381657403424),(993,16577749207),(994,9187586557925178097814),(995,138554371817693),(996,123709622419609),(997,136904298438801),(998,8670987647470515396778),(1000,114363102093451),(1001,9335178530411660304589),(1002,13892763793),(1003,1139534415615631505),(1004,16980050077),(1005,228707009282110),(1006,316949223531480426020239458329),(1007,1121528813467705501),(1009,466993),(1010,123708548259985),(1011,74357424381469331744735432),(1012,9113587888804125139090),(1013,75264635363109005894017224),(1015,13208413754460270772294),(1019,74962477695182193261469903),(1020,1121530463808970968),(1021,932341341542989959),(1022,316946805790553200696800821280),(1023,9224435015574619799756),(1024,15101239504),(1026,1121528814205984976),(1027,1228939),(1029,58491062362195244701993486051009331232),(1030,83572548182049),(1031,16779256039),(1032,16779256023),(1034,8855139800492855271457),(1035,1163287),(1037,131953744789648),(1038,221207),(1040,9076838534540707881110),(1041,316949224232528776009641082936),(1042,1108004270019068057),(1043,1139544861982818461),(1045,14228807831),(1046,16712114359),(1047,127008090284233),(1048,1253437),(1049,16510705851),(1050,16174776465),(1051,132506990485703),(1052,132506252443863),(1054,1139543212648308937),(1055,76171551088751611135893706),(1057,38689205319407381120532512),(1058,9076843046387410452654),(1060,136905372786904),(1061,1121531563320475849),(1063,16711647385),(1064,1121531562716496025),(1065,1612416766616059942),(1066,139104932946151),(1067,139103322177736),(1068,16980558059),(1069,13892796561),(1070,13892722715),(1072,8486479672687237652682),(1074,2072729),(1075,1612398074985767010),(1076,100067236438159),(1077,16711647415),(1080,9187564043225576104141),(1081,1058460275534569670),(1083,13893157003),(1084,900817241850847366),(1087,74962477695182193261486278),(1088,114363102478481),(1089,16979828793),(1092,139104932864208),(1096,8892375600151817486536),(1097,12482699315),(1098,2213875031462281166870),(1100,1121520016837714127),(1101,2007228),(1103,136905708208312),(1107,9224435015573008933003),(1108,1013429227062796441),(1109,96218408689806),(1114,9224430485583491711115),(1115,123709890822301),(1116,100067437764751),(1117,132502896591014),(1118,8486322025257252274310),(1119,9187564045425740357849),(1121,12550643854),(1124,9113750042583590322314),(1126,1286297),(1127,1507485),(1128,74962293182699961126068424),(1131,1228815),(1132,15975159617400802197518),(1134,98416425255046),(1135,1013429227130282184),(1136,579425458483194356600140841094),(1137,74357461319984127709397126)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521673,get4 s2521673 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521673 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c1c481b90619 0xcc438642f38036 0x1742181c09900d2 0xc0c05b85f909b6) (w 0xbcc05280bb042a 0xb1412186450b6e 0x117c32080490586 0x190c3d98647047e)) (q (w 0x6c00780990c0a 0x12422d822c8093 0x3a024c7b30036 0x3a10ac7b31072) (w 0x1d04143422d871a 0x162438185730922 0x8b418a846f0b06 0x6c14e84ab037e))) (q (q (w 0x31a11fc0990c0a 0x209436280fd0492 0x1744063c337016e 0x1924018831f047e) (w 0x191432387b3001e 0xc63218049042a 0x19a41d988b90f41 0x26443f83050202)) (q (w 0xb34225423f8036 0x19bc2cf83530fde 0xef41ca84690dea 0x18540c3823f0c82) (w 0xe3418a8267090a 0x6c14e81bf0736 0x191c04c86050f66 0x190c02482150c8a)))) (q (q (q (w 0xe32018c00f0062 0xc42e88215866e 0xc602487b3001e 0xe3432283150cf9) (w 0xa7400781bf1072 0x26430287b30036 0x3a11fc6490c8e 0x1d943d94215842a)) (q (w 0x1744137823e84cf 0x12cc22f8641042a 0x1ecc00d800f0062 0xe32018c0490c86) (w 0x3c018823f866a 0x1222018c0490f66 0xa3c25a80ff052a 0x14240f482e50616))) (q (q (w 0x3c1c48085055e 0xe2436e80310036 0x126018801b001e 0x21600d8189001d) (w 0x1240078031071a 0xe32024c0010c66 0xad4157878f116e 0x3fa0c4c01b001e)) (q (w 0x187438b83ab0dde 0x199410083130eae 0x1b742f7835105ca 0x1e3c0c48395045a) (w 0x198c32e86570a12 0xaec15780990c16 0xf820c4c00f0036 0x62432d86550f36))))) (q (q (q (q (w 0x6c22f829d06a2 0x3fa100c085045a 0xb3604c807511c2 0xc0e00d829d09b9) (w 0xb3407f87b70529 0x103c26242cd80ea 0xc1600d829d0b86 0x5e418183e10c1d)) (q (w 0xa7404c8395060a 0x19fa181c3bd0036 0x19840df8179089e 0xef418186090b7a) (w 0x62415e80990402 0x17e417780d50ba2 0x12ac1728313059a 0x21411683510a12))) (q (q (w 0xc4024845f053a 0x11d2100c01b001e 0xb4c0f5826d0e2e 0x17043338179080e) (w 0x17e410082050cbe 0x14241728313059a 0x264042822d06a2 0x12cc00d82bd053a)) (q (w 0x12422f8189001e 0x1e3c36e40498062 0xc41578049010b 0x126123801b001e) (w 0xb9417686cf0fd5 0x14241c68189866a 0xc400d82bb056a 0xc60078049066a)))) (q (q (q (w 0x402024c1431179 0x91a100c7b7018a 0x7c1da40318062 0xd4c40e871e840b) (w 0xadc2cd850f09b2 0x19241a885e703da 0x1ffa123c0990c0a 0x1cec29984b30f86)) (q (w 0x6fc12388b70586 0x1ecc30286470c2a 0x9dc00780310132 0x6da123c5d10036) (w 0x141c07f86d501ba 0x99c16481a700ba 0x1a1435987f9014a 0x1c942f382e503da))) (q (q (w 0x61c19e88b70432 0x185422d879d0a66 0x12bc32487b30c0a 0x9dc00783890132) (w 0x14720d3c2470036 0xe4c07e87cd01ba 0x167c1a98447014a 0x16342c0850f09b2)) (q (w 0x8b418a832d08de 0x191c0df831f030e 0xc400d800f0956 0x18143d985d1034e) (w 0x1ecc11f86150132 0x3fa0d3c1a7001e 0x8fe27a81b78a36 0x1dcc17282eb0012)))))) (q (q (q (q (q (w 0x10040b683bd0c8a 0x117c3e186410ffe 0xe2413b83ab096a 0x121c00d800f06a2) (w 0x18140df87b30062 0x99c46b416d8132 0x52437e817902c2 0x19142db85f9026a)) (q (w 0x9e438c83fd0b1a 0x1a8c2378773070e 0x12ac18a832d0f1e 0x121c00d800f095e) (w 0x8b418f87b30062 0x191c0df831f02da 0x26432485d10c0a 0x20443d94099834e))) (q (q (w 0xc40d384870132 0x10c39d84c88133 0xa3c14580ff01d2 0x7a417286cf0616) (w 0xabc0188509116e 0x18cc25982b50576 0x3c1c480990002 0x1e3c1c6416d8036)) (q (w 0x3c04c82af02da 0x5b600086330036 0x2fc0d3c0710205 0x97c3b1810083d3) (w 0xb9441f8313051a 0xaec018838d0a12 0xabc3c7801b001e 0x12d43e1800f0036)))) (q (q (q (w 0x4319809902da 0x2405f855882db 0x5b438383ab045b 0x26600086330132) (w 0x1dcc41c82ef01a9 0x1eca06ac00f0036 0x20fa063c00f018e 0x1f0c10a87af04c2)) (q (w 0x3f401e80c70966 0x3c19b80310202 0x2643d980d5016e 0xc3412c8214818f) (w 0x2dc36280fd051e 0x3c04c801b066e 0x2660008633018e 0x120c007826f0035))) (q (q (w 0x99a063c0310132 0x1f0c12182f3047e 0x3c06384b50dca 0xc404c84830036) (w 0xabc04240318f66 0x3c01880990036 0x1a24000c0010c66 0x12f425b8664801f)) (q (w 0x12dc25c86628037 0x26613b88d08063 0x1912063c01b0ccd 0x82206ac625053e) (w 0xb141c8416d8322 0x18fc15c87c08323 0x84c1b642158002 0x191c25e8644847f))))) (q (q (q (q (w 0x191c25f863e848f 0x9b619986e484cf 0x16ba018c031018d 0x1f9a063c5bb0232) (w 0x135a137c2e505ce 0x9bc27f427985da 0x744417426f8fce 0x41c2428b916e)) (q (w 0xade0008380851b 0xdfa15cc0010705 0x418042c58002 0xb4e00082fe859b) (w 0x1f02144c0010511 0x41b842e58002 0xbbe00086b885d7 0x1f72179c0010d1d))) (q (q (w 0x434842ff8002 0xc0e00084ec8603 0x1f6a182c0010b45 0x42d343138002) (w 0xcc600084b0863f 0x762006c0010019 0x413541d98002 0xb7600082dc84d7)) (q (w 0x14e219ec0010d29 0x42c2434f8002 0xdb6000884286b7 0x14ea1b8c0010b2d) (w 0x416d43798002 0xdde000837685b7 0x57a188c0010621 0x4142415f8002)))) (q (q (q (w 0x62e000818a850b 0x202a171c00105c5 0x4306437f8002 0xe0e00087328703) (w 0xca01ac0010069 0x441140338002 0xe260008590870b 0x1d6a1c5c0010e11)) (q (w 0x40e143d18002 0x5600080148387 0x115a000c0010ff9 0x150416643e1839a) (w 0x190403c863287f3 0x18cc1d2860487fb 0x6412444078c82 0xedc10d82888493))) (q (q (w 0xad40c48508884f 0x10f621e83908313 0xc6c18f854b0589 0x121c45a4445897e) (w 0x4fc0ec444b81ce 0xc3422f823a88af 0x9c4111423b904a 0x3ee09080fa8447)) (q (w 0x1692230c1970949 0x201426544638dc2 0x12e02582b10432 0x17e2234c16f0bf1) (w 0x128435e446f82ea 0x11f61b1838e88f7 0xe3a20ec3630839 0x64442b4489870e))))))) (q (q (q (q (q (q (w 0x12463668856891f 0xa9430c82850bfd 0x124e0018748854b 0x9c61fb82710ffd) (w 0xfde217800f0ad9 0x1e82250c5350661 0xc9446144a582fe 0x22dc05c432581c6)) (q (w 0x65c0d644a781b6 0x12ae0078544835b 0x1b92257c2ab0571 0x1fea258c72f0fca) (w 0x6fc18044bf8242 0x131e0f88208898b 0x1532267c1f30ec1 0x128c0f88767082e))) (q (q (w 0x15340f144d1890a 0x9cc14941e383ca 0x5941e1845083cb 0xc64295416582c6) (w 0x10dc3344293862e 0xc5e259880f076a 0xf0e25d835906d9 0xc7a228c7b50d8d)) (q (w 0xde21fcc21f07f2 0x1bc29744db83da 0x13a615e888089bb 0x432275c4590aed) (w 0x762086c44b0292 0x6fc2e04149830e 0x106402541d98b56 0x106622f88208097)))) (q (q (q (w 0x112e07187670fb1 0x13b61af83870ee1 0xc12111c0410445 0xa7c1bb44f58a5a) (w 0x13de39b864a86ef 0x1892046c08d0c9d 0x13ee2a084f98712 0x3b613a80ed0c9d)) (q (w 0x832153c2a70bf5 0xa7c31144ff82f6 0x2c30a408d811a 0x1d422845018076) (w 0x117441684de88a3 0x15c10645038392 0x1b9202bc1c910d6 0xaec36e838f0bea))) (q (q (w 0x144618d82b68a0f 0x13ca289c4850a29 0xd9c1c744f38906 0x112e242844a8a2b) (w 0x12ba101c2030d51 0x84c04c44af8982 0x8ee05b823a8133 0x47200dc01b0065)) (q (w 0x12f41c2403388ba 0x62608000870b 0x6a086c4870219 0x16c03c401b88ce) (w 0x191c25b864888cf 0x563cb8015096f 0x19143cb84b90c91 0x1e5413e86b6897b))))) (q (q (q (q (w 0x1c9c244819504aa 0xcfc22e81ad04a2 0x724106819f0816 0x1d3440d801510d6) (w 0x117408e819f09be 0x47600a886b0392 0x5205ec4a10179 0xcc00a41958a06)) (q (w 0x12f401a863e8067 0xcc0ca811f0bf2 0x15c00a4033823a 0x13dc27a40158066) (w 0x88c26440338c96 0x15e18e85d0806b 0x12ac1c0411d851a 0x13a446f85a0823f))) (q (q (w 0x21420cac283057a 0x19ac44841c98686 0xb9c13c422385ce 0x2cc008810084ab) (w 0x1e643c785c884f3 0x88c42440f581ea 0x5e40c5427d879a 0x10dc1eb418b80b6)) (q (w 0xb2a126c391049a 0x87c3f742bd843e 0xb8a165c6410c8e 0x25c16b433f827e) (w 0xb2c39186428687 0x10431542cb8c66 0x117c35086df0532 0x102e0cd846087af)))) (q (q (q (w 0xcf2025c2170095 0x8c249445d8636 0x118603a8175117a 0xffe25987c307fd) (w 0xb8e16d818505c5 0x1afa244c3bb10cd 0xf561ea83d904a2 0x10521ecc54105a5)) (q (w 0x97c45344158032 0xc03680488927 0xe3c32c838c8093 0x50c3b181d680db) (w 0x50e1dc81750042 0x5ec031812b02e5 0x11e2250c005002a 0xbb61c6849d05da))) (q (q (w 0xbca23cc19901dd 0x58c0c282e309c2 0x61618186fd02c2 0x7ac0dd82e30351) (w 0x6140bb820b041a 0xe3a0c2c3030a1e 0xfcc18b42e3887a 0x12fc39f84b50536)) (q (w 0x1cc0ee82350242 0x7c00c852680e7 0xfce0df81a8862f 0x1d121e1c29f0785) (w 0x10d439d443d879a 0x1e2c1d681ff07f6 0xa3c1d841ff8de6 0xbe22c802f079a)))))) (q (q (q (q (q (w 0x1242157c2af10e5 0xeb6241841d0d3a 0xf5a1d8c4650969 0x1d821ebc2bb0462) (w 0x14cc164441d83ee 0xb6a13bc27708b6 0x702255c4b903da 0x220d2c3a7034a)) (q (w 0x96c2b184bd8eba 0x82c0be80cc8983 0x8bc00440cd83ee 0xece22c83b2845f) (w 0x107400a846509e1 0x13a62fb82cc89bf 0x812278c2eb0b6d 0x2403081010fd2))) (q (q (w 0x39411f83db108a 0x144c26887710896 0x1d9c021814d07da 0x5425181f10336) (w 0x137c24281f70412 0x1b92102c41d019a 0x3ac092422f845e 0x39411783b510d2)) (q (w 0x144c1f6820506aa 0x1d9c2518043029a 0x8240f884d10336 0x121400a841d09be) (w 0x7dc39a80cd03ee 0x12441368838819b 0x148c00c807683e3 0x81600a80fd01fe)))) (q (q (q (w 0x1bfc02680930189 0x1852117c015040a 0xed6321823f827e 0xed424281f7098d) (w 0x93424043b5826a 0x936104820d033e 0xed61da84cf096d 0xf6e22d827d04dd)) (q (w 0x8fe32183b5047d 0xed632584bb0cb5 0xfb610186730d95 0x5430384bb0c1d) (w 0x134622d87c48947 0x18820c9c19302d9 0xe9a26fc6170976 0x1bac36882030fc6))) (q (q (w 0x61c0e085190a2e 0x7ac251823f0232 0x6b2251c1f309be 0x128c1da8459079a) (w 0x1d842bc43b58af2 0x5430243b5876a 0xd1411186708947 0x734104819f0902)) (q (w 0x190c32083ed0776 0x541cd824b0946 0x1e841da817702ae 0xec211fc4b7047e) (w 0x118c11288370932 0x1b9409780150b4a 0x1c84312823f06c6 0x141c11f4225847e))))) (q (q (q (q (w 0x3343e4822e868b 0xb1c0d881f10922 0x3441a2838f057e 0x6c611f822502ae) (w 0xba42188827045d 0xe3c35e80cd0682 0x55c3dd81f10922 0x141c0d8823f044a)) (q (w 0x7dc0f141b1847e 0x10dc1054225890a 0xd06097826685d3 0x8fa0d8c23f0362) (w 0x7c411743418682 0x147c14085150e6a 0x3440ab819303c6 0xd04105817f0866))) (q (q (w 0x3420c9c23f0362 0x64c11f80a305d2 0xe4412886e48363 0x28e051823e83c7) (w 0xd0405181e301a1 0xe3c0c9823f0362 0x8fc0fd83410362 0x192425c86448147)) (q (w 0x22243eb82c081a3 0x28c09782468327 0x6c405180d08363 0xeec18a82ec8147) (w 0x15043ef8407059a 0x142c28686710d36 0x12b408c821f0356 0x2ac05184830966)))) (q (q (q (w 0x190431280150c66 0x185400a8605030e 0x21220d8c0a3090e 0x78e05183cd117e) (w 0x28c0d882bb0441 0x9bc1c641b183c6 0x6c419a86bf0d9a 0x120c06884b303c6)) (q (w 0x127c27641b18146 0x9c420d8795071a 0xe640ab888906ba 0x34405188550362) (w 0x203c0e6824c83c7 0x88423988be8443 0x28c0d881e3096a 0x78e25b81b18ba2))) (q (q (w 0x78e0f183ad0145 0x6c60f181b1048d 0x78e0bf82c705c5 0x81a110c3150721) (w 0x60401881fb0396 0xc40d884b102ae 0x1b9423d84908303 0x6c4241841701b6)) (q (w 0x28e25b80a30302 0xb4009819d01ad 0xe443988083049e 0x73c1a4884f0696) (w 0x862009c1b10146 0x18fa041c3e11096 0x4c09786490976 0x91a009c01304ce)))))))) (q (q (q (q (q (q (q (w 0x4c2fc820b02fa 0xc2051c1fb0ec2 0x4c2fc80a30dd2 0x17e40be80d08063) (w 0xc2009c0a30026 0x1d22009c0130dee 0x40407383170042 0x10ec03a86c70402)) (q (w 0x7cc10481cd0506 0x62a018c01502f6 0x4c18f40a38546 0x60600983f681a3) (w 0x18020c5c05b0b61 0x178a0d8c0c700b6 0x214c23f422f8c6a 0x91e009828c847f))) (q (q (w 0x11c2126c013056d 0x4c23542518026 0xa36009846c84cf 0x10a2151c0130859) (w 0x4c24a42b78026 0xb36009842a8583 0xb1215cc0130571 0x4c21742c58026)) (q (w 0xb9600982e485c7 0xbfa174c01305e5 0x4c00742ed8026 0xbce0098300801f) (w 0xc1217fc0130605 0x4c18943018026 0xc1600983308607 0xcf216ec01305b9)))) (q (q (q (w 0x4c1ad43138026 0x2260098088863f 0xdc2198c01306d9 0x4c16d433d8026) (w 0x57e009815e85b7 0x552142c0130509 0x4c1a641558026 0xbf600982fc8683)) (q (w 0xe021a2c01306fd 0x4c1c1434d8026 0x48e009812286b7 0xf421b6c0130715) (w 0x4c0e143718026 0x85600982148387 0x522152c0130549 0x4c1fc41498026))) (q (q (w 0xe06009851086ff 0xca08ec0130239 0x4c05e40338026 0x47e009811e817b) (w 0x13121c1c01308ad 0x4c19f438b8026 0x6160098184867f 0x502009c01308b9)) (q (w 0xb820a0c145090e 0xeb626e80ff00d2 0xeb407284dd0529 0x1a40a388bc852b) (w 0x3740a443ad8006 0xa7c0c043b581fa 0xf460c382e88303 0xbfa1f0c4410c7d))))) (q (q (q (q (w 0x59c21e43ed8dfa 0x53a0b3c4b30f02 0x3ca1fbc483090a 0x5dc1fb40f3877a) (w 0x186436585fe87ef 0x430843f98c36 0xe0a203c61d0c2e 0x9641864383830e)) (q (w 0xd661ac84da8853 0x93c016807f0d55 0xd240e783910e62 0x1fe10e838c805b) (w 0x22dc1b282b50f31 0x22643c8407f80fe 0x154142421d8efe 0xad60098646849f))) (q (q (w 0x117c001822b11c5 0xd2600a81248457 0x185a1b2c89305d1 0xf7c24d837b86f6) (w 0xd92215c0150076 0x1814055842b1106 0x174400a81fd019a 0x1952215c3670c66)) (q (w 0x1dc41c1828503de 0x2324014442d8bf2 0x10b40be807502d2 0x3ba014c17700aa) (w 0xa40cc805101ba 0xa60fe87c308be 0x14c401486e70011 0xdac1b3844b06f6)))) (q (q (q (w 0x1d7416a81fd0416 0x181426087d906d2 0x11e2014c42b002a 0xa407080270072) (w 0x14a014c1fd0fb2 0x14e3bd80630a46 0x6fc1ef80ab06c9 0x191c0298633019a)) (q (w 0xe1c0c982530f1e 0xa42e886e5091e 0xd8c1af80150c0a 0x179c08285d080a7) (w 0xa402980ef8b6e 0x8240dd82e880a7 0x5a600a860503f6 0x7ac06588350385))) (q (q (w 0x18c15382db030a 0xec0c380dd00aa 0x17843ea80fd0202 0x32e08383ab0176) (w 0x178401d818702d1 0x40407380a502d3 0x32c004805d01fe 0x41c00a860504b6)) (q (w 0x33405581688197 0xd4408380cb0c66 0xa402980150c0a 0x32e2e880530c7e) (w 0x16e42e981050bd1 0x14c06581698746 0x4242d840298052 0x155c00440538bc2)))))) (q (q (q (q (q (w 0x20541dd81808197 0x8240bb817f035a 0xf0a0bfc1cd0f42 0x1784308861d00a6) (w 0x6fc17741818c42 0x174430286490c8e 0x6b60558352830b 0xe6a0d2c1870349)) (q (w 0xeec04441c3828a 0x1bc09081748113 0x152c126863e84a7 0x12fc0e18356854f) (w 0xac22c86688387 0x4840e1817d028a 0x7741a384bf046a 0x5142288008828b))) (q (q (w 0x173c1624145838a 0x116431f80ed019e 0x27c2a281430062 0xe6c38b800f0242) (w 0x54005817d02f6 0x2e07f80e30202 0x40400583170e2d 0x2e066814501fe)) (q (w 0x48407d858b0189 0x484065801502e6 0x2e00581c502e6 0xe6a018c4b3098d) (w 0x5ac10540cb8282 0x32e03780cb03ae 0x7cc065808b0061 0x2e2fc81450016)))) (q (q (q (w 0x141408888950c09 0xbd4052809301d2 0x13fc10481eb033a 0x17e404f80dd0396) (w 0x32e06f80088063 0x185404f803101c2 0xa12018c00b0bf2 0x7ac0d240fb82ee)) (q (w 0xc1c1a141218376 0x85c00b82628283 0x97c3b240179056 0xa6a00bc343002e) (w 0x50416b80bf0dde 0xa9200bc097002e 0x17e41cd822b07da 0xbfc0d888d8812f))) (q (q (w 0xf4c0c2414182be 0x84c45b86bc8287 0x2ac1f94145842e 0x7ac06e833e82d7) (w 0x404052835282e7 0xee01d83d0830b 0x10620d2c6e90495 0xce40d8c6cf002e)) (q (w 0xabc3c741c390e2 0x30606086de838b 0x1e3a0eec50904e1 0x5428042138f7a) (w 0x8ae1de8250842f 0x8d610b80130c5d 0xbfa068c21701a1 0x85c0074251842e))))) (q (q (q (q (w 0x98e10b8312801f 0xba202fc2b300bd 0x85c1814285842e 0xace0f581c0855f) (w 0x5aa162c21705c9 0x1e4216bc2170232 0x11f43cc42e59152 0x58e10b816285d3)) (q (w 0x6a20b0c21702c1 0x85c0d541a9842e 0xbbe10b82ee8357 0xbca176c21705d9) (w 0x85c18042f3842e 0xbfe10b830485eb 0xc7a180c217069d 0x85c1984303842e))) (q (q (w 0xde10b8036860b 0xde2183c2170679 0x85c1884313842e 0x57e10b815e8623) (w 0xe1200dc2170035 0x85c1b8431f842e 0x610b80008663 0x111210ac2170429)) (q (w 0x85c0b24339842e 0xcf610b837e82cb 0x2f2019c2170065 0x85c08f40bd842e) (w 0xcfe10b838a823f 0x4a1a1c21706ed 0x85c15a4013842e 0x50610b8140856b)))) (q (q (q (w 0xd620bfc21702fd 0x85c04b4347842e 0x60610b8180812f 0x101a1a7c21709b5) (w 0x85c12b4359842e 0x5ae10b816a84af 0x80210bc4590f01 0xaec0c44201802a)) (q (w 0xde1a180368313 0x16f406383030b75 0x341358292818f 0xf22006c0ad05f2) (w 0xa8c09884050ab6 0x110c1ec413185c6 0x2ac19f828501a2 0x614310426b837e))) (q (q (w 0x54307870d01ce 0x1a617a86d100d2 0x8240c2c1eb06b5 0x188406e80690376) (w 0x1a607380150c1e 0xa4e15d843504e1 0xbe62dd810b0ba9 0xc0e31781bf0b99)) (q (w 0x22a075c0eb0011 0x3740e080ff03d6 0x22e09a8149030e 0x107a1a1c0d50511) (w 0x120c13f8051106a 0x102c39680f70952 0x1f640fe81990336 0xca419f40f78052))))))) (q (q (q (q (q (q (w 0xcfa0ccc5c1081e 0x13040cc419b889e 0x42c00a860501ee 0x5240a886a481ef) (w 0x18c06e85f906b6 0x29c096810101fa 0xd4c1d380a50152 0x113401485130bc2)) (q (w 0xbcc19885f30a1e 0x17c40df82ef04a2 0x41c07b83a3055a 0x6aa053c0150c0a) (w 0x2a60c383a70192 0xa12064c4ff0bf1 0x3de0c3835b09c2 0x3fc096c0a501ba))) (q (q (w 0x8b20a8c0650faa 0x6661d1875d0142 0x3fc38b86d90bc1 0x664032825b02a2) (w 0x19608380150c0a 0x5fa0a8c635014d 0x1942f180a708b6 0x18d41d1406582a2)) (q (w 0x1744053806502a3 0x9b410940658c7e 0x66c31040a7891e 0x44c356817f8c3e) (w 0x1bf40b08163022e 0x2041c88251062a 0x134405387a102ee 0x15407c80870136)))) (q (q (q (w 0x181407a87a301d2 0x20603285d1002a 0x96c040876301f9 0x20412d82e08103) (w 0x3d607b86148103 0x3740738199814a 0x20402e87a50202 0x1782040c0150c0a)) (q (w 0x3dc0cdc5b1020a 0x38401e8101014a 0x174400a860501ba 0x4142db403d8102) (w 0x206a0fec0810ba2 0x46419a85eb09d6 0x6ec0df80a90be2 0x61c12882850a1e))) (q (q (w 0x5430281570336 0x3c60e880f08153 0x25c0b2811900b1 0x22dc3b9853307fe) (w 0x1ebc1c8828b06c2 0x94437e80f1071a 0x5430281fd0152 0x29404081570ba2)) (q (w 0xfc02a806501fa 0xf407f80410072 0x1e2436f83d48073 0x20e419983350446) (w 0x17ba01ec2bb0d7e 0x16ea020c5bf020a 0x1b7c2e081d9063e 0xe441398315066a))))) (q (q (q (q (w 0x3ea02cc799071e 0x1e8c2dd87a100aa 0x164284832d0362 0x1e8c12785ea80b3) (w 0x25e284832d0362 0x17ac054c1bf063d 0xc5419a86df0be2 0x1e641c7839104e6)) (q (w 0x1640828179012e 0x54302803d0082 0xe404080650ba2 0x1dc37f82d880b3) (w 0x2040ab80590f46 0x7e43b840598072 0x25e0ab878f028a 0xb5412187650619))) (q (q (w 0xe341c88361116e 0xe402c875d012e 0x17ca01cc08100ca 0x3ba02cc5c3020a) (w 0xe40ab877103ea 0xc4c02c40978102 0x60c0f081eb03ea 0x2941a8803f050a)) (q (w 0x1340f8883901fe 0x55c001870701ce 0x3ee00a8605037e 0x51616c807701fd) (w 0x74186831505dd 0x14c40ab807701f2 0x514071825900b2 0x18140df83ab02ae)))) (q (q (q (w 0xf40f88839002a 0x2042e8809701f6 0x170202cc0650072 0xb2204bc5f1020a) (w 0x10740c4807b07b6 0xcd41c687af0722 0xe404085d1012e 0xeba02cc05900ca)) (q (w 0x1fc1048077007e 0x230c07181f5064a 0x2040ab806500b2 0x137400440398072) (w 0x3bc02cc76b0eba 0x17b2032c0390bf2 0x126a03dc5bd020a 0x20627f807f832e))) (q (q (w 0xe601c85f900ca 0xe32032c3330321 0x9e443c40978426 0x67406b80d30676) (w 0x2dc36287a10412 0x92201cc0390396 0x6c2069c0031192 0x3740c240d7862a)) (q (w 0xe3429988b681f3 0x13c07840fb8f1e 0x6e4187404f81c2 0x3c607d879881c3) (w 0xb0207dc2370f51 0xb34087837d02a6 0x75416784ef056e 0x123415b410588aa)))))) (q (q (q (q (q (w 0x99c08282a90672 0x1c0c2b68581037a 0xc6c157800f0662 0x59c0178170820b) (w 0xf2c095402f82fa 0x86c11f410f802a 0x5c0d4830b0376 0x104a00bc45b014a)) (q (w 0x14f427c4137826e 0x51630282f50156 0x4120a9c1a306b1 0x3041eb4105877a) (w 0x35c31940c18576 0x5960f285a481af 0x59e0d882310389 0xf8a0b8c4830fa5))) (q (q (w 0x55209dc13b0812 0x60e15c824d0482 0x91a0c2c2b10531 0x994317418981aa) (w 0x192422786468323 0x4a40574197888e 0x1744324844f037e 0xbc25a41298c8e)) (q (w 0x116400a839b0496 0xacc103402f825e 0x172a0acc17702b2 0x1ee416441a384d6) (w 0x41431941b9871e 0x43c40841058072 0x6f60828620821f 0x8aa0e2c1bf0351)))) (q (q (q (w 0x18a431783030322 0x5ac30f41918c5a 0x16c20b5c1190b96 0x28e30c86110146) (w 0x18742e580a90c3d 0xa4443040a98c32 0x1afc1c78165031a 0x1c2a0b2c2bb007a)) (q (w 0x522033c06702f6 0xbc402f4149827a 0x3a41b78877038e 0x233c0fd819d033e) (w 0x4640d481bb0412 0x1f5404980a50c32 0x17e03385f910b6 0x1f54052885d01e9))) (q (q (w 0x17e403f80c881eb 0xb141c080d680ff 0x1db20bdc0d10a96 0x1b1c03a845101d6) (w 0x3f405a820881d7 0xe0c1ba80dd03d6 0x664080418d830e 0x1b1c03a819981ba)) (q (w 0x7bc1d485f8833b 0xc6409b419f8732 0xbac16f82030546 0x191415584af02f2) (w 0x204431986410b6e 0x152c1cc81ef033e 0x15b412886fd01a2 0x122c1ee85f9001e))))) (q (q (q (q (w 0x139c32241378906 0xf840bd82eb06a2 0x3442a586470b6e 0x4dc36088550c66) (w 0x18fc241819d0c2a 0x82407c80fc826f 0xe9c0d581bb014a 0x18543a980f9830e)) (q (w 0x67e128850f002a 0x134c06541a98bf2 0xfac05780a10ba2 0x191c324817b089e) (w 0x35a057c00f0b02 0x73c15582eb023a 0x35e2db881b0c8a 0x7241f487770239))) (q (q (w 0xf3410b86330096 0x203c06b84590386 0x185407c8111015e 0x143c068854b0352) (w 0x3d409b819d04a2 0x63430a404b8c7e 0x17e40258643015f 0x94426c850f033a)) (q (w 0x118402180ea8097 0x5cc10540438d8e 0x57c02a817701fe 0x4fc12886fd04ae) (w 0x11441d6800881af 0x1fdc1f7858681eb 0x124a09bc45f0d82 0x1cc00481e70e76)))) (q (q (q (w 0xfc41ab407388a2 0x12cc01880c504a6 0x55c00a813700e6 0x1d408084510d8e) (w 0x97c0a381fe8063 0x1e8431a80e90a0a 0xc636384510062 0x3d40be83e50201)) (q (w 0x1c2a039c01500ea 0x128a074c07502fa 0x94076404b8096 0x3e2012c11f060a) (w 0x5f437b411f8232 0x2ec1da8614826f 0x137446481350012 0xe6400a83ad10b2))) (q (q (w 0x51e069852e827f 0x2ec07e809b0b31 0xe6446481470012 0x57e22481b6828f) (w 0x120c09f811b028e 0x12f41f5413f8732 0x18e03188aa82e7 0x9418a80ed021e)) (q (w 0x13740b982c5060a 0x9408d8146804b 0x3e2012c04b027e 0x944287810f8ea2) (w 0x941d681a8827f 0x4bc2324025802a 0xfaa0a3c01510b2 0x3b4182811d119a))))))))) (q (q (q (q (q (q (q (q (w 0x152c07c811100c6 0x18cc128850f01a2 0x12c01281470c2a 0x9631f819f0bf2) (w 0x83410581210c29 0x94426c850f02fa 0x9601281218352 0x5ee0fd889b09e5)) (q (w 0x5f445d814b0415 0xad20cec5f90297 0x30c42a863301aa 0x57c08d88c88357) (w 0xbb443285d2836f 0x54c0c381ab0ca2 0x54e06188550c66 0x2ec18a86970d85))) (q (q (w 0x5cc00482c5069a 0x4a20d5c0d10a96 0xc12094c0a5016e 0x6aa0e1c17301aa) (w 0x1eb430a8129100e 0x12c012815308be 0x191c18d81888253 0x6ac16e85448357)) (q (w 0x12c09486330c2a 0x3743d2881a8253 0x29414280f70376 0x4440e188070a0a) (w 0x9440c3850f01f2 0x233a0d5c7ad0c2a 0x138c08e83eb039e 0x152c31280d50c8a)))) (q (q (q (w 0x11640d5863301a2 0x12c01281530252 0xc8c0c140d58c7e 0xb143238649089e) (w 0x164c068854b02e6 0x6ec1e34129801e 0x29405b828506da 0x117c3d68129100e)) (q (w 0x18540c380d10a96 0x4a60bd83dd084a 0x6da0a9c187032d 0xee20a5c4b30296) (w 0x5ce27e81d70b52 0x4a40a983930296 0x15f40c380f90222 0xbd430a850f09b2))) (q (q (w 0x354025817b04a2 0x7342b84129804a 0x18fa0c1c459079a 0x9406a81830252) (w 0xb8c1cf8640804b 0x53c02a81770686 0x14dc14f811108a6 0x1914007856d01a2)) (q (w 0x201c096870c81ab 0x3e42fc862501aa 0x13642878615031a 0x94025864304a2) (w 0x15403c813081ab 0x37410680ff02ee 0x341a980f70376 0xa7c27182df0632))))) (q (q (q (q (w 0x3442a585370002 0x3c2b682510a1e 0x3606a863e8003 0xe6c07c81110e9d) (w 0x117c06ac2510a1e 0x4a6012800d0c2a 0x98c00980010341 0x44403180ed046a)) (q (w 0x143c0c680f90bf2 0x190c30a825109b2 0x9402581290c66 0xb8c1fb86308003) (w 0xbea009c62d0602 0x3b4009828900aa 0xee403183bb0436 0x17e4088880f0766))) (q (q (w 0xe6c321818d01f2 0x136428780d10a6e 0x1164007856d04a2 0x12c00086150027) (w 0x631f800d004a 0x17e4088817d029d 0x190c30a818d01f2 0x9412884d90a1e)) (q (w 0x46406b40018002 0x1b0c0d786c4801b 0x540008604804b 0x12e27886448003) (w 0x191c2e881bf0359 0xc540d8867681af 0x4b623288588253 0x1ffa042c1710109)))) (q (q (q (w 0x1ebc14e82b70802 0xef418f83150722 0x120c0df86450732 0xe6404288650ba2) (w 0x191c320800f0ada 0x4c6190826a810b 0x21600a80850259 0x5c607a86ff0d8d)) (q (w 0x3e20cbc0850001 0x1364287818d0872 0xc5436e41a184a2 0x17e437181a10152) (w 0x28a0d5c0150086 0xef432340a38342 0x4440b7817705c6 0x143c30a80f90116))) (q (q (w 0x3c2b6825109b2 0x1904174829d0c8a 0x187c1de83f882df 0x540d0861d0c32) (w 0x6420d6c2f50aaa 0x5bc31986450596 0x160443281ad0bf2 0x6ac17a8555001e)) (q (w 0x2a626180a882df 0x646000819702dd 0x29c0cbc2770719 0x7720d5c675066a) (w 0x1a3424181b90836 0x9c424f8760835f 0xd741cc81af0906 0x5d20d7c1931112)))))) (q (q (q (q (q (w 0x189408883fd00aa 0x17e430a80f90116 0xa7431986450146 0x64c1ae88890356) (w 0x136428780d10a6e 0x644051c1af04a2 0xef41d241918002 0x187430c861f0c22)) (q (w 0x8640fc807c8357 0x1ca40b8822900a2 0x5403380f5075a 0x19e00080518352) (w 0xe4421482430591 0xcdc361838d0f5e 0xa74110407d816e 0xef40df82e30662))) (q (q (w 0x191c320800f0ada 0x1f42e887a102ee 0x2de0d486450102 0x5d402a80bd0c49) (w 0x1854031808b0b6e 0x1914319825109b2 0x190400a809f0256 0x108c13084c880c7)) (q (w 0x18c05487b10116 0x94426c8015075a 0x17e408f81aa80c7 0x2dc319864100c6) (w 0xbd42aa82510a1e 0x644000806700c7 0x10c0d685f880cf 0x96411d40a9802a)))) (q (q (q (w 0x1b0c04b806504b6 0x187a032c07d066e 0x18941ca82bd02a6 0x1f631986450c86) (w 0x19417a857d0aaa 0xe4204bc6410152 0x6c18a87af0592 0x1641418647037e)) (q (w 0x190200dc5d10102 0x6b42fc801b00fa 0x2a417a857d0aaa 0x4033801b812e) (w 0x65c33a40598322 0x1cec01a4067866a 0x9ec13983fa806b 0x5d401a871d071e))) (q (q (w 0x185407c808b0222 0xe6412884d90a1e 0x1f607c8614806b 0x143c01a85f90232) (w 0x1f201ac64104a2 0x17e43a982510a1e 0x1f601a80150086 0x185404081a10bf1)) (q (w 0xefc0914081806a 0x4ec1d085e70806 0x18d432183950c92 0x19143128115043e) (w 0x143c03380f90c66 0x1554007859304a2 0x1f4040861505ea 0x1f601a82af0ac2))))) (q (q (q (q (w 0x20607f86ff0401 0x16403ec07d0c81 0x1e3202cc0010322 0x124441e869d057e) (w 0x2ac2e54097882e 0x2a6308833d10ca 0x219432f82d70bad 0x94428780a9001a)) (q (w 0x22054c6e90bf2 0x1a9c1b98071000e 0x79c400838f0996 0x78c15d803d0d7e) (w 0x12cc14987a0816f 0x1e3c1cc82c304de 0x2f641c80990f32 0x17e408c80f902d5))) (q (q (w 0x184423385b0822b 0x26404e829d01f2 0x143c31981150172 0x34412880bd0a6e) (w 0x17e408c80b703c6 0x8ea04ec6410dd2 0x1b0c19b80050136 0x62c1524005804a)) (q (w 0x12942fc81770342 0x1bf431286e90f42 0x9600a816504a2 0x187a02cc12100b1) (w 0x143c06b809b8346 0x1b8c36e831504a2 0x192205bc1670c66 0xd442f38647069e)))) (q (q (q (w 0x35c036c06d05ca 0x18cc128850f0c2a 0x26a05bc167016e 0x35c05ec6330986) (w 0x35e31982510a1e 0x30e061811590ca 0xf141a8840d060d 0xc9c195828d071a)) (q (w 0x5fc22781bf062a 0x30c30e86210c3e 0x1942e8800f0b02 0x13c004411f816e) (w 0xa2c3ae80f1071a 0x12ac324404f88be 0x29407e80dd0c8a 0x179c32381bf06a6))) (q (q (w 0x174408f8187009e 0x2dc22f80650f5a 0x13e128850f0186 0x46c08088c909f9) (w 0x196004809f0166 0xc0af84b303ad 0x3e4088806501e3 0x54c1c982510a1e)) (q (w 0x46a032c2f50afa 0x23240b9408b8116 0xe4c08880f10116 0x13c30a815301f2) (w 0xbd428784d90afa 0x13e06180b704a2 0x17e2061c1570249 0x55c03b406f80de))))))) (q (q (q (q (q (q (w 0x3c60be85f880ef 0x17e208dc1570299 0x1db42fc407580ea 0x48e0ab8126823f) (w 0x2112092c5050bf1 0x16742fc412782ae 0x4ee0ab82448257 0x10fa0a6c15711c5)) (q (w 0x27c2fc415f82ae 0x59e27285f8813f 0x1320b5c71b0bf1 0x1c342fc404d82ae) (w 0x5d624d85f882e7 0x17e20bec1570edd 0x157c2fc418b85ee 0x65e3a485f88323))) (q (q (w 0x17e20d0c6c70bf1 0x1242fc41a38942 0x6a63b585f88093 0x1dc20d5c3170bf1) (w 0x55c11241ad82ae 0x6c60ab8204835f 0x17e20abc1570691 0x94c2fc41b7875a)) (q (w 0x70e14a85f88373 0x17e20a7c14f0bf1 0x3a42fc406980d2 0x3ae07585f881d3) (w 0x17e207ac0f50bf1 0x10c2fc4137826e 0x1ce03985f88087 0x17e2018c0310bf1)))) (q (q (q (w 0xe4319417182e2 0xe400a83b0838f 0x84237829b07ea 0x1d407a8101003e) (w 0x16c200fc001002a 0x15b4287820f00be 0x186430b800f04a2 0x286050800880bf)) (q (w 0x7c30f805f0c39 0x726035853e80bf 0x401c80150259 0x17c09f801e825b) (w 0x187c0de861c803f 0x2cc340405f8c2e 0xbe2059c009067a 0x24c05941bd90ca))) (q (q (w 0x15407f8101014a 0x5d203cc1c700f2 0x6dc0c881a30b8e 0x4143184093802a) (w 0x2ce313862d0c5e 0x6dc04980ed00f1 0x5402f80b3027e 0x409680d10a6e)) (q (w 0x14a00fc641003e 0x134c07c800901be 0x129401c81c9101a 0x1cc128850f0232) (w 0x185a02fc001003e 0x944287805f021e 0x17aa02fc01f00e6 0xbe408484d30196))))) (q (q (q (q (w 0x129402f864b0b76 0x7c00080390392 0x1ce252801e80bf 0x14dc312813f0da5) (w 0x185a03cc1c701a2 0x1cc0228079027e 0x190402f801f0002 0x5431a8170803f)) (q (w 0x1ce432822e80bf 0x148a03cc039028d 0xe400a880710ca 0x1e603c80008167) (w 0x3f2087c6350301 0x7ac38f80dd0f26 0x94426c81cf0412 0x17c31f810f02a2))) (q (q (w 0x540db81370126 0x67c03c801f0002 0x17e0fd8174803f 0x155432282bd0c49) (w 0x191c02f81bd05ea 0x10c31f8643038e 0x7c0008045002a 0x1540cc80fe80bf)) (q (w 0x1cc322829f07fa 0x18fc01c804500be 0x402180d10a6e 0x191202fc01f002a) (w 0x191c3248641020a 0x402f80450c7e 0x1e60e680c880e7 0x5dc049c2870c89)))) (q (q (q (w 0x3b40a880c98696 0x11403980790c92 0x3c2b6863f0c86 0x400f80150086) (w 0x219405e404380be 0x94426c850f031a 0x1904006861480bf 0x3600f86430086)) (q (w 0x27c06f81a90011 0x7e30b837b00a6 0xe8c014840b0fb1 0x32c2f3402990ca) (w 0x4242e88125013e 0x3e408885b70216 0x1fc00f82510a1e 0xa2021c63f0002))) (q (q (w 0x1fc02280d50966 0x5dc04986488053 0x6a4075814f04ea 0x444084819d0bce) (w 0x15b40c380f90b6e 0x94426c850f001e 0x18fc03f801f0052 0x400680430c86)) (q (w 0x2cc07580128053 0x60c03f801f0086 0x4e000800d0052 0x1f44291829d0191) (w 0x684075810100d2 0x7e01c801500ea 0x16dc06481090be5 0x7c13a86350746)))))) (q (q (q (q (q (w 0x15b401481830026 0x190c31f807f001e 0x4e00680010086 0x7e00080390229) (w 0x3f426680dd0291 0x233a014c0a5015a 0x179a01dc03b0376 0x18fc324803b068e)) (q (w 0xe5c2a780290c8e 0x185407c8153022e 0xbd4287857d003e 0x4c1ce81c704a2) (w 0x7e00683dd0002 0xee1a980ab0ba1 0x1892021c1bb039e 0x216c3248645006e))) (q (q (w 0xb6c0e080dd02ba 0x82409c815903d6 0x3e40c384d90086 0x185431f82510a1e) (w 0x40c18013038e 0x6006801f10aa 0x94428784d9015d 0x600980010c86)) (q (w 0xe407e854301fd 0x4e22c856e801b 0x181200fc39302a5 0x2da000c0150002) (w 0x4e201bc00106ba 0xc4108804f039a 0xc60008059006e 0xee09c81bb0075)))) (q (q (q (w 0xa426682d105a5 0x54c09e83970a9e 0x58c0b081170c2a 0xc540bb86a700aa) (w 0x1ce4074838f0c66 0xaec06081830d7e 0x1bf42be80370062 0x34412882f50a82)) (q (w 0x1641ce800107ba 0x1d408f81a08053 0x3e40888643031a 0xa4128850f09b2) (w 0x3ac01380808053 0xa430a402780ea 0x2dc02880008053 0x66c2e540318002))) (q (q (w 0x87401680ee806f 0xa400082110062 0x197c13585d68063 0x9c18a809b031a) (w 0xe41ae86e30dba 0xc412884d90a1e 0x10e01481c70002 0x40b2807d0035)) (q (w 0x634036802680a3 0x136428780390c86 0xa4000803104a2 0x175a029c6150086) (w 0x1042ec406980f6 0x1a42db81d302f2 0x204013803700aa 0x14c10e8183005a))))) (q (q (q (q (w 0xe402180510422 0x401882510dfa 0x21400040278052 0x401380628053) (w 0x25c04e40298052 0xc4a014c0010052 0xb6310861f1062 0x4443db814b09f9)) (q (w 0x61c07c801f00ca 0x36c1a88005005a 0x143c01384a70172 0xbd42be825109b2) (w 0xa4000804f02f6 0xeec0618426800b 0xcac146805b02aa 0x6fc1a88045064e))) (q (q (w 0x20e422f87ad02fe 0x172c30885b1089e 0x54310861f017a 0x78c21283dd004e) (w 0x14dc00785930b02 0x4027817b01a2 0x11a2016c0050052 0x6fc323403181e2)) (q (w 0x1eb402680a506a6 0xde013845f0ba2 0x52c27e881701ed 0xdc0d8801f01ba) (w 0x61c07c81110062 0x15f4002802d0116 0x94417a850f09b2 0xa4027817b03c6)))) (q (q (q (w 0xd2002c001004e 0x7e00081210146 0x227a014c1cf07cd 0xcd41c680e1016a) (w 0x189404483b6805b 0x5dc14182390b6e 0x6e423486350c8a 0x60c42a845900fe)) (q (w 0x7b435681c0806b 0x2432485e7010e 0x1f2c040806100ba 0x61c407802910aa) (w 0x44c01d8001003e 0xb43198035022e 0x185404580f90222 0x15b428784d90052))) (q (q (w 0x203c0c1800f04a2 0x4002801f08b2 0x40b78005804e 0x11402f8654803f) (w 0x7c24883150152 0xe40008005004e 0x6a00fc059038e 0x7c0008005004a)) (q (w 0x90c35d80d68037 0xd5422f802b0472 0x6c01381b90e9e 0x6e002839b0002) (w 0x44400d818d0c85 0x136428780f90116 0x6e30a800504a2 0x3e40c681110061)))))))) (q (q (q (q (q (q (w 0x94426c850f0116 0x7c0028642803f 0x75a00dc01b0c2a 0x444321818d0372) (w 0x136430a80f90116 0xe6c03382510a1e 0x9c0c980a308b2 0x7e00d8001000a)) (q (w 0x6c00f801300f9 0x19c2009c0050002 0x48409783cf04fa 0x6c00080050026) (w 0x214c21040018946 0xac40c282970436 0x65c113823c800b 0x6e21082968027))) (q (q (w 0x87c32381b30711 0x6ca00fc4e90c4a 0x18942748389043e 0x9e27d80d0804b) (w 0x2014c18f0001 0x121c000402b83e6 0xc60738000805b 0x201ac0e30001)) (q (w 0x394000403783be 0x1060fa80008077 0x2021c4850001 0x7dc000404583c2) (w 0x13e0ed8000809b 0x2028c7110001 0x15fc00040538e2e 0x166419800080ab)))) (q (q (q (w 0x202dc13b0001 0x59c000405d88ea 0x18e1d5800080bf 0x2032c5510001) (w 0x434000406782fa 0x1b6099800080d3 0x2039c6030001 0x6ac00040498092)) (q (w 0x1ee066800080f3 0x203ec1af0001 0x70c000407f899e 0x21638380008103) (w 0x1912000c00b0001 0xa62005c6250596 0x6e1ca801b0912 0x8c010805f02d5))) (q (q (w 0x1d4024812b0026 0x4ac2d480128047 0x4e04080750092 0x404009807901e9) (w 0xc740a2401380ea 0x16da02fc5d10093 0x1d615085d109aa 0x2a03cc02b0e69)) (q (w 0x16417f869b0026 0x8a005c08108ca 0x14400440138102 0x294323806f004a) (w 0x2040b980fd01fe 0x3442a080130c66 0x4e040846500b2 0x12d401b80f10315))))) (q (q (q (q (w 0x2c009808108ca 0x204000801500fe 0xac0b680448003 0x1340b6807c8017) (w 0x3f400c80768027 0x30c0eb402381fe 0x1b201bc459004b 0x18407f406f8236)) (q (w 0x474046818880c3 0x193203ec6330a96 0xb43a5408185fa 0x16ac150811c810f) (w 0x20432540898b9a 0x22040c6270c0e 0x1b5c004406980d2 0x12cc012408b80da))) (q (q (w 0x2362e78142804b 0x11e02383090535 0x16e00088dd00b5 0x69c0378021010d) (w 0x117c07d402180e2 0x1d2043c0bf0076 0x9343198625063a 0x3442a5863f0572)) (q (w 0x24e01f806c80eb 0x25e016802b00b9 0x17204dc36d0c7d 0x3fa021c043009a) (w 0x1fc04d405d8782 0x1b0c068854b00ba 0x94045409b80c6 0x961cd80150002)))) (q (q (q (w 0x224466807f0681 0x17401280810092 0x18cc007854500f6 0x25c00080150136) (w 0xe6c01b8080801f 0x1ec028808d0c66 0x17a012c001002a 0x234012807d034a)) (q (w 0x18cc068800f00a2 0x25c1cd809b00f6 0x8a007c0150002 0x4007800300c2) (w 0x502007c0530007 0x232409a804f0f4e 0x41cc803100b2 0x96c00a8003010e))) (q (q (w 0x16cc0634023801e 0x362012c7a90436 0xd1436280110396 0xc1418a802508b6) (w 0x33c324863f0622 0x152c12d80230026 0x404380bf01a2 0xc01d8035002a)) (q (w 0x33c03a4011801e 0xd4007801100f6 0xa403940038006 0x20440678214801f) (w 0x1a4032800f005a 0xc0f486c3005a 0x12bc07985c0801f 0x4602581290cf2)))))) (q (q (q (q (q (w 0x1fc008815b0065 0x3442a580cf0ea6 0x5432182f50aaa 0x41cd815f0086) (w 0x216c00786c3002a 0x4600181e90142 0x12d40da806b008d 0x4e0f4800900da)) (q (w 0x1ac14b825d0105 0xc1418a829d0012 0x4c25981e9058a 0x1419780168027) (w 0x1bb4048864b0206 0x143c14080130c0e 0x33c17a855504a2 0xe6c0af80430142))) (q (q (w 0x7a400780150002 0x6a002c0110006 0xc14094829d0dde 0x4e17a8555058a) (w 0x19442e985650389 0x4c30386ed0122 0x2840678011000a 0x190c128850f0502)) (q (w 0x41cd815f0086 0x3c36181e9002a 0xa62002c0630006 0x8cc12d86c50246) (w 0x14c0388087017e 0x1400180150002 0x33c15380d0800b 0x3c02b863e801f)))) (q (q (q (w 0x1a43878633001f 0xb4032800500f6 0xa74182863e8023 0x440d38415019e) (w 0x1ec001802d00ca 0x2140044011800a 0xb1200bc0030027 0x3f200dc63300ae)) (q (w 0xd441f58055011e 0x1403d863f0036 0x21401080170e1e 0x4600180010022) (w 0x134c007401780a6 0x18cc0088035002e 0xe001800500f6 0x55a002c09300dd))) (q (q (w 0x3e07e80ff0032 0x204013807f0881 0x14259800f09fa 0x5400080970736) (w 0x3fc05281c70072 0x5a2002c00301fa 0x3600a800d000e 0x216c00680b10011)) (q (w 0x3fc00c8005010a 0x16da002c00301fa 0x1742004c5e70212 0x179c004810709aa) (w 0x1401a80530c7e 0xb1c12a40038006 0xc541c8849d071a 0x8e40a6801f004e))))) (q (q (q (q (w 0x18cc06885410506 0x17440988646800b 0x1d9400240098c0a 0x19c02284b30082) (w 0x1e9446e805b0236 0x29400a800110b6 0xc07e80ff0032 0x2a002c0970736)) (q (w 0x3f400c8077007e 0x405d801301fe 0x1407e80ff0032 0xa3c23b83908017) (w 0x540a681270272 0x1e5424b84d6801b 0x4006823d0cda 0x12cc001807b0506))) (q (q (w 0x340178164801b 0x19c004839b0006 0x148c0d88095000e 0x140058633018a) (w 0x6400a8001012e 0x1603c80fd01fe 0x13405381f10359 0x1e001800100f6)) (q (w 0x18ca005c0530009 0x2c12d80098012 0x402006c07f002a 0x1b0405f839901a6) (w 0xb40d6843b009e 0xdcc1738268801f 0x20e405f82590132 0xc00280350d82)))) (q (q (q (w 0x540044011805a 0x2c00780110013 0x1c1418001001a 0x1fc00280350006) (w 0x2603f80088017 0x1e32006c02b0359 0x20e43e384290cd6 0x21c080801d001a)) (q (w 0x14c004825b017e 0x1c141807f0016 0x1400180350002 0xaec208400980f2) (w 0xa0c03f8009007a 0x1401a8003000e 0x40038195001a 0x2400280350006))) (w 0x426980528003 0x50012 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h45 h55 h57 h59 h61 h79 h80 h84 h86 h95 h96 h97 h109 h111 h119 h128
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3997 u45 45) u109 109)
  have u81 := (R (R Z3998 u45 45) u109 109)
  have u33 := (R (R Z4083 u45 45) u109 109)
  have u50 := (R (R Z4125 u45 45) u109 109)
  have u114 := (R (R Z4126 u45 45) u109 109)
  have u90 := (R (R (R (R u82 (R (R Z916 u66 66) u81 81) 82) u84 84) u86 86) u114 114)
  have u26 := (R u90 Z1288 90)
  have good : Claims4 f s2521673 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u63 Z1568 63),Z2753,Z4038⟩,⟨Z389,Z1958,(R Z3123 u128 128),Z389⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R Z2195 u59 59),Z3553,(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨(R (R Z1231 u84 84) u86 86),Z2458,Z3858,(R (R Z1231 u84 84) u86 86)⟩⟩,⟨⟨(R u65 Z129 65),Z1764,(R (R Z2804 u86 86) u114 114),Z4064⟩,⟨Z472,Z2020,(R Z3224 u128 128),Z472⟩,⟨Z962,Z2233,Z3620,Z962⟩,⟨Z1341,(R (R Z2615 u55 55) u59 59),Z3882,Z1341⟩⟩,⟨⟨(R u65 Z233 65),(R u34 Z1810 34),(R u57 Z2920 57),(R (R Z4127 u45 45) u109 109)⟩,⟨(R u79 Z557 79),Z2052,(R u63 Z3272 63),(R u79 Z557 79)⟩,⟨Z1039,Z2262,Z3722,Z1039⟩,⟨Z1414,Z2654,Z3916,Z1414⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z1900 u97 97) u109 109),(R u127 Z3062 127),Z4161⟩,⟨(R u79 Z646 79),(R u34 Z2134 34),Z3427,(R u79 Z646 79)⟩,⟨(R Z1153 u55 55),Z2368,Z3803,(R Z1153 u55 55)⟩,⟨(R Z1494 u95 95),(R (R Z2721 u55 55) u61 61),Z3945,(R Z1494 u95 95)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z2762,Z4045⟩,⟨(R u1 Z411 1),(R Z1983 u55 55),(R (R Z3175 u109 109) u121 121),(R u1 Z411 1)⟩,⟨Z792,Z2216,Z3575,Z792⟩,⟨(R u57 Z1251 57),Z2472,Z3862,(R u57 Z1251 57)⟩⟩,⟨⟨Z158,Z1779,(R Z2880 u55 55),Z4108⟩,⟨Z520,Z2028,(R Z3229 u128 128),Z520⟩,⟨(R (R Z966 u81 81) u84 84),Z2242,Z3639,(R (R Z966 u81 81) u84 84)⟩,⟨(R Z1366 u59 59),Z2624,Z3886,(R Z1366 u59 59)⟩⟩,⟨⟨Z249,(R u98 Z1829 98),(R (R (R u57 Z2935 57) u59 59) u61 61),(R (R Z4132 u45 45) u109 109)⟩,⟨Z571,Z2060,Z3320,Z571⟩,⟨Z1069,Z2268,Z3760,Z1069⟩,⟨(R u96 Z1427 96),(R Z2671 u50 50),Z3923,(R u96 Z1427 96)⟩⟩,⟨⟨(R u79 Z340 79),(R u34 Z1911 34),Z3086,(R u79 Z340 79)⟩,⟨(R Z669 u109 109),(R u98 Z2157 98),Z3488,(R Z669 u109 109)⟩,⟨Z1158,Z2374,Z3816,Z1158⟩,⟨(R Z1499 u95 95),Z2731,Z3952,(R Z1499 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2776 u50 50),Z4053⟩,⟨(R u65 Z437 65),Z1997,(R Z3199 u61 61),(R u65 Z437 65)⟩,⟨Z917,(R Z2221 u111 111),Z3586,Z917⟩,⟨(R u90 (R u82 Z1316 82) 90),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3868,(R u90 (R u82 Z1316 82) 90)⟩⟩,⟨⟨(R (R Z193 u66 66) u84 84),Z1789,Z2897,Z4113⟩,⟨(R u79 Z539 79),Z2040,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R u79 Z539 79)⟩,⟨(R u18 Z985 18),Z2253,Z3647,(R u18 Z985 18)⟩,⟨(R Z1388 u95 95),(R Z2641 u119 119),Z3902,(R Z1388 u95 95)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u98 Z1839 98),(R u57 Z2968 57),Z4139⟩,⟨Z591,(R u57 Z2080 57),Z3328,Z591⟩,⟨(R u18 Z1081 18),Z2329,Z3774,(R u18 Z1081 18)⟩,⟨Z1447,Z2681,(R (R Z3930 u45 45) u109 109),Z1447⟩⟩,⟨⟨(R u79 Z344 79),(R u98 Z1932 98),(R Z3096 u59 59),(R u79 Z344 79)⟩,⟨(R Z719 u80 80),Z2166,Z3496,(R Z719 u80 80)⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2379 u109 109),Z3828,(R (R Z1179 u95 95) u119 119)⟩,⟨(R (R Z1521 u26 26) u32 32),Z2744,Z3959,(R (R Z1521 u26 26) u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2782,Z4059⟩,⟨(R u65 Z449 65),(R (R Z2009 u111 111) u119 119),Z3211,(R u65 Z449 65)⟩,⟨Z935,Z2228,Z3594,Z935⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3876,(R u90 (R u82 Z1328 82) 90)⟩⟩,⟨⟨(R u65 Z221 65),(R Z1794 u97 97),(R (R Z2906 u119 119) u128 128),Z4120⟩,⟨(R u79 Z550 79),Z2044,(R u63 Z3266 63),(R u79 Z550 79)⟩,⟨Z1027,Z2257,Z3690,Z1027⟩,⟨(R Z1393 u95 95),(R Z2646 u119 119),Z3909,(R Z1393 u95 95)⟩⟩,⟨⟨Z306,(R (R Z1877 u33 33) u45 45),(R u127 Z3049 127),Z4156⟩,⟨(R Z616 u80 80),Z2117,Z3339,(R Z616 u80 80)⟩,⟨Z1130,Z2345,Z3793,Z1130⟩,⟨(R Z1473 u61 61),(R (R Z2697 u84 84) u114 114),Z3936,(R Z1473 u61 61)⟩⟩,⟨⟨Z353,(R u98 Z1943 98),(R Z3118 u128 128),Z353⟩,⟨(R u79 Z761 79),Z2179,Z3539,(R u79 Z761 79)⟩,⟨Z1192,(R u63 Z2399 63),Z3833,Z1192⟩,⟨(R u96 (R u90 Z1538 90) 96),(R Z2748 u119 119),(R (R Z4024 u45 45) u109 109),(R u96 (R u90 Z1538 90) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 Z1571 63),Z2755,Z4039⟩,⟨Z398,Z1971,(R u127 Z3152 127),Z398⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2204,Z3559,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨Z1235,Z2459,Z3859,Z1235⟩⟩,⟨⟨(R u65 Z130 65),(R Z1768 u33 33),(R (R Z2805 u86 86) u114 114),Z4103⟩,⟨(R u90 Z491 90),Z2021,(R Z3225 u128 128),(R u90 Z491 90)⟩,⟨Z963,Z2235,Z3632,Z963⟩,⟨Z1342,(R (R Z2616 u55 55) u59 59),Z3883,Z1342⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1826 98),(R u57 Z2922 57),(R (R Z4128 u45 45) u109 109)⟩,⟨Z558,Z2054,Z3317,Z558⟩,⟨Z1063,Z2265,Z3756,Z1063⟩,⟨(R (R Z1415 u26 26) u32 32),Z2664,Z3917,(R (R Z1415 u26 26) u32 32)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z1903 u97 97) u109 109),(R u127 Z3063 127),Z4163⟩,⟨(R u79 Z647 79),(R u98 Z2145 98),Z3432,(R u79 Z647 79)⟩,⟨(R Z1154 u55 55),Z2369,Z3806,(R Z1154 u55 55)⟩,⟨(R Z1495 u95 95),(R (R Z2722 u55 55) u61 61),Z3949,(R Z1495 u95 95)⟩⟩⟩,⟨⟨⟨Z88,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z2767,Z4046⟩,⟨(R u1 Z415 1),Z1985,Z3177,(R u1 Z415 1)⟩,⟨Z795,(R Z2217 u111 111),Z3577,Z795⟩,⟨(R (R Z1256 u17 17) u26 26),(R (R Z2482 u111 111) u128 128),Z3863,(R (R Z1256 u17 17) u26 26)⟩⟩,⟨⟨Z159,Z1780,(R Z2881 u55 55),Z4109⟩,⟨Z522,Z2031,(R u63 Z3235 63),Z522⟩,⟨(R (R Z967 u81 81) u84 84),Z2243,Z3641,(R (R Z967 u81 81) u84 84)⟩,⟨(R Z1367 u59 59),Z2628,Z3895,(R Z1367 u59 59)⟩⟩,⟨⟨Z261,(R u98 Z1836 98),(R (R (R u57 Z2938 57) u59 59) u61 61),Z4135⟩,⟨Z572,Z2063,Z3324,Z572⟩,⟨(R (R Z1070 u81 81) u86 86),Z2269,Z3762,(R (R Z1070 u81 81) u86 86)⟩,⟨(R u96 (R u90 Z1432 90) 96),(R Z2673 u50 50),Z3924,(R u96 (R u90 Z1432 90) 96)⟩⟩,⟨⟨(R u79 Z341 79),(R u34 Z1916 34),(R Z3092 u59 59),(R u79 Z341 79)⟩,⟨Z689,(R u98 Z2158 98),Z3491,Z689⟩,⟨Z1161,Z2375,Z3823,Z1161⟩,⟨Z1500,Z2732,Z3955,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u98 Z1735 98),(R Z2778 u50 50),Z4054⟩,⟨(R u65 Z443 65),(R (R Z2005 u111 111) u119 119),(R Z3200 u61 61),(R u65 Z443 65)⟩,⟨Z922,(R Z2222 u111 111),Z3589,Z922⟩,⟨(R u90 (R u82 Z1319 82) 90),Z2488,Z3873,(R u90 (R u82 Z1319 82) 90)⟩⟩,⟨⟨Z194,Z1790,Z2898,(R (R Z4114 u45 45) u109 109)⟩,⟨(R u79 Z543 79),Z2041,(R u127 Z3253 127),(R u79 Z543 79)⟩,⟨(R u18 Z986 18),Z2254,Z3661,(R u18 Z986 18)⟩,⟨(R Z1389 u95 95),(R Z2642 u119 119),Z3906,(R Z1389 u95 95)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u98 Z1840 98),(R u57 Z2971 57),Z4140⟩,⟨(R Z612 u80 80),Z2094,Z3331,(R Z612 u80 80)⟩,⟨(R u18 Z1087 18),Z2341,Z3784,(R u18 Z1087 18)⟩,⟨(R Z1469 u61 61),Z2690,Z3931,(R Z1469 u61 61)⟩⟩,⟨⟨Z345,(R u98 Z1936 98),Z3105,Z345⟩,⟨(R Z720 u80 80),Z2170,Z3500,(R Z720 u80 80)⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2380 u109 109),Z3829,(R (R Z1180 u95 95) u119 119)⟩,⟨(R u96 (R u90 Z1527 90) 96),Z2745,Z3960,(R u96 (R u90 Z1527 90) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1746,Z2787,Z4060⟩,⟨(R u65 Z450 65),(R (R Z2010 u111 111) u119 119),Z3212,(R u65 Z450 65)⟩,⟨(R Z941 u17 17),Z2229,Z3596,(R Z941 u17 17)⟩,⟨(R u90 (R u82 Z1329 82) 90),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z3879,(R u90 (R u82 Z1329 82) 90)⟩⟩,⟨⟨(R u65 Z225 65),(R Z1795 u97 97),(R (R Z2907 u119 119) u128 128),Z4122⟩,⟨(R u79 Z551 79),Z2045,(R u63 Z3267 63),(R u79 Z551 79)⟩,⟨Z1032,Z2258,Z3716,Z1032⟩,⟨Z1394,Z2647,Z3912,Z1394⟩⟩,⟨⟨Z310,Z1881,(R u127 Z3050 127),Z4157⟩,⟨(R Z617 u80 80),(R u34 Z2125 34),Z3341,(R Z617 u80 80)⟩,⟨Z1132,Z2348,Z3799,Z1132⟩,⟨Z1481,(R (R Z2699 u84 84) u114 114),Z3938,Z1481⟩⟩,⟨⟨Z377,(R u98 Z1948 98),(R Z3119 u128 128),Z377⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z2181,Z3540,(R (R (R u79 Z771 79) u80 80) u95 95)⟩,⟨(R u96 Z1216 96),Z2435,Z3835,(R u96 Z1216 96)⟩,⟨(R u96 (R u90 Z1539 90) 96),(R Z2749 u119 119),Z4025,(R u96 (R u90 Z1539 90) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u96 Z1643 96),Z2756,(R (R Z4040 u45 45) u109 109)⟩,⟨(R Z401 u80 80),(R Z1979 u55 55),(R u127 Z3154 127),(R Z401 u80 80)⟩,⟨Z788,Z2205,Z3572,Z788⟩,⟨Z1247,Z2460,Z3860,Z1247⟩⟩,⟨⟨Z139,Z1777,Z2859,(R (R Z4104 u45 45) u109 109)⟩,⟨Z512,Z2025,(R Z3226 u128 128),Z512⟩,⟨(R (R Z964 u81 81) u84 84),Z2236,Z3633,(R (R Z964 u81 81) u84 84)⟩,⟨(R Z1363 u59 59),(R (R Z2619 u55 55) u59 59),Z3884,(R Z1363 u59 59)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1827 98),(R (R (R u57 Z2933 57) u59 59) u61 61),(R (R Z4129 u45 45) u109 109)⟩,⟨Z562,Z2055,Z3318,Z562⟩,⟨Z1064,Z2266,Z3758,Z1064⟩,⟨(R u96 (R u90 Z1421 90) 96),Z2665,Z3918,(R u96 (R u90 Z1421 90) 96)⟩⟩,⟨⟨(R u79 Z335 79),Z1905,(R Z3068 u121 121),Z4164⟩,⟨(R u79 Z656 79),(R u98 Z2148 98),Z3437,(R u79 Z656 79)⟩,⟨(R Z1155 u55 55),Z2370,Z3810,(R Z1155 u55 55)⟩,⟨(R Z1496 u95 95),(R (R Z2724 u55 55) u61 61),Z3950,(R Z1496 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z2768,Z4048⟩,⟨(R u1 Z426 1),Z1988,Z3194,(R u1 Z426 1)⟩,⟨(R u18 Z890 18),(R Z2218 u111 111),Z3578,(R u18 Z890 18)⟩,⟨(R u90 Z1264 90),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3864,(R u90 Z1264 90)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1781,(R Z2883 u55 55),Z4110⟩,⟨Z528,Z2032,(R u63 Z3236 63),Z528⟩,⟨(R u18 Z974 18),Z2250,Z3642,(R u18 Z974 18)⟩,⟨Z1375,Z2636,Z3896,Z1375⟩⟩,⟨⟨Z277,(R u98 Z1837 98),Z2965,Z4136⟩,⟨Z588,Z2064,Z3325,Z588⟩,⟨(R (R Z1072 u81 81) u86 86),Z2271,Z3763,(R (R Z1072 u81 81) u86 86)⟩,⟨(R u96 (R u90 Z1433 90) 96),Z2678,Z3928,(R u96 (R u90 Z1433 90) 96)⟩⟩,⟨⟨Z342,(R u34 Z1917 34),(R Z3093 u59 59),Z342⟩,⟨Z707,(R u98 Z2160 98),Z3493,Z707⟩,⟨(R Z1176 u95 95),(R Z2377 u109 109),Z3826,(R Z1176 u95 95)⟩,⟨Z1510,Z2733,Z3956,Z1510⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u98 Z1736 98),(R Z2779 u50 50),(R (R Z4055 u45 45) u109 109)⟩,⟨(R u65 Z446 65),(R Z2006 u111 111),(R Z3201 u61 61),(R u65 Z446 65)⟩,⟨Z926,Z2223,Z3591,Z926⟩,⟨(R u90 (R u82 Z1323 82) 90),(R u57 Z2499 57),Z3874,(R u90 (R u82 Z1323 82) 90)⟩⟩,⟨⟨(R u1 Z207 1),Z1791,Z2901,Z4115⟩,⟨(R u79 Z544 79),Z2042,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u119 119) 127) u128 128),(R u79 Z544 79)⟩,⟨Z1023,Z2255,Z3684,Z1023⟩,⟨(R Z1390 u95 95),(R Z2643 u119 119),Z3907,(R Z1390 u95 95)⟩⟩,⟨⟨Z300,(R u98 Z1841 98),Z2977,Z4153⟩,⟨(R Z613 u80 80),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3333,(R Z613 u80 80)⟩,⟨(R u18 Z1094 18),Z2342,Z3787,(R u18 Z1094 18)⟩,⟨(R Z1470 u61 61),(R (R Z2695 u84 84) u114 114),Z3934,(R Z1470 u61 61)⟩⟩,⟨⟨(R u79 Z346 79),(R u98 Z1937 98),Z3107,(R u79 Z346 79)⟩,⟨(R Z721 u80 80),Z2171,Z3536,(R Z721 u80 80)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u63 Z2388 63),Z3830,(R (R Z1181 u95 95) u119 119)⟩,⟨(R u96 Z1529 96),Z2746,Z4017,(R u96 Z1529 96)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1751,Z2793,Z4061⟩,⟨(R u65 Z452 65),Z2011,Z3213,(R u65 Z452 65)⟩,⟨Z960,Z2230,Z3598,Z960⟩,⟨(R u90 (R u82 Z1331 82) 90),Z2594,Z3880,(R u90 (R u82 Z1331 82) 90)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1796 u97 97),(R (R Z2909 u119 119) u128 128),Z4123⟩,⟨(R u79 Z555 79),Z2046,(R u63 Z3269 63),(R u79 Z555 79)⟩,⟨Z1037,Z2259,Z3719,Z1037⟩,⟨Z1403,Z2652,Z3913,Z1403⟩⟩,⟨⟨(R u79 Z328 79),Z1882,(R u127 Z3051 127),Z4158⟩,⟨Z618,(R u34 Z2126 34),Z3397,Z618⟩,⟨Z1141,Z2349,Z3800,Z1141⟩,⟨Z1482,Z2700,Z3939,Z1482⟩⟩,⟨⟨Z385,(R u98 Z1949 98),(R Z3120 u128 128),Z385⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z2183,Z3542,(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨(R u96 Z1217 96),Z2450,Z3837,(R u96 Z1217 96)⟩,⟨(R u96 Z1542 96),(R Z2750 u119 119),Z4032,(R u96 Z1542 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u96 (R (R Z1653 u80 80) u95 95) 96),Z2757,Z4041⟩,⟨Z406,(R Z1982 u55 55),(R u127 Z3165 127),Z406⟩,⟨Z790,Z2211,Z3574,Z790⟩,⟨(R u57 Z1248 57),Z2461,Z3861,(R u57 Z1248 57)⟩⟩,⟨⟨Z146,Z1778,Z2871,Z4105⟩,⟨Z515,Z2027,(R Z3227 u128 128),Z515⟩,⟨(R (R Z965 u81 81) u84 84),Z2239,Z3635,(R (R Z965 u81 81) u84 84)⟩,⟨(R Z1364 u59 59),(R (R Z2620 u55 55) u59 59),Z3885,(R Z1364 u59 59)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1828 98),(R (R (R u57 Z2934 57) u59 59) u61 61),(R (R Z4131 u45 45) u109 109)⟩,⟨Z565,Z2057,Z3319,Z565⟩,⟨Z1065,Z2267,Z3759,Z1065⟩,⟨(R u96 Z1426 96),(R Z2670 u50 50),Z3922,(R u96 Z1426 96)⟩⟩,⟨⟨Z336,(R u34 Z1910 34),Z3071,Z4167⟩,⟨(R u79 Z658 79),(R u98 Z2154 98),Z3439,(R u79 Z658 79)⟩,⟨Z1156,Z2371,Z3813,Z1156⟩,⟨(R Z1497 u95 95),(R (R Z2726 u55 55) u61 61),(R (R Z3951 u45 45) u109 109),(R Z1497 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u34 Z1719 34),Z2769,Z4049⟩,⟨(R u65 Z434 65),Z1991,(R Z3198 u61 61),(R u65 Z434 65)⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50),(R Z2219 u111 111),Z3579,(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50)⟩,⟨(R u90 Z1267 90),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3866,(R u90 Z1267 90)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1782,(R Z2884 u55 55),Z4112⟩,⟨(R Z534 u15 15),Z2039,(R u63 Z3246 63),(R Z534 u15 15)⟩,⟨(R u18 Z983 18),Z2252,Z3644,(R u18 Z983 18)⟩,⟨Z1387,Z2640,Z3901,Z1387⟩⟩,⟨⟨Z282,(R u98 Z1838 98),(R u57 Z2966 57),Z4137⟩,⟨Z590,(R u57 Z2074 57),Z3327,Z590⟩,⟨(R (R Z1074 u81 81) u86 86),Z2273,Z3773,(R (R Z1074 u81 81) u86 86)⟩,⟨(R u96 Z1439 96),Z2679,Z3929,(R u96 Z1439 96)⟩⟩,⟨⟨(R u79 Z343 79),(R u34 Z1922 34),(R Z3094 u59 59),(R u79 Z343 79)⟩,⟨(R Z718 u80 80),(R u98 Z2161 98),Z3495,(R Z718 u80 80)⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2378 u109 109),Z3827,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1520,Z2743,Z3957,Z1520⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u98 Z1739 98),Z2781,Z4056⟩,⟨(R u65 Z447 65),(R (R Z2008 u111 111) u119 119),Z3209,(R u65 Z447 65)⟩,⟨Z934,Z2224,Z3593,Z934⟩,⟨(R u90 (R u82 Z1325 82) 90),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3875,(R u90 (R u82 Z1325 82) 90)⟩⟩,⟨⟨(R u1 Z213 1),Z1792,Z2904,Z4118⟩,⟨(R u79 Z545 79),Z2043,(R u63 Z3265 63),(R u79 Z545 79)⟩,⟨Z1025,Z2256,Z3686,Z1025⟩,⟨(R Z1392 u95 95),(R Z2645 u119 119),(R (R Z3908 u45 45) u109 109),(R Z1392 u95 95)⟩⟩,⟨⟨Z303,Z1862,(R u90 Z3007 90),Z4154⟩,⟨(R Z614 u80 80),(R (R (R Z2116 u97 97) u109 109) u121 121),Z3335,(R Z614 u80 80)⟩,⟨Z1129,Z2343,Z3789,Z1129⟩,⟨(R Z1471 u61 61),(R (R Z2696 u84 84) u114 114),Z3935,(R Z1471 u61 61)⟩⟩,⟨⟨Z349,(R u98 Z1942 98),Z3117,Z349⟩,⟨(R Z723 u80 80),Z2177,Z3538,(R Z723 u80 80)⟩,⟨Z1182,(R u63 Z2390 63),Z3832,Z1182⟩,⟨(R u96 Z1530 96),(R Z2747 u119 119),Z4023,(R u96 Z1530 96)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1763,(R (R Z2802 u86 86) u114 114),Z4063⟩,⟨Z460,Z2019,Z3223,Z460⟩,⟨Z961,Z2232,Z3613,Z961⟩,⟨(R u90 (R u82 Z1332 82) 90),Z2604,Z3881,(R u90 (R u82 Z1332 82) 90)⟩⟩,⟨⟨(R u65 Z232 65),(R u34 Z1802 34),(R (R Z2910 u119 119) u128 128),(R (R Z4124 u45 45) u109 109)⟩,⟨(R u79 Z556 79),Z2051,(R u63 Z3270 63),(R u79 Z556 79)⟩,⟨Z1038,Z2261,Z3721,Z1038⟩,⟨Z1404,Z2653,Z3914,Z1404⟩⟩,⟨⟨Z330,Z1894,(R u127 Z3061 127),Z4160⟩,⟨(R u79 Z645 79),(R u34 Z2128 34),Z3399,(R u79 Z645 79)⟩,⟨(R Z1151 u55 55),Z2367,Z3801,(R Z1151 u55 55)⟩,⟨Z1493,Z2707,Z3943,Z1493⟩⟩,⟨⟨Z386,(R u98 Z1950 98),(R Z3122 u128 128),Z386⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R Z2193 u59 59),Z3543,(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨(R u96 Z1228 96),Z2456,Z3854,(R u96 Z1228 96)⟩,⟨(R u63 Z1566 63),(R Z2752 u119 119),Z4034,(R u63 Z1566 63)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
