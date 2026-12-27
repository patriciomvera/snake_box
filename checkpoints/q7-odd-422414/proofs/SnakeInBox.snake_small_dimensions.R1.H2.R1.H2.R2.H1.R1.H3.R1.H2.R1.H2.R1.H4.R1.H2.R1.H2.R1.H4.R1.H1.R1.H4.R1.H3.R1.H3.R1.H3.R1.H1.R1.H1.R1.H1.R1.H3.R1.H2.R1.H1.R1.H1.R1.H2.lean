import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s2521676 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 131403384971407) (lf 1612345298024710182) (lf 1753174)) (node (lf 783713206245908618) (lf 172627285393434) (lf 1085498367919587504) (lf 783713206245908618)) (node (lf 972878684850651272) (lf 14027432139) (lf 3408175) (lf 972878684850651272)) (node (lf 100617059360903) (lf 1108003719927611542) (lf 3383707) (lf 100617059360903))) (node (node (lf 13356032135) (lf 11879686289) (lf 131957033337000) (lf 13356032135)) (node (lf 3422740499) (lf 2072733) (lf 135805122822326) (lf 3422740499)) (node (lf 12550660251) (lf 6510223437) (lf 3350935) (lf 12550660251)) (node (lf 15637749927) (lf 14765670602) (lf 1179664) (lf 15637749927))) (node (node (lf 5033385995) (lf 7852171315) (lf 1941613) (lf 5033385995)) (node (lf 17044108140563) (lf 127008023044231) (lf 3227907) (lf 17044108140563)) (node (lf 10551960965571011592206) (lf 5839167571) (lf 3490135) (lf 10551960965571011592206)) (node (lf 129204361732267) (lf 16980353181) (lf 126454307012636) (lf 129204361732267))) (node (node (lf 1171471) (lf 1107986675685277862) (lf 16175194343) (lf 1171471)) (node (lf 118209782161559) (lf 1663051) (lf 3522845) (lf 118209782161559)) (node (lf 1417385) (lf 16443449557) (lf 3457387) (lf 1417385)) (node (lf 11879686315) (lf 106390194929471084095471648) (lf 102266795671606) (lf 11879686315)))) (node (node (node (lf 9799024774) (lf 1071953480082833550) (lf 9076843046387410583718) (lf 1835104)) (node (lf 82208726765350394861289480) (lf 12550824091) (lf 203417436569682) (lf 82208726765350394861289480)) (node (lf 32437673615379) (lf 14832771277) (lf 3522863) (lf 32437673615379)) (node (lf 819750800968704134) (lf 53332287348761) (lf 3506559) (lf 819750800968704134))) (node (node (lf 92919001325703) (lf 16174686353) (lf 1630362445917274154) (lf 92919001325703)) (node (lf 10403094675) (lf 178126521466952) (lf 1711438235534458972) (lf 10403094675)) (node (lf 10478164982626875818004) (lf 7583965201) (lf 3260741) (lf 10478164982626875818004)) (node (lf 12416524425) (lf 14094516378) (lf 102264782405656) (lf 12416524425))) (node (node (lf 13624254603) (lf 1515701) (lf 68727060930637) (lf 13624254603)) (node (lf 47832447000599) (lf 7047028807) (lf 3416479) (lf 47832447000599)) (node (lf 87421510402190) (lf 14430134419) (lf 3408225) (lf 87421510402190)) (node (lf 129205167055019) (lf 123709890863261) (lf 138548935098396) (lf 129205167055019))) (node (node (lf 2080497675) (lf 1515577) (lf 16040911023) (lf 2080497675)) (node (lf 100615985488007) (lf 1486246156249423882) (lf 3473695) (lf 100615985488007)) (node (lf 1368103) (lf 48934106488855) (lf 3391859) (lf 1368103)) (node (lf 15906250925) (lf 15101296856) (lf 128655075131446) (lf 15906250925)))) (node (node (node (lf 9597689991) (lf 62125695688721) (lf 62129454243913) (lf 1884262)) (node (lf 114908697059469) (lf 1532085) (lf 2007157) (lf 114908697059469)) (node (lf 87421711769739) (lf 14832738445) (lf 3506487) (lf 87421711769739)) (node (lf 3825541159) (lf 123709622509769) (lf 86871082516496) (lf 3825541159))) (node (node (lf 900812294115631238) (lf 3959873587) (lf 130307900137643) (lf 900812294115631238)) (node (lf 14161240211) (lf 14228750536) (lf 2023663) (lf 14161240211)) (node (lf 990878240020267148) (lf 132505178579089) (lf 3342667) (lf 990878240020267148)) (node (lf 32438747504683) (lf 68725987057693) (lf 131951596797976) (lf 32438747504683))) (node (node (lf 11476885643) (lf 1499191) (lf 132507057873069) (lf 11476885643)) (node (lf 47830836371463) (lf 15638012103) (lf 3547567) (lf 47830836371463)) (node (lf 18144022437905) (lf 6241820755) (lf 3309923) (lf 18144022437905)) (node (lf 1053944579064430763) (lf 794719) (lf 123155906297886) (lf 1053944579064430763))) (node (node (lf 96216999387275) (lf 12416639145) (lf 13577380161132188991568) (lf 96216999387275)) (node (lf 7896026205551489900690) (lf 128656552321162) (lf 3309861) (lf 7896026205551489900690)) (node (lf 56628003266567) (lf 135804250415315) (lf 3252619) (lf 56628003266567)) (node (lf 1433647) (lf 1859683) (lf 117660227125306) (lf 1433647)))) (node (node (node (lf 11208351879) (lf 132503030849705) (lf 132506789404873) (lf 2064508)) (node (lf 936845489248256140) (lf 1482909) (lf 16443408564) (lf 936845489248256140)) (node (lf 102815008776339) (lf 1504253957957566478) (lf 3440955) (lf 102815008776339)) (node (lf 7046897705) (lf 977398781112287384) (lf 123154966773776) (lf 7046897705))) (node (node (lf 2885787659) (lf 102816619585683) (lf 8781713157805590528170) (lf 2885787659)) (node (lf 117108525670547) (lf 5839052807) (lf 8657969249) (lf 117108525670547)) (node (lf 17044242358287) (lf 132506252353681) (lf 3490127) (lf 17044242358287)) (node (lf 58827026554891) (lf 16980386013) (lf 100066027552796) (lf 58827026554891))) (node (node (lf 24740957921293) (lf 1396146674501828630) (lf 1080994218401956012) (lf 24740957921293)) (node (lf 87421443301511) (lf 14027399305) (lf 3211543) (lf 87421443301511)) (node (lf 53328528777241) (lf 7852433429) (lf 3211625) (lf 53328528777241)) (node (lf 3288703019) (lf 778271) (lf 1294366) (lf 3288703019))) (node (node (lf 96217938911371) (lf 833265998702641304) (lf 132507057856689) (lf 96217938911371)) (node (lf 828746454143238280) (lf 6241787981) (lf 3162411) (lf 828746454143238280)) (node (lf 96218610196615) (lf 1108004270019068102) (lf 3375485) (lf 96218610196615)) (node (lf 1360113478899417102) (lf 1917155) (lf 1523770) (lf 1360113478899417102))))) (node (node (node (node (lf 1138823) (lf 792729753094504590) (lf 9076870068535266394310) (lf 138552827412566)) (node (lf 783713206245908614) (lf 172627285327898) (lf 1085498367919390896) (lf 783713206245908614)) (node (lf 1269787) (lf 14832738507) (lf 3440943) (lf 1269787)) (node (lf 127005875364007) (lf 1777753) (lf 3408255) (lf 127005875364007))) (node (node (lf 7305658333200028598407) (lf 16174686381) (lf 1925227) (lf 7305658333200028598407)) (node (lf 5570224147) (lf 1135009372759752860) (lf 2072701) (lf 5570224147)) (node (lf 12550627475) (lf 6510223433) (lf 3547567) (lf 12550627475)) (node (lf 12416589993) (lf 120960373571738) (lf 85772107743256) (lf 12416589993))) (node (node (lf 5033517067) (lf 7852204085) (lf 68727060930667) (lf 5033517067)) (node (lf 17044108140551) (lf 117661167575174) (lf 3293443) (lf 17044108140551)) (node (lf 10671571094) (lf 5839151123) (lf 3342685) (lf 10671571094)) (node (lf 102815948431499) (lf 139103322218709) (lf 128653330300956) (lf 102815948431499))) (node (node (lf 25840603766799) (lf 1107986675685277846) (lf 16175194287) (lf 25840603766799)) (node (lf 100615985488019) (lf 7181279307) (lf 3359007) (lf 100615985488019)) (node (lf 1482921) (lf 14564368533) (lf 3285391) (lf 1482921)) (node (lf 1417387) (lf 106390194929471083827036192) (lf 117659958689846) (lf 1417387)))) (node (node (node (lf 1543626759) (lf 1071952929991475342) (lf 9076870068535266164902) (lf 138553498501216)) (node (lf 82209907356971112272592904) (lf 12550758555) (lf 203417436569650) (lf 82209907356971112272592904)) (node (lf 32437673615371) (lf 15906513101) (lf 3408183) (lf 32437673615371)) (node (lf 1035923583082487942) (lf 53332287332377) (lf 3539327) (lf 1035923583082487942))) (node (node (lf 110511187370119) (lf 8855234388183685070992) (lf 1630361895557480490) (lf 110511187370119)) (node (lf 12013723795) (lf 1679561) (lf 16980484317) (lf 12013723795)) (node (lf 10478164982626875817996) (lf 62128917192721) (lf 3293509) (lf 10478164982626875817996)) (node (lf 15637881001) (lf 1810525) (lf 117657945423896) (lf 15637881001))) (node (node (lf 10403045515) (lf 12416622741) (lf 68727060930605) (lf 10403045515)) (node (lf 30238650327059) (lf 5973352521) (lf 3449251) (lf 30238650327059)) (node (lf 18144022470681) (lf 117661972979858) (lf 3490145) (lf 18144022470681)) (node (lf 129204361715851) (lf 139103322218653) (lf 100066161770526) (lf 129204361715851))) (node (node (lf 2080497671) (lf 31339772813337) (lf 1080995317913796782) (lf 2080497671)) (node (lf 118208171532423) (lf 15772262603) (lf 3490079) (lf 118208171532423)) (node (lf 30239724216359) (lf 12617996333166656897094) (lf 3424627) (lf 30239724216359)) (node (lf 1417357) (lf 15101296848) (lf 131953610063926) (lf 1417357)))) (node (node (node (lf 11208302727) (lf 11879702701) (lf 62129454243881) (lf 1917034)) (node (lf 97316511015049) (lf 1532077) (lf 8389566549) (lf 97316511015049)) (node (lf 10671595675) (lf 5436432455) (lf 3522871) (lf 10671595675)) (node (lf 7046766631) (lf 123709622509721) (lf 100065222246416) (lf 7046766631))) (node (node (lf 900812294652502150) (lf 3691405331) (lf 131407411765419) (lf 900812294652502150)) (node (lf 14161436819) (lf 1630279) (lf 2015470) (lf 14161436819)) (node (lf 1302559) (lf 132506252353737) (lf 3359055) (lf 1302559)) (node (lf 58827831877675) (lf 12839492372788570325020) (lf 1245208) (lf 58827831877675))) (node (node (lf 13624369291) (lf 31339772796967) (lf 139104127639757) (lf 13624369291)) (node (lf 47832447049751) (lf 13490512009) (lf 3383707) (lf 47832447049751)) (node (lf 53328528793625) (lf 7852433491) (lf 3342691) (lf 53328528793625)) (node (lf 1053937981860438154) (lf 6510338079) (lf 126454441230366) (lf 1053937981860438154))) (node (node (lf 87420906365063) (lf 12416639129) (lf 13577380161132188794928) (lf 87420906365063)) (node (lf 7896026202252887867526) (lf 5436448843) (lf 3326245) (lf 7896026202252887867526)) (node (lf 56628540137479) (lf 119311441748119) (lf 3449251) (lf 56628540137479)) (node (lf 26941189349415) (lf 7181492323) (lf 123157785346106) (lf 26941189349415)))) (node (node (node (lf 13355835527) (lf 11879702673) (lf 132506789404841) (lf 13355835527)) (node (lf 936845489248256136) (lf 2072757) (lf 16577781975) (lf 936845489248256136)) (node (lf 10671579283) (lf 1504253957957533710) (lf 3473723) (lf 10671579283)) (node (lf 11879653543) (lf 1008925627771322520) (lf 126453501706256) (lf 11879653543))) (node (node (lf 1812062219) (lf 100067639189650) (lf 1071986469458493610) (lf 1812062219)) (node (lf 954862087250813074) (lf 12027736550504451858438) (lf 3162371) (lf 954862087250813074)) (node (lf 10551960966121102983190) (lf 1080987069898653896) (lf 3539279) (lf 10551960966121102983190)) (node (lf 58827831861259) (lf 15101304989) (lf 102265050841116) (lf 58827831861259))) (node (node (lf 9887797121270329483274) (lf 1396146674501730326) (lf 1135037413930401964) (lf 9887797121270329483274)) (node (lf 100615985504407) (lf 15638143177) (lf 3244315) (lf 100615985504407)) (node (lf 53328528777233) (lf 14564368595) (lf 3309929) (lf 53328528777233)) (node (lf 3020251149) (lf 1843297) (lf 138549069316126) (lf 3020251149))) (node (node (lf 96217938911367) (lf 1531963) (lf 132507057660081) (lf 96217938911367)) (node (lf 972861642219094152) (lf 5436448781) (lf 3309867) (lf 972861642219094152)) (node (lf 127005338443943) (lf 972895731106496662) (lf 3391869) (lf 127005338443943)) (node (lf 1360113478899384334) (lf 1892455) (lf 126458199326806) (lf 1360113478899384334))))) (node (node (node (node (lf 1204359) (lf 1071953480082866342) (lf 9076870068535266394278) (lf 126458870415456)) (node (lf 783713206178758790) (lf 1414162721943142426) (lf 1085498367650955440) (lf 783713206178758790)) (node (lf 32437673631771) (lf 15906480331) (lf 3457327) (lf 32437673631771)) (node (lf 127005338427527) (lf 53332287348821) (lf 3441023) (lf 127005338427527))) (node (node (lf 1122313) (lf 11879653521) (lf 1630362445917470794) (lf 1122313)) (node (lf 5570256915) (lf 1515697) (lf 1711438235534524524) (lf 5570256915)) (node (lf 12550627467) (lf 7584096337) (lf 3178821) (lf 12550627467)) (node (lf 11879653513) (lf 14765670554) (lf 86871619387416) (lf 11879653513))) (node (node (lf 9597722763) (lf 12416622771) (lf 62129722712141) (lf 9597722763)) (node (lf 30238650343447) (lf 126457260597382) (lf 3326211) (lf 30238650343447)) (node (lf 10671571086) (lf 1522263958689046546) (lf 3318163) (lf 10671571086)) (node (lf 129205167038635) (lf 123709890928797) (lf 131951865233436) (lf 129205167038635))) (node (node (lf 2080514063) (lf 1107986675685179542) (lf 16040943847) (lf 2080514063)) (node (lf 118208171532435) (lf 5167996939) (lf 3408159) (lf 118208171532435)) (node (lf 1482925) (lf 14832803989) (lf 3375473) (lf 1482925)) (node (lf 15906218155) (lf 123709890961617) (lf 123157516910646) (lf 15906218155)))) (node (node (node (lf 2617368583) (lf 1450033) (lf 9076870067985174806694) (lf 128658296356966)) (node (lf 82209907429036952849072140) (lf 102816351084699) (lf 203417436438578) (lf 82209907429036952849072140)) (node (lf 10404224881745549475850) (lf 14027432077) (lf 3424567) (lf 10404224881745549475850)) (node (lf 1035927981128999046) (lf 53332287234073) (lf 83572547584016) (lf 1035927981128999046))) (node (node (lf 110512261177481) (lf 1466419) (lf 130307900334283) (lf 110512261177481)) (node (lf 14161207443) (lf 1745097) (lf 139104597410012) (lf 14161207443)) (node (lf 10537361557) (lf 132506252353741) (lf 3342661) (lf 10537361557)) (node (lf 8560118009301034123400) (lf 68725987057749) (lf 123155503644696) (lf 8560118009301034123400))) (node (node (lf 11476787339) (lf 1482901) (lf 139104396091627) (lf 11476787339)) (node (lf 47832446984211) (lf 14027399367) (lf 3482023) (lf 47832446984211)) (node (lf 18144022470673) (lf 1744981) (lf 3514795) (lf 18144022470673)) (node (lf 129205167022219) (lf 9298167940976408625308) (lf 102265185058846) (lf 129205167022219))) (node (node (lf 3154370575) (lf 31339772715033) (lf 1974385) (lf 3154370575)) (node (lf 118209782210711) (lf 13758980235) (lf 3522847) (lf 118209782210711)) (node (lf 30239724199943) (lf 12617996333166656897046) (lf 3277173) (lf 30239724199943)) (node (lf 1941677) (lf 15101264080) (lf 1490998) (lf 1941677)))) (node (node (node (lf 13355786375) (lf 11879702697) (lf 1621353597059530792) (lf 1966192)) (node (lf 792713258540826760) (lf 1532061) (lf 8389566517) (lf 792713258540826760)) (node (lf 10537361547) (lf 5436399631) (lf 3359035) (lf 10537361547)) (node (lf 3825606697) (lf 123709622493337) (lf 102264245534736) (lf 3825606697))) (node (node (lf 1138699) (lf 102816619602099) (lf 1071986469458690250) (lf 1138699)) (node (lf 15944596496403) (lf 5839069255) (lf 8658067569) (lf 15944596496403)) (node (lf 18144022454295) (lf 123709085524113) (lf 3408207) (lf 18144022454295)) (node (lf 32438747488267) (lf 15101305045) (lf 138548666662936) (lf 32438747488267))) (node (node (lf 13624500363) (lf 31339772698647) (lf 139104127639725) (lf 13624500363)) (node (lf 84023517546404981246148614) (lf 14564335817) (lf 3244301) (lf 84023517546404981246148614)) (node (lf 53328528793617) (lf 6241853525) (lf 3424615) (lf 53328528793617)) (node (lf 1053944578930204810) (lf 778327) (lf 128653464518686) (lf 1053944578930204810))) (node (node (lf 96216999387271) (lf 12416622745) (lf 13577380161131920359472) (lf 96216999387271)) (node (lf 7896026205551489900678) (lf 6241755211) (lf 3211559) (lf 7896026205551489900678)) (node (lf 10847144907794660253702) (lf 119311441649815) (lf 3187075) (lf 10847144907794660253702)) (node (lf 25841409253391) (lf 194620672491619) (lf 126456320278586) (lf 25841409253391)))) (node (node (node (lf 11208417415) (lf 16174686383) (lf 132506789159081) (lf 11208417415)) (node (lf 936845489248239752) (lf 1417373) (lf 16577781943) (lf 936845489248239752)) (node (lf 102815008776331) (lf 1504253957554880526) (lf 3506491) (lf 102815008776331)) (node (lf 12416524455) (lf 14832787611) (lf 128652524994576) (lf 12416524455))) (node (node (lf 5033287691) (lf 102266662445202) (lf 1062978719843958954) (lf 5033287691)) (node (lf 954862087519248530) (lf 127008023060679) (lf 3187075) (lf 954862087519248530)) (node (lf 10551960966121102983182) (lf 1080978823225868432) (lf 3342675) (lf 10551960966121102983182)) (node (lf 10994736881380184383498) (lf 16980353237) (lf 117658213859356) (lf 10994736881380184383498))) (node (node (lf 918828891648401546) (lf 1396146124410372118) (lf 1135039063399170220) (lf 918828891648401546)) (node (lf 118208171548823) (lf 14564270217) (lf 3375389) (lf 118208171548823)) (node (lf 53328528744465) (lf 14832804051) (lf 3342697) (lf 53328528744465)) (node (lf 7315234829) (lf 106390194929471084095537232) (lf 117659421818926) (lf 7315234829))) (node (node (lf 711647915559436422) (lf 32439015923739) (lf 132506789224625) (lf 711647915559436422)) (node (lf 972878684850667668) (lf 7315628109) (lf 3457325) (lf 972878684850667668)) (node (lf 100616656707719) (lf 1108004270019068054) (lf 3416479) (lf 100616656707719)) (node (lf 1360112928808026126) (lf 1612345848116297798) (lf 128657222615126) (lf 1360112928808026126))))) (node (node (node (node (lf 1204363) (lf 1071953480082866318) (lf 8781695141208057757862) (lf 131956428636256)) (node (lf 1187857) (lf 12550824107) (lf 1085497268139327664) (lf 1187857)) (node (lf 32437539397651) (lf 13758980237) (lf 3506479) (lf 32437539397651)) (node (lf 127005875298439) (lf 53332287348809) (lf 3473791) (lf 127005875298439))) (node (node (lf 92918464454791) (lf 16174686377) (lf 1630362445917470762) (lf 92918464454791)) (node (lf 10134659219) (lf 1507504) (lf 1711438235534524508) (lf 10134659219)) (node (lf 6862900449933387776138) (lf 6510223377) (lf 3195205) (lf 6862900449933387776138)) (node (lf 15637815465) (lf 14765605018) (lf 100065759117336) (lf 15637815465))) (node (node (lf 10403029131) (lf 1482931) (lf 62129722712109) (lf 10403029131)) (node (lf 47830836387863) (lf 1646665) (lf 3350935) (lf 47830836387863)) (node (lf 10671538318) (lf 14430150867) (lf 3375457) (lf 10671538318)) (node (lf 102816082649227) (lf 139103322218701) (lf 1277980) (lf 102816082649227))) (node (node (lf 3154255887) (lf 1107986125593821334) (lf 16040943791) (lf 3154255887)) (node (lf 118209782145171) (lf 7181262859) (lf 3440927) (lf 118209782145171)) (node (lf 12081004712) (lf 1761367) (lf 3482023) (lf 12081004712)) (node (lf 1450157) (lf 123709823844560) (lf 126456051843126) (lf 1450157)))) (node (node (node (lf 4765048839) (lf 26941189365777) (lf 1908841) (lf 131956831289446)) (node (lf 82209907429036952849072136) (lf 102816283967642) (lf 203416228479026) (lf 82209907429036952849072136)) (node (lf 87421711769747) (lf 15906611405) (lf 3473719) (lf 87421711769747)) (node (lf 1384489) (lf 123709622509781) (lf 85771570872336) (lf 1384489))) (node (node (lf 110512261243017) (lf 3691421747) (lf 130307900334251) (lf 110512261243017)) (node (lf 12013756563) (lf 1745101) (lf 25636634718) (lf 12013756563)) (node (lf 14832345237) (lf 123709085556881) (lf 3211591) (lf 14832345237)) (node (lf 1400875) (lf 68725987057741) (lf 126454038577176) (lf 1400875))) (node (node (lf 13624270987) (lf 2007221) (lf 132507057873101) (lf 13624270987)) (node (lf 30238650327047) (lf 14564270279) (lf 3514795) (lf 30238650327047)) (node (lf 53328528793629) (lf 5973385299) (lf 3539297) (lf 53328528793629)) (node (lf 837765199746654346) (lf 6510338135) (lf 117658348077086) (lf 837765199746654346))) (node (node (lf 87420906365067) (lf 12416639157) (lf 70926084186193) (lf 87420906365067)) (node (lf 118209782145159) (lf 15772246155) (lf 3178789) (lf 118209782145159)) (node (lf 56628540203047) (lf 12617996333166656798742) (lf 3342709) (lf 56628540203047)) (node (lf 15906218125) (lf 123709823844560) (lf 138550679928886) (lf 15906218125)))) (node (node (node (lf 10134610055) (lf 97318524493969) (lf 1621357445551554600) (lf 138554572243056)) (node (lf 7674638247921714299016) (lf 2072763) (lf 1675407238955171892) (lf 7674638247921714299016)) (node (lf 12550643867) (lf 1504253957957566534) (lf 3391803) (lf 12550643867)) (node (lf 7046832169) (lf 123709622395033) (lf 117657408552976) (lf 7046832169))) (node (node (lf 1006739467) (lf 102816485367955) (lf 1071986469458690218) (lf 1006739467)) (node (lf 29139004497941) (lf 6912925767) (lf 8658067553) (lf 29139004497941)) (node (lf 18144022454287) (lf 132505178546321) (lf 3457359) (lf 18144022454287)) (node (lf 58827831894059) (lf 15101305037) (lf 86871887822876) (lf 58827831894059))) (node (node (lf 15944059559947) (lf 1396146674501828646) (lf 130307900154029) (lf 15944059559947)) (node (lf 87421443301523) (lf 15638077641) (lf 3457297) (lf 87421443301523)) (node (lf 18143888220177) (lf 7852499029) (lf 3457383) (lf 18143888220177)) (node (lf 1417261) (lf 6376054815) (lf 131951999451166) (lf 1417261))) (node (node (lf 96217938927759) (lf 12416524441) (lf 132507057856721) (lf 96217938927759)) (node (lf 1253401) (lf 7315497035) (lf 3309863) (lf 1253401)) (node (lf 100617059377319) (lf 135804116164759) (lf 3219847) (lf 100617059377319)) (node (lf 1360113478899417126) (lf 1884387) (lf 131953878499386) (lf 1360113478899417126)))) (node (node (node (lf 13355901063) (lf 132503030849681) (lf 128108541313192) (lf 13355901063)) (node (lf 1543675923) (lf 2072749) (lf 16577650871) (lf 1543675923)) (node (lf 10671579275) (lf 1712209) (lf 3522875) (lf 10671579275)) (node (lf 11342766217) (lf 14832722075) (lf 131951059927056) (lf 11342766217))) (node (node (lf 2885902347) (lf 1482805) (lf 1071985919098699946) (lf 2885902347)) (node (lf 1237015) (lf 118210990497927) (lf 3195139) (lf 1237015)) (node (lf 10551960966121102950414) (lf 1728595) (lf 3424599) (lf 10551960966121102950414)) (node (lf 102816082665643) (lf 16980353229) (lf 123155772080156) (lf 102816082665643))) (node (node (lf 918828892453707914) (lf 828762948696850582) (lf 16175194347) (lf 918828892453707914)) (node (lf 100615582834823) (lf 15638012041) (lf 3490077) (lf 100615582834823)) (node (lf 160532187676712) (lf 14832836821) (lf 3391851) (lf 160532187676712)) (node (lf 11068532859376786292748) (lf 106390194929471084095537184) (lf 1425454) (lf 11068532859376786292748))) (node (node (lf 783705509597364358) (lf 172627285393450) (lf 1085498367919587536) (lf 783705509597364358)) (node (lf 972878684850667656) (lf 7315496973) (lf 3359023) (lf 972878684850667656)) (node (lf 127005875314855) (lf 1108004270018969750) (lf 3359103) (lf 127005875314855)) (node (lf 131403519221931) (lf 1612345848116297766) (lf 131955757547606) (lf 131403519221931))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x7e230dc2d50561 0x1604271461d80c6 0x187e2b9850289c7 0x13fa310c2d50735) (w 0x138c2a344ff8b02 0x12ba312c13f0c47 0x151a269c4d30afe 0x16042bf46278b02)) (q (w 0xf8c314c4af0a8e 0x14562c085148c57 0x10042abc4cd0aad 0x18be180861a8c5b) (w 0x18c62bf85810ac9 0x82a319c4d109d9 0x5bc0fb46358392 0x13fe27f85648c6f))) (q (q (w 0x162a2c4c589095d 0x13b627684af09a2 0x18e6282856709d1 0x52231dc1b703f1) (w 0xaf40c5463d81da 0x113423f463f8042 0xfac1ad862e8c83 0x190e1d383a507d2)) (q (w 0x127c25946458772 0x192613a81668c8f 0x12ca325c21d054d 0x3740a1464d8936) (w 0x152e2a6854a8c9f 0xa9a29bc5670a6d 0xccc1f64651844e 0x14e62a685388ca7)))) (q (q (q (w 0x145a265c4cb0a19 0x195e27286558afa 0xa9c32cc1e70545 0xaa4263852c8cb7) (w 0x1614257465d89e6 0xf1c1e182b08b0b 0x192613b86488cbf 0x173a266c4cd0a09)) (q (w 0x22330c3d907aa 0x199608d8663823e 0x1442333c49f04c5 0x13ac12d8669899e) (w 0x14fe2b9853e8cd7 0x139a336c36f09ce 0xc2c256466f8996 0x161a338c2b10932))) (q (q (w 0x141625785050ace 0x36c07c467383f6 0x1344284467584e6 0x19de33883ea8a13) (w 0x9721dfc3bf0561 0x15f42bd46798462 0x133e26784ea8af7 0xaa2275c21302cd)) (q (w 0x131c279467b8a4a 0x15a424644c782be 0x1e40a2448d8992 0x35e06b81428993) (w 0x142a275c21509d5 0x97414084f38caa 0xa0233fc2310cfb 0x46c0a146818462))))) (q (q (q (q (w 0x22342c0e30d07 0xee41d246878236 0x151c2c085328d13 0x160610e85de8a67) (w 0x13a2345c4b50c2a 0x12dc304468d8a6e 0x1a4625c86088d1f 0x1432349c29f02cd)) (q (w 0x4bc05e450d8c3e 0x4fa097c24d06ca 0x29c09743658cda 0x40407f83e9025f) (w 0x2a409680bc8c3f 0x187c0a18363049a 0x4b613980db0cea 0x4fa30fc3d90bb1))) (q (q (w 0x107a336c1fb0c72 0x1a56241848105ae 0x17d42e981050b81 0x13b6276813e8b83) (w 0x1212348c6910c29 0x117234bc2d505b6 0x6dc14146998616 0x5840b282788d37)) (q (w 0x15ae2b9856a8d3b 0x1104240469f8a32 0xea418182f08d43 0x9241514303874a) (w 0x1a9609081448d47 0x1a9e07580e50011 0x1822341c0e50d05 0x143412b46a987a2)))) (q (q (q (w 0x78c0e9450d83fa 0x15d425d46ab851e 0x57c00084ef0d5b 0x15a62be85688d5f) (w 0x50a358c3490605 0x6dc0fe46b381ca 0x1ade07181428d6b 0xc235cc3630179)) (q (w 0x12ec00042dd85ba 0x44c0a244bb897a 0x19fe0b7867e897b 0x14020f0c1e103a9) (w 0xf32280c5170afa 0x8c412c43cd86ba 0x5840b182a28a2f 0x17e40db85de8d77))) (q (q (w 0x1346268851e8d7b 0x15e228fc16f0801 0x113421b46bf8a2a 0x1b0e27982568d83) (w 0x22362c44d0959 0x1340a246c780f6 0xfda365c0510d93 0xef41df46cd893a)) (q (w 0xefe09183a4877b 0x146c2b0c5670ac1 0x78c0f382068d9f 0x66c00e818c8da3) (w 0x1b4e25882070416 0x109a2afc57d0abd 0x9fa2bec2830d9e 0x13fc0fc46cf89a2)))))) (q (q (q (q (q (w 0x1b560b4840689ff 0x12a236bc121051d 0xb3c16246d98886 0x1b6e1c0837d058b) (w 0x155236ec44308e5 0xedc15845558ae6 0x1b7e1db83a08ae7 0x1b8600e80210701)) (q (w 0x11fc24181a7083d 0xe3c1c882b08dc7 0x10f423283f68dcb 0x1ba61db86e48dcf) (w 0x82a375c3b50ae5 0x7b434c46ed8396 0x98c0ce818a8d33 0x92415346ef84ce))) (q (q (w 0x58c0b2822b0de3 0x435685248de7 0xd741f445258552 0x79c15346ad86fa) (w 0x1bde151869d0deb 0x1bcc37cc3330561 0x8ec14786f68df7 0x1e4037804d0df6)) (q (w 0xee41db81450012 0xdcc1f683e90776 0x19940a180ed01ba 0x51206ec3470692) (w 0xb34158437380de 0xed425883ed06f2 0x3741db86e5076e 0xb541c782b08df7)))) (q (q (q (w 0xe841f583e90602 0x99a06ec0dd0df6 0x1bcc33886f7047a 0xe741f586e5065a) (w 0x50c25881210226 0xdfc1c8839306b6 0x64039801b0702 0x14075814700f6)) (q (w 0xfa206ec4b101ba 0xe64379c3ed0612 0x12b237bc2ab055e 0x1bee158836108b2) (w 0x180237ec3350561 0x37606e86ff87aa 0x1c060a180170011 0xea232ec65d02bd))) (q (q (w 0xb541f447038696 0xd84256470587d6 0x1c1e1ad83a086c3 0x165a384c3d50bf9) (w 0xf542ee459787aa 0x1c2e1ea85fe8bbb 0xb0a016c02d0561 0xc4404b470d859e)) (q (w 0xcbc1f543118612 0x1c4631483de8e1f 0xbc2389c49b07ed 0x14e1d283a100a6) (w 0x19be12c866f027d 0x120238ac30f08b5 0x110c2124717844e 0x5416980328e33))))) (q (q (q (q (w 0xe5c1ca82b0802b 0x1be619686f885a7 0xc9c09e862307c5 0x41409d462380ca) (w 0x16340a685a28e37 0x96433485408e3b 0x1c7e11282a68cd3 0x12ba390c19b0315)) (q (w 0xec438845838b06 0x14b629682a88e47 0xf72392c1a9054d 0x15022bfc57f0c4e) (w 0x13442c545418a9a 0x1c9e25782850c4f 0x162c289c5230a25 0x512394c4af04b2))) (q (q (w 0x7c1be472b809e 0x9a4153401f86f2 0x1cbe289825c8e5b 0x984131801d0315) (w 0x1cce069813a8e63 0xf9e187830b07cd 0x1b7a318c631095d 0x14ac15446df85d6)) (q (w 0x10040c984168a57 0x15fc257419387fa 0x1cd609283a88aff 0x1b8a313c627095d) (w 0x189c140473788be 0xfac1af83ec8e73 0x50c02581468e77 0x1cfe032813c8e7b)))) (q (q (q (w 0x1bb23a0c2b30635 0xf6431146ed80f2 0x130e26180008c47 0x2262c4c50001) (w 0x130400044bf897e 0x1306277815e8003 0x77a0afc4f102bd 0x149c15441df89fa)) (q (w 0xaa629482a889df 0x12ba278c58b095d 0x159c26b44af8b0e 0x77e2b381de89af) (w 0x138226fc54d09bd 0x15d427c44e18a46 0x12fe2bb84be89f3 0x2277c57709dd))) (q (q (w 0x158c15440018ae2 0x130e2a284c28553 0x131227ec5450a55 0x119c37644c58a42) (w 0x148e1eb87328a43 0x1bba293c1550c45 0x1aaa294c005015a 0x11ca295c0070162)) (q (w 0x7a422d45458c62 0x11622a6c47f090a 0x114098445983da 0x2ea2b1c111028a) (w 0x50c09880a7049a 0x159e1e4870e8177 0xe922a2c4430a89 0x15c61b68103067e))))))) (q (q (q (q (q (q (w 0x4ea2bac3010741 0x12ca2bbc589099e 0x834396458788ca 0x188e0f2845c8b17) (w 0x12ca376c0190011 0x1cce23086ef893a 0x1bba3a1c4610c99 0x1cc0a346ef88ca)) (q (w 0x112c224865c8e8b 0xa9c0f3822a8893 0x11c631884708897 0x12b2318c0c709d9) (w 0x2cc294465d88b2 0x126612784988a53 0xa9c0f381a50455 0x12b23a3c12d04e6))) (q (q (w 0x14bc15d44998932 0x14be192857e8577 0x12641b0c35f06c1 0xacc19f83788aff) (w 0x120c16b848086f3 0x1d2e11484848e93 0x1d3617c82f5062d 0xc5c01e800b0989)) (q (w 0xbac21a403d8636 0xa640b34317889e 0x1d4611482a68e9f 0x1092320c45f0c81) (w 0x50a17ec2fd05ea 0xbbc1d347538242 0x103416884048eab 0x1d6624d85868eaf)))) (q (q (q (w 0x1d6e24d82c106fd 0xa3c3aec2470475 0xafe15f82b08ebf 0x190616a82db0c81) (w 0x1d861d380b10695 0xabc1db82eb0dbe 0x1d9605782628ec7 0x15323b3c6f907d5)) (q (w 0x2cc295476985b6 0x3fc09781008a57 0x1d9c1c783e8825f 0x118420c854c8ed7) (w 0xb841d3454d8556 0x1dbe17883a68edb 0x3fc08080a70179 0x10fc1878622814f))) (q (q (w 0x117c2594623886a 0x1dce31483e08ee3 0x101420180210311 0x994122823c8313) (w 0x3a40c3824584ce 0x1dd619f83a08807 0x186a3adc0ef0eb5 0x11fa30dc35f0612)) (q (w 0x1d841d04777889e 0x1d8431783ea8ec3 0x1de618f84848c5f 0x4ea3bbc6f90eed) (w 0xc141d0477b818a 0x7940e7477d861e 0x123c120849683cb 0x114c24c42418912))))) (q (q (q (q (w 0x34c09f44538562 0x1dfe05783a48913 0x113432083610561 0x1c5e20d87168c83) (w 0x114a0ddc1bb0855 0xee41f544538cbe 0x1e0e062866e8f03 0x1d9a3c2c35b00a5)) (q (w 0xed41f44787876e 0x47c0a247898df2 0x3f23c6c06f0f17 0x24c225478f849a) (w 0x1e4607f8147034a 0x6f23c9c0ad0011 0xdfa260c4c109f2 0x1d041bf44f98726))) (q (q (w 0x1e560e6828e8e83 0x1e5e084810b0989 0xf261e483c50561 0xa3a3ccc1210751) (w 0x874102479b848e 0x1e7e03a82088f3b 0x15ca3d0c21f040d 0x784105457386be)) (q (w 0x2c41d041e18412 0x31c1b240b1874e 0x87e10f820886cb 0x1e8e1af835b0749) (w 0x46608e81190011 0x8943d2c277054d 0x1ea614e874e8f4f 0x59a3d5c17b0409)))) (q (q (q (w 0x1ebe14987ad8522 0x1ec609881eb00b9 0x16da3d9c27702cd 0x1afc36c47b582b6) (w 0x5a40fd46bf8d36 0x7e23dcc5090f6f 0x6dc27f47bb8a12 0x2ac00444ff8dba)) (q (w 0x1ef634180088dbb 0x12ca3dfc1c70ebd 0xbc41d147c188c6 0x1f1611882568f87) (w 0xa023e3c5010505 0xc3c22e46c38d86 0x1406280827e8f93 0x79621f81e50869))) (q (q (w 0x58c0ce823d04c5 0x10e23e5c2450316 0x14240fb443987ee 0xb6c168837e83ef) (w 0x1f3623584b285a3 0x16e00084d500b5 0xe041be801b0589 0xe9c187843c858b)) (q (w 0x7b422e44d585d6 0x1f2c00c82448f9f 0x140628081fc8fa3 0x1f4e08d80ad0291) (w 0x1f5607480e30011 0x1f5e1d3835d0695 0x1c07947358e6a 0x1f5c1d440f38006)))))) (q (q (q (q (q (w 0x1f660b786048faf 0x5123edc2470479 0x16435747dd8222 0xc1421f405780ae) (w 0x1b42c84305886e 0xadc18d47df80ce 0x1f8e03684ec8fc3 0xdb23ecc7d90bc9)) (q (w 0xedc1d347e581a6 0x34c33747e785d6 0x1fa619283188cdf 0x1f3e18287cf086d) (w 0x13ea367c6cf09e1 0x1ec0a344fb8986 0x35a3f6c0d90fd7 0x12c37647ef8236))) (q (q (w 0x22376c207040a 0x118c10247f1838e 0x1214185845a8fe7 0xd241bd47f58902) (w 0x1b1e03c86c68fef 0x1fe613380af0d6d 0x1fee0d1819d0409 0x119c0e08455086d)) (q (w 0x52603d814888ab 0x102c204846507f1 0x68c0ce82028817 0xb46168841e8ffb) (w 0x12ca3ffc6f90909 0x19940a1480188d2 0x1134240480381da 0x201e0ce818c900b)))) (q (q (q (w 0x2026103820500f6 0x1aca369c0510da5 0x1440ea46b3821e 0xc0a028c1450ffa) (w 0x3ac0a4480b8166 0x52435880088293 0x71e0e481c70242 0x220a4c1210291)) (q (w 0x18f2406c06f00e6 0x154004463d8242 0x204619385a0901f 0x17a409c3f30bcd) (w 0x205604a809b061a 0xa407f86b901f1 0x2b4181402981b2 0x119c31a46b98286))) (q (q (w 0x205e0e4843e8c6b 0xa4c14887fb02cd 0x1ae600386b89033 0x1fcc23181c90fe9) (w 0x1e7e0bc879e9037 0xf8237ec32f0df9 0x1340ea481d864a 0x5843fd881f8412)) (q (w 0x1532410c1a3033a 0x1b122a6c2ad0df2 0x118420f424f849e 0xcde19b82b08d8b) (w 0x11c625a844308e1 0x6ac411c2db0841 0x1a3e3478618904b 0x18b61f9862d095d))))) (q (q (q (q (w 0x1082413c0770679 0xe2430442d785ae 0x9c415348298b66 0x1fe2416c2151057) (w 0x119c25947f981c6 0xab4157833c905f 0x20a641486009063 0x8f2419c04d0409)) (q (w 0x20d613282610156 0x194a419c8330411 0x1dea41bc2ab05a6 0xeac1d2477b8296) (w 0x126024805e9073 0x59a41dc1050b71 0x20fe110883d844a 0xfb2420c3bb0c85))) (q (q (w 0x37435448438dca 0xc5e22f831681bb 0x1b6238bc4610e2d 0xf5c3f24845896a) (w 0x1eae23487aa8fcb 0x2012423c0d90e89 0xf6439f480588be 0x12261eb84888e7f)) (q (w 0x100a40ec4b91039 0x12d435f4403800a 0xa60b180288d7f 0x14a35cc11b0d71) (w 0x12e4297484988ce 0x1dde22f87768a5f 0x20a1b2c3d706c9 0x3d2040c0810006)))) (q (q (q (w 0x1fa2041c0f1000a 0xf4440e40f187a2 0x100e24e840281eb 0xa23dfc0070f7d) (w 0xf442974029800a 0x13fe25a84fe87a3 0x14be305814f0b91 0x49e0018005024d)) (q (w 0xffa326c4690c99 0x9bc0b347e987e6 0x62a425c271103b 0x1a52426c23d000a) (w 0x213e231818302ee 0x1400b87db04bd 0x214e08786b690a3 0x99413080ab0fb5))) (q (q (w 0x215e24e880090ab 0x108620287570841 0x1d5e07187650d6d 0x59a3b2c0790fb9) (w 0x5fc41a47dd8536 0x10d402a81ce90b3 0x66c41a4435886e 0x2176194859890b7)) (q (w 0x117621b830508b9 0x1e2a42fc0af04bd 0x8d40b3486180f2 0x218e10a82a6846b) (w 0x4a405a80b700ad 0x30c26240b58256 0x14b424a84c6816f 0xa4c148883c892b)))))))) (q (q (q (q (q (q (q (w 0x118c3d04865854e 0x1b9e373843a8f43 0x740be823504c5 0x6400b8264803b) (w 0x11740f4843690cf 0x21a6108859083d3 0x8d2435c33f1071 0x1274131826502fe)) (q (w 0x1eae10a87aa846b 0x4ba436c1230dd9 0x21be15383e9034a 0x1aa2438c1c90f55) (w 0x1cac1d4487387da 0x374259472b823e 0x1e76258879c90eb 0x62243bc65f07d1))) (q (q (w 0x117c360418988c2 0x5a40d782048d83 0x34c06285aa90f3 0x17840db85e88b57) (w 0x56c0ac858c90f7 0x640ea82068b1b 0x31c2f141d58006 0x13c22d5c5ab0b4e)) (q (w 0x5bc30841f783ee 0x21f625a84ae8bc7 0x50a3bdc1050ef5 0x90c0af487f802e) (w 0x5bc30648818322 0x12d419485448c1b 0x5e60bc82088a8b 0xebe1d783ad0a59)))) (q (q (q (w 0x35a441c2ef087d 0x158421340d7821e 0x221e0888372910b 0x2226221888510f9) (w 0x1a82445c3390905 0xf1437e440f881e 0x1fbc00443c587d2 0x223603d80790d43)) (q (w 0xa64153829d0f65 0x223e14c84ea8f67 0x195c0a047b38f66 0x22340a248918506) (w 0x1492446c7ed0cca 0xd6404f800b0596 0xf8425382fb006e 0x4a409e813b07be))) (q (q (w 0x133c2a585790256 0xa0428e851509be 0x12dc1e981050762 0x3e400982dc8017) (w 0xde124824d01fa 0x1fca04fc7490779 0x125a07cc1af02d2 0xe5437e40fd86a6)) (q (w 0x1ce2094c3e907d6 0x84c3ee413b8462 0x201441042cb842a 0xa9c16ec1ab08c6) (w 0xd66195877285f7 0xffc20082c9082d 0x1a5c18782b08593 0xed437c43d38906))))) (q (q (q (q (w 0x7f409c825c8803 0x125e0db86ce882f 0x1a5e0fd858b04b5 0xfd424580fd091d) (w 0xa6c34940fd8ade 0x1b3e10681fa8adf 0x120a07ec55301f9 0x16ac2e7448388be)) (q (w 0xf4e1af83d28b9f 0xcda402c63903f1 0x6dc13f43318662 0x224e1f98888866f) (w 0x1fca10cc21905b9 0x8343bc42dd909e 0x213e1d587108ef3 0xfaa164c55d0591))) (q (q (w 0x1074158455d8776 0x6dc3e3863a912b 0x58c01b825e8f8f 0x77402d4037848e) (w 0x30406182ff0072 0x1c6c09582830952 0x18cc27084d10af6 0xe6082854f0a92)) (q (w 0x15ba02dc2710add 0xf8a095c2a7044a 0xc9c1f041dd8c4a 0x426d810c85ff) (w 0x4fc31c81fc8003 0x136e15b851e821b 0x1682270c06509d9 0xec430c42ff85fe)))) (q (q (q (w 0x152617f851f8b8e 0x153e19383250b3d 0x1692312c06d0b95 0xd9e1b385ab0192) (w 0x19ca31cc06d027d 0xadc316467382de 0xc94315462d82de 0x22662a7862a912f)) (q (w 0x15da3dcc7b904c9 0x2fc3dc489b820a 0x6f23dcc4ed09e2 0x1af430941bd89f6) (w 0x35626c80d489f7 0x4c226cc50503f9 0x7b43fa45058c36 0xd0429246bd8902))) (q (q (w 0x22760f684808683 0x163a367c6cf054d 0x175a44fc14f02aa 0x41434d486990d2) (w 0x1a6e2fc85c70bb2 0x8aa297c52f0bb5 0x16422edc16302ca 0x17323dac89f0f6a)) (q (w 0x6dc28045cd80da 0x20ee41d85e08a03 0x163a450c14d0b7d 0xa9a451c595020a) (w 0xbbc004485b90b6 0x54c0a785a2914b 0x16940ac85b6914f 0x113438b48a9914e)))))) (q (q (q (q (q (w 0x168c0ae858e9157 0x8840b3458d8b1a 0x22be1928614915b 0x9c432848b187c2) (w 0x16c40ac85c48ca3 0x88c2a743d187a2 0x14fc2b848b38442 0x54c06385850aee)) (q (w 0x7722b8c153109e 0x15c20eec7df0a9e 0x113421a45718712 0xa7c1fb844d88be) (w 0xfdc3668858909f 0xa742de48b582c6 0x59c30185f10016 0xe0401086da8017))) (q (q (w 0x20a444b48b784ca 0x13fa45cc3db0bfe 0xcae031832b0422 0x22ee11081eb012d) (w 0x1854309832b0b41 0xe6a195c5f90c32 0x54c3f148bd855e 0x1a6c30948bf817e)) (q (w 0x230612382628d37 0x1c1a480af0605 0x15c4460823d0016 0x22fc131822d02a6) (w 0xabc3e1400b8ee2 0xdf4167839b06be 0x1c05780b30702 0x1682057c24504ce)))) (q (q (q (w 0xeac1d381030a4e 0x7bc04b862905fe 0x1884155848705e2 0xdfc1c1835b0736) (w 0x8400c86e10446 0xb440b380030026 0x180405787330316 0x7c4005826f0ee2)) (q (w 0x54c2b888bf07b6 0x1b6c300400b81ee 0x99c00280b30b0e 0x4e2b888bf048a) (w 0xabc0b3833b1175 0xdf400a863f0736 0x1c05980850702 0x230200ac263047a))) (q (q (w 0x54c44c40af84de 0xb4628f83de83df 0x186428f80390b8d 0xa7416881530bf2) (w 0x2bc0b381ef010e 0x84300837f0706 0x7c400985870316 0x2c0a98571117e)) (q (w 0xe6005832b0027 0x9940c380af0029 0x2c0f888b907b6 0x3dc0a98571117e) (w 0x18a428f88b0802b 0x9bc0b3829d010f 0xe40058153002a 0x62c00287da802b))))) (q (q (q (q (w 0xe60f8826304ca 0x41428f86bf0c25 0x17e430c86150b8e 0x9bc0b3829d015f) (w 0x2c00980150072 0x127c300400b917e 0x2e2b8800b0027 0x184c27d88930c29)) (q (w 0x19ea00ac6190c22 0x185c1d684bb0646 0x185201cc32505f2 0x21620f7c153112e) (w 0x2a168c163093a 0xdf20f7c1ef0ca2 0x13b405f87cb0a52 0x5f441485a100c6))) (q (q (w 0xb440b181f1106a 0x9c438f838304e2 0xf6c00581ef0026 0x2e2b8815301ee) (w 0x2a0f7c0bf0fc5 0xbb422d42f98f5e 0x68411c8009090e 0x99413183a702fa)) (q (w 0x4f405f87710206 0xeac267806d0fc6 0x18ac3888589063e 0x686138822702c2) (w 0x1c4406080c30071 0xd40a987e30c56 0x98c0be82390012 0x68413881ef04ca)))) (q (q (q (w 0xd60a9800b05f2 0x1c441d882950b79 0x54c01a849f0c06 0x1492005c00b0ae2) (w 0xc7418d82f30082 0x30c09e837f0566 0x1f8c03680bf0182 0xe341c5838302a6)) (q (w 0x14e407b83db1052 0x2c0098589099e 0xa6c11e400b8ae2 0x8f4294877e806b) (w 0x7bc02d82630536 0x7c439987110756 0x2c14b81530016 0x1b8c15684988073))) (q (q (w 0x157c18f84270882 0x18ac0db83f30756 0x17c42fe87110b06 0xa7c2fd8297089a) (w 0x12c424f849d0d9a 0x15c40a981f10072 0xde412040398016 0xaa42ac856d0326)) (q (w 0x10ac21382f709de 0x16142af85690aaa 0x1ccc30883f30b06 0x11b425181f109f6) (w 0x184c1ed88290706 0xe3414b80130ee2 0x15c407b80390716 0x225c2ff40398016))))))) (q (q (q (q (q (q (w 0x16c168856e8187 0x25a0d0c00b0327 0x22941d3804b008e 0x1cc40cf819b0012) (w 0xeac18f803504c2 0x138c2a383df07c6 0x3bc07381dd0c72 0x25e24f81f1017e)) (q (w 0x98c45b85290069 0x1f3424f81f1012e 0x30c02d849f03e2 0x2fc29c8740812f) (w 0x1b43f183250b12 0xe0c1ed86151052 0x54c07b80970026 0x68401c800b0ae2))) (q (q (w 0x2e2ec800b052e 0x1fd201cc2710f51 0x25e0b082270836 0x1a6a061c14f0b8d) (w 0xd642d040e78c4e 0x1ea207bc6150a3e 0x1ccc37780af05a2 0x67e1238730815f)) (q (w 0x112a0d0c00b0b65 0x3da0eec29910b6 0x7c43b881dd0f6a 0x7be113816683bb) (w 0x8e614c82a7053a 0x90626985470a91 0x7e2131c2390f6a 0x8340f481af0fbe)))) (q (q (q (w 0x98c2788509054e 0x7760ee84b10d9a 0x20d2131c71f0e9d 0x1c7c154c731109a) (w 0x91c15442ed8532 0x7c417686bb0e62 0x7e2176c1dd015e 0x13c40d7850900da)) (q (w 0x1d44153820d03d2 0x77417684b10d9a 0x1ea4113801483bb 0x77407382a703e2) (w 0x16ca057c5d9015e 0x2be00580af04e6 0x1b409e41dd8542 0x229c0f4c589099e))) (q (q (w 0x16940ee85a3020a 0x20f2005c00b0b52 0x4140f442ed8536 0x7a60ee85f90b8e) (w 0xa9c2a788b305d9 0x4ac44f42ed8c56 0x9cc0ee80af03d2 0x2042005c5d90016)) (q (w 0x147c3b988af0ea2 0x684139800b052a 0x53c14a85c6815f 0x1ee2057c00b015e) (w 0xf341d4412b80c6 0xa5c05741a1874e 0x902005c5d90016 0x77611c80af8b1a))))) (q (q (q (q (w 0x7a62d183890b79 0x520e7c6cb039d 0x73c22e801583e2 0x22d40cd88350962) (w 0xa9c225829d05a2 0x77400581f10532 0x16340ee80f68473 0x219c00440f78472)) (q (w 0x8e6074874483bb 0x8e4120c8870011 0xbce00580f710a6 0x8e417cc78d0011) (w 0xbfe00580f70eae 0xcae40680ed028d 0x91c12f80e305f1 0xa9c0c582210546))) (q (q (w 0xbcc35d82ff093a 0x2c0f880f70472 0x51c02581dc81c7 0x3de42980db0286) (w 0x8f412f80190e41 0x3dc24e8299054e 0x3de06d814710a6 0x19620eec75703b9)) (q (w 0x36c07b82a7006e 0x12c3ab80088443 0x22123c143028e 0x91c24e818b10be) (w 0x88442380f70d76 0x36c0a181470096 0x38e00581f101c6 0x1fa07bc2231139)))) (q (q (q (w 0x62c3fc42218096 0xb64019418b800a 0x51a019c0950132 0x91e07681430442) (w 0x9cc057803901c5 0x1f440a340af81c6 0xbce24f80ed0316 0xca17cc6850015)) (q (w 0x1bc0a28047115a 0x2bc11c82f90012 0x9cc005826f04e2 0x19c2d0403381c6) (w 0x2be1288366808f 0x2142071c3d50fc1 0x9dc43742518032 0xbfe1eb866e85f3))) (q (q (w 0x1f8a01bc249006d 0xf54316433b87b2 0x1460b0805086b3 0x2d21afc3cf0a91) (w 0x13c39a40b582ae 0xd74157876e86cf 0x1f521aec3030696 0x1be0a2814300de)) (q (w 0x1adc00b83670011 0xd9e09081450286 0xca1bcc00b0066 0x2c1bc80ed0ea6) (w 0xca1bcc2970067 0x36c3c842ed85da 0xdf615383831052 0x50c12f80a90069)))))) (q (q (q (q (q (w 0x6942c6867501b6 0xa9c15082250336 0xa7c1be82ed02ce 0xcc00583db0536) (w 0x16a201ac1f106f2 0xd2054c59502ba 0x7ba01ac03300b6 0x16e14f82a70536)) (q (w 0x16a0d2c27102cd 0xa7c01980351096 0x89441540358066 0x1f44138875680b7) (w 0x3b40a3849f05e6 0xa7c02d816685db 0xa5c17684030442 0x3b40a181470536))) (q (q (w 0x12c24f81dc8443 0x7760768143028e 0x2c01982210069 0x18c318400b83e2) (w 0x17642d085b30c02 0x2243bc808a8067 0x22615b85d2806b 0x1822045c0c70e35)) (q (w 0x199403742218016 0x19443d7406f8472 0xfb439d839885e7 0xdf637b833d06f3) (w 0xe641b185630011 0x3a41dd83e90e0a 0xa8c429823d04be 0x112c0f385db0336)))) (q (q (q (w 0xd9c1108747054e 0x1c040a2423d83e2 0x12c41cf82ef0316 0x78c0f68437087a) (w 0xdf438283bb0d46 0x7c41108747002a 0x8f413883f706ce 0xab40278702802b)) (q (w 0x1d1c0a2837d00fe 0x7c420186850cc6 0x561108367002a 0x4b40a38093054d) (w 0x52049c0db04e6 0x24c018401580de 0x20dc09681470022 0x51a037c65101b6))) (q (q (w 0x22049c0e904a2 0x62e39d834b0e56 0xe8a11ec35b0745 0x2408f8145009e) (w 0x10041f4839906b6 0x1bc049818b0666 0xb6c1bc418b8d0a 0xfa2128c3ed090e)) (q (w 0x47c1da82e1047a 0x11c00486f90632 0x94418f84af0a6e 0x1f442588694847b) (w 0x97e0748403028e 0x94412f83390479 0x9bc0b3822303da 0x1bc1b386850316))))) (q (q (q (q (w 0x7c411080150ca2 0x17640a88032802b 0x163a019c5a10b66 0x1c742d2406f82a2) (w 0x175c0a585c48317 0x946382837c847b 0x1eba019c0150065 0xd9e019825f80b6)) (q (w 0xe5c1ca85730c5d 0xa4c0b3838185f2 0xd9e11083670522 0x171a1cdc14b0e35) (w 0x31c1cd83ad8f52 0x18042d985f90bb2 0x1624267803300b6 0x8aa019c01506ce))) (q (q (w 0x9cc15381e70702 0xe0616983ec86cf 0x4a41da83b70dfa 0x7c430483670737) (w 0x1ba1b3c0330016 0x1c6a037c18b0296 0x16fc05f84cf029a 0x17cc14c80370b12)) (q (w 0x1744179859902ce 0xa9c0f387510ca2 0xe543b343cd84e6 0x15cc3b343cf87d2) (w 0x37c0188101072a 0x1d44151824d006e 0xa9c0f387ad106e 0x9cc00583cd0ca2)))) (q (q (q (w 0x1d3c00a83670066 0xcc13982a703ce 0x94200ac3670ca2 0x5402d82210772) (w 0xe5432f86768063 0x88401882f9072e 0xa7c0b380150536 0x1912018c0150536)) (q (w 0x19440b340338206 0x5414d8031053e 0xc619480e2802b 0x37e2d08611008e) (w 0x1172080c32909fd 0x88623382930392 0x93630a851f01e9 0x31c3d7889b0bf1))) (q (q (w 0x18042e385b30bb2 0xca610a87ae84a3 0x1bc415382930349 0xd9e00a85df0652) (w 0xf3610982151039 0x86c304858d010d 0x166445085d087af 0x21c30443d98f6a)) (q (w 0xa8c01b80db07b2 0x21e10d821307ae 0x1864309851f0db1 0x134c30a85790c12) (w 0x10f6233843687af 0x78c0f683f707ae 0x60c234820487af 0x1bc415181e307ae))))))))) (q (q (q (q (q (q (q (q (w 0x8543a78087810e 0xa740d241838426 0x21c0c186f1054e 0x21e00a85df06ce) (w 0x1e2a0c1c2931095 0x1a1404980090d8e 0x16cc2d0815704a2 0xf3410d82150b8e)) (q (w 0x1ea400a83670bbe 0x94600a85df042a 0x36c2ec814d1135 0xa6401b85c7017e) (w 0x9442fc81670b42 0x177c10a821b0426 0x1b4201bc01506ce 0xe64413835b1092))) (q (q (w 0x1bdc1f483eb0e0a 0x17640a5808a81b7 0x184c42283ab01b6 0x16242bc84cf087a) (w 0x16cc2fc85c709a6 0x78c30086190c2a 0xfdc0d281ed053a 0x541b385df010e)) (q (w 0xdc15382730de2 0xde00a85df10ae 0x177c10e86f102cd 0x78c16e40878ca2) (w 0x21c11185df03da 0xa9a01bc015006e 0x4ac2ec4087911e 0x8f42d8408b8b42)))) (q (q (q (w 0x4ae1dd83e881b7 0x16fa045c20d0115 0x52c2e3423d8296 0x219404585b30bb2) (w 0xdc24f81dd052a 0x5442d0408b854e 0x177c0c1808a83bb 0x98414483a68117)) (q (w 0x1ebc42281770756 0x184c1f9871905c2 0x127c30c86150c22 0x134c2bc808b006e) (w 0x20bc0c185830abe 0x22e01b849f0116 0x994153819b0f5d 0x22c139849f01c2))) (q (q (w 0x66c154408b806e 0x58c0cf40e1906a 0x5de24f82a701c2 0x185430985450b41) (w 0x5dc106821b0c32 0x5de15380370116 0x129417e83570929 0x110c20984110952)) (q (w 0x134c2bc81d707e6 0xff20ebc87d0ac2 0x10940eb84710626 0x110c1f985570ac2) (w 0x1844309816710fa 0x9bc13886190c2a 0xcf41f6417782ee 0x94614c80e083af))))) (q (q (q (q (w 0x2154106806d0f6d 0x133417682a70bb2 0x12cc23385df10fa 0xdc24f86190c2a) (w 0x4f2130c08b02ee 0x1764082806d0296 0x98413985b305da 0x171c25984670bbe)) (q (w 0x18cc0bb8037093e 0x5de04585f909e2 0x21e0438251054d 0x21a128c1031081) (w 0xdc24f81770072 0x84408040398116 0x40613882d08117 0x75a0bbc1050501))) (q (q (w 0x102415e83750de6 0x112c0bf81a7046a 0x5fe15381e7093e 0x50c123811b0655) (w 0x1ab2076c40301da 0x69e19786fd0dca 0x5fa0ebc64d006d 0x1bbc1fc825f0306)) (q (w 0x2fc0d383ea82ff 0x41435f88910756 0x1b404585a1075a 0x3b430984fb0bb2) (w 0x4042ef8615093e 0x161c30c817f0bf2 0x182401c8037093e 0xe40eb85df0016)))) (q (q (q (w 0xe63b880e68017 0xe414e881d010d 0x177c32882f305da 0x1ccc0058037093e) (w 0xdc24f87c10016 0xde14b800b8016 0xa6c0d280e1054d 0x5424f800b053e)) (q (w 0x164200ac0370bbe 0x1bc0c585b702ae 0xe60d7827e806f 0x59a037c81f0409) (w 0x2c14d829f105a 0x5a40f04015802a 0x386328856e810f 0x2c00a82970325))) (q (q (w 0x5619280e28017 0x220a073c4b104c9 0x22076c4670396 0x78c36041018246) (w 0x12ac04f417f889a 0x60e1a18340813f 0x59c0c5c47b0de1 0x1aec20f80f7086a)) (q (w 0xfac382837d02fe 0x8e400181e5073e 0x44096807b0d9a 0x44c35480e9028e) (w 0x4643a84b1093a 0x9c434a84410af9 0x83410882a70e16 0x17c41f981b70f8e)))))) (q (q (q (q (q (w 0x4438483d50bf6 0x51c030807b0bba 0x8e42cb80e90206 0x50c43a849d0962) (w 0x1984074875301d2 0xdfc1a382be8023 0x7e35486e5003e 0x60403d863d0489)) (q (w 0x4b6077849f000a 0x4b423586470021 0x1e1a096c0110c3e 0x127c077801f055e) (w 0x4b609686a90022 0x1024230882501cd 0x1d6c16083f9081a 0x3bc24f812d030e))) (q (q (w 0x5f43d4412d8022 0x7c3f38127048a 0x3bc09680050d52 0x1b9a093c011093e) (w 0xa340b3818188ae 0x39c133826f04e2 0xa340c040e7893e 0x3bc24f8667003a)) (q (w 0x6060e28180803b 0x39c0be881d0039 0x60435487e70966 0x4424f80ef05d6) (w 0x3bc093801f025a 0x127c43a8011093e 0x49439a40118022 0xed41a5401d800e)))) (q (q (q (w 0x7e35483a9074e 0x14c1a384590931 0x20ca073c6a90772 0x1a1430f40ef82d2) (w 0x243c5861e824f 0x7a096c011024e 0x2408f812d009e 0x200c30f8011024e)) (q (w 0x1aa2008c61f0022 0xd241df401f87d6 0x14c17783a0824f 0x1b94185857e825b) (w 0x14a0c0c3e902fb 0xf9c07341878aea 0x145a073c6a90932 0x1be4073419384d2))) (q (q (w 0x1b941b886de81cf 0x69e34f848e834b 0x22a057c0af0b9d 0x177c2fc861500ce) (w 0x22e30c86130b42 0x187a0e5c0eb0e89 0x1ba435441d790ea 0x50a00fc873003e)) (q (w 0x47c3aa41e1873a 0x7e00f86fe83cb 0xdea11ac4c90c3d 0x1aa41f2861f03c2) (w 0x1b4c11a41e1803e 0x4630f801100f2 0x1daa11ac3e90d51 0x91619982398dd6))))) (q (q (q (q (w 0x61a123c01f0d52 0x185212fc23506e2 0xc041784247848e 0xa9c34e86a284c3) (w 0xea4027830284cb 0x99e30f81210d4a 0x99c04580110011 0xb340f080eb06ee)) (q (w 0x7c1da86eb0dfa 0x1aa4341824708da 0x97c0eb849b0c3e 0x39a008c1d7003e) (w 0xee40c3834702fa 0x1bfc00f86a90022 0x188c075880e8023 0x1a0c38981e1086e))) (q (q (w 0xb3434c80110c3e 0xed400f86eb0df2 0x187c43a80dd0d52 0x69443a408b8dfe) (w 0x187c35486ff046a 0x2f2008c08b0022 0x22e07d80ff0496 0x443548181003d)) (q (w 0x4635480110772 0x7e28b84f30d01 0x134c008c0110dfd 0x6c00b837e817b) (w 0x37625a86148037 0x39e008816f09b1 0x3ae184830f0e6d 0x218a07dc1e3039d)))) (q (q (q (w 0xcd41f640ff84ee 0x37606e861882fb 0x164a0c0c06d01cd 0x17aa0c3c59b02de) (w 0x175a0d2c60f02de 0x60630785eb0302 0x75e008866b0c71 0xdaa09fc011027d)) (q (w 0x441f141e18022 0x91e00883de846b 0x50209ec0110279 0x441f041418022) (w 0x97e00883dc8497 0xdb2133c01106dd 0x4418c426f8022 0x9ce008831a84e3))) (q (q (w 0x13b2146c0110639 0x4433642a98022 0xb060088710857f 0x1ca2168c0110e35) (w 0x4427842dd8022 0xbb6008858485d7 0x1622178c0110b05 0x4425742f38022)) (q (w 0xf6008803c85fb 0x15da184c0110e4d 0x443a6430b8022 0xc4e008862a861f) (w 0x1ce218cc0110ee5 0x443bd431b8022 0xcae0088888863b 0x7da197c011092d))))))) (q (q (q (q (q (q (w 0x4433941f78022 0xd1e00884e08683 0x1e0a1a5c0111161 0x4409d43578022) (w 0x436008810c8277 0x2a1b3c0110e45 0x4444b400b8022 0xdae2a082668023)) (q (w 0x2be2d580af0b95 0x121a1b6c66904dd 0x68e0b081a30e2a 0x4fa0c6c0190319) (w 0xe34296436f80ca 0xf4c1f643758716 0xdee346827286ef 0x13121bec1050279))) (q (q (w 0x201409f438b8182 0x14cc125438d80c6 0xe7631982ea8733 0x4743ca41418282) (w 0xefe0db8308875b 0x721e6c2110c39 0x11443e7404f809e 0x7ac04e43d5887a)) (q (w 0xfcc30941eb83ce 0x14ec319813c87af 0x1941bd836e87bb 0x74c02a801c86f7) (w 0xd6c3208052803b 0x156063837a80a7 0x1b52063c65310ed 0xf74138437b8566)))) (q (q (q (w 0x7600e81d087bb 0x4f202ac2b700a9 0xeac12541d180c6 0x6600c807c8497) (w 0x102a1efc48d05e1 0x1d741d643e18566 0x87440c82a6875b 0xa21f1c45f0392)) (q (w 0x244282402984ee 0x106c23084848123 0x100e2b082fc87cf 0x636103818d0409) (w 0x8ea102c0bd0a8d 0xe5c0be44098166 0xfda094c1290cbe 0xb84138440d90e2))) (q (q (w 0xac437587848827 0x12c41998768884b 0x109437583e8886f 0xe141c3852c8897) (w 0xe761ce813c870b 0xec625b83b10631 0xadc1b5c36b05e5 0xfac1dc80dc889b)) (q (w 0x10aa228c607063e 0x12ac38a44038806 0x1cbc175442b83da 0x1166118830888af) (w 0x17a0bbc65702ed 0x11604d809d008a 0x1c091852b0605 0x81c0cd86348137))))) (q (q (q (q (w 0x114a0cdc1c908ce 0xafa1cbc395072e 0x1fbc2da42bf80c6 0x182c2e481590a5e) (w 0xf4e30d83d288b7 0x9ba238c467102d 0xbb429f82c110d6 0x1261838048891b)) (q (w 0xc1e2a7885d0c0d 0xa9a21ec1c90879 0x32413344958436 0x5dc16842678712) (w 0x37402d856e82ef 0xb461dc869080b7 0xd921c4c68f0015 0x16842d9860100c6))) (q (q (w 0x125e44a87fe86cb 0x25a24cc2af0eed 0xaac075409788c2 0x68e0d581a281d7) (w 0xd9a02ac15100a9 0x1c1d64367896e 0xf5623383d4875b 0xf52008c4b90021)) (q (w 0x38434843d58392 0x196a070c3890016 0xa94243419f833e 0xfb416d8437033e) (w 0x1aec070854d0856 0x121a0cfc00b01ba 0x1ebc2158227083a 0xedc1da82b10802)))) (q (q (q (w 0x38400583b901ba 0xed41588401033e 0xee406e83b70776 0x1d220cfc0e10016) (w 0x118c10e86eb0856 0x2c1dc80dd033e 0x3a40a1419f81c2 0x10fc177839f0012)) (q (w 0xd942ec81cf0d0a 0x87411485a102ae 0x16cc3d7868b0446 0x194441b838307a6) (w 0x186424f83f707da 0x1be437583bb0b8e 0x12cc00982b7076a 0x67c399861108be))) (q (q (w 0x38400583b901ba 0xfa43b884248027 0x3743b382af0e0a 0x3a607080130016) (w 0x44c34386a30125 0x12c43d1812d01ee 0x107c02a85d901d2 0x1dac30087050c22)) (q (w 0x1ebc1ad831f055e 0xfac19c85a10ca2 0x1d9c1f483950b66 0x384009800b01ba) (w 0x15600580dd0e66 0x24e2e381050bf1 0x1e043b3832d00a5 0x16c418867080a7)))))) (q (q (q (q (q (w 0xfa414d870500a6 0x38402a800b0f02 0x8f42d6400b8026 0x7040c640139152) (w 0x14003807c80ab 0x386008861480b7 0x75a074c2050695 0xadc0f040f7818a)) (q (w 0x63614c83d8825b 0x67e2f380d30ba5 0x29a0e0c4110305 0xadc0cf402f805e) (w 0xeba053c26f03c2 0x67e12382350646 0xf120ebc1171081 0x7862b388430dca))) (q (q (w 0x9dc169802f0cbd 0xf1c1e183cb02c6 0x16740a685c2805f 0x8940168044840b) (w 0x11639f8592805b 0xfb2111c83108a5 0x182211ac82305ae 0x204c2f440e181c2)) (q (w 0x91e29c828c847b 0x9be193815d0625 0xa96089887f0979 0xb5e20281ab0841) (w 0x59a16dc3e104e5 0xa9c37882930356 0xcb635c8008864f 0xd2e3b584011085)))) (q (q (q (w 0x7421b2c0c50719 0x10c438b41d1829a 0x20dc37583ce8713 0xdde1bb83ea871b) (w 0xe561d5876d01e1 0xb841d5839904e1 0xe821ccc3a9074a 0x138c17085470496)) (q (w 0xe64081813d07ba 0x87e231821e8497 0xdd21ccc3250761 0x194c1e4438b8716) (w 0x5441b7439f87a6 0x118c10e86bc875f 0x47608e87be8763 0x9fa1e1c4b50635))) (q (q (w 0x144c26887c501f2 0x43c00440f98462 0x8c4197410f8222 0xf160e587bc8223) (w 0x1942c943c98f1a 0xf3e03285a08797 0x17642d081550c11 0xf4e250877082ab)) (q (w 0x14e06383b900a5 0x1fa063c1f109f5 0x50c0a280f3002e 0xa5c06343d98016) (w 0x1b941db876a87bb 0xa9a1f0c3dd01ba 0xa440b382270346 0xf741f280dd0526))))) (q (q (q (q (w 0x1d9c37b8784880b 0x374149816704ee 0xf84202829104ef 0x7bc06e43e187ba) (w 0xa441f082a70dea 0x1e241f643e187ba 0x17e41ee80dd07c2 0x1a3a1eec613036e)) (q (w 0x31e1ee80c7052e 0x17b21eec0c50b65 0xf1c01643e18016 0x1f121e3c6fd07d6) (w 0x133426586370b16 0x8c413f851b0a32 0x31c202c3e102de 0xf742ec44118bf2))) (q (q (w 0x132c12d80bf0ea6 0x1e9403381fd0a06 0xf843d785a102de 0x31c20882a704d2) (w 0x1ebc04b8610883b 0x2c1c68264883f 0x107c30880970f52 0xfba20ec68f083a)) (q (w 0x68c151876b04ee 0x1b120d1c68f02c2 0x7ac445848705be 0x1bc419c816703da) (w 0xa9a0f5c68f083a 0x107437883390346 0x18420d1c1eb0d1e 0xa540f580970822)))) (q (q (q (w 0x8c42fc40978346 0xc7c07186008347 0x136a0f5c3eb0ed6 0xedc421860107e6) (w 0x14e403381eb0802 0x18dc28185070aaa 0x31c347820d0c22 0x25c11485a107c2)) (q (w 0x1bdc22540978c26 0x1534375876b071a 0x184204bc68f012e 0xa5c2fc8717080a) (w 0x9ca0f5c097018e 0x205213bc50106f6 0x168415381a90f1a 0x18403680670bb2))) (q (q (w 0x106c1f3831f04ee 0x109c1f9861108c2 0x9fc28d85370ac2 0xa5c15085f90462) (w 0x89c0b0800b0bda 0x31c0f5844107f2 0x25c2b780970c26 0x10a42378450812f)) (q (w 0x25c06e41eb84e2 0x61c10881a484ef 0x31c00581fd03f2 0xcc34842df812e) (w 0x114416d82de8067 0xf6c25885a10422 0x6740d585370d22 0x184c3e3820d054e)))))))) (q (q (q (q (q (q (q (w 0xcc141851b099a 0x17e414d829f02ce 0x25c0638277052e 0xfa41ad83c68423) (w 0x7ac17083b90742 0x146c29b85610422 0x59c1ed80330506 0xa6c34886130bf2)) (q (w 0x9dc14b82a1053e 0x11a0f5c097018e 0xfa437d86910e1e 0x3740f58705053e) (w 0x1a441dc80970d22 0x16ca0f5c09701ba 0x168404b86910252 0x1474267831d03a2))) (q (q (w 0x8c40638093050a 0x24e2e383e10bf2 0x9a41538225008d 0xa1428c84cb0a2e) (w 0x5140a38103017e 0x17e411880c700c2 0x16ca094c3e1052e 0x145c24d86010192)) (q (w 0x1e94153826905ae 0x5a40b7820d0c22 0x133426581fd03f2 0x7ac063851b0a32) (w 0xa5c2fc83f907c2 0xa12094c129012e 0x24c2ec81290066 0xa5c2fc8231018e)))) (q (q (q (w 0x15bc150809707c2 0x31e0a883648127 0x24e04b809301b9 0x25e28485130d2d) (w 0x83411480c70b41 0x59a094c3e101ba 0x4a40e8c6f103c6 0x24c0d7842f0e2e)) (q (w 0x9e437a412981ba 0x84600581eb82ce 0x9de0628151057d 0x9740d1c2910345) (w 0xd2a142c4cb07c2 0x1d6406e876b01d6 0x140c14280c90c02 0x3ae1f085b30126))) (q (q (w 0x1684075806703f5 0x374378820d0452 0x24c1dc824e81d7 0x3ae14d80ea849f) (w 0xdda142c2291115 0xb5e11482bf8672 0xb6e23b847906ed 0x11ec1f682cf06f1)) (q (w 0x101c0c4849b0de2 0x68c1f041898016 0x171c08180b48347 0x144426f83bb0752) (w 0x68c1b68259067e 0xe0c30085a10192 0xfac1f688430e96 0x62c1f583ab07c2))))) (q (q (q (q (w 0x1d9c38383e88347 0xa0428a84dc859f 0x17641ec8103016a 0xa440ab85f902ee) (w 0x1d2c2d082990b8e 0x117c0f883e50dca 0x5de1d585b30126 0xb3c0bb818b07d9)) (q (w 0x10b40d1825504a6 0x117c0b481f10312 0x18440b6816b0b66 0x113c07583e102de) (w 0x24c22f82db0126 0x1bc423e837882ef 0x5bc30884190eb2 0xa020c4c09307c2))) (q (q (w 0x6d40af84c3014a 0x15a40fc848f0362 0x14ec29a850909a2 0x4a40e785d8814b) (w 0x29413882e10876 0x8c404981f107e2 0x8fc21a83e10bf2 0x18440b6816b0b66)) (q (w 0x7c40b283e102de 0x11c18f8481041a 0x3ac127818908fe 0x24c22f8177050a) (w 0x15bc06e40478522 0x2c0f58047014b 0x14dc2098438808f 0xdbc08684e9035e)))) (q (q (q (w 0x168418f816f02a2 0xa1424187df0c22 0x89c049845f0e2e 0x1764062804701ba) (w 0x3da075c5b307c2 0x89c308816f0e5a 0xf842ec80dd008e 0x8c426041298b66)) (q (w 0x974135820f0086 0x108c07b8277021a 0x4fc27384cb0126 0x8cc0de40f7818a) (w 0x9a41ab8517021b 0x23401281db035a 0x3140f98043011e 0xd2046c16d02d2))) (q (q (w 0x8c01285c700ae 0x49437580b10012 0x8cc2fc8295051e 0x63c116822f0462) (w 0x4fc27484d701ba 0x8e2d983e1018a 0xd0c27e82e50985 0x122c17f848f1102)) (q (w 0x942178022804b 0xad404680c7041e 0x126c1f886010106 0x5a40b6840b080e) (w 0x9cc17082b301ee 0xf9c20d831f04e2 0x2c2d080810252 0xab40c7842303e2)))))) (q (q (q (q (q (w 0x3ac2278497069a 0x374113809308be 0x132c2728569008e 0x13a429b84d709ce) (w 0xf842ec80c5027e 0x17640a880630b66 0x89c15f85a10b66 0x24c06e845f008e)) (q (w 0x117c12283768047 0xae4340810c804b 0x83c13983e10846 0x9c40fd81fd0086) (w 0x142c29d84cd0caa 0x40c12d80970a1e 0x7c430083d90192 0xa9c13485b307c2))) (q (q (w 0x16841bb8067063e 0x117c0238227057e 0x24c012809301ba 0x8c02380dd044e) (w 0x17e414486d6804b 0x8e41ec81030502 0x143428581af0caa 0xf840f8802504ae)) (q (w 0x19c19982a704d2 0xafc2d0802306ee 0x37422f8047044e 0x48415140258126) (w 0x58c0f883d90226 0x89c15f802302c2 0x24c06e845f008e 0x940b786110eb2)))) (q (q (q (w 0x114a011c09307c2 0x1c141f4844106c2 0x6c402c83ab03be 0x9ac07e84c7016a) (w 0x132c2b5816d04b2 0x1464064867d09be 0x1804118851b0a3a 0x168401987590d02)) (q (w 0x63c211820d044a 0xa5c2fc83fb0946 0xa842e383e10b66 0x24c02380231156) (w 0xcc134801e804b 0x32400fc3e1054e 0xa5c2fc87590c02 0x22ac01283e10b66))) (q (q (w 0x9604980470046 0xf84012867f0c21 0x8c14b85f90066 0x9a426686ce806b) (w 0x8c434086c30a36 0x3142ec814700c2 0x17e40198035017e 0x94308816f052e)) (q (w 0x213a01ac02307c2 0xd42d94043852e 0x7c401180250086 0xe5c1f440238126) (w 0x8c06e80a5005e 0x8e011838d0126 0x1a3c012c8ab0add 0xbe01186910126))))) (q (q (q (q (w 0x24c0f8829702fd 0xfdc011868f0d22 0x27c1684023805e 0xbe01185df08ce) (w 0x59c14b82fb0d21 0xa6c01185df053e 0x59c14b82fa806b 0x8c2ef829b053e)) (q (w 0x176403b82228087 0xa0c28e84cf063a 0x6743fd8209035e 0xa9c38283eb0066) (w 0x10c2e385f90b66 0x2c01a87a50bda 0xbc0b382970542 0x8c2ef829f08ce))) (q (q (w 0x194018402f8536 0x177c165802e8063 0xb2c2ef402f8046 0xb1402840358046) (w 0xf7406485d90c02 0x12c4234801f017e 0xa9c10c88210b66 0x15bc3d2802f052e)) (q (w 0x7e01a80230bbe 0x184434083f3034d 0x208430984690066 0xa5c01185df0432) (w 0xcfc118856f005e 0xf8401a82a7003e 0xa0a00fc2970bf2 0x9943fd81af04a2)))) (q (q (q (w 0x1e94231800b054e 0x177c06e821d0d1e 0x195400f85f90046 0xc9c35e402f89ca) (w 0x118c10e83e30067 0x8c2ef801f01ba 0x192c06e402f805e 0xd600f80230bbe)) (q (w 0x43c1cf80b90261 0x2c03d82650012 0x174104881b0ffe 0x5843d283b10932) (w 0x121419c819d1066 0x87423180350356 0x1a3c06e80230bbe 0xf741d74043803e))) (q (q (w 0xce42d080430bb2 0xbc01a81ab090a 0xf8434787a50b66 0x7c06e8463043a) (w 0x842017c0230bbe 0x7c06e821d0de2 0xe3401780230bbe 0x7e00f80dd0d1e)) (q (w 0x1eba011c21b0b41 0x2c3ae402f81fe 0x202c0044035800a 0x12a430c4043806a) (w 0x180409383ab0956 0x66c030828d056e 0xb8422081ed02ce 0x15e40218471087a))))))) (q (q (q (q (q (q (w 0x184417980bd0a72 0xd4004823707ee 0x2c3df4035803e 0x1ebc438828f006a) (w 0xca437640358392 0x72401a846700b6 0x11e03d81188087 0x12c02180750201)) (q (w 0x1b5a01ac035008e 0xcb2021c3030166 0x11e01a807b00f2 0xaa40a587a50b65) (w 0xa5406985c70f5e 0x2c2f683490c02 0x1c10d8303003e 0x1764030805b0246))) (q (q (w 0x2201ac035008e 0x171a025c07500e2 0x17640aa814d03ae 0xbc1ee40578b42) (w 0x7c00585ed068e 0xd402585a100ae 0xe72017c0470bb2 0xbca01ac01f00da)) (q (w 0x7d422b4047803e 0x12e00f84590462 0x11ca02bc067030d 0x7c2544059803e) (w 0x17600f825e80b7 0x11d2031c01f094d 0x7c1544067803e 0x1d600f82c080e3)))) (q (q (q (w 0x2f203cc01f05b9 0x7c1754081803e 0x23600f82ec8107 0xbf2047c01f05e1) (w 0x7c1844093803e 0x27e00f830a812f 0xc62052c01f0625 0x7c18d40b1803e)) (q (w 0x2d600f832e8167 0xd0205cc01f03ed 0x7c19d40bd803e 0x37600f835e818f) (w 0x4ea075c01f06b1 0x7c07340f7803e 0x3f600f818081cf 0x100a080c01f0899))) (q (q (w 0x7c246410d803e 0x4a600f8140821f 0xf7a098c01f06d5 0x7c074413b803e) (w 0x50600f83be81d3 0x9ba0b1c01f033d 0x7c1254177803e 0x7e00f811082ff)) (q (w 0x1e6c149840d02cd 0x882088c1c90232 0x52414b811107c6 0x118c10e80328223) (w 0x1d7c3df80428067 0x484088800b038e 0x44608180f68087 0x221208cc23100f1))))) (q (q (q (q (w 0x5020a4c09307e6 0x5641b341418462 0x62615588bc8303 0x2ea0c5c7070ec1) (w 0x1ec205dc2b1061a 0xe3c1b180f30122 0x5140a180bb055e 0x44c1dd870507d6)) (q (w 0x85c03b82088123 0x16e205dc17b08d2 0x40c04f40f38542 0x67608280f6831f) (w 0x4a025c04b0251 0x67e1e081330772 0x1742054c0a90be5 0x9a403c41a39152))) (q (q (w 0xb419883d0834f 0x5640f4829b02ce 0x1e341e282ad0556 0xee40d1829f0756) (w 0xb61de819f0782 0x1f7411281a7054d 0xa5c06485f30462 0xa7c00585ed0c02)) (q (w 0x68c1e483b9005a 0x16cc0cf83c10772 0x16b40ab85be805b 0xee4016858d0b32) (w 0x56c2ca402d8782 0x2204245415b8b76 0x2d40d8819f87ea 0x5b4261855104fe)))) (q (q (q (w 0x974085810902de 0x144c118804b00f2 0x2342b5808309a2 0x69c09a80f6834f) (w 0x69e43c827e826b 0x82a0d5c2310f8a 0xc0a03dc07b030a 0x2c3af41858812)) (q (w 0x21142bd808e835b 0x10e02185de838f 0x6aa0e7c4430291 0xeac05841ab84d2) (w 0x20c02b87ba83af 0x7c2ef40578172 0xa9c41081668173 0x118c14e81db8de2))) (q (q (w 0x7a605f851683bf 0x16fa019c2970065 0x24a0cec5f3033a 0x30405b41eb8aae) (w 0x1b443cd8166816f 0x30623381c90336 0x66e35981cb0481 0x210202ac16100a9)) (q (w 0x87400582650226 0x12fc19182ba82c3 0x14e40678271051a 0x25a0e5c04700e2) (w 0xe6c2cf4097835e 0x36c0a7814d0c0e 0x29206dc5c50bae 0x1c20f6c131062a)))))) (q (q (q (q (q (w 0x12542ef41f581a6 0x68c099801283ef 0x15623380548027 0xf520d1c1d500dd) (w 0x2c13241d588aa 0x7ae0f587e883f7 0xda401e830f0709 0x13f42ad403d819a)) (q (w 0x1640cc8445082a 0x7b4038405980ce 0x33617381ba80cf 0x66613f803f0501) (w 0x6ee2cd815d0b5d 0x8220bfc32502fd 0x2c10d8495100e 0xadc123804683db))) (q (q (w 0x6bc118827e841f 0x86628e86808423 0xc8413882f50161 0x352058c0470a72) (w 0x54c2ec40d5897e 0x66c2d041538b66 0x50a0a9c15302ba 0x171a0aec0bf0222)) (q (w 0x17b20a9c15902a6 0x16ca09ac00b026a 0x1aba0a9c60902a6 0x16820acc1b1036a) (w 0x16cc1e485c702ae 0x4ac005809082af 0x55e0a981570123 0x7ea0bec17d0dd5)))) (q (q (q (w 0x7840a9419b8436 0x1b94375870e82a7 0x5f41f441b58722 0x54c00981b502fb) (w 0x7742ec415382ae 0x54e2d9815702a6 0x812095c3930255 0x5342d04157838e)) (q (w 0x4ac2e385d9036b 0x173409441c782a6 0xe6c0e3404b8096 0x1e9c0a941c782a6) (w 0x145a0f0c7a903bb 0x7740b342058e5a 0x30e0f080c283bb 0x774149819d0bb2))) (q (q (w 0x7840e3800b0bda 0x30c0ce41dd8bb2 0x71c0f0800b0bda 0x5540ee82910bb2) (w 0x3dc2fc40c3838e 0x193c09081558206 0x2c2f681530186 0x54e10185de8187)) (q (w 0x1e5a0cec33f0275 0x21c12e41c780d6 0x20c038851300c2 0x6fe0df85de810f) (w 0x1812060c0c10bbd 0x4c2033c10100ce 0x152033c0670112 0x83a02ac00b0426))))) (q (q (q (q (w 0x60c034813d0082 0x14dc1878323025a 0x29406886330a7e 0x20c046809300ea) (w 0x13da044c2b70202 0x19e2052c1750986 0x4430740d181a6 0x52420781ea825b)) (q (w 0x177a0c1c1af02d2 0x3d430a41dd905e 0x7ae23485de83c3 0x71e03881c7013d) (w 0x71c06780cb0989 0x80e13e825c838f 0x21040c5811504c1 0x4561dd83eb07d2))) (q (q (w 0x18220c5c4630bbd 0xeca0bfc61502fe 0x4fa107c5430162 0x42c3cb80b700d6) (w 0x2de31183a680d7 0x22209fc64d0bbd 0xd541074089870a 0x19743be84ac841f)) (q (w 0x122c2478491067e 0xfa415e86ea8443 0x126c05f83dd09f2 0x2960c880a48447) (w 0x126c06388010bbd 0x89a111c223044f 0x88e111839307ba 0x12fc27a80c702e9)))) (q (q (q (w 0x424068800d0322 0x1c404f84cb0076 0x34c1188079011a 0xfec11186010bf2) (w 0xee304800b0bda 0x14c40e580b505d1 0xd405887970216 0xfec118813f00da)) (q (w 0x17e406780cb01a6 0xee01d80d30c02 0x11a40b480230411 0x18403285df04ba) (w 0x23403880c70996 0x8e01d85f90462 0x145c08480a504b9 0x8c2f6403b8462))) (q (q (w 0x78c03740238016 0x84c0c6816680df 0xa9c052c2150436 0x8c403c80b584d2) (w 0x2c2f680d30266 0x145a09fc0c30c02 0x5640fc40b5816a 0x9fa0acc0830a12)) (q (w 0x90c245417583e6 0x5d431d815907ea 0x5b40b587970aa6 0x15ac28484d101a2) (w 0x1e409b81090996 0x8c4025808d0106 0x17b406983fb0266 0x8c06186010016)))))))))) (q (w 0x4fc2fc404b8bf2 0x4fe02585df0046 0xe0c1f6831f04e5 0x34401d800f0262) (w 0x14e426581370216 0x34c023808d01ee 0x2c2f680c30c02 0x1f)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2139948428184489377798),(5,183),(7,8301494232769970315295),(8,62128917250080),(9,1008893188419813409),(10,12322934004627232448526),(12,752188008854315146),(13,1108004270018519175),(14,1053959972227219627),(15,58827831959599),(17,127006075519007),(18,139104396075239),(20,761195758670258311),(22,139103053217825),(23,12550791311),(24,12322934004626560901137),(25,132506856153263),(26,25840670990362),(27,711654513233231905),(28,172634801659954),(29,51509653788538611608340421009354080262),(30,826973266125254944301039149079),(33,118210050646062),(34,86444911365836851571318810),(35,428),(36,111611974221965),(37,127006075641887),(39,117660294701195),(40,70729023469513376347185294),(41,16980517089),(42,129208052736173),(43,8486322008206633984042),(44,7464206540935222400783436843786288),(45,208915598770268),(46,1585320401323098192),(49,208915598835804),(51,69521499480803324899622934),(53,123623216858935967258730521),(55,71939720181063231424782502),(56,17594266599438),(58,53332488683552),(60,30790016974870),(61,8781690606818346393735),(64,413),(65,432),(67,39549279419015091920086155802288840726),(68,123314234066868357698945055),(69,65289816381322892860866696),(70,420),(71,416),(72,123705729720472),(73,424),(75,94012204007450),(77,128655411232915),(79,17594266632214),(82,1008903635055394849),(83,103371643899066700337438802),(84,8264979098125117898785),(87,963870386419859479),(88,53331481591822),(89,3959832602),(90,767590530659906216649992445974),(91,76171182144862937689964698),(92,95664692748343),(93,1040427732532715665),(94,463901001410535438),(96,1058448727105191982),(97,1761313),(99,25840670990358),(102,1630361895557357579),(104,11437373171306787553311),(106,25993897478173524536410118),(107,87421711753363),(109,1080950782457413665),(110,106394769987741230205427744),(111,12323460948324696907823),(112,131956428439584),(113,1504258906229702670),(115,463901001343385614),(116,131947905646624),(117,481941790816395311),(118,129207784300683),(119,1071953480082612263),(120,1504264404458881038),(121,139100435169308),(122,1585329197751697440),(123,3959873562),(124,130875112096656881810341943),(125,102266259726495),(126,72544035498893657992716330),(127,11745435801),(128,56630755123222),(134,58830449360938),(135,5682034072250747191318),(136,10402357303),(138,128657961697437),(140,32439351566358),(142,842273197621764235),(147,120960708993171),(148,17044175241230),(149,123709487816857),(150,8855473039376483287072),(151,995414277253963912),(154,32438747406367),(157,7785300018),(158,1288047087694594062),(159,127008626917407),(160,481917599413035034),(164,59380809392170),(169,792727004046802990),(170,12483518519),(171,579403091805748244500957110303),(173,6862891436133170233377),(174,87415134281751),(175,222104838832168),(176,76171218979777348495466648),(177,15054128499941815549984),(187,53332219731985),(188,8781442908838773768327),(190,15101264017),(191,8855446077147984420878),(192,563003285641076761),(193,72846562074688047392055399),(194,8633895980596311834762),(195,8486322008206566809616),(196,123159866613912),(197,16175194158),(199,85214298890262),(201,1396217593270296598),(204,172627285393419),(205,9297996778898042585233),(206,14160920626),(207,8195009662498192237714924686901287),(208,9298167931629888307354),(209,71939720181063231424790663),(210,8855473083357954695207),(211,94909458282657221605474343),(213,777520045203722388183267631159),(214,102815746965650),(218,79167052046365),(221,8486186900221437157409),(222,32038674240282247750041606),(223,102815948431406),(224,279806186981681964129619886086),(227,15089702394911145582602),(231,563012083009773610),(232,11812561064),(234,1058470169796796589),(235,121502545084448),(237,8781704123664945242284),(238,16510705710),(239,8892384588107202551965),(240,1585399016740061216),(242,129207381516427),(244,1396198901572632631),(245,16040910894),(246,8781686103217041162374),(247,132503232192684),(250,391843406298734606),(251,12349218862),(253,1135009372491186328),(257,93693927983656080322551830),(258,1396212645467971606),(263,1010196552336365591817514876942),(264,172634801659959),(268,235299448217626),(271,1085463728604979342),(272,111834973447847063887560754),(282,131957033541800),(286,1053968768856514614),(294,12987642866949486813216),(305,101166613766289),(307,12618009843414642122777),(312,183623811153934),(338,10671595655),(356,123323641973908741550309414),(361,123709622419609),(363,132507124899985),(380,123709555024025),(385,128656954572938),(386,1071985919098724522),(387,131956428898385),(392,8154384215269987958920),(395,132506923581645),(405,563012083009732650),(411,1414189110826254383),(421,132506252402892),(430,1053959970884829322),(439,1288047087694561297),(441,87421510361227),(442,1837521980254421017),(446,10551803340134145040398),(448,123709018439833),(452,8892389116447653453993),(453,240187269024894923367306575878),(454,16175079577),(458,12323118657709512826894),(460,563012082338103325),(461,15100747921),(470,1058448728984379531),(471,1288046537536094225),(481,563012079788113946),(485,819734300642762767),(486,11142342353119804121105),(487,9663930383),(489,1085496718249345206),(491,15704318051),(492,7895990177304360976528),(494,83566574952471),(496,54),(497,132506923262127),(516,116010692018355),(523,6288294709540321106910483858055195),(528,74357793415438794904371366),(542,1062978719843836079),(548,37783101318056363772248104),(557,9298167905237917990945),(558,76171182144862937689718954),(580,10551929453568162258958),(586,12349464721),(587,72846562295386971605172393),(606,10671595662),(609,222652312666118),(610,224851335921670),(613,3449143),(614,3481903),(615,3514655),(616,3547451),(618,1058470171004715162),(629,12081045679),(637,128655344123947),(644,3547439),(649,3547447),(651,1396148323836420118),(656,1058442130840871051),(657,10551929453568162258970),(668,3514703),(672,3514711),(677,3514721),(682,3449191),(683,3481959),(686,15101198493),(687,3416427),(693,3449203),(704,16174686254),(710,702645114417979425),(736,8486340030308973068315),(753,126447528566823),(774,8634112112688173015079),(786,819741997224288271),(801,15101296794),(802,16980385946),(804,12416549017),(807,118208171557017),(818,10671579270),(832,172627285434394),(833,14429708435),(835,87421577412742),(836,139103322128538),(841,16980017320),(846,101717040799896),(848,87421443195014),(851,118208171532426),(853,8633918497494601515146),(855,1918659564040838266886),(856,1053960520640651402),(858,11142315338119445266446),(860,15704776851),(861,138550948733084),(868,94018915745931),(872,130853629173902),(875,102816283967647),(877,9076834030390988685446),(878,98416425255046),(882,123709622509772),(885,15101305032),(888,1482928),(889,15101264077),(890,1507501),(891,123709421101208),(893,626470204061646434574234353836),(898,15101296841),(902,119311374540934),(908,13356005721448725102666),(914,11812544649),(926,10671538315),(929,16175128791),(936,16174743697),(940,15772475607),(943,842273197286178962),(945,129207717511373),(946,96217939026059),(949,132506252443863),(954,14765604947),(966,10671497355),(967,972878686729740438),(969,116008611299462),(971,1842004685268148230),(972,115462278439071),(973,102816485294234),(974,1112521610857103526),(975,8781442908838773792903),(976,1085463728873414798),(978,11812544665),(979,11342651537),(980,1376413),(981,127005338452137),(985,11745337497),(991,842273197621723275),(992,16510754991),(994,1396148323836420134),(996,1135039063399309484),(999,9298240007917839073450),(1001,116009148244110),(1003,117661301424274),(1004,8486511180284925698087),(1007,86871082655759),(1010,12617969311018801094687),(1011,129207717437594),(1013,96217938968711),(1014,96217938993287),(1015,10671562899),(1016,842269349062525062),(1017,1085464278964977830),(1019,972895730300797075),(1022,833262149740863630),(1024,16510673071),(1028,589328978760583911203012952223),(1034,53199082445646305766228104),(1040,8781704123665549222057),(1044,123159664853081),(1047,16510705839),(1048,131955691233424),(1052,14094123101),(1053,6863008536317665730587),(1055,12081045649),(1056,15100780698),(1059,87421443252359),(1072,11745353867),(1076,8855148803289835233310),(1078,8781492448984833540251),(1085,8633913996085943459883),(1088,1819518574713471015),(1094,11745353881),(1105,6862891436128740794384)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521676,get4 s2521676 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521676 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x4c61f587050679 0x4fc01183fb001d 0x67a007c5f90096 0x1e5c0d884c30aa6) (w 0xcdc0cc827f0212 0x2342b5823101ee 0x1e40b6808309a2 0x132c068823101a6)) (q (w 0x17b40618601011a 0xce42ae40238016 0x5440a585950b76 0x972025c38d0b52) (w 0x134404684cb034e 0xcac2f741378106 0x8f42f485eb10f6 0xdf4079401f803e))) (q (q (w 0x3ce099800b0c4a 0x4b407a806d041d 0x1f640d2816f038e 0x50420b81050216) (w 0x151c0db80f30462 0x132c02384cf0102 0x128c0418509011a 0x2c0078613003e)) (q (w 0x8c0b780d0803f 0x2c06186010bda 0x234265801f0047 0x3c308401f8bbe) (w 0x122c1a9834481a3 0x3441f980f3891e 0x34c06787970a7a 0x8c4084808d0ad6)))) (q (q (q (w 0x111c0d9814881a3 0xec1f9848b1102 0x145c12e800d0986 0x132c0f880d100e2) (w 0x424085808d0ad6 0x7c30986150462 0x361f080f707c2 0x180406981330169)) (q (w 0x7c00585ed0186 0x36006808d0996 0x117404184d10421 0x3c1fb846700aa) (w 0x7e00585ed001a 0x7c08282a10b8d 0x2c07b85ec803f 0x6740bf401f803e))) (q (q (w 0x6c40ca86af0486 0x5bc07380bd0f8a 0x154c29e80f307ea 0x42c08481390f2e) (w 0x34c067856b0846 0x132c118800d018e 0x3dc00f85df011a 0x18941ca80f48077)) (q (w 0xd42ef81330206 0x20402385470a72 0x179400585eb0bbe 0x7e00f800b0076) (w 0x2c2f680a5026d 0x1804069813308ce 0x2c2f682310186 0x29609a85de8077))))) (q (q (q (q (w 0x80c073403b8076 0xec00640b582de 0x1ecc2d7400d803e 0x14f407983f30b82) (w 0x34c06780c50f2e 0x424118800f0266 0x21c077825c803f 0x234265856b003e)) (q (w 0x7e118821d08c6 0x81a01dc00d0c26 0x133c09e8061012e 0x118c118803b0432) (w 0xdd201dc00d043a 0xf2c058817700d6 0x169c02384cf0b26 0x2c08285b90f66))) (q (q (w 0xec02384cf008a 0x25c3d0403b8016 0x864267813d00c2 0x1ea200fc231003e) (w 0x11623187511042 0x18410f81830f41 0x133c02285b906fa 0x2c00f85e7008e)) (q (w 0xec10e8463001e 0x1ad200fc613001a 0x177c099800b0c4a 0x2241c580d48077) (w 0xa842f780c702c6 0x42c08487970b72 0xbdc0408547020a 0x2c0db85e70292)))) (q (q (q (w 0xec0b88035001e 0x8f4041810d0a12 0x2e42f385df036e 0x184c00f800b001e) (w 0x81c00c87f2803f 0x117c076827f035e 0x340998231043a 0xfdc04184d1003e)) (q (w 0x9a43a84019801e 0x3400c821d01f2 0x20ba00cc3e10106 0xd4403a403b8942) (w 0x90c09d8345069e 0x1f140d8819502be 0xfd40b780e7017a 0x130c2a9853d01e6))) (q (q (w 0x8c406781390f2e 0x15ac26581090216 0x31c2ef4045811a 0x1ac069804480d7) (w 0x6407b85df0846 0x182400585ed003e 0x7e10e81368033 0x1804069800d08c6)) (q (w 0x2c00c85ed0186 0x17b411886130172 0x34c00f40458016 0x2c2f680c30c02) (w 0x2c2f68231014a 0x3400c804508be 0x7640de400d8bf2 0x4e407380bd007e)))))) (q (q (q (q (q (w 0x3c200cc0cb019e 0x7e034813d0082 0xfe2ef80190069 0x1540b382750f1d) (w 0xe4c05f800f01fe 0x17841ee80d30c02 0x108c01f800d0016 0x2c2f0800f0bea)) (q (w 0x1e7c1248166807f 0x7b424a821b00aa 0x1842ef859508ce 0xfc03880c706de) (w 0xfe0078047099e 0xb6416687f70115 0xfb43798831067a 0x18041cd83930256))) (q (q (w 0x2fc00680d307ba 0x2c022c5ed0083 0x5a401c820a80ab 0x234265823104ba) (w 0x1c4030808309a2 0x177c23385ed00d3 0x154035c00b018e 0xd2c0574055807e)) (q (w 0x1ac1c681330016 0x3c1fb8317007e 0x165201fc00d00aa 0x404018838302fa) (w 0x34c00685f50bee 0x11c29c85ed0c02 0xc6007800b0186 0x8c01dc03b0bbd)))) (q (q (q (w 0x30c04185130062 0x156007800b007e 0x12c25087c10149 0x2c01f80c3001a) (w 0x4ba01fc055001e 0xeec16c80370c92 0xfb41f486f3067a 0x1b440d1404b8266)) (q (w 0x1654030821b03da 0x1784020836f00e2 0xfc0078047099e 0x10403440558016) (w 0x15602a800b0bda 0x144c24a821b0355 0x4441d1406989a2 0xcfc03481310602))) (q (q (w 0xfa41f583830fca 0x1a602385410106 0x1862035c39b0335 0xee406d806b02ae) (w 0xc403483ab0776 0x15406186010bda 0xfc005800d0266 0x177c02080c680ab)) (q (w 0x1a600585ed00aa 0x177c03480230061 0x8e041851300aa 0x17b44208041031d) (w 0x1aa020c00b001a 0x40c03288a30c8a 0x11ac006809f00e2 0x104007803f0046))))) (q (q (q (q (w 0x452020c00b008a 0x104061800d007e 0xee438286fa808b 0x1254035869d0dee) (w 0x34005839b02fa 0x3c01f802308d6 0x8e02280410186 0xe0c1808775014d)) (q (w 0x2c1f483eb0262 0x12c0c986f480ab 0xdc02a83b705a6 0xc406980450046) (w 0x10406186010bda 0x11c04185410a26 0x3c005800d0266 0xeec3b58114801f))) (q (q (w 0x8e01f800d001e 0x7ea018c22903f5 0x20ec09e403f843a 0x177c06387df07ba) (w 0x4cc0298031007e 0x11c267800f071a 0xfe011800d0016 0xfc01b80530061)) (q (w 0x4cc007838d0046 0x8c419b400d801a 0x8c40ae825c801f 0x50c05f810e8047) (w 0x342ec403f8236 0x1a9c3f580088083 0x20bc2508683008b 0x12e1fb800b01da)))) (q (q (q (w 0x8c02585e30bbd 0x10404185130bf2 0x79418381d68097 0x5c3c940538f1a) (w 0x40c0a18145074a 0x7841d585f901ee 0x10402980470a96 0xe43ce40538c12)) (q (w 0x15635088288073 0xfe02a803f0011 0x374114884703f5 0xbbc3eb4055854a) (w 0xfa032c007023e 0x1804023854b00aa 0xe42ef403f8082 0x104032803e8073))) (q (q (w 0x12c02980250eb2 0x2184022403f8c12 0x13442fc800f0bbe 0xfc30985d90106) (w 0x4441ae4053801a 0x17e4259846b10c2 0x2c35c80530942 0x14e006803f0bb2)) (q (w 0x1344022800f0bbd 0x2d40a040458106 0x2fc2ef80610c22 0x47c39e8861028a) (w 0x144c34185f9008a 0x3430985d90106 0x1840718058808b 0x40c1538145041a))))))) (q (q (q (q (q (q (w 0xf428b80f704d2 0xc9407a8355070e 0x11c2a585390022 0x2042b280830a26) (w 0x200419b85de8023 0x126c118808309a2 0xfc30980530bf2 0x17e40088614807b)) (q (w 0x3430085d90c26 0x46304803f007a 0x177c10e846303b5 0x118c40482a6807b) (w 0x1bc029c00b043a 0x177c0b4821d08c6 0x1042fc800f0046 0x20c26885130c26))) (q (q (w 0x8740e8805280ab 0x16610e81da80a7 0x87402c81e30fe5 0x3c01185df02d2) (w 0x20c28984d10bf2 0x15423080410c26 0x2c2f68011007e 0x3c30680228023)) (q (w 0x17e404184d10a26 0x1561188220807f 0x177c43087ed0011 0x70201fc7ef007e) (w 0x33424783fd05c6 0xfcc30a81730e32 0x144c11880230c32 0x23c2af856b0106)))) (q (q (q (w 0xadc309808d0aaa 0x1a610d85de80b3 0x11430080590bf1 0x116308800d0bb2) (w 0xc410684fb00ad 0x58404885df03f6 0xc60058041071a 0x1ae1dc81550c85)) (q (w 0xa9406c802b0115 0xe040048831067a 0xae3f7839b05a6 0x16c16384930891) (w 0x9ac1d586eb00c6 0x40c03c864304da 0x18642d983c30192 0x15e42fc82310c2a))) (q (q (w 0x19401586010102 0xae3ac806b0ec6 0x177a02dc4670bbd 0x7c403f40638392) (w 0x1d610485de80df 0x177a03cc1f103a5 0x1dc2ef407f842a 0x21e10085de80ef)) (q (w 0x177a042c1f10109 0x85c2ef408982f6 0x23e0f8846a8117 0x8aa048c1ff0bbd) (w 0x1b442ef409783e2 0x2c629085de814b 0x177a05ac7bf0bbd 0x1fb42ef40b989d6))))) (q (q (q (q (w 0x14602885de818f 0x177a064c7f30bbd 0x5e42ef40cd8ffa 0x35643685de81a3) (w 0x7206dc1f10d55 0x7542ef401d83e2 0x38e1f185de81bb 0x26a076c43d0bbd)) (q (w 0x1d942ef409b83e2 0xbe01785de81df 0x177a078c1f107b1 0x2ec2ef40f38fe2) (w 0x1ee03d85de8177 0x177a07ac11d0bbd 0xcc2ef40f783be 0x3e60b085de8067))) (q (q (w 0x3ea07fc7ab0bbd 0x14c2ef40fb83e2 0x40643085de80a7 0x1802082c88d0bbd) (w 0x1e9434941098186 0x2c01d410b8536 0x17e2086c0110186 0x10404185130046)) (q (w 0x436308810d02de 0x51c0a180730d0d 0x364332410f8f1a 0x99c0a281470b52) (w 0x17dc00a82b700c2 0xfcc02a40158be6 0xfc30885f9005a 0x17d2016c08d0ad6)))) (q (q (q (w 0xf40164015802a 0x1040868613053e 0xfc13c402d8022 0x1dc0fb86f100a2) (w 0x6ea01ec00b00d2 0x182400a803f00b2 0xf402385410a72 0x424020810d005a)) (q (w 0x3dc35d40158022 0xb400a858100a6 0x2200ac041021a 0xd72016c58d018e) (w 0x17d2016c02d0226 0x20c26880eb001e 0x184c00a80110212 0x2940b34015821a))) (q (q (w 0x2ec03480770de2 0x3bc004403d83d6 0x2a40ad80c701ae 0x1e4c1d2403f8be6) (w 0x44c15283ab0286 0xc1c414858d00ba 0x30c0ee8039020a 0x2042a382310162)) (q (w 0x144c011816909a2 0x10401e803f0106 0xe63048011002a 0x40406186b90059) (w 0xe43048041007a 0xa9a016c0150022 0x2fc28b8269107e 0xa6c05981030286)))))) (q (q (q (q (q (w 0x17e411880830a26 0xa400440398082 0x163408587ef012e 0x9430482a10072) (w 0x54032802d053e 0xa600880c30082 0xa7408c826904c5 0xa940a1806f017e)) (q (w 0x7a201cc4bd0226 0x130c24581431102 0xfc408181070362 0x1f3c059827f0332) (w 0x15ac04184d10a26 0x171c0b68231011a 0xf604185130046 0x43c11480bf0409))) (q (q (w 0x50c0818680807f 0x16343f7800901b2 0x1344289803d007e 0x30c03280390106) (w 0xb42fc860901f6 0x44020801508ca 0x3c2fc40118052 0x44309808309a2)) (q (w 0x9c40a4011805a 0x2c00885ec802b 0x3e40aa80f08023 0x119416b838d0eb2) (w 0x12c008802b004a 0x160406440258082 0xae03580108053 0x4401280310089)))) (q (q (q (w 0xb341f6402b8056 0x101c24d82c30e1a 0x3fc03d82350842 0x3c309402d83d6) (w 0xfe40118169005a 0x844041851309a2 0xac020808309a2 0x462fc8011004a)) (q (w 0x8c00781690051 0x20c26885130422 0x4400685d90c26 0x361f085f9004a) (w 0xa5c006400f84f6 0x8e14a800c8023 0x9630881cf0c31 0x171c126814f0bb1))) (q (q (w 0x2042a386090046 0x2d40c240298022 0xae006879b051e 0x32016c2910019) (w 0x7340064031838a 0xf6031800c8073 0x3201fc1250019 0x45c00640418246)) (q (w 0x12e090800c808b 0x32028c28f0019 0xa1c0064053837e 0x1660e1800c80ab) (w 0x3202ec28b0019 0x6b400640638526 0x1a605a800c80cb 0x2035c0d50019))))) (q (q (q (q (w 0x13c0064001801e 0x1de06d800c809f 0x3203dc0dd0019 0x3b4006408181c6) (w 0x26e04d800c812f 0x32054c3ad0019 0x1e6400640b1824e 0x2d63af800c8167)) (q (w 0x3205dc79b0019 0x1b5c006402f805e 0x326079800c818f 0x32021c0430019) (w 0xcc00640d581ea 0x36060800c8067 0x123a007c00f0031 0x32c05080a3047a))) (q (q (w 0xf401980288033 0x2861eb86108067 0x1aa040c0810051 0xa40c5802b0b02) (w 0xa600580810066 0x12ca010c02106fd 0xac1ae87d3010e 0x77406a804b0606)) (q (w 0xa4019c0430942 0xf7403840298016 0xf435880c88087 0x1f2404584968103) (w 0x59c03e8689076a 0x25c03d83490162 0x2ec02d800d060a 0x1a4040802b016a)))) (q (q (q (w 0x5f41e78488801b 0x17b402384cf0bb2 0xcfc2a080a70706 0x1a401e8303008e) (w 0xa41fb800d0c02 0x16c0ee802a80b7 0xfdc014800d0942 0x59c05c80d0801b)) (q (w 0xbe4030804280b7 0x1764016816700b6 0x12c42f680530052 0xf41ae830306e2) (w 0x340028069016a 0xebc00a85a0807b 0x59c3d285b307ba 0x12cc0438091005a))) (q (q (w 0x17b401e85d91082 0x2d40298047099e 0xa4034800d000a 0x5601680b8801b) (w 0x59a01ec05d0019 0x18041c982f9005a 0x54a021c52307ba 0x2940f384b10042)) (q (w 0x10c30083930012 0x1842f6852307ba 0xa404f80bf027a 0x133c020803f0206) (w 0x1764006803d008e 0x34061803a801b 0x6a404a80368043 0xa9c37881670c92)))))))) (q (q (q (q (q (q (w 0xedc043809100be 0x190c259806900a6 0xa4061802b022a 0x8400680c30942) (w 0x92406682788043 0x1740da81f70736 0x4a403080450b8e 0x17642f6810901a6)) (q (w 0x840818029001a 0x184a006c00b0066 0xbc03a4021804a 0xb40b3808900fe) (w 0x9600681eb00a6 0xe92014c05500a2 0x18c0b3402b8dd6 0xa400680ff0176))) (q (q (w 0x9400a806a8053 0x3600681eb0052 0x21a40d283cd030d 0x13343ef805703fa) (w 0x18413840158126 0xb8404e8815063e 0x2dc02385390092 0x44112802707ee)) (q (w 0x8c01881670072 0x6bc00a80390012 0x8407e4025801a 0x440d7800d004a) (w 0x21439288148043 0x8940028007004b 0x6bc00a803102ce 0x26c00680210046)))) (q (q (q (w 0xc42010c00d0042 0x6841d381890036 0x1b943eb401b8fae 0x9c00d817d0fce) (w 0xe425880090046 0x543d382250866 0x59c00681af0022 0x9200dc0210062)) (q (w 0x89400d80050046 0xe40188167002a 0x8404781af001a 0x4c0334015801a) (w 0xb5404c40139052 0x17c009817d0056 0x8c03183f709aa 0x2143d38225015e))) (q (q (w 0x1b6c300800d000e 0x2d400280510156 0x441fb87cf0962 0x14e406f8614800f) (w 0x1b6c3008007008e 0x59c00284090156 0x18c05a80510962 0x441fb800d0f9e)) (q (w 0x26c05a4005802a 0x1600a800d000a 0x1b4038800f0279 0x11c2678423001a) (w 0x1e2ec85ed0c22 0x65c0dc84c50591 0x2f40738019019e 0xffc046856b00e2))))) (q (q (q (q (w 0x1b4049855702de 0x3423680a10c26 0x1c2f685d90c22 0x30c1e94007800a) (w 0x18c0f782a6801f 0x34c0b7825b04d2 0x23426581090bda 0x1c0028611001a)) (q (w 0x3c07585d48027 0x4242f680130ba6 0xb4002800d000e 0x140818034800b) (w 0x1802002c5d9001a 0x1764002875903ea 0x1c036800c800f 0x7c00040078bb2))) (q (q (w 0x11c29c84cf0732 0x3e1cd85a08003 0x1940d783cd0c12 0x3404185090136) (w 0x32c00080c50b66 0x4f40818071019e 0x186430a8047099e 0x1c006801100da)) (q (w 0x12243a186008003 0x40368047099e 0x17b42ec800d000a 0x53c30440018016) (w 0x1600080230b8e 0x52c0a6800f0b65 0x400280230b8e 0x1602c801c8003)))) (q (q (q (w 0x1ba000c0010bb1 0x1e0a28143002e 0x2d411d816500f1 0x2a4004400f80ee) (w 0x13c1ae40138002 0x13405a40158136 0x4c34180008033 0x20a4070401b8016)) (q (w 0x2c00987ef0036 0xe24028401d8002 0x2b405581670166 0x740318143005a) (w 0x76000800b0026 0x2b441c80e90c11 0x741e980010286 0x6e00580130036))) (q (q (w 0x403286c90011 0x2200ec0010d06 0x160068065000a 0x6c04d801b003a) (w 0x1cc0a24009801a 0x340048003000e 0xe000804b0002 0x18242e381810b65)) (q (w 0x8c3f7882908b6 0x30c008800b0026 0x40a18145002e 0x6400740078006) (w 0x3400380148013 0xc00081450186 0xaa001c0010096 0x6a402f809d066a)))))) (q (q (q (w 0x2a411282a70dee 0xb40b380ad0046 0x5c009868300c6 0x40018143028a) (w 0x4c34180f10016 0x51400b800b001a 0x31a001c0010286 0xdcc03186dd00f2)) (q (w 0x50c0a28017001a 0x22003c0030002 0x2c0a2814301ca 0x3c40018001001a) (w 0xe000800d000e 0x1fbc32780130009 0x50c0a280170006 0x402580010016))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h55 h57 h59 h60 h61 h80 h94 h95 h96 h97 h103 h109 h111 h124 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4013 u60 60) u124 124)
  have u81 := (R (R Z4014 u60 60) u124 124)
  have u33 := (R (R Z4099 u60 60) u124 124)
  have u39 := (R (R (R Z4112 u60 60) u103 103) u124 124)
  have u50 := (R (R Z4149 u60 60) u124 124)
  have u114 := (R (R Z4150 u60 60) u124 124)
  have good : Claims4 f s2521676 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1171,(R (R Z2620 u55 55) u59 59),(R (R Z4122 u60 60) u124 124)⟩,⟨(R Z350 u103 103),(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z2907 u128 128),(R Z350 u103 103)⟩,⟨(R Z617 u80 80),(R u98 Z1932 98),Z3538,(R Z617 u80 80)⟩,⟨Z960,(R Z2222 u111 111),Z3881,Z960⟩⟩,⟨⟨(R u65 Z130 65),(R u96 Z1222 96),(R (R Z2699 u114 114) u124 124),(R u65 Z130 65)⟩,⟨(R u1 Z420 1),(R u96 (R u94 Z1542 94) 96),(R (R Z3068 u121 121) u124 124),(R u1 Z420 1)⟩,⟨(R u109 Z660 109),(R u39 Z2013 39),Z3613,(R u109 Z660 109)⟩,⟨(R u82 Z1000 82),(R (R (R u109 Z2323 109) u111 111) u125 125),(R (R Z3916 u60 60) u124 124),(R u82 Z1000 82)⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1297 18),Z2753,(R u1 Z212 1)⟩,⟨Z513,Z1792,Z3321,Z513⟩,⟨(R Z750 u31 31),(R u57 Z2067 57),Z3722,(R Z750 u31 31)⟩,⟨Z1053,(R u109 Z2365 109),Z3955,Z1053⟩⟩,⟨⟨Z300,(R Z1389 u95 95),(R u127 Z2837 127),Z300⟩,⟨Z548,Z1852,Z3458,Z548⟩,⟨(R u82 Z906 82),(R u98 Z2157 98),Z3806,(R u82 Z906 82)⟩,⟨(R u82 Z1103 82),Z2459,Z4034,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1180 u95 95),Z2644,(R (R Z4139 u60 60) u124 124)⟩,⟨Z374,(R u94 Z1479 94),(R (R (R u57 Z2933 57) u59 59) u61 61),Z374⟩,⟨Z630,(R u98 Z1942 98),Z3543,Z630⟩,⟨(R Z964 u81 81),Z2230,Z3885,(R Z964 u81 81)⟩⟩,⟨⟨Z175,(R u96 Z1228 96),(R (R Z2724 u55 55) u61 61),Z175⟩,⟨(R u65 Z437 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z3201 u30 30) u61 61),(R u65 Z437 65)⟩,⟨(R Z694 u30 30),(R u39 Z2021 39),Z3637,(R Z694 u30 30)⟩,⟨(R u82 Z1010 82),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3924,(R u82 Z1010 82)⟩⟩,⟨⟨(R u65 Z227 65),(R u94 (R u82 Z1325 82) 94),Z2767,(R u65 Z227 65)⟩,⟨Z522,(R u34 Z1802 34),Z3331,Z522⟩,⟨(R (R Z776 u95 95) u111 111),(R u109 Z2103 109),Z3759,(R (R Z776 u95 95) u111 111)⟩,⟨Z1064,Z2370,Z3960,Z1064⟩⟩,⟨⟨(R u39 Z315 39),Z1394,(R u127 Z2850 127),(R u39 Z315 39)⟩,⟨Z555,(R (R Z1877 u33 33) u45 45),Z3464,Z555⟩,⟨Z917,Z2179,Z3835,Z917⟩,⟨(R u82 Z1115 82),(R (R (R Z2484 u80 80) u111 111) u128 128),Z4045,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1192,Z2653,(R (R Z4156 u60 60) u124 124)⟩,⟨Z383,(R u96 (R u94 Z1527 94) 96),Z2965,Z383⟩,⟨Z646,(R u98 Z1949 98),Z3578,Z646⟩,⟨(R u18 Z972 18),Z2254,Z3897,(R u18 Z972 18)⟩⟩,⟨⟨(R Z190 u66 66),(R u57 Z1248 57),Z2736,(R Z190 u66 66)⟩,⟨(R u65 Z450 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u127 Z3257 127),(R u65 Z450 65)⟩,⟨(R Z719 u80 80),Z2053,Z3670,(R Z719 u80 80)⟩,⟨Z1025,Z2345,Z3936,Z1025⟩⟩,⟨⟨(R u65 Z237 65),Z1341,Z2783,(R u65 Z237 65)⟩,⟨Z530,(R u98 Z1828 98),Z3339,Z530⟩,⟨Z782,(R u34 Z2122 34),Z3773,Z782⟩,⟨(R Z1071 u81 81),(R u63 (R u39 Z2390 39) 63),Z3972,(R Z1071 u81 81)⟩⟩,⟨⟨Z329,(R u96 Z1425 96),(R Z2880 u55 55),Z329⟩,⟨Z561,(R (R Z1901 u97 97) u103 103),Z3495,Z561⟩,⟨Z936,Z2199,Z3854,Z936⟩,⟨Z1129,Z2488,Z4054,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1215,Z2679,(R (R Z4167 u60 60) u124 124)⟩,⟨(R Z403 u80 80),(R u96 (R u94 Z1538 94) 96),(R (R (R Z3015 u114 114) u121 121) u124 124),(R Z403 u80 80)⟩,⟨Z656,(R (R u39 Z1982 39) u55 55),Z3593,Z656⟩,⟨(R u18 Z985 18),(R Z2273 u124 124),Z3909,(R u18 Z985 18)⟩⟩,⟨⟨(R u1 Z200 1),Z1273,Z2749,(R u1 Z200 1)⟩,⟨Z492,(R u39 Z1764 39),(R u63 Z3272 63),Z492⟩,⟨Z735,Z2057,Z3686,Z735⟩,⟨Z1039,(R u109 Z2358 109),Z3944,Z1039⟩⟩,⟨⟨Z261,(R (R Z1364 u31 31) u59 59),(R Z2802 u114 114),Z261⟩,⟨Z543,(R u98 Z1838 98),Z3424,Z543⟩,⟨Z790,(R u34 Z2137 34),Z3794,Z790⟩,⟨(R u18 Z1077 18),(R u63 (R u39 Z2402 39) 63),(R (R Z3979 u60 60) u124 124),(R u18 Z1077 18)⟩⟩,⟨⟨Z340,(R Z1444 u124 124),Z2898,Z340⟩,⟨(R Z612 u80 80),(R u34 Z1916 34),Z3517,(R Z612 u80 80)⟩,⟨Z949,(R Z2217 u111 111),Z3873,Z949⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),(R (R Z4063 u60 60) u124 124),(R (R Z1153 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1176 u95 95),Z2641,Z4123⟩,⟨(R Z351 u103 103),(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z2909 u128 128),(R Z351 u103 103)⟩,⟨Z618,(R u98 Z1936 98),Z3539,Z618⟩,⟨Z961,Z2223,Z3882,Z961⟩⟩,⟨⟨Z139,(R u96 Z1223 96),Z2700,Z139⟩,⟨(R u1 Z421 1),(R u94 Z1551 94),Z3177,(R u1 Z421 1)⟩,⟨(R u109 Z663 109),(R u39 Z2016 39),Z3620,(R u109 Z663 109)⟩,⟨(R u82 Z1007 82),(R (R u109 Z2324 109) u111 111),Z3918,(R u82 Z1007 82)⟩⟩,⟨⟨(R u1 Z213 1),(R u18 Z1303 18),Z2755,(R u1 Z213 1)⟩,⟨Z517,(R (R Z1794 u97 97) u103 103),Z3325,Z517⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u57 Z2080 57),Z3749,(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨Z1057,Z2367,Z3956,Z1057⟩⟩,⟨⟨Z308,(R Z1390 u95 95),(R u127 Z2841 127),Z308⟩,⟨Z550,(R u39 Z1855 39),Z3460,Z550⟩,⟨(R u82 Z907 82),(R u98 Z2158 98),Z3823,(R u82 Z907 82)⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2460,Z4039,(R u94 (R u82 Z1107 82) 94)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1181 u95 95),Z2645,Z4140⟩,⟨Z375,(R u94 Z1481 94),(R (R (R u57 Z2934 57) u59 59) u61 61),Z375⟩,⟨Z632,(R u98 Z1943 98),Z3574,Z632⟩,⟨(R Z966 u81 81),Z2236,Z3886,(R Z966 u81 81)⟩⟩,⟨⟨Z176,Z1231,(R (R Z2726 u55 55) u61 61),Z176⟩,⟨(R u65 Z446 65),(R u98 Z1735 98),(R u94 Z3223 94),(R u65 Z446 65)⟩,⟨(R Z695 u30 30),Z2031,Z3639,(R Z695 u30 30)⟩,⟨(R u82 Z1011 82),Z2329,Z3929,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1328 82),Z2768,(R u65 Z231 65)⟩,⟨Z524,(R u34 Z1810 34),Z3333,Z524⟩,⟨Z778,(R (R Z2114 u97 97) u121 121),Z3762,Z778⟩,⟨Z1065,Z2371,Z3964,Z1065⟩⟩,⟨⟨(R u39 Z318 39),Z1397,(R Z2855 u103 103),(R u39 Z318 39)⟩,⟨Z556,(R u109 Z1886 109),Z3465,Z556⟩,⟨Z922,(R Z2191 u59 59),Z3837,Z922⟩,⟨(R u94 (R u82 Z1119 82) 94),(R (R (R Z2485 u80 80) u111 111) u128 128),Z4046,(R u94 (R u82 Z1119 82) 94)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u96 Z1210 96),Z2654,(R (R Z4160 u60 60) u124 124)⟩,⟨Z385,(R u96 (R u94 Z1528 94) 96),(R u57 Z2971 57),Z385⟩,⟨(R u109 Z648 109),(R u39 Z1959 39),Z3579,(R u109 Z648 109)⟩,⟨(R u18 Z974 18),Z2256,Z3901,(R u18 Z974 18)⟩⟩,⟨⟨(R Z191 u66 66),(R u57 Z1251 57),Z2742,(R Z191 u66 66)⟩,⟨(R u65 Z452 65),Z1746,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127) u128 128),(R u65 Z452 65)⟩,⟨Z724,Z2054,Z3680,Z724⟩,⟨Z1032,(R Z2354 u45 45),(R (R Z3938 u60 60) u124 124),Z1032⟩⟩,⟨⟨(R u65 Z238 65),Z1343,Z2787,(R u65 Z238 65)⟩,⟨Z531,(R u98 Z1829 98),Z3341,Z531⟩,⟨Z784,(R u34 Z2125 34),Z3774,Z784⟩,⟨(R Z1072 u81 81),(R u63 Z2392 63),Z3975,(R Z1072 u81 81)⟩⟩,⟨⟨Z331,(R u96 Z1426 96),(R Z2883 u55 55),Z331⟩,⟨Z562,(R u34 Z1906 34),Z3496,Z562⟩,⟨Z937,Z2200,Z3861,Z937⟩,⟨Z1130,(R u57 Z2499 57),Z4056,Z1130⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u96 Z1216 96),Z2680,(R u65 Z127 65)⟩,⟨(R Z404 u80 80),(R u96 (R u94 Z1539 94) 96),(R u127 Z3061 127),(R Z404 u80 80)⟩,⟨(R u109 Z657 109),(R (R u39 Z1983 39) u55 55),Z3594,(R u109 Z657 109)⟩,⟨(R u82 Z997 82),(R Z2275 u124 124),Z3912,(R u82 Z997 82)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1285 u81 81) u121 121),(R Z2750 u125 125),(R u1 Z205 1)⟩,⟨(R Z509 u66 66),(R Z1770 u33 33),Z3317,(R Z509 u66 66)⟩,⟨(R Z747 u31 31),(R Z2058 u103 103),Z3688,(R Z747 u31 31)⟩,⟨Z1043,(R u109 Z2359 109),Z3945,Z1043⟩⟩,⟨⟨(R Z270 u2 2),(R (R Z1366 u31 31) u59 59),(R Z2804 u114 114),(R Z270 u2 2)⟩,⟨Z544,(R u98 Z1839 98),Z3445,Z544⟩,⟨Z792,(R u98 Z2145 98),Z3799,Z792⟩,⟨(R u18 Z1082 18),Z2435,Z3980,(R u18 Z1082 18)⟩⟩,⟨⟨Z343,Z1447,Z2901,Z343⟩,⟨(R Z613 u80 80),(R u34 Z1918 34),Z3524,(R Z613 u80 80)⟩,⟨Z950,(R Z2218 u111 111),Z3874,Z950⟩,⟨(R (R Z1154 u31 31) u55 55),Z2594,Z4118,(R (R Z1154 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1177 u95 95),Z2642,Z4135⟩,⟨(R Z352 u103 103),(R (R Z1473 u31 31) u61 61),(R Z2910 u128 128),(R Z352 u103 103)⟩,⟨Z621,(R u98 Z1937 98),Z3540,Z621⟩,⟨Z962,Z2224,Z3883,Z962⟩⟩,⟨⟨Z141,(R u96 Z1225 96),(R (R Z2721 u55 55) u61 61),Z141⟩,⟨(R u1 Z424 1),(R u96 (R u94 Z1643 94) 96),(R (R Z3199 u30 30) u61 61),(R u1 Z424 1)⟩,⟨(R u109 Z664 109),(R u39 Z2019 39),Z3632,(R u109 Z664 109)⟩,⟨(R u82 Z1008 82),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3919,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1316 82),Z2756,(R u65 Z221 65)⟩,⟨Z518,(R (R Z1795 u97 97) u103 103),Z3327,Z518⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R (R Z2086 u33 33) u45 45),Z3756,(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨Z1058,Z2368,Z3957,Z1058⟩⟩,⟨⟨(R u39 Z309 39),(R Z1392 u95 95),(R u127 Z2843 127),(R u39 Z309 39)⟩,⟨Z551,(R u39 Z1856 39),Z3462,Z551⟩,⟨(R u82 Z910 82),(R u98 Z2161 98),Z3826,(R u82 Z910 82)⟩,⟨(R u82 Z1109 82),Z2472,Z4041,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1182,Z2646,Z4153⟩,⟨Z377,Z1490,(R (R (R u57 Z2935 57) u59 59) u61 61),Z377⟩,⟨(R Z643 u45 45),(R u98 Z1944 98),Z3575,(R Z643 u45 45)⟩,⟨(R Z967 u81 81),Z2241,Z3895,(R Z967 u81 81)⟩⟩,⟨⟨Z186,Z1235,Z2732,Z186⟩,⟨(R u65 Z447 65),(R u98 Z1736 98),(R (R Z3224 u125 125) u128 128),(R u65 Z447 65)⟩,⟨(R u94 Z703 94),Z2051,Z3641,(R u94 Z703 94)⟩,⟨Z1021,Z2341,Z3931,Z1021⟩⟩,⟨⟨(R u65 Z232 65),(R u94 (R u82 Z1331 82) 94),Z2781,(R u65 Z232 65)⟩,⟨Z528,(R u98 Z1826 98),Z3335,Z528⟩,⟨Z779,Z2117,Z3763,Z779⟩,⟨Z1069,Z2381,Z3965,Z1069⟩⟩,⟨⟨(R u39 Z320 39),Z1402,Z2859,(R u39 Z320 39)⟩,⟨Z557,(R u109 Z1887 109),Z3467,Z557⟩,⟨Z934,(R Z2193 u59 59),Z3847,Z934⟩,⟨(R u94 (R u82 Z1120 82) 94),(R (R (R Z2486 u80 80) u111 111) u128 128),(R (R Z4048 u60 60) u124 124),(R u94 (R u82 Z1120 82) 94)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u96 Z1213 96),(R (R Z2671 u50 50) u60 60),(R (R Z4163 u60 60) u124 124)⟩,⟨(R Z400 u80 80),(R u96 (R u94 Z1529 94) 96),(R u57 Z2972 57),(R Z400 u80 80)⟩,⟨(R u109 Z653 109),(R u39 Z1965 39),Z3589,(R u109 Z653 109)⟩,⟨(R u18 Z981 18),Z2262,Z3902,(R u18 Z981 18)⟩⟩,⟨⟨Z194,Z1262,(R Z2747 u125 125),Z194⟩,⟨Z460,(R u39 Z1751 39),(R u63 Z3266 63),Z460⟩,⟨Z725,Z2055,Z3682,Z725⟩,⟨Z1037,(R u109 Z2356 109),Z3939,Z1037⟩⟩,⟨⟨(R u65 Z239 65),Z1349,Z2788,(R u65 Z239 65)⟩,⟨Z536,(R u98 Z1836 98),Z3375,Z536⟩,⟨Z786,(R u34 Z2128 34),Z3787,Z786⟩,⟨(R Z1074 u81 81),(R u63 (R u39 Z2399 39) 63),Z3976,(R Z1074 u81 81)⟩⟩,⟨⟨Z332,(R u96 Z1432 96),(R Z2884 u55 55),Z332⟩,⟨Z563,(R u34 Z1910 34),Z3500,Z563⟩,⟨(R Z940 u17 17),Z2205,Z3866,(R Z940 u17 17)⟩,⟨Z1141,(R (R (R Z2511 u17 17) u33 33) u50 50),Z4059,Z1141⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u96 Z1217 96),Z2692,(R u65 Z128 65)⟩,⟨(R Z405 u80 80),(R u96 (R u94 Z1540 94) 96),(R u127 Z3062 127),(R Z405 u80 80)⟩,⟨Z658,(R (R u39 Z1984 39) u55 55),Z3595,Z658⟩,⟨(R u82 Z998 82),(R u109 Z2309 109),Z3913,(R u82 Z998 82)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1286 u81 81) u121 121),(R Z2751 u125 125),(R u1 Z207 1)⟩,⟨(R Z510 u66 66),Z1780,Z3318,(R Z510 u66 66)⟩,⟨(R Z748 u31 31),(R Z2060 u103 103),Z3706,(R Z748 u31 31)⟩,⟨(R Z1048 u17 17),(R u109 Z2361 109),Z3950,(R Z1048 u17 17)⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1367 u31 31) u59 59),(R Z2805 u114 114),(R Z296 u66 66)⟩,⟨Z545,(R u98 Z1840 98),Z3451,Z545⟩,⟨Z795,(R u98 Z2148 98),Z3800,Z795⟩,⟨(R u18 Z1095 18),Z2456,Z4023,(R u18 Z1095 18)⟩⟩,⟨⟨(R Z348 u103 103),Z1464,Z2904,(R Z348 u103 103)⟩,⟨(R Z614 u80 80),(R u34 Z1922 34),Z3531,(R Z614 u80 80)⟩,⟨Z951,(R Z2219 u111 111),Z3875,Z951⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2615 u55 55) u59 59),Z4119,(R (R Z1155 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z1179 u95 95),Z2643,Z4137⟩,⟨Z353,(R u94 Z1478 94),(R Z2911 u128 128),Z353⟩,⟨Z624,(R u98 Z1938 98),Z3542,Z624⟩,⟨Z963,Z2228,Z3884,Z963⟩⟩,⟨⟨Z173,(R u96 Z1226 96),(R (R Z2722 u55 55) u61 61),Z173⟩,⟨(R u65 Z434 65),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R Z3200 u30 30) u61 61),(R u65 Z434 65)⟩,⟨Z665,(R u39 Z2020 39),Z3633,Z665⟩,⟨(R u82 Z1009 82),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3923,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z225 65),(R u94 (R u82 Z1319 82) 94),Z2757,(R u65 Z225 65)⟩,⟨Z519,Z1799,Z3328,Z519⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u109 Z2091 109),Z3758,(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨Z1063,Z2369,(R (R Z3959 u60 60) u124 124),Z1063⟩⟩,⟨⟨(R u39 Z310 39),(R Z1393 u95 95),(R u127 Z2847 127),(R u39 Z310 39)⟩,⟨Z554,(R u39 Z1868 39),Z3463,Z554⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2170,Z3830,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u94 (R u82 Z1113 82) 94),(R (R Z2482 u111 111) u128 128),Z4044,(R u94 (R u82 Z1113 82) 94)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1185,Z2647,Z4154⟩,⟨Z378,(R (R Z1499 u95 95) u125 125),(R (R (R u57 Z2938 57) u59 59) u61 61),Z378⟩,⟨Z645,(R u98 Z1948 98),Z3577,Z645⟩,⟨Z970,Z2250,Z3896,Z970⟩⟩,⟨⟨Z187,(R u57 Z1239 57),Z2733,Z187⟩,⟨(R u65 Z449 65),(R u98 Z1739 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u65 Z449 65)⟩,⟨(R u94 Z716 94),Z2052,Z3644,(R u94 Z716 94)⟩,⟨Z1023,Z2343,Z3934,Z1023⟩⟩,⟨⟨(R u65 Z233 65),(R u94 (R u82 Z1332 82) 94),Z2782,(R u65 Z233 65)⟩,⟨Z529,(R u98 Z1827 98),Z3337,Z529⟩,⟨Z781,(R u34 Z2119 34),Z3764,Z781⟩,⟨(R Z1070 u81 81),(R u63 Z2388 63),Z3970,(R Z1070 u81 81)⟩⟩,⟨⟨Z328,(R u96 Z1421 96),Z2873,Z328⟩,⟨Z558,(R u109 Z1898 109),Z3488,Z558⟩,⟨Z935,(R Z2195 u59 59),Z3849,Z935⟩,⟨(R u82 Z1121 82),(R (R Z2487 u80 80) u128 128),Z4049,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1214,(R (R Z2673 u50 50) u60 60),Z4164⟩,⟨Z402,(R u96 (R u94 Z1530 94) 96),(R (R Z2991 u50 50) u60 60),Z402⟩,⟨(R u109 Z654 109),(R (R u39 Z1979 39) u55 55),Z3591,(R u109 Z654 109)⟩,⟨(R u18 Z983 18),Z2267,Z3907,(R u18 Z983 18)⟩⟩,⟨⟨(R u1 Z195 1),Z1267,(R Z2748 u125 125),(R u1 Z195 1)⟩,⟨Z471,(R u39 Z1763 39),(R u63 Z3267 63),Z471⟩,⟨Z726,Z2056,Z3684,Z726⟩,⟨Z1038,(R u109 Z2357 109),Z3940,Z1038⟩⟩,⟨⟨Z249,(R (R Z1363 u31 31) u59 59),Z2789,Z249⟩,⟨Z539,(R u98 Z1837 98),Z3395,Z539⟩,⟨Z788,(R u34 Z2134 34),Z3789,Z788⟩,⟨Z1076,(R u63 Z2401 63),Z3977,Z1076⟩⟩,⟨⟨Z334,(R u96 Z1437 96),Z2897,Z334⟩,⟨Z565,(R u34 Z1911 34),Z3505,Z565⟩,⟨Z948,Z2212,Z3868,Z948⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z4061,(R (R Z1151 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1218,(R (R Z2697 u114 114) u124 124),(R u65 Z129 65)⟩,⟨(R u1 Z408 1),(R u96 (R u94 Z1541 94) 96),(R u127 Z3063 127),(R u1 Z408 1)⟩,⟨(R u109 Z659 109),Z2011,Z3596,(R u109 Z659 109)⟩,⟨(R u82 Z999 82),(R u109 Z2311 109),Z3914,(R u82 Z999 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1288,(R Z2752 u125 125),(R u1 Z211 1)⟩,⟨Z512,Z1781,Z3319,Z512⟩,⟨(R Z749 u31 31),Z2064,Z3719,(R Z749 u31 31)⟩,⟨Z1051,(R u109 Z2363 109),Z3952,Z1051⟩⟩,⟨⟨(R Z298 u66 66),(R Z1388 u95 95),(R u127 Z2834 127),(R Z298 u66 66)⟩,⟨Z546,(R u98 Z1841 98),Z3456,Z546⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z2154 98),Z3803,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R Z1100 u30 30),Z2458,(R (R Z4032 u60 60) u124 124),(R Z1100 u30 30)⟩⟩,⟨⟨(R Z349 u103 103),(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z2906 u128 128),(R Z349 u103 103)⟩,⟨(R Z616 u80 80),(R u34 Z1924 34),Z3536,(R Z616 u80 80)⟩,⟨Z952,(R Z2221 u111 111),Z3880,Z952⟩,⟨Z1159,(R (R Z2616 u55 55) u59 59),Z4120,Z1159⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
