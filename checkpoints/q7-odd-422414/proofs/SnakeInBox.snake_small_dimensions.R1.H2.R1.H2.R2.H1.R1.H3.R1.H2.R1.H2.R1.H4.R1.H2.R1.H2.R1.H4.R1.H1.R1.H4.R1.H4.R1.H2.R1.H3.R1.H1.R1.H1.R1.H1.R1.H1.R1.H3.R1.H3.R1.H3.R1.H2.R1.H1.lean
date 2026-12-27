import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s2574694 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 13087752250) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 127005338443943) (lf 44535523106831) (lf 8658034785)) (node (node (lf 43432789794827) (lf 136355548954736) (lf 43432789794827) (lf 43432789794827)) (lf 1974447) (lf 14094483606) (lf 3342661)) (node (lf 30238650343447) (lf 66524279136297) (lf 1908965) (lf 3506559)) (node (lf 990878240020267148) (lf 1745101) (lf 16175177961) (lf 113260301500446))) (node (node (node (lf 9597689991) (lf 1876163) (lf 9597689991) (lf 9597689991)) (lf 1515689) (lf 53331750412305) (lf 3326221)) (node (lf 113811198697611) (lf 63225878437907) (lf 1558297153620230170) (lf 3391835)) (node (lf 12282224791) (lf 9150418326558640242840) (lf 1908841) (lf 131951059927056)) (node (lf 10671571094) (lf 15503777927) (lf 16309182643) (lf 1597475))) (node (node (node (lf 1138699) (lf 133054732320846) (lf 1138699) (lf 1138699)) (lf 102815948431499) (lf 123709085556881) (lf 3162407)) (node (lf 9731940489) (lf 4094074931) (lf 1135028616360984732) (lf 3457383)) (node (lf 101165338624136) (lf 33539064438813) (lf 9150666052579048063144) (lf 15369175064)) (node (lf 319523) (lf 1044949476249747592) (lf 9298276040562678857908) (lf 16643981347))) (node (node (node (lf 13624500363) (lf 16241279077) (lf 13624500363) (lf 13624500363)) (lf 1941677) (lf 1744981) (lf 3473719)) (node (lf 12013756563) (lf 1499191) (lf 1843420) (lf 3424627)) (node (lf 102815008792731) (lf 581699) (lf 13429720636300764741676) (lf 123155772080156)) (node (lf 1876137) (lf 7315497035) (lf 2072811) (lf 136351119769646)))) (node (node (node (node (lf 1597575) (lf 15369453626) (lf 1597575) (lf 1597575)) (lf 127005338427527) (lf 12322848423038629232654) (lf 3195139)) (node (node (lf 43433863667727) (lf 16913465464) (lf 43433863667727) (lf 43433863667727)) (lf 1384593) (lf 53332287332377) (lf 3162443)) (node (lf 87421443301523) (lf 136901614297269) (lf 57731273252903) (lf 86871082516496)) (node (lf 990895282651824268) (lf 1630279) (lf 1990771) (lf 126454441230366))) (node (node (node (lf 11208351879) (lf 16241279043) (lf 11208351879) (lf 11208351879)) (lf 15637881001) (lf 62128917192721) (lf 3375385)) (node (lf 113811198828687) (lf 100617462112403) (lf 6510321693) (lf 3318163)) (node (lf 31338296188951) (lf 1414163272303001642) (lf 66527500755017) (lf 85772107743256)) (node (lf 18144022470681) (lf 5973286983) (lf 66528306159669) (lf 15033172003))) (node (node (node (lf 2885902347) (lf 15369764960) (lf 2885902347) (lf 2885902347)) (lf 8633913991695816810658) (lf 8855378520966094717072) (lf 3309867)) (node (lf 1812127763) (lf 7852236853) (lf 778319) (lf 3309929)) (node (lf 32437673631771) (lf 12685107357) (lf 1925227) (lf 133051108442136)) (node (lf 1368227) (lf 7181295691) (lf 13872528070710125199448) (lf 100067235512366))) (node (node (node (lf 95118293049483) (lf 2064485) (lf 95118293049483) (lf 95118293049483)) (lf 25841409253391) (lf 7852499029) (lf 3473723)) (node (lf 1220629) (lf 1396146674501730326) (lf 63229100089443) (lf 3252619)) (node (lf 102815008776331) (lf 1630403) (lf 139104127393965) (lf 128653330300956)) (node (lf 1026919682631073954) (lf 14027432139) (lf 1925307) (lf 13087719478)))) (node (node (node (node (lf 1335443) (lf 133053390143546) (lf 1335443) (lf 1335443)) (lf 8486322021408760414342) (lf 936862535504150670) (lf 3326211)) (node (lf 113809185431691) (lf 1080959579624636560) (lf 12691900403601361141784) (lf 3440975)) (node (lf 10671562903) (lf 136901614297257) (lf 1612345298024710182) (lf 102264245534736)) (node (lf 18144022421519) (lf 12027736542807803314182) (lf 1666395641519685682) (lf 136350046027806))) (node (node (node (lf 13356032135) (lf 2064451) (lf 13356032135) (lf 13356032135)) (lf 58827026571307) (lf 114912858316945) (lf 3440927)) (node (lf 7600842271574581174410) (lf 133603213631667) (lf 123709890863261) (lf 3514795)) (node (lf 84628054252200188107210760) (lf 12685107379) (lf 136905372803303) (lf 95667712540696)) (node (lf 53328528793625) (lf 7047159881) (lf 136905641320661) (lf 1876131))) (node (node (node (lf 10403029131) (lf 133055940280416) (lf 10403029131) (lf 10403029131)) (lf 4094009387) (lf 1728595) (lf 3457327)) (node (lf 5570256915) (lf 16443154611) (lf 53332555800657) (lf 3244397)) (node (lf 2080595987) (lf 12684992669) (lf 1630362445917274154) (lf 10469269532)) (node (lf 434217) (lf 129206509478091) (lf 136905641238713) (lf 113261375242286))) (node (node (node (lf 1171471) (lf 133056342933606) (lf 1171471) (lf 1171471)) (lf 1360112928808026126) (lf 16443482325) (lf 3309885)) (node (lf 117108525703317) (lf 101717107859607) (lf 8634112179769926238370) (lf 3187075)) (node (lf 837755303000948874) (lf 696397) (lf 9298240007367613317292) (lf 16912711708)) (node (lf 56628540153895) (lf 14832771277) (lf 16980549821) (lf 15369420854)))) (node (node (node (node (lf 2617368583) (lf 15033172035) (lf 2617368583) (lf 2617368583)) (lf 7046897705) (lf 1712209) (lf 3514795)) (node (lf 113810124972175) (lf 63225878454323) (lf 5570650139) (lf 3162451)) (node (lf 10671546515) (lf 136901614280857) (lf 127558852821158) (lf 9664503824)) (node (lf 10551960966121102950414) (lf 13490512007) (lf 16443662515) (lf 12214255651))) (node (node (node (lf 92919001391241) (lf 15369617486) (lf 92919001391241) (lf 92919001391241)) (lf 58827831861259) (lf 132506252353743) (lf 3178785)) (node (lf 9731956877) (lf 8929043885775664726162) (lf 1135030266232471756) (lf 3342691)) (node (lf 828746454143238280) (lf 12550758555) (lf 136904835915945) (lf 13087473688)) (node (lf 53328528777233) (lf 13490512009) (lf 139104933028021) (lf 15704809578))) (node (node (node (lf 11476787339) (lf 15436914790) (lf 11476787339) (lf 11476787339)) (lf 1417387) (lf 16309199059) (lf 3309875)) (node (lf 14161191059) (lf 12685058197) (lf 106390194929471084095537184) (lf 3375473)) (node (lf 3959644179) (lf 139100905906333) (lf 1062978719843958954) (lf 102265050841116)) (node (lf 1417379) (lf 1053954476615417994) (lf 136905574121656) (lf 126455514972206))) (node (node (node (lf 25840603766799) (lf 133056611369066) (lf 25840603766799) (lf 25840603766799)) (lf 96218677297294) (lf 14161600663) (lf 3195205)) (node (lf 1237015) (lf 101167352037526) (lf 860261) (lf 3383707)) (node (lf 121506572230805) (lf 1745091) (lf 1657395039200706664) (lf 100066161770526)) (node (lf 56628540137479) (lf 15906480269) (lf 1139544861982818492) (lf 133053121708086))))) (node (node (node (node (node (lf 1138823) (lf 113262180548666) (lf 1138823) (lf 1138823)) (lf 100616656707719) (lf 12322848423588720623686) (lf 8657969249)) (node (node (lf 43433863536651) (lf 16913399920) (lf 43433863536651) (lf 43433863536651)) (lf 1417361) (lf 1622166) (lf 3162439)) (node (lf 30238247673863) (lf 66524279136281) (lf 1941733) (lf 3539327)) (node (lf 990895282651873428) (lf 1876173) (lf 16175177937) (lf 123155906297886))) (node (node (node (lf 10134560903) (lf 15436636262) (lf 10134560903) (lf 10134560903)) (lf 1384585) (lf 62127843434513) (lf 3211535)) (node (lf 96217938911367) (lf 92487031301390908245950482) (lf 1810525) (lf 3473755)) (node (lf 12282159239) (lf 1531963) (lf 66528037642343) (lf 133050571571216)) (node (lf 10671571086) (lf 8486430125394151096454) (lf 1099011914909499570) (lf 1597603))) (node (node (node (lf 1812062219) (lf 136353267253326) (lf 1812062219) (lf 1812062219)) (lf 102816082649227) (lf 132506252353737) (lf 3211559)) (node (lf 14026940557) (lf 7852171315) (lf 794719) (lf 3539303)) (node (lf 1269787) (lf 1423171020843745308) (lf 8855486620552901755048) (lf 126454038577176)) (node (lf 352291) (lf 1663051) (lf 2039929) (lf 16644333688))) (node (node (node (lf 7453250302387237781643) (lf 16242221170) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12684992653) (lf 5973385299) (lf 3522871)) (node (lf 14161240211) (lf 30239992635415) (lf 15101296848) (lf 3178869)) (node (lf 102814874558611) (lf 614467) (lf 13429734148748914294828) (lf 10469810204)) (node (lf 1482925) (lf 6241787981) (lf 2072763) (lf 16912859182)))) (node (node (node (node (lf 1204363) (lf 126456320278586) (lf 1204363) (lf 1204363)) (lf 127005875298439) (lf 114912858300615) (lf 3227907)) (node (lf 81605370651179753903570950) (lf 1974441) (lf 66526963769417) (lf 3342667)) (node (lf 10268893331) (lf 12416639145) (lf 1612345848116297798) (lf 10939924496)) (node (lf 1302559) (lf 56630151028807) (lf 64329148424243) (lf 128653464518686))) (node (node (node (lf 13355835527) (lf 16241942642) (lf 13355835527) (lf 13355835527)) (lf 15637749897) (lf 101553901283135817486237712) (lf 3490073)) (node (lf 6420178585566483398790) (lf 133602945179827) (lf 139103322218709) (lf 3375457)) (node (lf 48930482233367) (lf 1414163272303001626) (lf 66527500754985) (lf 86871619387416)) (node (lf 18144022470673) (lf 7047028807) (lf 13724904574675183108148) (lf 15033720928))) (node (node (node (lf 5033385995) (lf 126458870415456) (lf 5033385995) (lf 5033385995)) (lf 8633859947400709554314) (lf 8855446076609906966672) (lf 3359023)) (node (lf 3422740499) (lf 12416622771) (lf 778271) (lf 3359083)) (node (lf 2080612379) (lf 16980091067) (lf 59930565173291) (lf 136349643374616)) (node (lf 1400995) (lf 5302214667) (lf 13872528070710125199416) (lf 102266258800686))) (node (node (node (lf 112710479093899) (lf 2064613) (lf 112710479093899) (lf 112710479093899)) (lf 166029410254886) (lf 14832804051) (lf 3506491)) (node (lf 86321931657363) (lf 1396146124410372118) (lf 106993846205060452603936802) (lf 3375481)) (node (lf 711654513434574986) (lf 1663171) (lf 9298240007368016167084) (lf 131951865233436)) (node (lf 1368103) (lf 14832738507) (lf 138554707361978) (lf 113261912113206)))) (node (node (node (node (lf 1597587) (lf 136351925076026) (lf 1597587) (lf 1597587)) (lf 8486322024707295297670) (lf 114363102478478) (lf 3350935)) (node (lf 87420906365063) (lf 1466419) (lf 6241804363) (lf 3457359)) (node (lf 10268893319) (lf 136901614297241) (lf 128108608643271) (lf 13087408144)) (node (lf 17044242358287) (lf 13893181639) (lf 1666395090623021106) (lf 16912728094))) (node (node (node (lf 84122371432583) (lf 2064579) (lf 84122371432583) (lf 84122371432583)) (lf 32438747488267) (lf 123709085573321) (lf 3473695)) (node (lf 7600842271574581174406) (lf 133602945163411) (lf 139103322218653) (lf 3539297)) (node (lf 84122774184073) (lf 12685107371) (lf 132506789404873) (lf 100065759117336)) (node (lf 53328528793617) (lf 7047028745) (lf 136905641320629) (lf 15435874339))) (node (node (node (lf 11476770955) (lf 136354475212896) (lf 11476770955) (lf 11476770955)) (lf 7315234859) (lf 7718215763) (lf 3506479)) (node (lf 10134659219) (lf 12685090997) (lf 53332555735073) (lf 3309933)) (node (lf 32437673615371) (lf 16980091053) (lf 1630361895557480490) (lf 10940022812)) (node (lf 434221) (lf 113813212455051) (lf 16712106216) (lf 123156980039726))) (node (node (node (lf 17043571204107) (lf 136354877866086) (lf 17043571204107) (lf 17043571204107)) (lf 11745452199) (lf 14832803989) (lf 3350935)) (node (lf 117110136348821) (lf 100617327796375) (lf 8929260084949279064226) (lf 3219847)) (node (lf 837756402512576650) (lf 11953940565911115726914) (lf 1974385) (lf 10603487262)) (node (lf 30239724199943) (lf 15906513101) (lf 16980484317) (lf 126456051843126)))) (node (node (node (node (lf 4764852231) (lf 15033983072) (lf 4764852231) (lf 4764852231)) (lf 1384615) (lf 53331750412365) (lf 3547567)) (node (lf 113811198713999) (lf 32439284424723) (lf 1558297154291384394) (lf 3277139)) (node (lf 12282159251) (lf 12416524441) (lf 1044962122311188646) (lf 15369109520)) (node (lf 10551960965571011592206) (lf 15503843527) (lf 134706483585203) (lf 12215148598))) (node (node (node (lf 110511187435657) (lf 126457662455886) (lf 110511187435657) (lf 110511187435657)) (lf 90067113590792198824411146) (lf 123709085573265) (lf 3178789)) (node (lf 9731956873) (lf 8929061900174174208146) (lf 1008927826794610844) (lf 3359079)) (node (lf 84122707067016) (lf 846779546229620890) (lf 128108608430249) (lf 113259898847256)) (node (lf 53328528744465) (lf 15638077641) (lf 136905641074869) (lf 16107462768))) (node (node (node (lf 13624270987) (lf 15704342629) (lf 13624270987) (lf 13624270987)) (lf 15906218155) (lf 14295916691) (lf 3359031)) (node (lf 10403111059) (lf 16443220149) (lf 106390194929471084095471648) (lf 3457393)) (node (lf 3959644171) (lf 9298010295745849426076) (lf 1941613) (lf 10469531676)) (node (lf 1482915) (lf 1679437) (lf 16712007864) (lf 128654538260526))) (node (node (node (lf 43432789811215) (lf 136355146301546) (lf 43432789811215) (lf 43432789811215)) (lf 1433773) (lf 1720518) (lf 3227973)) (node (lf 17044108140563) (lf 100617260679318) (lf 893029) (lf 3408255)) (node (lf 103914386137229) (lf 1679561) (lf 1657395039200706640) (lf 102265185058846)) (node (lf 88859811084653856798556166) (lf 8707854109071898132620) (lf 1056863) (lf 136351656640566))))) (node (node (node (node (node (lf 1204359) (lf 123157785346106) (lf 1204359) (lf 1204359)) (lf 127005875314855) (lf 12322848423588720623630) (lf 3162371)) (node (node (lf 25840603750407) (lf 136355683172466) (lf 25840603750407) (lf 25840603750407)) (lf 1974445) (lf 14094483606) (lf 3211591)) (node (lf 30238650327059) (lf 12416639157) (lf 2007269) (lf 83572547584016)) (node (lf 990895282651873420) (lf 1876181) (lf 16175145169) (lf 10604027934))) (node (node (node (lf 13355786375) (lf 15705071722) (lf 13355786375) (lf 13355786375)) (lf 1908905) (lf 62128917192781) (lf 3244303)) (node (lf 113810124955783) (lf 92487031319405306755432466) (lf 6510321749) (lf 3490139)) (node (lf 6715326495144419672198) (lf 33539064422427) (lf 62129454243913) (lf 136349106503696)) (node (lf 10671538318) (lf 1646665) (lf 2007157) (lf 13825064995))) (node (node (node (lf 2885804043) (lf 16913121358) (lf 2885804043) (lf 2885804043)) (lf 129205167055019) (lf 123709085524113) (lf 3162411)) (node (lf 14026940553) (lf 4094107701) (lf 6510338127) (lf 3211625)) (node (lf 17044376608787) (lf 12685107381) (lf 9150634525732254580904) (lf 128653061865496)) (node (lf 417827) (lf 5302231115) (lf 66528306077785) (lf 2064419))) (node (node (node (lf 9887797121271134814221) (lf 16643981413) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 15906218125) (lf 7852433491) (lf 3391803)) (node (lf 14161436819) (lf 1396146674501828646) (lf 1843408) (lf 3277173)) (node (lf 102814874558603) (lf 680003) (lf 139104396091597) (lf 15369207836)) (node (lf 1876141) (lf 7315529805) (lf 1990891) (lf 102266795671606)))) (node (node (node (node (lf 1335435) (lf 128655343566906) (lf 1335435) (lf 1335435)) (lf 6715398561535624495238) (lf 114912858267791) (lf 3260675)) (node (lf 81605370723237347941498886) (lf 16174620817) (lf 53332287234073) (lf 3359055)) (node (lf 87421443301511) (lf 12416639129) (lf 1612345848116297766) (lf 95667175669776)) (node (lf 18144022454295) (lf 56630151012359) (lf 1666395641519816786) (lf 131951999451166))) (node (node (node (lf 11208417415) (lf 16643981379) (lf 11208417415) (lf 11208417415)) (lf 1400875) (lf 123709085573325) (lf 3359007)) (node (lf 7600770206283894702214) (lf 102816485367955) (lf 123709890928797) (lf 3440993)) (node (lf 31337759301641) (lf 1414163272302936090) (lf 66528037642281) (lf 10200834072)) (node (lf 53328528793629) (lf 5973352521) (lf 13724918087123332661300) (lf 1876003))) (node (node (node (lf 80396297311661228071944203) (lf 128657893703776) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 8633913990596238000266) (lf 8855446076609906933904) (lf 3408175)) (node (lf 5570224147) (lf 12685058227) (lf 6375989279) (lf 3391851)) (node (lf 3959660571) (lf 12685058205) (lf 1630362445917470794) (lf 16912678936)) (node (lf 1466531) (lf 7181262859) (lf 13872528070710125068344) (lf 11677491246))) (node (node (node (lf 112710479126669) (lf 128658296356966) (lf 112710479126669) (lf 112710479126669)) (lf 166029410254862) (lf 16443416787) (lf 3522875)) (node (lf 117108525670547) (lf 101717107957927) (lf 106994141352965631956762658) (lf 3424633)) (node (lf 837756402579759250) (lf 1728707) (lf 8855504637150434525356) (lf 133051376877596)) (node (lf 30239724216359) (lf 15906480331) (lf 16980549869) (lf 123157516910646)))) (node (node (node (node (lf 873787397950750854) (lf 16912957498) (lf 873787397950750854) (lf 873787397950750854)) (lf 3825541159) (lf 114363102445710) (lf 3449251)) (node (lf 113809185431687) (lf 32439284441139) (lf 6241804315) (lf 3490127)) (node (lf 12282175639) (lf 12416622745) (lf 128108608413863) (lf 113259361976336)) (node (lf 10551960966121102983190) (lf 127007486189767) (lf 16443662563) (lf 11677319203))) (node (node (node (lf 92919001325703) (lf 123159127523406) (lf 92919001325703) (lf 92919001325703)) (lf 58827831894059) (lf 132505178595529) (lf 3490079)) (node (lf 1187857) (lf 6863008549520194945170) (lf 139103053717661) (lf 3162467)) (node (lf 101715094462613) (lf 12685107355) (lf 132506789404841) (lf 102264782405656)) (node (lf 18143888220177) (lf 14027399367) (lf 134706483601589) (lf 15436374118))) (node (node (node (lf 13624254603) (lf 16913268832) (lf 13624254603) (lf 13624254603)) (lf 4094009357) (lf 7718199315) (lf 3522863)) (node (lf 10403094675) (lf 12416622741) (lf 53332287299617) (lf 3342701)) (node (lf 2080595979) (lf 16980091037) (lf 15906726059) (lf 95667980976156)) (node (lf 10773348927599370633250) (lf 129206375243915) (lf 136905574121656) (lf 11677769774))) (node (node (node (lf 25839664226315) (lf 16913317990) (lf 25839664226315) (lf 25839664226315)) (lf 11745452175) (lf 16443416725) (lf 3547567)) (node (lf 954862087250813074) (lf 101167352135846) (lf 8929278099347788546210) (lf 3416479)) (node (lf 1286173) (lf 1646787) (lf 62129722695761) (lf 10940039198)) (node (lf 56628540203047) (lf 14027432077) (lf 16980484285) (lf 128655075131446)))) (node (node (node (node (lf 2617434119) (lf 1876035) (lf 2617434119) (lf 2617434119)) (lf 12416524455) (lf 53331750412361) (lf 3383707)) (node (lf 96217938911371) (lf 63225878470707) (lf 1558297154291384346) (lf 3178841)) (node (lf 100615985488007) (lf 16711622825) (lf 127558852591782) (lf 126453501706256)) (node (lf 87421577519247) (lf 13893165191) (lf 16309313747) (lf 12482723875))) (node (node (node (lf 110512261243017) (lf 128656685744206) (lf 110512261243017) (lf 110512261243017)) (lf 90068884478223274941366282) (lf 132505178595473) (lf 3309861)) (node (lf 114908697059465) (lf 1482805) (lf 1135030266232471708) (lf 3408231)) (node (lf 101165338640532) (lf 1548349) (lf 136905372803273) (lf 123155503644696)) (node (lf 10625756950164884652048) (lf 14027399305) (lf 9150688575524852891828) (lf 16241279011))) (node (node (node (lf 11476885643) (lf 15705350250) (lf 11476885643) (lf 11476885643)) (lf 1548461) (lf 16309182611) (lf 3408183)) (node (lf 12013723795) (lf 16443154581) (lf 106390194929471083827036192) (lf 3482023)) (node (lf 87421711769747) (lf 1548473) (lf 62129722712141) (lf 13087506460)) (node (lf 1417385) (lf 5436448843) (lf 136905574121656) (lf 131953073193006))) (node (node (node (lf 43433863553039) (lf 16913350762) (lf 43433863553039) (lf 43433863553039)) (lf 1433769) (lf 14094483606) (lf 3260741)) (node (lf 30238247673875) (lf 1515577) (lf 958565) (lf 3441023)) (node (lf 121508719730837) (lf 1745097) (lf 1657395039200673872) (lf 10603749406)) (node (lf 88859811120682653817520134) (lf 1695823) (lf 25636634718) (lf 16912924726))))) (node (node (node (node (node (lf 1335431) (lf 12483076154) (lf 1335431) (lf 1335431)) (lf 127005875364007) (lf 12322848423588720590862) (lf 3187075)) (node (node (lf 43432789794823) (lf 16913416306) (lf 43432789794823) (lf 43432789794823)) (lf 16174653585) (lf 66526963769429) (lf 3342663)) (node (lf 30238650327047) (lf 101717107974297) (lf 1892455) (lf 85771570872336)) (node (lf 8117414155484147122316) (lf 1026937276964864194) (lf 132506990739664) (lf 15369224222))) (node (node (node (lf 10134610055) (lf 16107724912) (lf 10134610055) (lf 10134610055)) (lf 12416524425) (lf 62128917192777) (lf 3490065)) (node (lf 113811198697607) (lf 102816619602099) (lf 6510321741) (lf 3539291)) (node (lf 1253401) (lf 32439015923739) (lf 62129454243881) (lf 16912613392)) (node (lf 87421510402190) (lf 5436416071) (lf 66528306159701) (lf 13825761358))) (node (node (node (lf 5033287691) (lf 15033213024) (lf 5033287691) (lf 5033287691)) (lf 129204361715851) (lf 132506252353681) (lf 3244331)) (node (lf 936828446616682632) (lf 7852204085) (lf 6510338079) (lf 3228009)) (node (lf 17044376608779) (lf 12685107373) (lf 9150666052578913616040) (lf 131951596797976)) (node (lf 811043) (lf 58829174317131) (lf 66528306077753) (lf 2064547))) (node (node (node (lf 86321394720907) (lf 16644874360) (lf 86321394720907) (lf 86321394720907)) (lf 1433647) (lf 6241853525) (lf 3440955)) (node (lf 7748434236364146507923) (lf 1396146674501828630) (lf 1859683) (lf 3309941)) (node (lf 102815008776339) (lf 811075) (lf 139104396091565) (lf 126454307012636)) (node (lf 1876149) (lf 7315628109) (lf 1990843) (lf 12214362166)))) (node (node (node (node (lf 1597579) (lf 131953878499386) (lf 1597579) (lf 1597579)) (lf 8486285992611741450374) (lf 114363102478534) (lf 3293443)) (node (lf 87420906365067) (lf 1974417) (lf 66526963769369) (lf 3408207)) (node (lf 100615985504407) (lf 16711622839) (lf 1612345848116068390) (lf 100065222246416)) (node (lf 18144022454287) (lf 12027628456416746422278) (lf 1666395641519816754) (lf 133051511095326))) (node (node (node (lf 13355901063) (lf 16644595832) (lf 13355901063) (lf 13355901063)) (lf 32438747504683) (lf 132505178595533) (lf 3408159)) (node (lf 7600842263877932630150) (lf 102816619585683) (lf 139103322218701) (lf 3490145)) (node (lf 84628054252200188107210772) (lf 1414162721943142426) (lf 108807751488355205353373736) (lf 10939990040)) (node (lf 18144022437905) (lf 7047094345) (lf 139104933028083) (lf 1335397))) (node (node (node (lf 9597722763) (lf 131956428636256) (lf 9597722763) (lf 9597722763)) (lf 1417261) (lf 8855446076609772716176) (lf 3440943)) (node (lf 3422773267) (lf 12148170901) (lf 1843297) (lf 3457387)) (node (lf 32437673615379) (lf 16980091061) (lf 1630362445917470762) (lf 86871887822876)) (node (lf 1859747) (lf 99740291179273090748661770) (lf 13872528070709319761976) (lf 13087653934))) (node (node (node (lf 918828891648401546) (lf 131956831289446) (lf 918828891648401546) (lf 918828891648401546)) (lf 166029410222094) (lf 14295916693) (lf 3178813)) (node (lf 99516339658901) (lf 101717107957911) (lf 106994141370980030466244642) (lf 3449251)) (node (lf 837756402579759242) (lf 1859779) (lf 9298226494919463764140) (lf 136349911810076)) (node (lf 56628003282983) (lf 13758980237) (lf 16980549853) (lf 12214640694)))) (node (node (node (node (lf 1543626759) (lf 13826023502) (lf 1543626759) (lf 1543626759)) (lf 7046766631) (lf 113813011087502) (lf 3482023)) (node (lf 96217938927759) (lf 63225610018867) (lf 6241738779) (lf 3211601)) (node (lf 100615985488019) (lf 16711622837) (lf 127558852821190) (lf 123154966773776)) (node (lf 10551960966121102983182) (lf 15503794375) (lf 16443662547) (lf 11678277678))) (node (node (node (lf 110511187370119) (lf 13825253454) (lf 110511187370119) (lf 110511187370119)) (lf 58827026554891) (lf 114912858284177) (lf 3522847)) (node (lf 10035389081661512728584) (lf 8929061901273753084066) (lf 139103053652125) (lf 3309923)) (node (lf 101715094462601) (lf 12550824091) (lf 136904835915977) (lf 10201096216)) (node (lf 53328528777241) (lf 15638012103) (lf 139104933028053) (lf 15704342563))) (node (node (node (lf 10403045515) (lf 15435874405) (lf 10403045515) (lf 10403045515)) (lf 7315365933) (lf 12470512450370236071954) (lf 3162419)) (node (lf 12013707411) (lf 16443187381) (lf 106390194929471084095537232) (lf 3285391)) (node (lf 3959676955) (lf 139100905971869) (lf 15772442827) (lf 100066027552796)) (node (lf 1384611) (lf 129206509461643) (lf 16712106168) (lf 15369355310))) (node (node (node (lf 17043571204103) (lf 131957099724906) (lf 17043571204103) (lf 17043571204103)) (lf 11745419407) (lf 1098999269653364884) (lf 3178821)) (node (lf 954862087519248530) (lf 101167352135830) (lf 827491) (lf 3359103)) (node (lf 103914386186389) (lf 1679555) (lf 13577380161132188991568) (lf 95668115193886)) (node (lf 56628003266567) (lf 15906611405) (lf 16980353213) (lf 131953610063926)))) (node (node (node (node (lf 4765048839) (lf 1597541) (lf 4765048839) (lf 4765048839)) (lf 15637749927) (lf 62128917192783) (lf 3490059)) (node (lf 113810124955787) (lf 63225610002451) (lf 1558297154291318810) (lf 3359067)) (node (lf 10671546503) (lf 16711622809) (lf 127008761233574) (lf 128652524994576)) (node (lf 87421510402190) (lf 127007486173319) (lf 16309313715) (lf 12483584058))) (node (node (node (lf 900812294115631238) (lf 131955220676686) (lf 900812294115631238) (lf 900812294115631238)) (lf 96218878664843) (lf 132506252353741) (lf 3326245)) (node (lf 14026940559) (lf 3825639475) (lf 1135030266232406172) (lf 3424615)) (node (lf 101165338640520) (lf 33539064504349) (lf 136905372803241) (lf 10201374744)) (node (lf 1335331) (lf 15638012041) (lf 9298262528114529304756) (lf 16241680498))) (node (node (node (lf 13624369291) (lf 16108003440) (lf 13624369291) (lf 13624369291)) (lf 1417357) (lf 1089987672217763986) (lf 3424567)) (node (lf 14161207443) (lf 9002857885867424759956) (lf 15101296848) (lf 3391859)) (node (lf 87421711769739) (lf 1540280) (lf 62129722712109) (lf 113260167282716)) (node (lf 1482921) (lf 6241755211) (lf 2072819) (lf 133052584837166))) (node (node (node (lf 25840603750411) (lf 133057014022256) (lf 25840603750411) (lf 25840603750411)) (lf 1433745) (lf 1720470) (lf 3293509)) (node (lf 17044108140551) (lf 66524279136309) (lf 1876195) (lf 3473791)) (node (lf 846763051944411276) (lf 1876169) (lf 132507057856721) (lf 13087522846)) (node (lf 100617059377319) (lf 44535523139599) (lf 8658034801) (lf 12482797626))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x222e20f84c50805 0x22361b083670a15 0x223e0e081c70a19 0x18b2448c07904d9) (w 0x1bbc327462d8df2 0x214a44ac6bf1127 0x1d0a44bc84b0a46 0x123c3a34899891e)) (q (w 0x104a44dc881109e 0x2264425489d8862 0x1bbc376489990e6 0x192e37c864a913f) (w 0x137437686ef0d59 0x1bb629185c88d5b 0x664450c62d0d55 0x187437b85fc9147))) (q (q (w 0x229e37c86aa914b 0x1aac454c6f90ded 0x22b626e88ab8bfa 0x22be43784290e39) (w 0x22c63c684290e11 0x1444459c6170d81 0x22de10e82f6916b 0x17f4454c8a90dd5)) (q (w 0x22ee10f85469173 0x1b6245ec0270829 0x10dc1c348bf8df2 0xf4c1c348c18862) (w 0x18de30d86369187 0x158433d86e90da1 0x1ac4313456186e6 0x19ee0fa826a8c4f)))) (q (q (q (w 0x17f2462c4a90ed5 0x18d430c87018e02 0x194436e8632918f 0x232e08984829193) (w 0x1e0a466c157032d 0x9b2467c4c30996 0x1ddc3bd88d1846a 0x195e378865691a7)) (q (w 0x170246ac121034d 0xed424148d785ae 0x1aee45f86ba91b3 0x65a45fc42f070d) (w 0x4040cc48db9192 0xb2c15a48dd8362 0x238621c84e491bf 0x692471c1110341))) (q (q (w 0x238c3bb48e58222 0x23a605481a291cf 0x20cc3f1809d0029 0xd543c948eb8f8e) (w 0x1abe35886ae91db 0x1bfc349c6dd0d25 0x219c18f85dc91df 0x13922eec5010a0a)) (q (w 0x1ac434a48f18886 0x197a479c6530d2b 0x1be434f48f58c2a 0x1864335469f8d56) (w 0x23e637a866491ef 0x23dc35248fb8c5e 0x1f1c419801491ef 0x1eac40d801491fb))))) (q (q (q (q (w 0x20043cf801491ff 0x24060ae815f0f3f 0xd7c481c25d06b5 0x12ac2198386920b) (w 0x241e27084e5095e 0x17f2484c39b081d 0x242e30a86fd8dfa 0x12be25784ab070d)) (q (w 0x20d2486c6170ca1 0x5b2487c8ff013e 0xe1a0b6c16f0016 0x1ec400a416f885a) (w 0x1e6c00a47b1870e 0x1b7437f479b8fd2 0x19462fe86511223 0x43c09c491384de))) (q (q (w 0x186c32a4915861a 0x18d248bc26f0cab 0x27c0d149198c32 0x7a248ec1691237) (w 0x1f1c3f1891f84f6 0x1864329492190d6 0x1f8a30cc63504de 0xdca31ac92104fa)) (q (w 0x1f1c0f449218cee 0x248e2f187c790d6 0x18fa492c3150636 0x68a309c1d50c26) (w 0x4240d0463f813a 0x24a62d785d6924f 0x1aaa48fc27d123d 0x73417d464b8c96)))) (q (q (q (w 0xdb4242492b8392 0x23e432e492d86d2 0x1a32497c2eb0656 0x1a82346c6ab0df2) (w 0xe6c20a49318dea 0x24d61c984149267 0x110c40b8839095d 0xa0444149378872)) (q (w 0x16bc2e949398fc6 0x24f634986329277 0x24fe3c186010f21 0x25062ff860310a5) (w 0x250e3f686010ff5 0x1eac424891f0fa5 0x224e449865e8f57 0x25160e481cd05e9))) (q (q (w 0xb64239817d01ed 0x103c02d80aa928f 0xb3417a4949882a 0x253606989469297) (w 0x253e0a0813f09c2 0x2514103894b123d 0xc344a7835e923f 0x1f442668776928b)) (q (w 0x253e291850e9297 0x5235dc6bb0af9 0x524a8c7970f9e 0x3da495c92d1256) (w 0x5e606a847302f2 0x1e9e40b87a70029 0x21324a9c4e90f15 0xb3c07b495589d2)))))) (q (q (q (q (q (w 0x25660a5876092af 0x256e425860110e5 0x257613788c90331 0x83a4afc45b08fd) (w 0x231c0cc420f8392 0x213c300888092c3 0x14142ea48819282 0x185c36d49418a02)) (q (w 0x140c1f985708db7 0xdf41c0844e92c7 0x1b2e37c86ca92cb 0xc8237cc39f0829) (w 0x1b824b3c1dd03c6 0x1bac2e746e18dde 0x47c08c801492d3 0x25b6281856e92d7))) (q (q (w 0x18124b7c4c91069 0x431d89718de2 0x8c411b897383aa 0x25d62d385cc846f) (w 0x200c3bd80990e21 0x25e624785cc92ef 0x9c24bdc6f50dbd 0x1bd435e497d846a)) (q (w 0x181400046bd8dbe 0x96412646058c0e 0x25fe37a864c8c0f 0x8d43f046658cca) (w 0x130c4b749819026 0x260e1c4847c92df 0x19b24c2c435070d 0xc0c4bc461b8c36)))) (q (q (q (w 0x25e607c81a68cdb 0x13ca4c3c1f50a21 0x692279c1cf09fe 0x47c47f4989814a) (w 0x2636214857c9317 0x164a4c7c29d1009 0x37c0d04991853a 0x2656085847c9327)) (q (w 0x1c5a36fc97f0dbd 0x1b74367497f80f2 0x1b7614e832a8d9f 0x1b324cbc2350aa1) (w 0x197632e86cd8dea 0xca24ccc5830ad9 0x130c487499b8c36 0x26764b783fd014a))) (q (q (w 0x267e0b384c31009 0x1a624d0c4c31095 0x1a2234cc6770de2 0x10e426f46898de2) (w 0x29405489509347 0x269e1c98482934b 0x83a35fc6ef0d7d 0xe6c20b46ef916e)) (q (w 0xb40188484916f 0x26ae05484129353 0x120a4d6c393081d 0x26c601689af8062) (w 0x9ac286854b0af1 0x161c11285448a97 0x26d61ce84849367 0x224e174889304d5))))) (q (q (q (q (w 0xe1a4dbc29305f5 0xb5c2df49b988d6 0x6824ddc5d30bb6 0x26fe23f89bd81c6) (w 0x152a4e0c5210bb5 0x185c36c864f0d82 0x197c330861d0c2a 0xc0c29182e90cb6)) (q (w 0x150a2a5c1f50bf6 0x18562e985d70452 0x9e230bc2250bb5 0x1b3c2a8461d848e) (w 0x5be219816e8cb7 0x105a4b1c26112c5 0x10e420749c38152 0x271e1b4847a938b))) (q (q (w 0xbea4e4c21d041d 0x1cbc00a46ef8dde 0xdb44e3472f8e72 0x272e2648838938f) (w 0x27360ef81e30521 0xdcc00089710ced 0x25c6166835e8cef 0x25ca4e7c8df056a)) (q (w 0x5fa4e8c2950536 0x210a4e9c06906a2 0x11ac27049d58992 0x75c00a49d788fe) (w 0x276626487a683af 0x276e1af82210641 0x26ea4eec443070d 0x68a4efc5d30a0a)))) (q (q (q (w 0x13243f549e1811e 0x2796264873a93c7 0x279e27283f109c1 0x6924f4c5210ba9) (w 0x27b60d189eb81b6 0x13c24f7c25d06bd 0xe0425f44f189fe 0x10a426e44bd897a)) (q (w 0x27c602f8416897f 0x175a4f9c09f0349 0x1c3a4fac5d30452 0x13624fbc7c900f2) (w 0xbda4fcc1951142 0x1bd431749fb8552 0x17f445485cc8deb 0x22a645584d88b9b))) (q (q (w 0x126c4fec9310df5 0xed428e49ff8bfa 0xfdc2b74a018776 0x154c19385928adf) (w 0x11de23c84769407 0x1a82502c1570329 0x127c50286a18dea 0x10fc4ee46f582ae)) (q (w 0xf240a5849e887f 0x161c130856e93bb 0x228645084dc8adf 0x173a503c1490329) (w 0x1ab6291848f0d5a 0x282638281ab0e51 0x9e2505c39b0909 0xa44a44a0d8436))))))) (q (q (q (q (q (q (w 0x15c2094a0f882a 0x1a7c26c4a1180be 0x89c01f4a13893a 0x1844339868a942b) (w 0x197a345c001079e 0x67a32fc2e71216 0x231c0ca490b811e 0x286620f8576942f)) (q (w 0x1d5250dc4a91151 0x6c40db877702be 0x287e20e84dc943b 0x83a510c48f09b1) (w 0xd541af4a238436 0x289e0d88730944b 0xd7a37dc6fb0bf9 0x1a041b94a298692))) (q (q (w 0x28ae01981388d03 0x142c2fe89110d81 0x174a360c7dd0a46 0x229c26b49118afe) (w 0x106420146f78dee 0x28b630d8702914f 0x198a517c5fd065e 0xbc23f46638cea)) (q (w 0x9c20b467588f6 0x28ce4da839d1463 0xbaa51ac02f082d 0xe8c23d4a378cc6) (w 0x22e43764a398cea 0xbdc016820e9173 0x6cc3bb4a3b85ea 0x137a51fc70d147b)))) (q (q (q (w 0x1b9a1fbc3f707e6 0xdcc2d5867f0d52 0x290e291850a9483 0x6cc522c28f0e19) (w 0x292618582f4948f 0x14e428c821d0bb5 0x145c45d851e9497 0x293629885d29177)) (q (w 0x42c513ca270eed 0x1f3c3cb801512d6 0x25ae0ab832e8f2f 0x150a527c5df0fc5) (w 0x55c24f4a51843e 0x19fe33f837294a7 0x142c28882170a5d 0x1bde37b85fc8a5f))) (q (q (w 0x1a9234cc69906e5 0x28b42fe46a58d62 0x295645c87dc945b 0x1f62360c6c10fb1) (w 0x28b41954a5594aa 0x295e45584da945b 0x27f62fe89fd0939 0x161a52cc39b08f5)) (q (w 0x15c0d24a5b8a62 0x1ec4b04a5d8342 0x298618787c894bf 0x65a477c8ef0bf9) (w 0xe242034a6380f6 0x299e18785d694cb 0x255a279c36f09e5 0x73c278495781ae))))) (q (q (q (q (w 0xaee0e682ba89e3 0x84a106c1c90419 0x14142de42138392 0x16fe28285be8b7b) (w 0xae227ac1cf09e9 0xdb422f42b9839a 0x9260e5824888bf 0x92a126c1cb0499)) (q (w 0x724108424b8396 0xe8e1b483a28423 0xad215bc1cd056d 0x141446b42b5839a) (w 0x170628285c091af 0x15b21ecc36b07b1 0x14042a0456d8a06 0x150e28085428a83))) (q (q (w 0x15c22a3c5010a8d 0x140c2b545718a06 0x151628085448ad7 0x233a46fc1cd11bd) (w 0x27c4d2499d933a 0x181e0e58606934b 0x1bb211ec1c30479 0x13f42d546ed8bfe)) (q (w 0xe461b083908b57 0x16b21e7c363079d 0x71415245ad89fa 0xa8e0e282a2854b) (w 0x115a2b1c4fb0ac5 0x70c11d445786ca 0x7f60e081fc8477 0xe3a0fdc1c103f5)))) (q (q (q (w 0x71c276438f86c2 0x13ae0e384ea89db 0x2372277c1c709dd 0x42c4af48dd898e) (w 0x19b6300866c94d3 0x28124ccc5031331 0x27430e4a058996 0x273e0e689ce8c3b)) (q (w 0x247a25fc603097d 0x12b4270491f86ba 0x1a2e1b1868a94d7 0x284a11bc1c3046d) (w 0x18043564a138986 0x29b60d78a048d5b 0x2307c60f0001 0x182400046118c22))) (q (q (w 0x182e30580008c13 0x132000c60d0001 0x18ec0ea404d8c3e 0x75631e81d48c1b) (w 0xdca30fc67906e5 0x1c0c2fe43738cfa 0x17f637f85fc8c77 0x132315c6b10c55)) (q (w 0x1bc435a404d8d62 0x19e637886828c7b 0x1912320c6f10c81 0x1bcc30446458de2) (w 0x187e379861e8c13 0x182a33ec6e90d8d 0x1b5c000460b8dd2 0xdce36b83728003)))))) (q (q (q (q (q (w 0x19fa307c6a90c1d 0x19cc310467f8d52 0x184633986108c43 0x520e4c1c90029) (w 0x73c00a41db83b6 0x6fe0df8014839f 0x520e5c1cb0029 0x76400a41cd839a)) (q (w 0x19ce3d7801483b3 0x52341c7750029 0x1efc00a46a98f6a 0x1ad63dd80148d63) (w 0x52363c7530029 0x1ee400a46d78f86 0x5638580148dd3 0x7a2003c00703d1))) (q (q (w 0x440f4400d801a 0x7a63d181e88023 0x13aa276c36709d9 0xd9c27744eb86ce) (w 0x13b627b84ec89df 0x13ba275c4f709d5 0xdbc27844ef89ee 0x13d627f84f489e3)) (q (w 0x6fa0e7c36f039d 0x207c33941bf8f42 0x7a641081e88ce7 0x1a0a1f9c3f31331) (w 0x208c35446838efe 0x1ac641586b08d53 0x1b1a35ac8270d69 0x20bc36b46c78eba)))) (q (q (q (w 0x1ba641286e88daf 0x1bd200ac7130029 0x24c434746f18996 0x1bce130896c8d1f) (w 0x73237ac2ef11bd 0x1bea37fc00d000e 0xf244ff47039262 0x1406f86ee8e17)) (q (w 0x1dd607c847e8ea7 0x65a3d0c3d91469 0x1ebe20487a3927a 0xf623dac1970eed) (w 0x105420787b980b6 0x1bce37985868f77 0x29623dfc6cf0bf9 0x106427247c388b2))) (q (q (w 0x20862d88a4c903f 0x68c4b6c04f0301 0xb6407a499982be 0x6840c0818501a6) (w 0x23be477840493ff 0x28d6008800712a1 0xc541428a6f801a 0x29c63eb835f0636)) (q (w 0x5c23d1c7a30809 0x108c3d14a73800a 0x1c0c24f47a380f6 0xacc08b82f694eb) (w 0x29de10d82f48567 0xd7a53cc3890805 0xc745374a7b85fa 0x15f253ec7d7062e))))) (q (q (q (q (w 0x12ac3f14a7f8db6 0x2a063e787d7070e 0x15ea541c92506bd 0x2a042704a858ab6) (w 0x2a1e07c8a169503 0x11ea544c1950eed 0x2a2e228849314f2 0x2542546c5a50b19)) (q (w 0x24c0d24a8f80b6 0x2de09680b69523 0xa2412e834d1469 0x692096c7d706be) (w 0x171c2be4a3581f2 0xd7c12e82908b8f 0x1bac2e385ce9527 0x171e37585c90db2))) (q (q (w 0x60a54ac33d06bd 0x114423f4a978286 0x2a6e18785da9533 0x1d4a54ec9e71501) (w 0x2a7e22f875381ca 0x3d2550c30d06bd 0x2a8e0c4818501aa 0xe24552c45108f5)) (q (w 0x158a554c49b154f 0x2aae2a9854d04a6 0x115a537c7d714dd 0x6c1c846998d32) (w 0x107c202888b155b 0x1bde20f86f6955f 0x135c558c4211489 0x6c30886869567)))) (q (q (q (w 0x101455784550086 0x107c24d849f1116 0x2ad6088847e8087 0x2ade25a84b7070d) (w 0x1dda55cc4e70b25 0x101426d8ab5031e 0x1a543578451093e 0x1bec380870b1262)) (q (w 0x8ac09f4abb8792 0x1c043578ab2957b 0x280e50184a0957f 0x280c22984550ced) (w 0x15dc2a9855d0472 0x1f6429184e90716 0x10141c4801b1176 0x1f5c3ee841f1116))) (q (q (w 0x1f843ca87cd0faa 0x1a14556455d8792 0x134430f84050806 0x86c28c4ac18916) (w 0x11bc54b84a09587 0x123c3984a9788a2 0x50c0ab88e71566 0x1bec49883c9093e)) (q (w 0x280a559c7010d5e 0x13445608a8b09d2 0x2a2e25284a70792 0x11ec1c48ab10805) (w 0x2a5e1aa8a969583 0x55c22f89930eed 0x11442508143152e 0x1bec49883c91582)))))))) (q (q (q (q (q (q (q (w 0x1d5425187010d2a 0x1b6c2ae8ab30952 0x1b3438086950bfa 0x24c43e784f50dc2) (w 0x1f6c3f086fd0df6 0x1f7c2f187cb0bc2 0x16322aec7e30bbe 0x1f642758397154a)) (q (w 0x1adc2be85230b8a 0xe943e687d50cfe 0x2a5e554888a9327 0x121c20f8993078a) (w 0x1a9434a8abb0fc2 0x1c042ae86fd0dc2 0x1bdc2478731083e 0xf163f085fd0db6))) (q (q (w 0x264e3f185e10fb5 0x2abc554c5230af9 0xf242fe86db083e 0x129430f86851326) (w 0x15741d283c5094e 0x1f343ea87010d2a 0x37c22f43c58fc2 0xe5c2aec48308f6)) (q (w 0x2ace2f087e2955f 0x2b061cb85330a2d 0x55420480870c21 0x2ad423d87770712) (w 0x127c34a87950f9a 0x114438086a50792 0x106c340870b08aa 0x123c39889931576)))) (q (q (q (w 0x1f343ea848b090e 0xf143ee8abf0fc2 0x2afe08a820c9577 0x6ec5224ac5805a) (w 0x1f6c54587ca948b 0x1b8436685e10bc6 0x1bf437d86950d4a 0x1f843e687d50e02)) (q (w 0x29c2545cabb0fc6 0x2b263f18ac786aa 0x1cc45228ab109b9 0x1d5438086af1592) (w 0xf143ee8abb0952 0xc5453743c59516 0x2ac608884829517 0x2ab62028aad0805))) (q (q (w 0xf161e28a4f0fbd 0x17242e782c70b55 0x2aee1a68a6e8b57 0x31a564c34d0019) (w 0x44c5134acb87de 0x2a223cbc797023e 0x120a513c0f90222 0xf7c2a64acd8712)) (q (w 0x19f43684acf87ce 0x147c1db85188cfb 0x2b461d084828da3 0x2542569c399070d) (w 0xbda56ac1130216 0x10fc2714ad781c2 0x4fc4a6814095b3 0xed42ae494d86be))))) (q (q (q (q (w 0x2aba56ec37d15b7 0x2b742724aaf86fa 0xdec29986f295bf 0x2b8e07c8a9895c3) (w 0x2b7c1e28a9d0fa5 0x17f21e2c3c50fa6 0xf1253fc52314fe 0x34c07b43c5949e)) (q (w 0x1012069c13f0282 0x16942ea493d927a 0x2b9e08f8ad095cb 0x1cc404781bb0e19) (w 0x68447381a30f2e 0x11bc4ff48e78eee 0x2ba603881a293ff 0x146428b80310419))) (q (q (w 0xbe416582ba95d7 0x4741058aed85f6 0x2bc61cb848295df 0x2b42579c5370a2d) (w 0x11c44dd4af58246 0x26ea526c531149a 0x26ea57bc37d0a7a 0x16fc2eb4af98a6e)) (q (w 0x2bf618f835e95f7 0x148457fc31f0bb5 0x120c28a82f89603 0xbc41064b038bb6) (w 0x120c28d802d043a 0xdf41dd89ba960b 0x1834322823a960f 0x1bf4370858c8c8b)))) (q (q (q (w 0x2c2e2288ab49613 0x16fa586c5210a1d 0x292c5374b0f85b6 0x14fc11085da9497) (w 0xdf41c08a809623 0x150c0ef85be9503 0xd5c1ac8a6e9627 0x17e42db855c86b3)) (q (w 0x128c254875506b2 0xea40214b158712 0x15dc2ad8b150dee 0x14e43ee841f1116) (w 0x1e543e685070a62 0x1f8c3e983c9078a 0x1a5445286d90a42 0x2acc3ed87010d4a))) (q (q (w 0x115430840438fbe 0x1a043e58a030472 0x1f5425384a50bc6 0x15de2a987950f9a) (w 0xe2c2bb8aa50e15 0x13a42858389071a 0x1b8436680430fb2 0x1bf437d86a50d7e)) (q (w 0x1f6c1e487df0e02 0x14843f187d31566 0xe2e2b38a4a8087 0xe2c3ee841f0af5) (w 0x106453c438b8ab6 0x146a385c5870a2e 0x222c1c48b15043a 0x16e41c5870b0fba)))))) (q (q (q (q (q (w 0x2982445c5d30bb6 0x176c2d2858f053a 0x13a42f187cb0ba6 0x1a54370888b0fb2) (w 0x229438086fd0db2 0xf243e784f50fbe 0x1f8c3e98ab30fb6 0x1f72445c043078a)) (q (w 0x1a941c58a970e16 0x229438086d90d2a 0x1f6c1e487cf09ea 0x16e444587d31566) (w 0x1f8c1e280430ba6 0xc9c2f187ca8717 0x154c2e985a50b1e 0x1a9437086cd093e))) (q (q (w 0x13a438086fd0df6 0x10c445838b0fb2 0xf243ef83c50fc6 0x2a72021cab30fb6) (w 0x2a041e287d715f2 0xe242ae438b8086 0x142c29089de8e17 0x13a437e86bf0e16)) (q (w 0x1f6c3ef838b0fb2 0x10c54083c51566 0x222e25784e08717 0x10c3eb87cf0a6e) (w 0x137a4efc3c50716 0x2c142578389114e 0x1f5c3808695155e 0x1f6c1e487cf09ea)))) (q (q (q (w 0x277c2ed838b1566 0x158a1c5c3c50086 0x15d4129852f0cfa 0x15342a983af07ca) (w 0x1afc36684030a16 0x1c0437e86fb0d2a 0xe2c3ec84e90e16 0x1f6c1e480431502)) (q (w 0xf142e187d51566 0x48454440438fbe 0xd642fc438b81f2 0x146410d8aea878b) (w 0x19f60a181a087cb 0x10a385c28514f9 0xed42724043949e 0x277e25184e0914f))) (q (q (w 0x68a525c63d0c19 0x8942a14a618132 0x2a261cd851694f3 0x287404c87970349) (w 0x6ec3bb88e70e1a 0x26943da48e78362 0x13a428547b580e2 0x242450ec3890fb2)) (q (w 0x287423d4a97881e 0x68250ec45114b2 0x175a54ec11902ba 0x22f42414af98b76) (w 0x16dc30a48bd873a 0xf0c50e849a960b 0x93c3094a1d952e 0x1494188868114de))))) (q (q (q (q (w 0xa6414e87dd0f92 0x178c2f687cb0b0e 0x14843ca87cd0faa 0x85c22983db0b72) (w 0x14442c6858f070e 0x157427483890726 0x2a242d285b70fb2 0x287429085d30bb6)) (q (w 0x1f3c2f087db09ea 0x1f8c02187d10fae 0x1b8435f87010d4a 0x2c121edc7df0dfa) (w 0x7e43e445ed86fa 0x2a5e048841683f3 0x118433c869d0921 0xe241d4855d071e))) (q (q (w 0x1246286850b003e 0x14e42418ac50a3d 0x124234ec39b1512 0x1a743ec84e91602) (w 0x1f3c2f087db09ea 0x239c39885c30fbe 0x135c26d87e30fa2 0x229437e86ab0d7e)) (q (w 0x1f4c02183db0832 0x254048895087b7 0x248434483ce8923 0x14fc298820e879f) (w 0x164c16185ac8d13 0xa7c30842c38b1a 0x1a1c2c987c90082 0xe3c22881150f2e)))) (q (q (q (w 0xea400f847b0906 0x1f34285850d0712 0x2a3c20a46878f2a 0x1a761cd8909117a) (w 0xe6c34e80df0905 0x10c3e8869d94b2 0x2a3e19e8a7a8f93 0x2b161be83930ab9)) (q (w 0x1cc2580c0590825 0x2b56247848315aa 0xf6c1cd85851175 0x13d454487c90776) (w 0x1f5c02187d11566 0xc55f4b058f9e 0x123c56a84830e62 0x7c342838e957f))) (q (q (w 0x10942d3850d0c3e 0x1b0452a8523084e 0x10c3e687d50fba 0x2b5637e86bf0fb2) (w 0x1e5c58ac4510909 0x10541e1805b0936 0x2aec3aa4797881e 0x1c340dc8a710516)) (q (w 0xf0c3bb84130132 0x156c2a68261148e 0x1f5c3cb83931366 0x2b543cbc8e70e62) (w 0x10c3e888a909ae 0x1a9445286ab09d2 0x1f6437d86cd0e02 0x148c50e4a478fc2))))))) (q (q (q (q (q (q (w 0x1a9402187d10fba 0x1f6437e86bf0e02 0x289c23f4a718fbe 0x16342a684510932) (w 0x28744d985c50ab6 0x2b143988a710f2e 0x1f443eb8a47091e 0x1a9448c84e90086)) (q (w 0x1bf437086bf0e02 0x1f843ec86fb0d9a 0x2ad451e47978fbe 0x163421e84510e1a) (w 0x1a1c29185c50fba 0x135c26d848f0e62 0x10c3e887970832 0x1afc45286ab09d2))) (q (q (w 0x1f843ec86fd0dc2 0x157c2bc46878fbe 0x143433f821503aa 0x10942d385a90b9e) (w 0x1f7452a8523084e 0x13a43ca87cd0faa 0x1afc45286eb0db2 0x1f6a2bcc7d90dfa)) (q (w 0x187c34246878d0e 0x2acc58286868f2f 0x2a0a1edc3db0fa6 0x7c428646878696) (w 0xe24285452b8a56 0x28f6187835e943b 0x4fc1ce8039041d 0xc4c08a848305f2)))) (q (q (q (w 0xf6a189c8e70e62 0x148428e43db949e 0xd7c1418924948f 0x55c53a49258696) (w 0x117408d847e94ab 0xf461e8889c94e3 0x1dda44ec3ed0b0d 0x10bc4c24a75919a)) (q (w 0x26b621a89ac930b 0x1052559c45d08fd 0x1ee61cd89090f72 0x105c55dc05f0345) (w 0x2c161c987ba95ab 0x1bca15ac2cd0569 0xf0c20b489d913a 0x26e61f589b8962f))) (q (q (w 0x1cc40dc8ac70ea9 0xa0c5454a45948a 0x2b1e33f86e69517 0x2afa58cc5311511) (w 0xe6c544851f0a6a 0x2afe1cf84168a6b 0x14d658c85350fc1 0x105404c807114e9)) (q (w 0x137425f84190e1a 0x229438086ab1232 0x10c3e885e30f96 0x1f8c3e9839b0fba) (w 0x296253ac0430fa2 0x2c661cd848301be 0xe1c2fc846d14b1 0xd6434e842f0afe))))) (q (q (q (q (w 0x147c28b8ac1043e 0x1f3c53a85e109ea 0x1d543f184a30fae 0xe6c3e983db0952) (w 0x282a2bfc0430fa2 0x142a34ec0e301b6 0x15dc2ba850d003e 0x15e416184930a9a)) (q (w 0x1c0435287d909d2 0x1afc37d897b0d9a 0x109c33f86e70dfa 0x12943e687d50fba) (w 0x264c1ed87d3094e 0x1f8c45286ab09ba 0x7c30845758fa6 0x143428586d508aa))) (q (q (w 0x14842b18a030472 0x178c2c382530f96 0xf0c2b2854d0aa6 0x1e543e6840f0f76) (w 0x1f6c2748573094e 0x11dc0ae80e68ac7 0x3b42d282930156 0x16342c9800b08b6)) (q (w 0x124c05a84130f6a 0xe1c21583c3092e 0x156c2b286970a9a 0x14841d785870c3e) (w 0xe241c9839d0a16 0x1afc26e84190ac6 0x246435286cd12f6 0x1c0437d86fd0d56)))) (q (q (q (w 0x17843ed84e9114a 0x15fc3ec85750ae6 0x1f343ea87d70f9e 0x1d543ef84a5094e) (w 0x128c3f187d30952 0x39e02187d107b6 0xb410682f10bad 0x120c23688bb043e)) (q (w 0x147c28b85350aba 0x1f5c1cd8a59155e 0x15dc1c581f881db 0x1144249849508fe) (w 0xec42e985a50b1a 0x142c28887e10a42 0x1f8c1ed87d30d82 0x1c04352891909d2))) (q (q (w 0x1afc37d897b0d9a 0xb0a1c5c7d90dfa 0x7c2868523154a 0x19fc33c86e7071e) (w 0xe2c1c483a91242 0x129c3e687d50fba 0x10c3e983db094a 0x1afc37d897b09d2)) (q (w 0xf121c5c7d90dfa 0xf162db89f51222 0x125c0cc80770aed 0x3e40888a270eee) (w 0x122c24787310906 0x1c341c383c50fc2 0x158c21e842f086a 0x1d5425187d70f9e)))))) (q (q (q (q (q (w 0x1de3ed84e90952 0x17142c684931555 0x19fc36486d30a5e 0x1dc1c4850b0762) (w 0x25ec35f838b0ae6 0x1bf448c86a50d9a 0x1f6427487010df6 0x17843ed84f501da)) (q (w 0x1f343ea87cf01ce 0x129c3f180430fa2 0x1f4c1ed87df094a 0x39e1ca8af280ef) (w 0x1da076c21b0419 0x28fa03bc7e30bbe 0x1cc21c5c491134a 0x4b40d882211516))) (q (q (w 0x5ca096c0990eee 0xd540c1818900ce 0x62c0d8873101e2 0x25441ec8abe872b) (w 0xe543bb8a6102be 0xe2e2f185e10716 0x2c1ec80bf116d 0x10c421b83870716)) (q (w 0xe2e2f087d70f9e 0x29bc1d8c2610bf1 0xc7c18a831b0b7a 0x6ec398835506be) (w 0x128c1c5870d12ca 0xf6c25487550f92 0x1f443e980770fc6 0x29a4398438b8086)))) (q (q (q (w 0x15dc18981f8878b 0x142c28887e10a4a 0x10541e183890d82 0x1c0435287dd0826) (w 0x1b3437e86e10d7e 0x17843ed84e90df6 0x1dc3f183db0fb2 0x7e602187d10fa6)) (q (w 0x2542096c0910259 0x29840d2815f0f42 0xf12189c3950eee 0x10dc1c3831311ce) (w 0x178c09681f90862 0x1dc3eb87cf0bc2 0x1f4c25487550fbe 0x1f441ed84a30fc6))) (q (q (w 0xd620fcc38b0086 0x19c0c280c70446 0x2aa43f043139422 0x1cc41aa835f063e) (w 0x1b640fc870d0376 0x134c1c587d9114a 0x12a43aa87e300ee 0x293c3ee87d307b6)) (q (w 0x17e416e818883f3 0xa1c146835914de 0xc4c1ec856507de 0x10f42f0812d0826) (w 0x1f8c254875503f2 0x10c3e883db0946 0x291438687d300ee 0x1f8c3e9807703f2))))) (q (q (q (q (w 0x4b618d835e80ef 0x138a0fcc10b0275 0x45c0d0428782de 0x2a040b784e4851b) (w 0x1f3c3eb80430fa2 0x12bc271404380ee 0xb7614982f480ef 0xd7a152c6570549)) (q (w 0xc4e2b385f514fa 0x29f41acc5b90bad 0x161c112828514de 0x1f7430087e10626) (w 0x1bc2189c7e30c06 0x1c2c2ed438b8202 0x18043f083130b0a 0xc4e3e986030fba))) (q (q (w 0x28e21cac04309ca 0x1f3c44543c588d6 0x17bc27043db8fae 0x10c2ff87e10ba6) (w 0x1f741ca83db0776 0xf6e3f180430626 0xe5421f84ab09c1 0x1f5c3e787e307b6)) (q (w 0xcb2021c0430626 0x11c458743138c36 0x17521cac5d706be 0x2640d243db85b6) (w 0x10ae16c813c87df 0x1272217c0bb1525 0x37c0e44435829a 0x5743cd443d805a)))) (q (q (q (w 0x1246532848288ef 0x124e20b843107b1 0x692292c39d0905 0x57c23b4535823e) (w 0x158e050841288ef 0x15d60a781530c21 0x15de0a881550c1d 0x15e625884ad070d)) (q (w 0x1fc4008800d0f35 0xa413b80ec8aff 0x15fe003857e8b1b 0x9e22e2c0a1082d) (w 0x9e232bca0d0422 0x80428c46078c0e 0x1a5e2f087fc8403 0xf62360c1610345))) (q (q (w 0x1a3420246c987d2 0x16ae56385aa8d1b 0xd7a2bfc7f10afd 0xd341af46d3862a) (w 0x1c2e01584828dab 0x98c037470d834a 0x15fa131c1810306 0x65a3bbc3150636)) (q (w 0x1e860a587958996 0x1d3a3dac46d0b79 0x25420847c98372 0x25420a47cb873a) (w 0x7ac13747cd873a 0x1f5635f850c8f9f 0x1f5e4dd8b130c29 0x120a3ecc6550f9d))))))))) (q (q (q (q (q (q (q (q (w 0x1a3edc47b087a 0x26b445f47dd863a 0x2a44b747e1881e 0x5a44c548bf919e) (w 0x233c0d281a3133e 0x47c46748e7900a 0x8440ee824c9223 0x195c02e86070cae)) (q (w 0x1b2636484148423 0x254613c805d0c0d 0x264e45f81a5119d 0x195a4d2c15f0345) (w 0x17c02e89c30736 0x48408c88ff0346 0x22fc4b789931222 0x72413c48bf919e))) (q (q (w 0xdac4e149118396 0x47c292499386d2 0x22fe26188be9377 0x8324e1c09f15a9) (w 0x83628b851f043e 0x267405280e10ddd 0x27d609081a50342 0x9ba501c0e308fd)) (q (w 0x160c4b14a0d921a 0xcb22c1c5590bc2 0x8d413586658cca 0xa7442885e5109a) (w 0x1f4c1af833d125e 0x50c26188e7117e 0x160a497c8cf0346 0x1742f28a1109e6)))) (q (q (q (w 0x8d4135458380be 0x24342c1884d144f 0x24bc17e82e90cc2 0x243c47f81a311ce) (w 0x25bc1fe811f0232 0x1f4c0fa8507119e 0x1f4a2c1c8bf0986 0x2132473c8bf141a)) (q (w 0x1794196892f846a 0xa741af8851067a 0x19a417482eb05fa 0x50c4cf88e70cc2) (w 0x6940d08071133a 0x1f4c0fa88cf0b06 0x21322c1c8bf0986 0xa7411a88510bca))) (q (q (w 0x22fc3e9832b065a 0xb9414e8850941b 0xd7c42a82fd0bbe 0x19843348a0d067a) (w 0x26740a1899f11ce 0x3e40d281a100e2 0x130c3e981f50b06 0x6822c1c8cf117e)) (q (w 0x23fa473c1190d3a 0x270c473899d0a6a 0x130c4b788cf0736 0x25bc45f89f491cf) (w 0x1fb245fc8cf11ce 0x239c4d088bf0b06 0x225c42745838986 0x22fe4978804912f))))) (q (q (q (q (w 0x193c47a8a7b05cd 0x239e08c81a0919f 0x147a497c1190e5d 0xe24288496f8736) (w 0x267e0f58a00933b 0x1aa44d0c39b0419 0x87415d82f693eb 0x2836576820f03be)) (q (w 0x28fe0fb81ef12e5 0xe3a522c94110cd 0x113a1b0c3610f2e 0x105c209839307e2) (w 0x1e5e4bd8590889f 0xb92532c65504d5 0x2a2442c4a75853a 0x296253ec4ff0a02))) (q (q (w 0xe6c2414a818b3a 0xd9c27b89729517 0x2a961cd851c92e7 0x9ba554c1f509d5) (w 0xa45764aab80fa 0xac28f4abf941a 0x108c4874ac18052 0x10a443f4ac78852)) (q (w 0xdec46c8b0495ab 0xca40f582dc95e7 0xb7632a861b04d6 0x1462582c1f51095) (w 0x12b40b74b0f8a62 0x14f42c34b1389ca 0x1f404487089637 0x1e0403c8714963b)))) (q (q (q (w 0x252c0214b1d963a 0x2c7e211857c9297 0x2582328c65104e1 0x7d44894b218112) (w 0x2c1658287ec9647 0x180c20f868d09b9 0x2c960b081a08d1b 0x200c3c081490ebd)) (q (w 0x1e340a4876a964f 0x107c2024b29901e 0x28663018a189657 0x19224cdc99b0c75) (w 0x1c8a11dc23b0c1e 0x1c3584b2d84fe 0x1a597c863001a 0x1bfa598c27d04f6))) (q (q (w 0x1e7a599c27d04f6 0x2cd6404800d000e 0x2cde08680a30349 0x2ce624f868f0809) (w 0xae259ac0111669 0x117a59dc33b0bce 0x343414b3d88d6 0x1e1c0088787000e)) (q (w 0xbec070828c967f 0x2d0e1c4851e9683 0x20fa01bc0370275 0x1dc25a2c4210852) (w 0x59c47f4b478952 0x425a4c80502d2 0x6925a5c1671012 0x6dc3984b4d8242)))))) (q (q (q (q (q (w 0x123c39447558eaa 0x12a43ac4b4f8ede 0xb40d24b51900a 0x100e1e4840296a7) (w 0x6225aac3c90809 0x12c625884e307ea 0x239a5abc27f0e21 0x27400a48e782ce)) (q (w 0x24aa5acc0a3012e 0xc5c3ee4b5b8242 0x2d7622d83868fbb 0x48404780931255) (w 0x5a4385892a96bf 0xe0422f847e8e17 0x13844f384c096c3 0x2d96165833a96c7))) (q (q (w 0x2d9e19d80dd1675 0x4fa5b4c4e90fe5 0x14d25b5c10d006a 0xd141af4b6d8146) (w 0x2dc6111813896df 0x441a282ad0675 0x9d613a827b04fa 0x2dce1bd837d0981)) (q (w 0x13825bacb4710a9 0x13d428c4b7796e6 0xe1a5bcc5e90bce 0x13ca220c441088a) (w 0x176a279c5590bca 0x175c2df837d14a2 0x112c1bd844c94a3 0x113620f84da8897)))) (q (q (q (w 0x2b825bdc03b0275 0x2b861be8375087e 0x23be26483c911dd 0x164a5bec3170bad) (w 0x16e45be4b7f8dc2 0x2e0e1e4849e9703 0x2e16270847116c5 0x117c2ae80050745)) (q (w 0x2e2611a854e970f 0x22225c5c05f02e5 0xbd25c6c8550c02 0x22d42fe4b8f861e) (w 0xeec2a348b589d2 0x2e4e247872a9723 0x2d025cac12105f1 0x39415d4b41822e))) (q (q (w 0x11222cdc2d10b36 0x21f25cbc37d0702 0x166c23f4b998792 0x2e6e1878a6705ee) (w 0x2e7623d83b71471 0xbe417a80dd0575 0x12ac2b685f8973f 0xef401f4ba18702)) (q (w 0x2e961dc84829747 0x2e9e10d811505f1 0x2ea61a8834d167d 0x2eae1458285167d) (w 0x2eb621c84471639 0x2ebe18e8317167d 0x2ec65cf833105e9 0x1f7400680110dd1))))) (q (q (q (q (w 0x1f7618e831710ba 0x2ece23d83b70bb5 0xfa5dac31f1451 0x4fc01883b98772) (w 0xa142bf4bb78906 0x107c3f54bb98516 0xa242bf4bbb8fee 0x3bc0a04bbd8506)) (q (w 0x1a0403f8610977f 0x13d61b784f49783 0x10f21f9c26107e5 0x38c59e443d86da) (w 0x1dde1868776967b 0x294a4dcc36d1371 0x4437f4a538996 0x2f0e0868a908dff))) (q (q (w 0x298a4eec4c913b9 0x132c4664a63899a 0x2bde1bf8af6919b 0x11324b9c1c712e5) (w 0xd9434c444d8c06 0x17b61c285ec8d33 0xf3a577c00515dd 0x70c11d436386c6)) (q (w 0xf3e013847e8477 0x1bda45cc5ff1171 0x13343d146f78c06 0x28fe0e08a3e8f47) (w 0x171a05bc129016d 0xc05945c78bfe 0x7a437f40b18162 0x1bfe2628b2a8167)))) (q (q (q (w 0x1a32226c4c50899 0x131437b468d898a 0x182c312808c8def 0x21540d68770811b) (w 0x2cd64048b349657 0x2f1618b83db06bd 0x14325e3c11f08ed 0xc5394bc989d2)) (q (w 0x211421087269797 0x27ee08b89fa979b 0x29ba5e7c2cd05ed 0x83a5e8c30b060a) (w 0x120a5e9c2bb000a 0x9c17c4bd58746 0x2f660ae828c97af 0x2f6e00681e90391))) (q (q (w 0x2f7628c86d10a8d 0x22225efc0e10341 0xa325f0c8750a46 0x269208bc11715ae) (w 0x112426f428d813a 0x2b5e1be838108d6 0x2f8e0ef821b173d 0x20d25f2c5310ba9)) (q (w 0x6925f3c7170846 0x2843414be9812e 0xb4417b4beb814e 0xd3c1af4bed8baa) (w 0x34008891097df 0x9ec13e81e91662 0x3400886a897e3 0x2cc613e827b1662))))))) (q (q (q (q (q (q (w 0x1c00680110dad 0x24b25fac86717e7 0x17942784bf78242 0xc144b882f697f3) (w 0x2fee04e81a492e3 0x1bca5fec3c90aa5 0x168a379c58707f2 0x27446a45b58b6a)) (q (w 0x3006236847e97ff 0xd7a49ec3c91279 0x45417b4c03860a 0xc3c1a3835e980b) (w 0x3400881ce980f 0x2f72604c4ff000e 0xa9c0594c0b840e 0x303e00881c8981b))) (q (q (w 0x16fa608c1e9001a 0x108c4204c1388da 0x11c43eb4c158e46 0x30660188414982f) (w 0x5160a381450c21 0x30320a3c289167d 0xcea60dc2830512 0xbda60ec34902c6)) (q (w 0xa45eb4c1f8236 0x30861128a9a97af 0xbdc17c82051819 0x14fe29f8a9a9847) (w 0x30963c785e50f15 0x309e18e85390bb5 0x30a627082231299 0x9b2615c29d05cd)))) (q (q (q (w 0x13942c146658cca 0x30be257874c985b 0x1ce43a08c2d0866 0x24ba618c9e50b06) (w 0x44397492f823e 0x1d040038741001a 0x3400386e89867 0x233261ac85d0022)) (q (w 0x30e603d8c37918e 0x30ee00880070395 0x4400680070f4d 0x7d43f54c3d9072) (w 0x14c45754c3f9076 0x163c36f826a9883 0x310e32a88d08dbf 0x14342c7852115c9))) (q (q (w 0x13a40fa88b30dc2 0xca435486690cce 0xb8413382351882 0xa0453742e1853a) (w 0x178461a82e11167 0x2cbc1a58b35067a 0x340038c090bbe 0xd4c2e18a450022)) (q (w 0x15fa170c35f069e 0x1c0e482e105ea 0x291400680b30022 0xd3c1a981e90b86) (w 0x16bc2ea42e186be 0x2b961e488348b5f 0xb92170c28b05c1 0x13a40fa8b890cba))))) (q (q (q (q (w 0x2434513465d853a 0x7d414e82e50cc2 0x19842f087dc8cc3 0x2cbc2f18b35144f) (w 0xbf43548c458bbe 0xc5c18e830f0afe 0x289c5974c4785c2 0xc3c2bf82fd0bbe)) (q (w 0x289e1708317063a 0x216451385e31011 0xc7418b8c47000e 0x311442c4a2785c2) (w 0x15fc17e8a27001a 0xb8418b831d061e 0x17843308c34944f 0x178c59a85df10c6))) (q (q (w 0xbf4513801110b2 0xc3c18e83170afe 0xc3c1338c4105c2 0xb8418b831d1812) (w 0xb8418e83171166 0xe1c235867485c3 0xa1417048b38012 0x289e03e884085c3)) (q (w 0x31163f282350fe9 0x1abc0dc84a909b5 0x62430087010d8e 0x23fc03780150dae) (w 0x1c1c084750b06 0x16f4270800d0022 0xa1420c850505ae 0xa2c2c385f9051e)))) (q (q (q (w 0x21ca623c5df05c2 0xc1457587fb0cc2 0x2214409887b17e6 0x1efa5f9c2fd09ea) (w 0x160c32e8b891286 0x123c4544c4989d2 0x201439a8c4b8c02 0x256c4544c4d8b06)) (q (w 0x313e2c1884b1132 0x160c4288c4b0e91 0x2134625874498a3 0x31346278c511892) (w 0x31243544c4d8b06 0x1c61a8b35165e 0x313418a800d0022 0x2fcc17e84f515d6))) (q (q (w 0x23fa626c5830086 0x3400880071896 0x313418683051866 0x312e2c1804317e6) (w 0x313636384a911fd 0x313e0068011000e 0x1db43b48c490ecd 0x212a628cb510952)) (q (w 0x213442887ed0cba 0xc145758b5118a2 0x10c17e84f5189e 0x1c47f465d8b06) (w 0xc54627c00d0022 0x1c5c3b081b50e7a 0x1b1c0dc801498a3 0x314e0068011000e)))))) (q (q (q (q (q (w 0x31560dc81b70e09 0x1da43b38c490eb1 0xc145758c550eda 0x312c6288c53062a) (w 0x10c17e84f50cba 0x144037465d8b06 0x1efa624c1890306 0x13a447f8b890c02)) (q (w 0x2cbc0e485190d52 0x1c61a81e9166a 0x312416a800d0022 0x160c0218bf30cba) (w 0xa3c14083f309c6 0x156c28184f50442 0x1efe30088ac8cbb 0x1c61988ff091e))) (q (q (w 0x312e2c1800d0022 0x31460a681570e9d 0x314e26484cb0f01 0x1faa62bc14b0eb1) (w 0x19725aac7f516aa 0xb8462385670aca 0x15962ef85e30bc2 0x1d94326893113b9)) (q (w 0x24dc5d684af04da 0x197625184430966 0x27760d781b10e2d 0x311e13688c91199) (w 0x1e438d8c4b0e49 0x2eac32e89dd188e 0x7a420c828f05c2 0x178461a82351866)))) (q (q (q (w 0x197614285e3166a 0x2d32625c00d0029 0x180426b4c5980e2 0x21246274c5b891e) (w 0x135c325826c989f 0x123c300858318b2 0x135e20c84a3099e 0xf240a6807d1671)) (q (w 0x12bc4e587650e36 0x10e422184b3126e 0x19745fa84d7189e 0x7a459a8c33046a) (w 0xc341828bd1186a 0x128c2f085e305c2 0xa14140828f0516 0x15942f985870832))) (q (q (w 0x23d434844d786ba 0x7d420282e50c97 0x21641e4829d00fa 0x12bc4e588630e36) (w 0x177c21c8443126e 0x1c354465d8832 0x1a4642c800d0022 0x17f4486826b03ea)) (q (w 0x19742c18c4f0c02 0x2cd45378bf5046a 0x17842bf8c3503d2 0x7d453a457f8bc6) (w 0x1cd43a487330e86 0x1c0433186af18b6 0x10c5f986010c76 0x197617e84cf0b06))))) (q (q (q (q (w 0x201442686611095 0x157249bc8510fda 0x110c25584af06d2 0x24dc3e94a6f8bbe) (w 0x79c18a865d14de 0x106426b8aeb0afe 0x161c1478281050a 0x159425185f30516)) (q (w 0x178c17082fd06ba 0x135e2ef85e109ea 0x30d22b2cbef1669 0x44597457f97de) (w 0x9b447984048be7 0x17de2fb84e08cbb 0x311a479c4d706be 0x48417b493780f2))) (q (q (w 0x2cbe197829314df 0x2ce613581eb1729 0x135c4798bef189d 0x2ce2479c2850516) (w 0x2cbc11a8669121a 0x1c446a4b2f846a 0x180431d865511a2 0x2cbc0a1814d0ede)) (q (w 0x18ea597c4cf0b06 0x18040fa8a6594ca 0x160c3b787570ece 0xa744424b39899e) (w 0x17f419789430c02 0x160c326890d11f2 0x7d44394bd1899e 0x2a541964bf38ff6)))) (q (q (q (w 0x2fcc30086fb11f2 0x2ce40a68bd104d6 0x160c11a8b2f15d6 0x13d4170857f099e) (w 0xa1414585df0bc2 0x23cc26785830086 0x159426b8a250502 0x135c2f182850516)) (q (w 0x15fe621863a8acb 0x28fc51780d10b25 0xb7417a82570526 0x7d427487791712) (w 0x2eac28c82bd0f12 0x1d40f5877d0f0a 0x8d4468826b00f2 0x1bec36686fd0dc2))) (q (q (w 0x2332068c63b0caa 0x3443c580790366 0x133c2c187011232 0xa7417a870e81a3) (w 0x9ac19781eb0526 0x1c7c384823502ae 0x18ec47c865501a2 0x133c2c1828f0df6)) (q (w 0x6cc49b40d18c02 0x1c8c3c78937846a 0x24dc3c84b2f90f2 0x2cbc068887b0e4a) (w 0x202a068c28f09ea 0x8c40f58a3f0a32 0x9b4137815502a2 0x18ec48c8655032e)))))))) (q (q (q (q (q (q (q (w 0xaf403c81b30e02 0x1c4459a877b0c02 0x203440387ff1026 0x160c021856501a2) (w 0xa1414088f3099e 0x13d426b828b051e 0xb842f085e30bbe 0x8c626687ae81a3)) (q (w 0x68c26bc0270341 0x85416381d48acb 0x2244ae47af89fa 0xef405e803e91e7) (w 0x141428085d2817b 0x2cbe0fa886c926f 0x2ce613788d10fea 0x17be27085ef1709))) (q (q (w 0x2e160ab8079032d 0x7f250fc48b143d 0x7f6135826d0032 0x2f7200ec01d03f5) (w 0x29820fdc519044a 0x19040fe4bd182c2 0x25437c41fd8c1a 0x190604b81a2812b)) (q (w 0x153a2b0c3e70ac1 0x57c4f046f98d9e 0xc4e189863a97e7 0x110221dc43b09c9) (w 0x316627284e1095a 0x1b4a62dc821087d 0x23ec0cd4c5d869a 0x16cc5be4c5f865a)))) (q (q (q (w 0x318622084e496fb 0x5fa631c1070c09 0xb4c2154c6584be 0x31a6254843498cf) (w 0xfca2d6c4650b59 0xfce27185f90bc2 0x295a531c8c714c5 0x13b45c44c6b8952)) (q (w 0xc040f682e498db 0x318e0828c628603 0x8cc0f981ed13a1 0xc5c1af4c6f845e) (w 0x266e11a899a98e3 0x18f6306863d09d5 0x16b62c785ad0b25 0x75427585a90b1d))) (q (q (w 0x1fc3074c738d6e 0x22462f4c75810a 0x31de18f85d698bf 0x15d2464c8c904d9) (w 0x8d41944c7981fe 0x175c1688a5098f7 0x31fe25188a898fb 0x67c0a189b7065d)) (q (w 0x2344135807103d6 0x67e32a861b046a 0x26de16682d305e9 0x265a640c0891199) (w 0x7fc5cf49978792 0x138422284ae83ff 0x1992642c4e51907 0x228c26e4665846a))))) (q (q (q (q (w 0x32262148882990f 0xfa645c0a704f1 0x107c3904c8d877e 0x27e25a2cb450e2a) (w 0x14c42ed49f98296 0x32460448198991f 0x30ee0f4800d1875 0x16e418cc3190bad)) (q (w 0x44006816a9927 0xf740428bc082d7 0x127c3d0845508c6 0x24c41d68637093a) (w 0x1bec52b863b1152 0x27e222ac14b0952 0x218c2f949f98952 0x2f060e482f48be7))) (q (q (w 0x325604483c90461 0xbe264bc14b0ed5 0x55c50b47d98fb2 0x18ec07c87d89933) (w 0x8145cf47d992c2 0x13f427c85c89937 0x17261e4871e89f3 0x145a64ec9190f41)) (q (w 0x127a64fc36f06d2 0x1bec52b893107ba 0x446254ca1894e 0x140b94c4b800e) (w 0x55c3f24ca38006 0x1b60368180994b 0x602653c5b70bad 0x3bc09c4ca981e2)))) (q (q (q (w 0x2f060e68bc09957 0x8324c0c98110f5 0x3012656c00906d2 0x23fa183c3070556) (w 0x28b2657c16502c6 0x11cc09d4cb1853a 0x1c00886c69967 0x57c4854cb5801a)) (q (w 0x1c00886b49217 0x265c3c54cb7801a 0x5640ad860e932f 0x32ee2d985d49973) (w 0x12824b5c23512d5 0x30ea65ec155079a 0x7d45e44cbf84b2 0x330e044883c9983))) (q (q (w 0x33162a984990b25 0x21f443b82e110f5 0xf240a587a2998f 0x1e045c287148f47) (w 0x244e58e89128e2b 0x33260d681b30e0d 0x332e1a9834f17e9 0x220a666c1b30e21)) (q (w 0x2cac3c94ccf8c06 0x203c11a88769657 0x334e1a786d299a3 0x1f2666487c90e11) (w 0x335640180890ef5 0x1d6266bc1ad140d 0x336e4668cd98f42 0x2e1266ec1ab0ec1)))))) (q (q (q (q (q (w 0x32043954b858366 0x30ca66fc73b0e6a 0x6cc0d887050506 0x338e4fc876e99c3) (w 0x33960d881ad0e51 0x339439581b70e9d 0x32de42f8cb699cf 0x33a639d848f1085)) (q (w 0x204a675c41f1159 0x337c6408ced891e 0x123c3824cdf99d2 0x136c67484210e4a) (w 0x1c6c6254cef89b2 0x1ca40dd870699e3 0x6dc65a4c5598aa 0x1e43884cf39866))) (q (q (w 0x33de247888899eb 0x22ac6774cf98e9a 0x1dec66a8cd899df 0x33ee5ba88a899b3) (w 0x1372676cced0e69 0xa3c65b4cfd979a 0x33e467e4cff8506 0x33a420f889a99fb)) (q (w 0x340626784d909b6 0x6ec3954d039156 0x6c43824d058366 0x1d7a683cd050e12) (w 0x1daa684c73b036e 0x1d92685c747036e 0x33ce6798c33036e 0x3d2686c9b7173d)))) (q (q (q (w 0x343e0bf818508e6 0x344614182851689 0x17ca689ca450165 0x2d146434d15869a) (w 0x2c9c50b4c87963a 0x11a42d54b279642 0xd4403481888b57 0x1bc61e186f09a2f)) (q (w 0x222268cc4b9030d 0x2dd431686ab1442 0x55c509462d899e 0x2dd43168cdf19b2) (w 0x284e0d88127099e 0x3192510c3eb00c5 0x228c67e4c6586a2 0x23cc42248a3963a))) (q (q (w 0xbd407c81eb11e7 0x2c741374cd985ee 0x34762cb8a669a37 0x2a6a68fc2671525) (w 0x34745c7847b0a2a 0x16662cc8a669a43 0x6c466c4d219a42 0x228c1478bdc99b3)) (q (w 0x6c409380f905e6 0x33642cf85a108fe 0x11e428f4cd99a42 0xa0c68d4d2385e2) (w 0x128c68086b30caa 0x82c0e482851a2e 0x3d469182fb03d6 0x11642ce8a130f8e))))) (q (q (q (q (w 0x49c1b6845108ba 0x336418783050362 0x346e14187c69a2f 0x348e0d881271146) (w 0x348c07c8d1708fd 0x345e66c8305061e 0x146428082850165 0x345c2cf82ed17ba)) (q (w 0xbb666c8305061e 0xc3c2ccc5991475 0x348a66cc2ed04ce 0x28ec15585a10eea) (w 0x345e66c82ed04ce 0x284c3e380f518c9 0x328c4d4845108b2 0x99c17d86ef000a))) (q (q (w 0x348c07c82ed024e 0xbb666c8d17060a 0xbb44d4c5a108fd 0x345c1828d2301f2) (w 0xa2445142ed99b2 0xbe407c8d211427 0x1752651c30b040a 0xbe423f821f0b36)) (q (w 0xe8c23d4cd985ee 0x33640918d1d1766 0x284a1d1cca30616 0x1aca1d1c3a301f2) (w 0x284e58e8cfd122e 0xe8c5d9c21b05f1 0x6c409382ed0616 0x1374644872685db)))) (q (q (q (w 0x1c444b5871e8747 0x18dc30d819900f2 0x2052644c3a30d66 0x34842cc4ca382ae) (w 0x33e4644459984ce 0x2d3a644c1b1024e 0x22a466ccced19ae 0xb7a68bcb750c5a)) (q (w 0xdbc2ca898501e6 0x3ce1a685851512 0xa142c28c091511 0x1bc438840f381e6) (w 0x6640388079082e 0x6c42678b750c5a 0x2e445408a8885bf 0x283c53e82df01e6))) (q (q (w 0x28ec17a85070736 0x3222079c2ed04ce 0xa4c15587c7050a 0x3e42cc85e501e6) (w 0xd7c1a68bda81e7 0x8d440a45958506 0x22ec273887d0aa6 0x1aac1e184370d96)) (q (w 0x1c426c8417082a 0x2dd4316819919b2 0xe6c53e828f0b2a 0x99c51d82f50a0e) (w 0x3e40d88127099e 0x346a21bc11b0246 0x166407984370556 0x282a079c2ed0bca))))))) (q (q (q (q (q (q (w 0x16844da44378b42 0xbdc17c8437041e 0x3ce176826701e6 0x3cc1788a8112dd) (w 0x7944c2459985da 0x18b61b684590f8e 0xc14365c2850f8d 0x2e2c1f48d188de3)) (q (w 0x61c1f884b89503 0x1a4540841700ae 0xd442d1836d03b2 0x25943e388d701ea) (w 0x133c133894905be 0x133c68b40f5824e 0x61a16fc1b1024e 0x764508835100d2))) (q (q (w 0x11d423889650f8e 0xda423c85a311ae 0x346c07c84cf01ea 0x166427886f105be) (w 0x3e417781230236 0x1794079830f060a 0x283c17d406985da 0x10dc1cd828f0c5a)) (q (w 0x18b450740f59416 0xbec37789b5073a 0x99c07a828f1352 0x3cc182806905da) (w 0x2bcc2ce88ba81eb 0x141c505839b14fa 0x33dc1d142df8bca 0xbec4d886ee886f)))) (q (q (q (w 0x1a407a82df1352 0x3cc18782ed04ce 0x1e40ab871080d3 0x18dc079c199032a) (w 0x308414584370d66 0x1a414481b101f2 0x1a6034830b1766 0x3d608d8123039d)) (q (w 0x2a6a034c5e700d1 0x6c459342ed8a62 0x10dc2ca8a92886f 0xc3c4a0826705da) (w 0x22dc0488a92886f 0x10dc17688fd07ae 0x99c51d8b8f183e 0xc3c5494437861e))) (q (q (w 0x166604888b688eb 0x2e3c01684370bd5 0x28f221bc0f900d2 0x374316c2bb059a) (w 0x228221bc069086e 0x1c420c819919f2 0x23f41eb88b71212 0xbd451d81eb11e6)) (q (w 0x10dc091811b04ce 0x10de09381b101f2 0x346c0d888c701e5 0x10de07c8437060a) (w 0x2522450c3511591 0x99c1cd8a890b0a 0x235e016806909ea 0x17aa479cb211071))))) (q (q (q (q (w 0x25ba21bc069086e 0x26dc1af494989ea 0xbbc17982bb136f 0x10de034843701ba) (w 0xa3c2c28a0f1225 0x7ac13386890062 0x1214072862c8d13 0x31f428a830f05ee)) (q (w 0xbdc17c8a9b0d12 0x200a242c30f1282 0x39423f462d8e2a 0x10dc57682fb0d13) (w 0x2334407471580d2 0x1374393842900f2 0x346a489c8c71156 0x12140f58a1312e2))) (q (q (w 0x49c0d88069086e 0x121638a84371516 0x83a346c0890d19 0x99c38a8485135e) (w 0xc1468d4437886e 0x205411a887c890b 0x25c61eb8a968e2b 0xe6c53e8aaf1175)) (q (w 0x82c49548bb8a0e 0x306450649af95da 0x326a507caed157e 0xa2c21b4a8183be) (w 0x6c41448912952f 0x11fa489c437152e 0x258407c8a0d0ea6 0x87c54d872500f2)))) (q (q (q (w 0x77c1338b9f0406 0x123c144830b1502 0x1a40d884371226 0x10de1c48b148407) (w 0xbb407c828f1145 0x284a3a9c1b1024e 0xbb417c828f03d6 0xa0c4558cfc9147)) (q (w 0x228c455c3050f8e 0x49c17681b10ea6 0x17a446b89488ea7 0xa3c545820300d2) (w 0xa9c3e347538ea6 0x1bc451d82851147 0x1d4e10182670ea6 0x654044814b0ebd))) (q (q (w 0x136435986370332 0x306c5c7859516ea 0x3e464381230236 0x235e1878941099e) (w 0x175a489c30f1605 0xdac1c38a5908da 0x1c420a84170862 0x136435986370332)) (q (w 0x46c549859516ea 0x39c1cd896f0246 0x13d448980f911ae 0x99c18789410bd2) (w 0x165467d40e7899e 0x133c4798c1b05ea 0x1ace1788bdc8863 0x321c091811b0862)))))) (q (q (q (q (q (w 0x1d4c0d880e701f2 0x1a410185e909ea 0x20e4675885e8863 0x22ac17b8d1f1836) (w 0x1a410180e70862 0x10c63a981270362 0x22ae65b8ceb1879 0x10c42f484f51175)) (q (w 0x80c03481b101ce 0xdf457d40e78ea6 0x28ec1538a9b0a86 0x79460d4431861e) (w 0xe8c2428a3b1146 0x39c13387010d5e 0x39e10181b10ea6 0x258403c82890e4d))) (q (q (w 0x39c1858bb301f2 0x14542ae40e78362 0x345c785bb0747 0x175c54d8941181a) (w 0x46c47e8c07061e 0x306c549448595ea 0xc3c4a0848505ee 0x1a40938cf904ce)) (q (w 0x12163a980e70406 0xe6c52c846d0ab9 0x10c467c45158bae 0x49c1338753090a) (w 0x1a6073820300d2 0x39c0348c2119f1 0x1c3774069824e 0x1c60740e78166)))) (q (q (q (w 0x2ec4101c00d03d2 0xa2c142835f069e 0x2fd2218c0d10a02 0x25a2242c2e1050a) (w 0xc142428753914a 0x177c145843105fa 0x10c603480d10a42 0x3252242c157150d)) (q (w 0x2a2c2418ce90712 0xb8443d8157090a 0x2a9c16144858bc2 0xdcc36286e50a5e) (w 0x154c2a783e10c3e 0x1bf4366897b0d7e 0x121444c84e90df6 0x33b44c085df110a))) (q (q (w 0x20b4267857304ce 0xb842f0887b10ca 0x1224246848f0bc6 0x1a40d881270862) (w 0x12161e4868c8863 0x6640ca815719a9 0x153e4fc87668a5f 0x1d4a297c8c70a5d)) (q (w 0x177c034461f8a46 0x3e40d8852e8d1b 0x2964653845e8d8b 0x178427a88bb0236) (w 0xc3c18586b29147 0x1ace2f084f51146 0x1a3421880690d8a 0x15b423585f88d8b))))) (q (q (q (q (w 0x2d8422f81e3069e 0x228e072859b0576 0x1a34463c2f708fe 0x10c403485e10d8a) (w 0x341a983b091af 0x26bc22f838508d6 0x32dc2428c348763 0x31fc2fc4485987a)) (q (w 0xec422d83870ad2 0x12141a981e5125a 0xc1455787b50bc2 0x235c23f830b061e) (w 0x1a434684310362 0xec63628a8b0d8a 0x16e42db83a3173d 0x65a1d1ca9b0bae))) (q (q (w 0x2464340819918f2 0x234432e8653078e 0x260443d8089083e 0x33a441687c110ca) (w 0x133c1d1889b19da 0x99c2f081b1024e 0xf1e247848d0912 0x33a4044893d19bd)) (q (w 0x226c674887b083e 0x49c26783c7061e 0xf1e24785e10362 0x178427a85151175) (w 0x121418788ba890b 0x178427a83b1078e 0xec6346843100d2 0x178429780f9118d)))) (q (q (q (w 0x22b41418b44878f 0xf1c182830b1156 0x28ec00282ba878f 0x16e45cf821f041e) (w 0x124210fca9b0bae 0x107c38080f90d2a 0x226c67480891642 0xc3c10f4485899e)) (q (w 0x49c13383c7090a 0x1a3421880690362 0x16e415d43c78762 0x46c5f18a3b14ce) (w 0x12464da8a22890b 0xbdc17c85d70b36 0x1d62242c267090a 0x11a43408575028a))) (q (q (w 0x148c45c888f111a 0x23142a784f9084e 0x2584512808519c6 0x1afc45286eb142e) (w 0x22b445483e30dfa 0xbe44518490828b 0x17840a280f905ee 0x5160d8848504ce)) (q (w 0x285c4b080850ae9 0xb0c228847f01f2 0xf8433f86810dce 0x1b344bd8b890aa6) (w 0x260443d86fb09d2 0x221441687c110ca 0xf862f08ced1132 0x1224246848f043e)))))))))) (q (w 0x6c409384cf028a 0x30042de414584ce 0x231430f854e88d3 0x60a242c8a919c6) (w 0x50c074848506aa 0x1c043158a17025e 0x3a60d888a90946 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(14,10847144907794660253719),(27,905307647808536711),(33,11677712430),(38,129660024460957366941220875),(52,5111620353931892074176886505463833),(54,8117490716677812420753),(59,9335079445721091997890),(70,1582191371073917348503010435743750),(74,1040445877024596103),(88,927837191354318991),(89,1026919683100868776),(91,82209907469565501607387150),(94,941344690694856838),(104,16980517096),(105,7822248248550802792584),(115,569521333595312034896233693334),(116,2821381867603614543058310076979548265451298838),(118,100067236438150),(121,708157922834935254932917575702),(122,124806851911818),(139,101167351980179),(150,12617851033),(162,189339183981962988317859764332728726527019816153505817),(163,810742501531066398),(181,68915413320611903885770907),(182,102265185861787),(183,8412728724089973891266),(188,121508115734677),(207,130872972197769397162958895),(223,80273610948643),(228,873790146729820294),(229,873792345753075846),(230,873796743799586950),(231,124804368777350),(234,14905419600110310195234),(235,873791246241448070),(236,873793445264703622),(237,873797843311214726),(244,107214464712872),(252,84122572841096),(253,1117024664487215270),(254,50180425894264476946815888659252052002),(255,73146875104243433854066857),(256,1044962122311000233),(257,1026919682631073959),(262,8523413684433464967302),(263,1035923583082487942),(264,579425458483194356600140841094),(265,1035927981531652230),(271,626472924439933491621731426478),(280,23879015370781403396653070),(283,2170465435547780508135207559380998),(285,163425616307353245215308726278),(286,10994736874783114616842),(292,1053944579064430763),(293,1053937981860438154),(294,1053944578930204810),(305,66498447057536491931697290),(314,8412557566959477219471),(323,8412728728488221728962),(326,96217939026059),(337,11289920813158069854226),(338,14352080331592878678034),(345,1094475876803010707),(346,851282596369686674),(347,1089973376620331187),(348,1089971177462849682),(349,1089973376486105234),(353,112443752355270242096283730),(366,130873009199294454394380330),(367,9150679567226287808662),(368,16980582641),(374,136905372786871),(384,11437526291494759424041),(387,133602945179801),(393,4722789854223926640666),(396,136905573703833),(428,139104932528309),(432,30226244894692669781499910),(433,262473514573395310948597170186),(441,14794739153262386675778),(453,27808024235001996764241945),(455,1468216364308684806),(456,1468229558448218118),(458,1135044011537178808),(465,76473745659172118557294775),(472,38385231359609536711923625233515536409),(476,896308694488260742),(482,8486497686535857045698),(483,34231393872781674609099228170139459609),(487,14094033031),(488,1058459725644046478),(492,128656552321162),(493,1121523863249158325),(496,852710346785071921520860215864403229082633818021048432561092064182303),(498,1044962122311057582),(503,113810125013137),(505,1139544861244620988),(507,15906644173),(513,12322906978080524984390),(533,851281496790737046),(535,8855265913380808024201),(536,4888513848291723699513466741317657),(538,12765570287955020832797),(539,10067009607),(541,15101190289),(542,116009685147786),(543,8892357587952331268290),(544,8412728724089973784721),(549,1080987069898670224),(550,12987016787981905813536),(551,72543814313632103021019278),(554,174243681544441050603901140249004011151389),(555,1522279351851835410),(559,133055135768722),(564,1117027414004105366),(570,9187559513234917884048),(571,6715331001493094449206),(585,70729872118832601561677962),(599,9335079445721964413122),(600,1013422628717961364),(606,138553499295900),(607,106389641527148872540094481),(619,87421510344839),(629,194620672491619),(630,194621209362531),(631,194621209395299),(632,15705358563),(633,1062978720112394410),(634,16242262243),(636,1693423836756484184),(658,13892763783),(661,13208413748962376736809),(666,10671472775),(671,136905372393641),(672,1117024664621465768),(673,1080992019110232232),(674,1117020816129196200),(675,1117024664621220008),(677,2454451368833296749082463522988054),(686,16242081990),(688,269902968788200383292715319340),(689,936862535503962251),(690,10671571079),(693,1135039063399415980),(694,1080994218401956012),(695,76171219020335037466517712),(696,1135039063399170220),(699,14942159955973921529862),(700,8412728729037172129949),(703,4722848419710780170254),(705,1835103),(710,12215181455),(714,564556274700693874521679208582),(716,1040445326933237899),(725,4192714342002567431554252824310961570000207938),(726,112443752355270242096021554),(727,1139547611231748280),(730,8966135550450710519986),(734,1117027414004367540),(735,1135041812513849524),(736,1135043461982617780),(738,932356186829086859),(739,15200662114420969373776),(740,1053921482944110608),(742,4722911482202540408888),(750,15369183352),(758,1139547611030405333),(759,16443515036),(761,1089970077414260850),(763,16980385981),(766,28455207006),(770,14351864145614343323654),(771,8633913992245169733770),(772,14499438098204019736582),(773,14647012050793696149510),(774,14315123789751604543522),(775,14942159955973048975366),(776,15089733908562725388294),(777,15089887040847405711394),(778,9187577558973267345608),(779,16711614633),(780,157783073013774),(781,3547451),(782,1058442130840871051),(783,38690090848697360352739384),(784,3350797),(787,3514641),(790,5801279234161443749699749771862048),(794,16912908334),(795,3547423),(797,28992077918),(798,262474119626695491017844785186),(799,96217939001483),(800,96217939001489),(802,2028384577127457100133599765872650),(805,2744631),(808,4722789847075960176654),(810,3547439),(811,8486322025257252274310),(813,1914089222441615402),(814,28412708595820634780811278),(815,4722789852024635015190),(816,34760565381055563587575855),(817,3547447),(818,3947873480190233624590),(822,13872496542762679066649),(825,80273610948709),(826,1720455),(827,2028448957264014187361744988487686),(828,3187015),(829,1360143716006092842),(830,10671538203),(831,14942313105852063088706),(832,15052993570294320398402),(833,711649014735487006),(835,139100771680409),(836,12013715603),(837,262466865186225991416331452422),(838,4929078667499027040361361243889689),(839,2842959),(840,1035926881885814886),(841,3481935),(842,3514703),(843,15772074038),(844,34458075586179676921987090),(846,127007485812883),(847,2892123),(848,2842911),(850,3514715),(852,1035908187906162790),(854,2454451367624149564049094705676313),(855,3514721),(856,1089951383434608754),(857,76473487395747888778109079),(858,1080944184179867760),(861,1616862642554339408),(862,3039591),(863,3449191),(864,102815008792718),(867,702641815480746012),(868,8634008583232654786698),(869,138554639810728),(870,3416427),(871,3481963),(872,127008761258150),(873,12617949337),(874,12349513885),(875,1116972981198831736),(877,3481969),(878,11585073225236054728730),(879,35063091961341453690814502),(880,3449203),(884,1053922586415644778),(886,13872496542763753201752),(887,8486326530506415587462),(888,1135039609665151144),(889,9298244509318241714317),(890,837771247530205330),(891,508960090381549647),(892,1914089222441812010),(893,27918336094),(894,28186771550),(895,12322934001327489499150),(896,28723642462),(897,23287824478),(901,56524034291472454583992463),(902,10671538311),(906,1135035761440448555),(919,684627416971264024),(937,4722911475605470642232),(938,6420169582762187407393),(954,1720343),(955,101716369547318),(970,1288047087694594062),(971,1878064824006098994),(973,819735405792378934),(975,837749804301860922),(976,1288047087694618638),(977,34156102363147012858421265),(979,927821796849270862),(981,123157382692910),(983,14905496164052754554914),(984,64080595611984007657504902),(988,1053969320358043852),(989,1053956675907190982),(991,4464548966684519170080),(993,133606166667471),(995,138550546104488),(996,711654512695975969),(997,936862535503716487),(998,114363102011527),(999,166037463359502),(1002,1896072624640639014),(1003,623997044361407791260415721672),(1004,455617247536057157522909552654),(1005,108864671637642),(1006,1121524962492252266),(1008,72846193301955953345216706),(1039,1843281),(1040,1121529914053157077),(1088,136355549806721),(1093,1139536065151434946),(1096,1360112928807968785),(1097,2066283060076317294614),(1098,2941231),(1099,9150666050929376960608),(1100,9150621011629736509529),(1101,9150666047626010296409),(1102,9298244509318241714379),(1103,3449209),(1104,1026924630164873355),(1106,27717009502),(1107,15101141191),(1108,4722803383716721393696),(1110,4722803383716452892704),(1111,8855473062466563088465),(1112,8855148803293056737310),(1113,1026942224767189127),(1114,38689869460746878073749542),(1115,127007486197902),(1116,4464634545523806421080),(1117,9150675063626660593871),(1118,13960339591),(1119,8634085135073625366571),(1120,8412670175645416308881),(1121,68916594069877852527411339),(1122,1080949679992873053),(1124,157783073046542),(1125,13288808583),(1126,1288061931168718862),(1127,1364694044877668374),(1128,1360145915297783822),(1129,91280762353413126405472270),(1130,100615985512590),(1132,14027399318),(1133,11179150264627227738126),(1134,10551974489564368805902),(1135,837771247731761298),(1136,16175079631),(1137,10671571097),(1138,10671562894),(1139,12550660243),(1140,113811198828698),(1141,9297875165764312416302),(1142,103914453311518),(1143,576519581544865806),(1144,16175079625),(1146,3449143),(1147,2842939),(1148,3416379),(1149,2580767),(1150,138548264124550),(1151,1008886590141939808),(1152,6862904954082770862138),(1153,1135011022429913244),(1154,1135009373028253852),(1155,1139536065151492290),(1156,127007553347786),(1157,716158662482206859),(1158,3481903),(1159,67705712620638843091812430),(1160,7158124910807975280774),(1162,824246153252077704),(1163,238047421841422),(1164,3514655),(1165,113810125045899),(1166,113812004135051),(1167,1040456870933225647),(1168,14315123807345938333762),(1169,102816418201768),(1170,139100771524753),(1171,87421510426771),(1172,139104933011640),(1173,824241204979908742),(1174,1597590),(1175,716155913770188824),(1176,3416411),(1177,127007553347726),(1178,114363102470286),(1179,2040037),(1180,16912351278),(1181,139104933011688),(1183,1117015863494451230),(1184,16711983288),(1185,1117015865105063990),(1186,123707340300424),(1187,121508719665298),(1189,113261375897646),(1190,121508384153736),(1191,13208413754460270542886),(1192,8633913992245169840270),(1193,8633787858466026315806),(1194,8634085096041432768608),(1195,116560246309013),(1196,1008892084880662555),(1197,1117019166458519654),(1198,28411490926041094410125326),(1199,14295416979),(1200,4722789838828884639758),(1201,138554573168849),(1202,1080987070167130256),(1203,1116994424628682904),(1205,11585037195888675905567),(1206,8117274542246028501131),(1207,127008761307302),(1208,1058459725174284427),(1209,29922832695026112912244742),(1210,113643749955256794804297784),(1211,6862832853051513225232),(1212,87421510336535),(1213,3416435),(1214,11142315338119445266446),(1215,8264789916147932979215),(1216,9150639005139001606187),(1217,14094090311),(1218,8892357580805304344770),(1219,13208332681418425950255),(1220,113810125013127),(1221,8264857500385557954656),(1222,13577380161131920498705),(1223,8264979077780931534899),(1224,13651108582383788974135),(1225,113812541137055),(1226,115462009725075),(1227,896339316432720334320329678878),(1228,990879339733221515),(1229,38689574254271261716135983),(1230,1612398074918617126),(1231,127007620407335),(1232,8523413689381267292294),(1233,132506252443855),(1234,87421711663243),(1235,13893181590),(1236,16308920470),(1237,936862535503962271),(1238,132505044336841),(1239,73148535320217264954949770),(1240,1368199),(1241,74962293209726508034818248),(1243,101167352160422),(1244,1026942225236975816),(1245,13892837511),(1246,116009148268691),(1247,10671538323),(1248,16711614569),(1249,113812742332555),(1250,1085491219147604166),(1251,195),(1252,1035929630799093894),(1253,15369617503),(1254,131953543463056),(1255,102266796662930),(1256,16616688732438838669006218255830958086),(1257,779209057533853835),(1258,136353267253343),(1259,15101239446),(1260,927821796849270879),(1261,1116996073896181912),(1262,1008885483583037465),(1263,1843293),(1264,87421510361227),(1265,113261912252470),(1266,113259898986520),(1267,1843405),(1268,136905573728361),(1269,87421577486478),(1270,10671513742),(1271,1507501),(1272,932353984919879819),(1273,113810125013131),(1274,559611466383555490753245397094),(1275,6715398548333900587023),(1277,828762948898119827),(1278,576512435524616218),(1279,544757393989323757898312097932),(1280,127007620407462),(1281,10403102867),(1282,1288061931168718870),(1283,86441664356061815668711446),(1284,5756068777307792465944),(1285,127007687565462),(1286,599232499111764944048062873734),(1287,4908912639373555927299068930474130),(1288,114363102093451),(1290,900821639964467334),(1291,4722789838828884672534),(1292,13577312604388730871887),(1293,4722803383716452499485),(1294,1612398074985767010),(1295,871548477747684348346489184288),(1296,66800715464475091397607563),(1297,126455515504774),(1298,16980050077),(1299,8929151935873978343439),(1300,12550865053),(1301,6789090952341408063623),(1302,4722789854223926706202),(1303,4722789853673566847002),(1304,932356186828890247),(1305,115462614106247),(1306,10671472663),(1307,1950088878576943126),(1308,1035943376842195138),(1309,8486331036855090659496),(1310,16711647415),(1311,2089335797133173826439968242941962),(1312,289712427268365160154757873716),(1313,13208413754460270772294),(1314,15369437304),(1315,127006881923177),(1316,100617260703910),(1317,13097638680886774136866),(1318,76171514204273961842016477),(1319,16308879406),(1320,5111783787408652626005323712725159),(1321,1558296053571608607),(1322,4722789871817119457311),(1323,4722803383716721328160),(1324,15503868111),(1325,1121528814205984976),(1326,10671538315),(1327,38689094571355955815170065),(1328,113810125045905),(1329,38689094571355955815202833),(1330,576512432504389670),(1331,16712106167),(1332,14295441555),(1333,15101239453),(1334,10551803339583986515985),(1335,101167352135839),(1336,16308953235),(1337,837755303000883335),(1338,11437499272096421175334),(1339,101167352135849),(1340,131957033582792),(1341,1540153),(1342,15369625702),(1343,4722911480553876996176),(1344,8929264565456276480169),(1345,103366643777689),(1346,1657454963591094352),(1348,127558852821199),(1349,15503843478),(1350,1666466560019808338),(1351,499769),(1352,87421241925767),(1353,1080965077316993168),(1354,1507389),(1356,1228883),(1358,10671595667),(1359,8929260076152112210094),(1360,12617965721),(1361,66498742345067553988214924),(1362,127558852665510),(1363,680007),(1364,13060772240176380764199),(1365,1360130521329614865),(1366,827042477460491789297842208840),(1367,16242237641),(1368,13288857753),(1369,16308682899),(1370,14094164121),(1371,9335079443521531822237),(1372,1666456664415027250),(1373,111611101692043),(1374,1049439879589732502),(1375,599232499111764944048062873743),(1376,127008760782983),(1377,127558852821161),(1378,16242041033),(1379,554645197788273402609268301841),(1381,7674768884196946591880),(1382,1228871),(1383,1630361895557636173),(1384,15503376519),(1385,8412670172896100368519),(1386,8929305058264664907793),(1387,8855450582408893153424),(1388,8892357587952868163778),(1389,133055135752393),(1390,16242057417),(1391,16242188489),(1392,76171219020334487710736585),(1393,679959),(1394,1008919573410086987),(1395,15503450247),(1396,10671570959),(1397,8560329705972183711912),(1399,8929264565456209174663),(1400,15503794326),(1403,1135044011537342665),(1404,136903493353653),(1406,16711647385),(1407,16712007833),(1408,936862535503929483),(1410,8486511180284925698087),(1411,9298280542513038762185),(1412,4722888963654916227154),(1413,10671562835),(1414,1612416766616059942),(1415,1121528813870399654),(1416,16712081577),(1417,8412728729037641891997),(1419,113812742193227),(1420,15503843475),(1421,1121528814205796553),(1422,927828394320977935),(1423,13577380161131920351249),(1424,38689094571364202219560982),(1425,4722830405312002252814),(1426,102815008792726),(1428,8855274911783164182555),(1429,1135030262004154401),(1430,133052651946000),(1431,8634112112688173015079),(1432,1035953270701809766),(1433,8412589094907325833362),(1434,837768498281513018),(1435,96217938993287),(1436,91282533493058972573622286),(1437,56826413423925238221193362),(1438,133055739748507),(1439,810742502202261534),(1440,100616455315603),(1441,127008760971335),(1442,1080977169931051089),(1443,138548934877277),(1444,8264857502583775559738),(1445,54408008319311827923263546),(1446,12282224782),(1447,9150287705671201398812),(1448,1008908581582118970),(1449,91819892392071),(1450,827014676003959744622267645966),(1451,102266325909520),(1452,788217355763310608),(1453,824246152782233734),(1454,8412665669296540106899),(1455,824246152782291087),(1457,138553566331036),(1458,6936818046562083356826),(1459,56826413423925238221193367),(1460,8486321992267675230262),(1461,828755250840281223),(1462,11745353863),(1463,12550865077),(1464,828755250437603476),(1465,138553297805468),(1466,138553498763357),(1467,138553566240924),(1468,1044962120163614886),(1469,905307647808536721),(1470,16712097973),(1471,1896078671618916402),(1472,16980582581),(1473,12765628835850359529498),(1474,86441775194167089364721681),(1475,8929260076152112398536),(1478,138555109933185),(1479,136901480038566),(1480,1117024664621293736),(1481,5829855740962542395422),(1482,101167352037535),(1483,1080981022584717456),(1484,138554169221195),(1485,136901681406102),(1486,1049465171109068994),(1487,8929061902373466046630),(1488,626471413208890032881357258924),(1489,941344690761965702),(1490,13490110601),(1491,101167352062105),(1492,851272699154243614),(1493,132503232036894),(1494,8892344068353730928655),(1495,1121498023584841758),(1498,136901748301977),(1499,6789158515682003042448),(1500,132503366434870),(1501,8855364996965891448886),(1502,100067638911030),(1503,828761847775830152),(1504,7158165463545855164550),(1505,87421443252359),(1506,16712007861),(1507,6715331001493094588470),(1508,13208386729564038815782),(1509,102265051635847),(1510,1135020365459497041),(1511,851281496925184150),(1512,932347937874485393),(1513,599232499111751435999570624679),(1514,1035941177415876742),(1515,101167351849095),(1516,100615985537171),(1518,9150666051479267508390),(1519,98416962224275),(1520,1135043460975173737),(1522,1121530463808970936),(1523,8265069165717538734161),(1524,96217938968721),(1525,7637740263321761865758),(1526,9187523484988258820246),(1527,16980050101),(1528,125356406595726),(1529,87421711687819),(1530,1116991675178483832),(1531,13087727775),(1532,16309338339),(1533,96217938968715),(1534,1630361895557521450),(1535,824254949747802251),(1537,12617965749),(1538,101167352135833),(1540,124806650757288),(1541,74962256293718160435437736),(1542,8412557571359201657000),(1544,8412526040113757872262),(1545,1135041812513841332),(1546,8929151952371149840465),(1547,5111783788315420822729689170419912),(1550,842270998262947987),(1551,101167352135827),(1552,16711606441),(1553,69823878640316744065187990),(1554,86869069873182),(1555,16711999657),(1556,123707407540377),(1557,11437499272096421175318),(1558,1704031),(1559,68917073748272514088501272),(1560,121506236194840),(1561,810742502202212376),(1562,1053941280395296874),(1563,4722789853672358797326),(1564,38689094571370799289327633),(1565,1026919682631098536),(1566,927840490828922958),(1567,8486430115490425069607),(1568,75264524642109965081100456),(1569,1950117466483318798),(1570,8633913996085943459883),(1571,2176927492972105424910),(1572,66498447197157976588845200),(1573,8412526040113757683728),(1574,8264843986837359870045),(1575,1008905284121591904),(1576,86871888060443),(1577,13825720415),(1578,702645114417979425),(1579,837755296490446875),(1580,1026944423119003793),(1581,616567590700032066023480500418),(1582,12147990681),(1583,1906742115405528331646885341380630),(1584,1026944424327266449),(1585,117570471175457090184601610),(1586,95118293155988),(1587,103915996782742),(1588,12765583799853414572061),(1589,4722803383715915628573),(1590,896375582583995310105178890287),(1591,2028404386284037923464322595741730),(1592,16711647413),(1593,549957784193497929607120731413282958934050),(1594,122406174417886809864421391),(1595,16712106137),(1597,11585037196439035723823),(1598,5111783787408652626005323712716967),(1600,10551893426971173191711),(1601,9335079445721159057553),(1602,1139536065151385745),(1605,932341341542989959),(1606,1049431081818857606),(1607,136905372786872),(1608,86441664446142054620454934),(1609,139104932503705),(1611,1080949679992332315),(1612,4722789853672358797334),(1614,1932061834408599566),(1615,15571148995),(1616,4722803383715714301978),(1617,138550947602459),(1618,837769589873172507),(1619,139104932765880),(1620,8117526745474831425676),(1621,6789217056979600720008),(1622,1040455771824242862),(1623,8264983604474263158880),(1624,38689869402176441069002778),(1625,995412625906122888),(1626,8412526040113757782044),(1627,1080962878159519856),(1628,14942159969718018203654),(1629,1121529913448792245),(1630,12765628835849688047627),(1631,125356406562984),(1632,108203104088588605979025455),(1633,8634004026296579121167),(1634,916185041101089603358413897755),(1635,128650914431082),(1636,702640713216827423),(1637,1139547057851531384),(1638,6862837367096501084191),(1639,138554572284001),(1640,8855491099955487432747),(1641,16980025497),(1642,7600896314764337471503),(1643,86441775194167088290963478),(1645,10552375365456609140750),(1646,8264843959342521901073),(1648,6641584554842230366239),(1650,702645111263338527),(1651,711654513232846881),(1653,38689795628729638756933664),(1654,9150422813660022513722),(1655,5030547658946294225975398674169888),(1656,810742502202146832),(1657,54408008319310178454085665),(1658,6862837345655286128655),(1660,1135043455740551257),(1662,58491143595836943402431902241421770784),(1663,98967321976944),(1664,58491062446391488167112047417361137696),(1665,5030631855189759344536765025976352),(1666,711652310518079505),(1667,711652313672720417),(1668,7600761203479598972961),(1669,8855139800492855271457),(1670,8929075414271926919334),(1671,56826155056903920744022156),(1672,113261308289105),(1673,6789212565475876470904),(1674,8929075406574271570034),(1677,138550546071697),(1679,1080965076914143279)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574694,get4 s2574694 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574694 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x61c03888cd16a1 0xf6407080d70826 0x2c2b482650dde 0x140c50780e7000a) (w 0x4be25185e10bf2 0x1eb440e84550ec9 0x332c07385f309f2 0x11a4097835506a6)) (q (w 0x1bac20c80e901f2 0x229445688a91232 0x99c0d884cf0e02 0xc3c185830505fa) (w 0x123c1f040e7828a 0xc3c0738489091a 0x1a341d883c7028a 0x6c409384cf04ce))) (q (q (w 0x1a42f1843100d2 0x2ea2073c79300d3 0x2cfa074c35f0512 0x286c3a7412f8506) (w 0x177c1d14145944a 0x87a0c3c30f01ce 0x99c18781870bbe 0x177c073418781ce)) (q (w 0x9965128ce6843f 0xe8e68282830e11 0x61c3c8848f0289 0x49c132806901ce) (w 0x14b43c6414581ce 0x19fc2fc81d50ace 0x22a41d784a307c6 0x1e143b9877d09ba)))) (q (q (q (w 0xe8c12787010d5e 0x2cfc2d285a906a6 0xc2c4ba87530b9a 0x1bac0a282fd060a) (w 0x49c10f878f114a 0x61c3c8848f01ce 0x109c2d5406980d2 0x22a445c86eb084a)) (q (w 0x51629188a50f7e 0x1a603485e301cd 0x39e00881c9171d 0x340f480b3000e) (w 0x1d320c3cc5d06a2 0x3174625421f80d2 0x9960d98cc90e36 0xa421d1cc5d0f8d))) (q (q (w 0xb6c51e43af84c2 0xf1e16d8a668763 0x28f40c3825d06b6 0x29920c3c21f1282) (w 0x4545db43e1846a 0x10c662e8b9f07c7 0x2a0421882830745 0x11bc4ab43a38bca)) (q (w 0x454602847f027a 0xe8e10f83a30863 0x45417c820507c5 0xb7431d43e38e9a) (w 0xa2461a8b35046a 0xa0c62e835f067a 0x1a41f1821f0862 0x29445cf43a38746))))) (q (q (q (q (w 0x148c4c643e39282 0xc40728a0c890b 0x3014241847f05f2 0x2f4c5cf4491822a) (w 0xaac3e344dd9476 0x1b2a27cc2671476 0xe8c1338a3b0556 0x121624287268a2b)) (q (w 0x229436c85151106 0xe8c43a81871112 0x13e20c3c21f174e 0x61c144835f04ba) (w 0x99c24841878746 0x61e0c3821f0746 0x1d321d1cc5d1755 0x61e0348187061a))) (q (q (w 0x30cc1418b850e09 0x246451283050616 0x1a439587350e02 0x61c1aa8aa1030e) (w 0x177c22a87488923 0x1cdc396873f030e 0x1244394872b19ca 0xa2465a406980d2)) (q (w 0x11561868430830f 0x51a034c49100d2 0x51e1af8353069e 0x10c2248c0790fb1) (w 0x87c218c30d1452 0x89428c421f80d2 0x9b228ac20509f3 0x1d9465a452f91b6)))) (q (q (q (w 0xd141a381868a9f 0x61e514876506be 0x1a603485e3043d 0x1a409089a905ed) (w 0x2f5c0b888d4843f 0xaec53745678006 0x2f022b4cbd90daa 0x33ba2bac36b07ae)) (q (w 0x2dd462a81211516 0x1a410f82ed0ad2 0x4840d04569899e 0x1b5414584dc8b37) (w 0x83c4fd85668b57 0xa2c09082f909ba 0x87c03482670b56 0x167c28a421f8ad2))) (q (q (w 0x159e0af891a8a2b 0x1a4549821b1729 0x7a210fc267043e 0x23c55d45698512) (w 0x16ae5af8b4c8b3f 0x22a468586f71a11 0x1a408b85aa8b6f 0x2f5c495421f843e)) (q (w 0x69402b82b30c57 0x2452159c10f0342 0xb3c1ba8a81007e 0x2f5c5e08abf0576) (w 0x69402b811705ee 0xace159810f0342 0x69402b81171255 0x43c1598bc30342)))))) (q (q (q (q (q (w 0x87e0348267043e 0xace0348bd916b5 0x1c32167c15f0b35 0xb3c159811d823a) (w 0x1a7449542b380d2 0x29cc167c057015e 0x4840d081a500ae 0x166e159806904ce)) (q (w 0x19fe002820f1681 0x694346c05702e1 0x1a7633f81210342 0x1a413382b30b36) (w 0x68210fc21f0616 0x2f6409089af02be 0x68416781a48567 0x1b16577859b8242))) (q (q (w 0x48433f8abf0349 0x1ca65ec85aa8def 0x87c09089bf0b55 0x289c391421f80d2) (w 0xbec19b81a68e6f 0x2f217dc20b1582 0x2a45f540bd8042 0x1eb6088892e866f)) (q (w 0x33fa3d7c1c10f5d 0xdfc57047b58512 0x1f0642c8b308f7f 0x31a2201c4c90805) (w 0x131c66b44c38986 0x20762658cbc898f 0x30a2184c30917d9 0x131450f482d8636)))) (q (q (q (w 0x22361bf8b06898b 0x1912447c2d3179d 0x13ec2b046458386 0x15860e28c6e89f7) (w 0x27423d1c1ab0f45 0x133459048a3838a 0x231e4a08c7c9157 0x1312266c4cd14c5)) (q (w 0x13245c144c58c02 0x235e2648c3891ab 0x68417d81691255 0x101217dc12111ce) (w 0x1c2c0d248db8842 0x48410f88e70342 0x12a4383421f80d2 0x1c440dd87348e17))) (q (q (w 0x50c57488d091e7 0x245612c824a9227 0x11fa48dc30517dd 0xc2c08b492f967a) (w 0x4840d286f7157e 0x1bdc50189ae8def 0x6840d280570bc6 0x45c315493d8242)) (q (w 0x4840d081a500ae 0x24f62ef893c8c57 0x87e1338069043e 0x1c5a4a4c55f03a9) (w 0x23fa4abc079051e 0xc145b7496997e6 0xa2c1428c4f12eb 0x26a65408a92931b))))) (q (q (q (q (w 0x43c4a280bb0349 0x26be0a687708177 0x69401080bb007d 0xa2c08788f1128a) (w 0x43e02b80ae8177 0x1d4a4a2c2af1839 0x6bc38349b597c2 0x1e40d587a08e0f)) (q (w 0x27463c987270ee2 0x1caa4fcc1570cc9 0x6a43b849fb9412 0x6a43b54a098f26) (w 0xd145fa4a0d8f1a 0xd346274a13868e 0x287e0d48a069437 0x1c1e4fd81a90e0d))) (q (q (w 0x3e448c81ab140d 0xd3463387010ec2 0x263438b8c4f100a 0x974147828b0f06) (w 0x39a503c30d06be 0x7a46898007001a 0x25042e183451842 0x1652073c25d061e)) (q (w 0xd6c5cf80070022 0x69408781a0944f 0x28a60a68766821f 0x13fc604891f1805) (w 0x247e13d827d1816 0x1f2438b8cdd0f05 0x13945d1814094a3 0x29be140804294c7)))) (q (q (q (w 0x2a1e39284910f21 0x1ed43c684910e41 0x2a5e40f857c8923 0x28343a34a9b8a46) (w 0x2a6c2484a0d9536 0xd7c1a28875141a 0x2a1a248c8a50db2 0x1dbc3c882890352)) (q (w 0xd7c248874b1426 0x124610f88550c56 0x7644f388b309c1 0xa440b481e516ee) (w 0x4845fb85ab0342 0x10ec4e8467f8cfe 0x2d8c1bc846b1472 0x1c0448c84e116ee))) (q (q (w 0xc2c10f88550cfe 0x21ac1c344918922 0x12b456e855d06d2 0x19fe4f384e509c2) (w 0x1f8c10f849110aa 0x143400f83608923 0x1d82506ca43003f 0x179c2484a138352)) (q (w 0xabc1538b328923 0x13a428681eb05ea 0x220c43e887517c2 0x1afc443886b1066) (w 0x1f1a157c4910dfa 0xc2c182849104f6 0x10c42f485e7055e 0x2e7c10d84dc855f))))))) (q (q (q (q (q (q (w 0x124613386348863 0x143a31ac2af0bd5 0x7ac17980e51306 0xaee1668b9f0576) (w 0x205438a8a9505b9 0x29b43c94a878c76 0xbdc3a680f90242 0x9fc15583070e4e)) (q (w 0x18ec31b88150922 0x18d41578a870086 0xb7611a82dc860f 0x15f420c84e510a9) (w 0x229436c85230c6b 0x1244021821f10ea 0x1e32543c307060a 0x23440388079169a))) (q (q (w 0xa0c390827b0086 0x203c65b863b0caa 0xc141858a8710ee 0xc1e44482af060e) (w 0x287a543c44909c9 0x301417b874d01f2 0x18ac1af87930576 0x18ec37e86370d7e)) (q (w 0x179440a88750ee2 0xc1c157888317c2 0x18d667c86348577 0x2f8445289b50db2) (w 0xaec18682fd1106 0x7fe0ef81fe8577 0x1f1a4dac2831669 0xd441a6843104fa)))) (q (q (q (w 0x18d42e74a1f86be 0x1bac50f82fd061a 0x220c5f088a50db2 0xc1c2f282bb055e) (w 0x7ac5ee42af9112 0x13d431d865504de 0x52426642bb963a 0x18d61858a80860f)) (q (w 0x2a1a50fc21f10a9 0x146c1cb8a8193ce 0xa245498205044a 0x22ec0218a1f0f8e) (w 0xabc2f4834509ea 0x1e2a54ac35f04ba 0x1f621f0c77b07c2 0x1d6439a8cd50352))) (q (q (w 0xb74661826e9537 0xf8454d863b0caa 0xb7602184f51176 0x22ec2ba859901e9) (w 0xf86044884481eb 0x1e4c31d865504de 0x301460f82dd01ea 0x7ac10582cd111e)) (q (w 0x26a40218d0d06b6 0xd7c19e825d152a 0xb3a07ac2af0c56 0x6840d285ab15a2) (w 0x1122105c12111ce 0xb3e4f384e511b2 0xb7642287a30e4d 0x3d4021830b0575))))) (q (q (q (q (w 0x17a427a88bb0416 0xc2c1828d1b055e 0x275c22042bb81ea 0x280c5af4575925a) (w 0x4840d081a50b36 0x166615782bb15de 0xe6c28e82f10905 0x1c1c61b88148b37)) (q (w 0x6a40448c36911f 0x1dc4422874d13af 0x2ddc2a3859b102a 0x87c2cc88550f26) (w 0xc3418582bb0086 0x317a07ac2af01ea 0x1c543c988450292 0x215421d88150ee2))) (q (q (w 0xaac4e682f701f2 0xd7c19e825d06b6 0x10c10f85e50c56 0xd6e02b8a728577) (w 0x15c1ad8a711255 0xd6e09081a1034a 0xe6c28e82f105bd 0x1dc416e879285e3)) (q (w 0xbc468d888310fa 0xd6c42a8b770a8e 0x87c15d83050616 0x3d42f285e70086) (w 0x3d6157891f055e 0x1d3439381af0999 0x25146878143108a 0xa443c9825f04b2)))) (q (q (q (w 0x82c18583051542 0x313a105c34906be 0x87c10582830cfe 0xd7c182830b0086) (w 0x179c1a484f51176 0x82e07a82af0bd2 0x2c7443e857f1029 0x3d415984f51176)) (q (w 0x966157820b0086 0x155c2078b910b35 0x235a15dc39b1176 0x21143a68727035e) (w 0x96415d88150f26 0xacc31a89a9061a 0x96610582af01ea 0xaee5d48c03167d))) (q (q (w 0x20e431d8089122d 0x302451381eb1176 0x18d41af834d1a1a 0xc143e342dd8506) (w 0xa0c15d82dd099b 0xabc31a82b304b2 0x966105804301ea 0x6840af8ad11255)) (q (w 0x311a159c12117b2 0x1c543a68727035e 0x145452442dd902a 0x1ee228aca93040a) (w 0xbc42a38b9106f6 0x27e461a42f18bca 0xb722abc33d06a2 0xbc43c98b1d061a)))))) (q (q (q (q (q (w 0x179415985150616 0xbd216ec043055e 0x46c1a685950166 0xbc416f835f0246) (w 0xa0c144850714fa 0x30f4044855685bf 0xa0c1af834d166a 0xa0c15d82df099a)) (q (w 0x179415982dd0512 0xabc105804304b2 0x247c15740f581ea 0x287c3f140f581ea) (w 0x9661a287c68417 0xa14157c4cd06be 0x65a159c0f50516 0x20140a481a912ae))) (q (q (w 0xb7618286d48577 0xaec3b08285189e 0x1c0450389190e7a 0x3d4145821f0f06) (w 0x1e414787268577 0x1d340a48a09032e 0x24643c988150ee2 0x1bdc22a80f50e02)) (q (w 0x13720cbc2b30086 0x2a7a16fc35f069a 0x23c42708a39095a 0x10c37b82bb11c2) (w 0xacc16f830503d2 0x3d41458197050a 0x2eb44998b1c832f 0x1f3c17a42b380e2)))) (q (q (q (w 0xa143ec8787181a 0xbea15dc63b0caa 0x1b1216fc5e909ea 0x153a16fc2df051e) (w 0x24641828b3f0f42 0xaca15dc7010576 0x30cc0d482bb051e 0x2cfc10f898d08aa)) (q (w 0xa2c14289750a9e 0x1154159888e8577 0x82c14782bb0f26 0x65e07a819705be) (w 0xaee14282dd0f8d 0x10c07a828b032e 0x1c4403c87a0832f 0x24644e842df8eb2))) (q (q (w 0x1a74021828f0e02 0x65c07a85e70516 0x18ec090819e85e3 0x23445d684e4833f) (w 0x67c31d865501ea 0xb7459a8c4f186a 0x87c14582f1050a 0x65c2f285e70086)) (q (w 0x234443e42f181ea 0x20544668633121a 0x24ac6048ac085f7 0xd6c0ae8057050a) (w 0x18ac0d081a5060a 0xbea1adc28b0242 0xa3c15987930e0e 0x10c2f2820b08aa))))) (q (q (q (q (w 0x179c145835b0576 0x65e07a819705e2 0x65a0ffc30b03fd 0x178c07ac0f50502) (w 0x2344141897e832f 0x2014627884d0f06 0x12742c585ca8417 0x2cfc0ab852312d6)) (q (w 0x30d43488bf50be6 0x105a159cb35196e 0xda4007836b0156 0x1e2a055c9070012) (w 0x233416f42bb91a6 0x2ac58e82bb0e0e 0x12cc15981e50506 0x227c10584e10946))) (q (q (w 0x246435286550c36 0xc2c380863b0dfa 0x1bdc21882fd061a 0x10c10f80f51236) (w 0x2ae07a85e1032e 0x30f459f89d70a9d 0x29dc51d42b39866 0x3d42ef80aa8577)) (q (w 0x1d3c0da87088157 0x283216fc70713f6 0x148c37684e90b4e 0x177c34885f3186a) (w 0x171c20f8427084a 0x229427e889f0d7e 0x32dc29188b90dfa 0x9f43d5869117ea)))) (q (q (q (w 0x1784133891b04f6 0x253a178c0f50156 0x120c17c838903d6 0x235217dc115061a) (w 0x534254844d0d3e 0x22d42ef887e86b7 0x120c17c838903d6 0x21dc44d8115061a)) (q (w 0x1afc17d411590de 0x2fd42478c330dfa 0x9ec13e87ab0d22 0x99c17881151236) (w 0x45607a80ab0bc2 0x138408d84ab08bd 0x290c1c4848308f6 0x1afc61a85f309d2))) (q (q (w 0x53446a42f18dfa 0x2fd42ef82f085f7 0x246c13d827d0d22 0x45407a80ab0bc2) (w 0x246c13d8cb6822b 0x2ac08a85df03fe 0x313a055c19701ea 0x3d4145891b050a)) (q (w 0x456021821f0156 0x154c1e488e11879 0x8d434885f309d2 0x1b342ef85e1186a) (w 0x246c1428b350df6 0x3d402181150516 0x2ac14080ab032e 0x18ec32a820a8157)))))))) (q (q (q (q (q (q (q (w 0x177c10f891b0c6a 0x17842f18043127a 0x200a08ac0f50156 0x1dec3ac87110f46) (w 0x15fa0cbc80f101a 0x1c7a105c043163a 0x20f43c58769060e 0x2d2c0cf8c3485e3)) (q (w 0x1b140d085ab0506 0x1784021891b0242 0x67e055863501ea 0x138414184b3032d) (w 0x12cc2704197966a 0xb7c10582f0860f 0xc1c22a82b30506 0x18d445d819f032e))) (q (q (w 0x10c48d811509ea 0x3d405585e10bc6 0x65e1e4865c822b 0x45607a85df0229) (w 0x178c27a81ff1815 0x2ac2f081150bbe 0x7a4445411581ea 0x87c48d8285189e)) (q (w 0x14cc280828b0086 0x2ac08a80f501a2 0x12fa055c1150502 0x27245a041158366) (w 0x258c2094117822e 0x91c1eb80a109e6 0x7fe20f8402833f 0x1b1a105c9931221)))) (q (q (q (w 0x31a10fc16702c2 0x1a3c201403b8076 0xace5f986d6818f 0xbc622f837d17a9) (w 0x11fa218c0611601 0xfb44d942f185e2 0x1eec207837b0706 0x11561d3850e87db)) (q (w 0x2b4a266c4210e21 0x2433a848308b2 0x1456265879289bb 0x48e62981230a49) (w 0x20ea299c4cb0f0d 0x47409145578992 0x48e264883e823b 0x1a0a105c0a90415))) (q (q (w 0x5bc20744cb8996 0x165602d84148aff 0x160c22c84790afd 0x11e400785950aff) (w 0x3c2c1845902de 0x166e15585b48b33 0x24122d3c5b10c29 0x12b423885a305de)) (q (w 0x30b40b7859b09c2 0x177c2f284f10b32 0x132c00785330bce 0x160c08d812118a6) (w 0x116423f4599823a 0x158a2d5c16f0b37 0x16841c386ef07a6 0x132c23f892d08b2))))) (q (q (q (q (w 0x47429985ab14e2 0x160c2cc89a7125a 0x29c44f9892a8ac7 0x158e2cc811d0ac6) (w 0x24ac2d08bfb0ddd 0x158c629847f08ba 0x11fa2b1c11d0b32 0x16664d3801316ba)) (q (w 0x103a2d0c4e10b05 0x132a2dac36906d6 0x1452265c00f0026 0x2b1429985a1095e) (w 0x132c2c1856318a6 0x223422445c7823a 0x69405481168b97 0x48408e892b023a))) (q (q (w 0x171c09089f30b8e 0x11fc4de82f0822f 0x158c2e381170242 0x140c2c34117823a) (w 0x132440145638a02 0x18ce26488448b8f 0x2c643ed81cf12dd 0x16e02d86358736)) (q (w 0x276233fc4c90fa1 0x6840d280e300ae 0x160c21c8c528d1f 0x1acc241469d985a) (w 0x314c34e81170736 0x1f0c0b7469d8a2a 0x141c08e8a7d0996 0x160c6168c53022e)))) (q (q (q (w 0x474347469d8d3a 0x1a74090847f0d3a 0x1a7408b81211516 0x3e417e8c2a822f) (w 0x132e00484ca823b 0x2400981251259 0x24241f587b88d1f 0x160c483851487d7)) (q (w 0x132e265853318a6 0x185228acc170c29 0x14ce235847114b2 0x276234ec43302de) (w 0x1a7e004800f0026 0x20f2359c11f1521 0x4445f444c98992 0x1bbe08c8ab28d8b))) (q (q (w 0x4642cc46f78996 0x4344c445998996 0x7240eb8bdc8e0f 0x132c08f84dc8e13) (w 0x168a26ec37f06f6 0x16c422c85d711be 0x1d3e4dd84ca8b63 0x1ee662085311585)) (q (w 0x160c34f84af0c65 0x267c449469f9396 0x48c2a582350aae 0x236407c85830886) (w 0x45c4f18303185a 0x177c4d28b768247 0x2794091867f013a 0x1bdc55885c713b2)))))) (q (q (q (q (q (w 0x2b741da84dd0bce 0x160c26484cb0d3e 0x11ea091c9d5185a 0xeec1da85d30b2e) (w 0x48c34f8add0887 0x28e2091c5a1185a 0x15fa264c82108b2 0x18d453e89f31372)) (q (w 0x10cc265850714b2 0x30b42c1874f138e 0x11ac23885a289bb 0x13042b387b08a97) (w 0x13c42f389cf0a96 0x132c08b86f709ba 0x1d3c4e38433085a 0x13760918c2d0b06))) (q (q (w 0xd7c0ed81d70641 0x68c2f5833502d2 0x1664235847b081a 0x49c26e886b02de) (w 0x271c21684cb022e 0x48c61685830e9e 0x120c20681a4822f 0x132c08b8c310222)) (q (w 0x290a08bc123185a 0x157427483890d76 0x217c29185df10c6 0x12ac4338a7d10ba) (w 0x10642fd8117120e 0x271c61685830872 0x138208bc5a10246 0x24dc29941278af2)))) (q (q (q (w 0x24dc0b785a1066b 0x30b421c8433138e 0x45e2c181170246 0x1c32091c2430cad) (w 0xed423d44dd823e 0x155e08681a48a67 0x13ca2bfc5e5022d 0x68c0b8805d12c6)) (q (w 0x296423d840d0816 0x5bc2bc859908d6 0x10e421681170996 0x160c31989c70866) (w 0x36c3d8440b985a 0x10340d181a5134a 0x102c1c28b630aba 0x10cc21684cb0e9e))) (q (q (w 0x271c2bf8c2d0b06 0x102e2c184e10c66 0x103608f80a5034d 0x102e20585e9022d) (w 0x45e20585e1022d 0x2d8c0b8811912bd 0x10b608b88a48817 0x211438a807d032d)) (q (w 0x65e08b887d0e4e 0x2352265c419088e 0x13ce401880d018e 0x45c14084cb0085) (w 0x15fe2ff88828997 0x160e43e88d51089 0x22242bf86fb1262 0x17942ef84a30996))))) (q (q (q (q (w 0x45c27281430bce 0x144c09085b08997 0x174c005847f08f6 0x102c23584c90b4e) (w 0x110c2bc83870bde 0x13941f884cb126e 0x23f2205c5e70bbe 0x684221c119023e)) (q (w 0x2352265c40b0bbe 0x65c52745138e06 0x177c272863f0832 0x132c4f085e70bca) (w 0x9c241440b8816 0x31c2c144cb8056 0x128c43e8845135e 0xe2427284190bca))) (q (q (w 0x177c5b1846b08f6 0x1d640a584f2818f 0x11ec1c480c70ef6 0x13945b1841908d6) (w 0x179c2f285df0946 0x23c42bc40c78816 0x165e08b8c9889e7 0x166608b81570939)) (q (w 0x1104202807b0e4d 0x1a8c34984e50832 0x21141e48157093e 0x128c435879310fa) (w 0x31c25685e50bbe 0x177c40a81170816 0x65c49c40c78bce 0x102e42a8573179a)))) (q (q (q (w 0x2fcc26e86ef11f9 0x12f42f385e50816 0x1e0a205c5df018e 0x213439e8ae50716) (w 0x45c380438b8fda 0x45c677838a8b43 0x30d411a8c468717 0xe2a2d3c28b1756)) (q (w 0x31741af8317171a 0x2c7414285a7069a 0x1e0a1c5c2811296 0x16c6683873d13ba) (w 0x2eac2e3c265189d 0x17be14585b118ba 0x17bc2d382dd0715 0xa14140894b163a))) (q (q (w 0x31c20584bd0946 0xe2e14785e50bbe 0x23aa205c34d18e1 0x23f45f989a5032e) (w 0x17942ef86ef09ba 0x29543c941978bce 0x333c1e4841f032e 0x215443e88451106)) (q (w 0x12f42f284a30716 0x205408b85df018e 0x2aa063c5e70bbe 0x271c06340ab822e) (w 0xdec1be84b8818f 0x45c0fa8650832f 0x20d4289884c86f7 0x1114272438b822e))))))) (q (q (q (q (q (q (w 0x12f606e86f4888b 0x185a289c9370c29 0x15fc44445a7863a 0x17be08b8a568aff) (w 0x1a422fdc07d0029 0x185620582890506 0x1e0a30bc2cb06bd 0xe6446546339902)) (q (w 0x7842808aea8ca3 0x3ac0fc467f89fe 0x1e0420f878c83f3 0x1a8e47d832e8d3f) (w 0x1aee42185ff107d 0x1bd643d85ff10ed 0x210a37bc07111c9 0x2fd2380c8350c02))) (q (q (w 0x1e32381cc4f0c02 0x52386c7910bfe 0x1804426474f8356 0xc8c02182351302) (w 0x17fc43747c3822e 0x108c39247cf90e6 0xa242a747d18bfe 0x16c23ecccd304f6)) (q (w 0x314419547e384fe 0x21ce14785b09043 0x1c3a177c2ef06bd 0x13ca447c71d03ea) (w 0x5844714893926e 0xe84104851e913f 0x5940b187a6914b 0x232e12181ca9173)))) (q (q (q (w 0x1bf246bcccf10a9 0x45c68146fd822e 0x23ee4e689da91d7 0x1e2a482c11713f9) (w 0xbf451249178792 0x28e41e28b86923f 0x2abc2bc43c5818e 0x65608b81949257)) (q (w 0x13620ccc1170331 0x45c0cd44d9822e 0x127e08b849e8337 0x126a24ec1170939) (w 0x45c26d449b822e 0x128608b84a089b7 0x101a202c1170809 0x45c2044407822e))) (q (q (w 0x24e608b89608813 0x22a249ec11712b9 0x45c25f48a9822e 0x1ab608b86ac897f) (w 0x173232fc1170cbd 0x45c31d45cd822e 0x1bee08b86fa8c77 0x2ab22fec1170bf9)) (q (w 0x45c5174945822e 0x255e08b8a169297 0x22b2021c1170085 0x45c21a48ad822e) (w 0x22d608b88b4886b 0x2d524aec1171611 0x45c32e495f822e 0x258608b8a2c8cbb))))) (q (q (q (q (w 0x31aa4b1c1171335 0x45c5324975822e 0x263608b8b2292ff 0xc4a4cdc1171941) (w 0x45c52f4313822e 0x269e08b8d00933f 0x5124d4c1171961 0x45c2974145822e)) (q (w 0x1a608b80688a5f 0x18b230fc1170c3d 0x45c61b462d822e 0x236e08b88da9367) (w 0x33f2079c11701e5 0x45c53749bd822e 0x1d4e08b87529393 0x3d22dbc1170b6d))) (q (q (w 0x45c67540f5822e 0x275608b8a7e9397 0x4524ebc1171921 0x32742d04115822e) (w 0x21fc1708886822f 0x8842f949d98c06 0x9842e985db0b72 0x218c03b8b1b0a7a)) (q (w 0x29341e240779056 0x20ac43184df15ee 0x2be203bc8e100ee 0xa142f944df862e) (w 0x218c21f8b1109be 0x1b0a03bc0771056 0xaac689453d946e 0x24dc4e38ad88d87)))) (q (q (q (w 0xde44d184c893bb 0xde603b89dd06fa 0x340f489e70f61 0x31a264c0070022) (w 0x1de03b837911c2 0xde60ca8a0518ad 0x1ec618e83170f8d 0x18d24d1c07b0331)) (q (w 0x10bc09f49dd8996 0x10be18f811111ca 0x1a024f1c0670301 0x101a244c489091a) (w 0x464358448d8712 0x27964d281a5023e 0x27ce1e482350cb9 0x1b6426d83e70af5))) (q (q (w 0x101a1f3c4250d56 0x129c26d49f98112 0x5243ca49fb8836 0x281607d861093fb) (w 0x232603c88c90331 0x1ac2503c26114b5 0x242c5e181a102ba 0x24c04786b09217)) (q (w 0x283608887488127 0x285e5f987230376 0x42608681090d61 0xd3450fc2890be5) (w 0x24c4f24a2786a2 0x4243a481bb0e46 0x2832084c119142e 0x426084876d036e)))))) (q (q (q (q (q (w 0xdc4345823512fd 0xa6c000869b08ae 0x22dc43881f505d6 0x127c04480851082) (w 0x246435286630336 0x1fe448285a10c76 0x3e43de882900d2 0x630181430f1e)) (q (w 0x1a60778283143d 0x41a684a30311 0xa3c144887f0be6 0x1f7c3a480690506) (w 0x59402f8811165a 0x1c8c020806700ae 0xdc618a85f28003 0x1a414182890282))) (q (q (w 0xdc618d837088af 0x4358802308ad 0x1db4391874901b6 0x44c08586b08003) (w 0x5fa22bc76d00ce 0x1db422b8069144e 0x6b43a487230002 0x4243c781b10366)) (q (w 0x4260778a1e8003 0x4e40bf80391a29 0x1a6141837100d2 0x1a408480c10271) (w 0x1c8c3b6828306e2 0x6843c781b3035a 0x31742f940698002 0x4241b881390072)))) (q (q (q (w 0x6b4391876d0506 0x21c201cc0010366 0x1b644c68b1f148e 0xa14300887f085a) (w 0xc7c1b887f9110a 0x1f7c420813f061a 0x29401580290042 0x242c35887230146)) (q (w 0x69402b807102ba 0xa0c1b8813c8043 0x6e4391809301aa 0x1e3c0d280210eda) (w 0x8600080690072 0x6840ae80930349 0x6dc3c787230eda 0x843a481b10376))) (q (q (w 0x30c0c440018002 0xa631b863a8043 0x1474438402b8336 0x2c7c20381eb0a12) (w 0x2104391873704de 0x214425988868073 0x442884e10002 0x24e272885080d3)) (q (w 0x218c64180a38002 0x1c8c00088511056 0x1d24034876d036a 0x32144434069910e) (w 0x4428882b10c6 0x4f40868a628183 0x30c14283708187 0x1db40d5878f105a))))) (q (q (q (q (w 0x1c8c270857908e6 0x23c40518447087e 0x4428882b10c6 0x5e409d40a380d2) (w 0x7740f180bd09c2 0x21440d280690342 0x442884e50002 0x1a2061c0690222)) (q (w 0x2f44a641098222 0x69427084e5105a 0x214406183710212 0x1a2061c0690002) (w 0x4260008851105a 0x974084842b0be5 0xe2084c06906be 0x10b434a86550db2))) (q (q (w 0x5bc1da85a10c76 0x6ac3b684ad0af2 0x9ec14187df0e46 0x138427284191722) (w 0xc7c1b888850bfe 0x20ac43181090636 0x21fc034800110a2 0xe6061878f0146)) (q (w 0x1db40bf81430055 0x1f7c39181ab00f2 0xd7413d828304be 0xdc407c80c30f1e) (w 0x22142ff8039026a 0x28c43f8069063e 0x6ac06087228073 0x28e061878f0eda)))) (q (q (q (w 0x28c62e882d0be5 0x214401c835f04ba 0x17e2000c0690002 0x8d44a540398ab6) (w 0x28e246847c80d3 0x30630089d91109 0x622061c6c9082d 0x1a8425041098de6)) (q (w 0x7d414e86de821b 0xc362988c9e82bb 0x95e12b82530659 0x4ea196c29d05d5) (w 0x128c46a40f781ee 0x10ae478888a86e3 0x12ba22bc5e11049 0x434466448d938e))) (q (q (w 0x1e43ca468b82ae 0x202c4c687e48d37 0x25644ab46a19672 0x1b6c2fe46b18bde) (w 0x1b7e3cb86fa8d93 0x2cea32dc65b0bf9 0x135c36046f38692 0x23c409344d782c2)) (q (w 0x1e5e62e8b3a824f 0x3da466c3c911b5 0xb4c1ed40f786fa 0x236e18b8cba87b7) (w 0xae2485c6cf0bf9 0x10a426d40e581ca 0x13d410e8aea92b3 0x127a10ec5e916f2))))))))) (q (q (q (q (q (q (q (q (w 0x1a542d049d98952 0x28362c6841493cb 0x128232dc3c90cb5 0x11c33b4a178792) (w 0x10d452980cd08c6 0x1e5400b86a51336 0x5244ab85a11232 0xeb62f788a9075a)) (q (w 0x10d61af8221197d 0x872231c14d13b1 0x207c427421d8bce 0x276654c849c8cef) (w 0x3d62f1857f01e9 0x175a16dc2db0bad 0xf8e1f183b18762 0x18ea485c90b0aa5))) (q (q (w 0xa744a54a1f946e 0x1c141818724944f 0x28be1f48aca945b 0xd7c11082d70be5) (w 0x14be03c852e946f 0x120a29dc53b0781 0x107c3564a3b804a 0x291e04484088d5b)) (q (w 0x211249ec0791279 0x1bf2524c8550dfe 0x180c3c147d58faa 0x6c43a14a4f8f1a) (w 0x212a52ac7891096 0x11b422f495592aa 0xbba52bc5d708db 0x2f9c42742ef81ce)))) (q (q (q (w 0xf5c27a4a5b968a 0x231a52fc96f116e 0xc4429f82f91846 0xbbc15382b10166) (w 0xac63aa87d2854f 0xbd447c82931041 0x180440242ef8c5e 0x211217cc9810f86)) (q (w 0x205a188c70105c2 0x24dc630453f8b6a 0x79462d8a068e03 0x1f0e21184068eab) (w 0x208605489eb11d1 0xf8a073c0e71479 0x81e055830f040e 0x81c1f1cd0d1479))) (q (q (w 0xf8a103c0ab061e 0x2fc21f1c0ab061e 0xf8c2eb82770b72 0x2ac1878941040e) (w 0x9dc2d98bf0840f 0x81c3618b8f0bae 0x25042e1827d04f6 0x105a103c0ab061e)) (q (w 0x105213bc36906d6 0x28f21f1c41707d2 0x250410d8c1104ba 0xfa601680ab061e) (w 0x11d60ef84750155 0x299c2dd88c11265 0x9dc055830f1282 0xfa40ef820f08ea))))) (q (q (q (q (w 0xb4511420f805a 0xc3c1028a9287d3 0x46c0ed420587d2 0x24401680bf0b6a) (w 0x46e055820f040a 0x83e144825d1821 0xb41028a3d0236 0x46e055830f1282)) (q (w 0xa0c51e86c31a19 0x2e3c18785c30512 0x169c54942058156 0xc3c08d820507d3) (w 0x974689411b8156 0x11d65cd80aa840b 0x11d210dc21b1525 0xb34102411b8236))) (q (q (w 0xc3c2e18a3d0512 0x81c18783e8840b 0xf1c61e44758156 0x11d451e828904ba) (w 0x46e05582070236 0x81e48d820f1479 0x83e1878941108a 0x235c1878941040d)) (q (w 0xbdc016820f0876 0x81e08d830f171e 0x83e65b85ff17e9 0x15fc144891b0506) (w 0x11d4102820688eb 0x20bc48342058236 0x7842bf8881040f 0x209c48345b58bfe)))) (q (q (q (w 0x22042bf85b50b73 0x46c0f085a70d76 0x220442f85b88b6b 0x219c10345b98afe) (w 0x15fc44085b90bfe 0x2a4a08dc11b0d76 0x46c18785b5040a 0x1c6088b9e840f)) (q (w 0x81c13d85df06b2 0x46c18789410b6a 0x124418783b0840f 0x46c18782071526) (w 0x26da08dc2050b6a 0xa143e38205860a 0x161450742078236 0xaac168830917ca))) (q (q (w 0xaa618782f30552 0xaa4155c2ed0575 0xa1410142a9861e 0xaa6154830f1282) (w 0xaa405588e11719 0x2aa103c11b040e 0xa2c10342a9971a 0x180439242078236)) (q (w 0x246c38142bb8e2e 0xbb6170828b050a 0x2aa179c1490a5d 0x46c10382e105da) (w 0x10e42b189068613 0xc2421c853f0763 0x30f2103c11b040e 0x46c14582851236)))))) (q (q (q (q (q (w 0xa041038845040e 0x39c07a811b8236 0xa0415540e78236 0x25041708285054e) (w 0x81e073811b061e 0xbb461e81e90761 0xa2c14282af1236 0x81c073811b0156)) (q (w 0x46e0b4821e81cf 0x1d52103c60312b1 0x271c3ed421f861a 0xaae1be8334854f) (w 0x2a0a184c60307cd 0xd2c12c430d8692 0xf9e2b1856e866b 0x2e72248c9c71471))) (q (q (w 0xef407b452f938e 0x14fe2ff89d481ef 0x1f5a1e2c9c70789 0x24dc28a4563926e) (w 0x121630084848a2b 0x187a2b7c7b10afd 0x180c4e545b58bfe 0xc6c18a80068b73)) (q (w 0x187e04480428b77 0x1d82361cc5d0869 0xbb44404755829a 0xd7a154c2a90156) (w 0x19da176c57f0de2 0x52440946778fa2 0x62c59485ff0ede 0x1c942ff87208de3)))) (q (q (q (w 0x1f5e14784748fa3 0x1f4393891b19e1 0xa2c3eb80e71392 0x9ec10747db850a) (w 0x1f448d804304fa 0x1f5c3ed87d10afe 0x66a3ebc0ab01ce 0xbdc07c81eb0c32)) (q (w 0x272418287d7040a 0x26bc17687c7059a 0xa1414582af102a 0x18ac3c942058156) (w 0xa2c3e38305040a 0x24c41b84205850a 0x234420c864d09c6 0x53461a82af93e6))) (q (q (w 0x153c2f18b350bc2 0x1f5c15482051236 0x39c14289c90516 0x1f5c15780e6840b) (w 0x1f1a166c2a91392 0xa1410282dd0bc2 0x13c68742ed8516 0x1f1c057835505ef)) (q (w 0x2f640d181a1004e 0x50c0ab8b3f0176 0x2cd41768c35059a 0x99c14780e707fa) (w 0xaa410282dd1392 0xb7449182850516 0x2ee1458285040a 0x17fc3b540f581ea))))) (q (q (q (q (w 0xc1c15442058ede 0xb3605d80ab0afe 0xb7640785ff1025 0x1e82176c30b0c55) (w 0xbb438681ab05de 0x86c16682050fa2 0x11d416e835f067a 0x3d413e87d70616)) (q (w 0x1bd2166c0ab0176 0x9ec02189f30bc2 0x246c16e82cd041e 0x2ac23a857f0cee) (w 0x133c3eb80bb01ea 0xbd2055c0e70552 0x170c5228d130406 0x9741e380ab061e))) (q (q (w 0x2ac2d380ab147a 0x2ee55587168157 0x212c42889550fa9 0x339c509873c81cf) (w 0xc0c080865e81eb 0x1fb43c1873d10a6 0x5b402881888553 0xc0c2e6416d82e6)) (q (w 0x8061128200859b 0xbb63c081571005 0x1e52177c157142d 0x2e6452440298052) (w 0xeb217ac8451106 0x1bfc5f343058952 0x22441f430b880a 0xc0c356430f8f1a)))) (q (q (q (w 0x5b60b6818286e3 0xeb62be841f1089 0x16c41e3cc5d14a1 0xf601e80d288eb) (w 0x26b2069c41f101d 0x18661c989850b2a 0x11ac0b785951211 0x1e4a2cac39b14b2)) (q (w 0x18ae3c3877f095e 0x1b1a33bc8e10789 0x3c009877f0e9e 0x6ac3b246ad8012) (w 0x1ab448387870e36 0x1e863ae8c608e9f 0x2cfc67881ab0a9d 0xb7c13d827d19a6))) (q (q (w 0x12ba3eac4b304fe 0x77c0f0831b007a 0x2b7a01ec4ab0966 0xa440f284af018e) (w 0xb7c356874f007a 0x15b20efc7d50966 0x17e21fbc5e107ee 0x13221aec5d106ba)) (q (w 0x12341ae8359194e 0xd6629b82250a02 0x1d5c38787a30fe9 0xc061435d8fee) (w 0x157445384ae891b 0x12ac0f285df138e 0xf2420244c989c2 0x52c62887588a6f))))))) (q (q (q (q (q (q (w 0x1d943ae84ae8ba3 0xa143e8474f8966 0x8d418947a38506 0x2ac1aa89da8fab) (w 0x1f6e5c884e48faf 0x22f4484805b0829 0x7e00f850a80b7 0x1432413c31716dd)) (q (w 0x202a10cc219042a 0x1fd2286c80d09d2 0xc424648a796d2 0x123605482790cae) (w 0x1cca463c2350cf5 0xc4a484c0ab15fa 0x14da48dc9610ac2 0x8ac64649338d2a))) (q (q (w 0x25561eb85c49283 0x256621081bb1159 0x15f24c0c5211439 0x23842a046c98d92) (w 0x1c8403c878c8a83 0x26de4c283ec935b 0x48a4e5c601198d 0x2f72091c0030142)) (q (w 0x151a4eac5190452 0x2b6a115c3bf0456 0x1f429b43bf818e 0x6ec00a49eb8846) (w 0x281e08c811f0f5a 0x283e1018c09161d 0x2a244b785851419 0xb42924a0d8736)))) (q (q (q (w 0xe1a509c96f1342 0x14cc24843e387c6 0xe6c53e83e28a67 0x285e52c845907c7) (w 0x28761a683510021 0xfa511c5e3110d 0x6ac34d4a398446 0xd24361833a947b)) (q (w 0x299663884349493 0x221a533c2d502fd 0x218c0608851120e 0x20ac1d84a6f9056) (w 0xec60608851110e 0xa142598a3707e5 0x1cdc1574a3786aa 0x5341d88841051e))) (q (q (w 0x21444438a370eda 0x21e2157c8110182 0x221c3ef82af0bc2 0xa2439b42af9446) (w 0x17cc0a68a6f0cca 0xd541a783530eda 0x20442f08879067a 0xec64438a230fbe)) (q (w 0x210439b8c1513e5 0xc5c2f98a6f0506 0x21e41d8835f063a 0x21fc2ff88850bc2) (w 0x20443ef8887055e 0x1adc63642af9446 0xa6c451860f04ae 0x1e3c0d181431296))))) (q (q (q (q (w 0x7b4038807900ea 0x25fc463826d03e6 0x1fe443088290f7a 0x186c32a82350156) (w 0x1d62fe86cf0c76 0x50c0ab81a30f1d 0x20c12b89728763 0x25bc420865b17fa)) (q (w 0xaf41d8894b0536 0x7cc0f6887100e2 0x231c13685f303d6 0x1c8c144828312fe) (w 0x8d405587f900ea 0x186c32a84f51022 0x17f436785490c76 0x20e547865e80eb))) (q (q (w 0x9b413785611236 0x221a1d8c63b0caa 0x1f7c03a88790bc2 0x275a03ac2af1446) (w 0x107434042af8202 0x122445488ad094a 0x15862d086af13f6 0x5444ab80cd0941)) (q (w 0x1d2332c5a10d4a 0xa0456a47238502 0x30a39bc075165a 0x1222030c41700c2) (w 0x25d43b64489940a 0x9ec13e85f318ba 0x1d4442848f0e92 0x600080c1115a)))) (q (q (q (w 0x17cc2be83171381 0xa0413d827d10fe 0x30421686d900ea 0x3122000c7370002) (w 0xb542588aaf0af2 0x9f42f9834d06be 0x20ac4318c5904f6 0x306000885100ea)) (q (w 0x11242ca88b30c69 0x9fc4f384e509c2 0x4428882b10c6 0x3045bb872300ea) (w 0x151a060c00110a2 0x132455783f706b2 0x145c1cb888a86b3 0x178427a820106b2))) (q (q (w 0x20ac43187230182 0x30603a800110a2 0x24e56e80010125 0x1b640008a9710a1) (w 0x21c42ff8523085a 0x1c8c43f40018182 0x2f142f940018002 0xa0413e827b0a86)) (q (w 0x221404980c100ea 0xbdc0d140018002 0x24e2f2800080eb 0x1382060c5e30e99) (w 0xfde00082f7818e 0xf122a1c37d0c31 0x152a2cac4e111e2 0x23842ca454b97f2)))))) (q (q (q (q (q (w 0xe6e1cd805a8b2b 0x13822f9c9e50805 0x10ac3a64619949a 0x231ac7390e82) (w 0x2b7422447238bce 0x1114617473787e2 0x1d0417b84e10e6e 0x1d3231ac6350e72)) (q (w 0x18d439c8741120e 0xd5c0cb463589ca 0x12942538920832f 0x1acc54e872e86af) (w 0xb843a3473997e6 0x1d2630086030e96 0xd7c16b828919c1 0x1d263a4874c8edb))) (q (q (w 0x26a23c7c5df0e99 0x1e3c000829d0106 0x3e439a80ab0e66 0x68c0d2814302d2) (w 0x1cf43a4872f011e 0x1a5405140838d66 0xa3c3a3841f0b42 0x1c404c80e30e76)) (q (w 0x20c08c81a50342 0x20e39e874919ce 0x1a5407c898313f1 0x24142d0802b08a2) (w 0x1cac3a48089083e 0x282c4c687428147 0x1d2a3c7c02b01f2 0xe244a7850f1382)))) (q (q (q (w 0x7d417482fd082e 0x1c40c888b70e86 0x1a9424f83c30f1e 0x168433186bf08a2) (w 0x1ccc31d86fd120a 0x55c39e87490156 0x55c39e80a30e76 0xa3c3a340a38e56)) (q (w 0x1e3e04187390146 0x17e2398c27f0e61 0xa3c3b68747150a 0x128c269874d06aa) (w 0x10b436c87310f1e 0x1ce4395873d0e92 0x18d439e47318106 0x1c3c03d87ea8edb))) (q (q (w 0x1fdc30187ec8f1f 0x1d263a4873c8f7b 0x13623efc0ab11f5 0x22fa25fc4bf0e16) (w 0xbe41708cd10c06 0xb8439042f98086 0x1c5c30086030e4a 0x1c2e02182f91192)) (q (w 0x19da3fcc6031395 0x1384279867796ee 0x1dc2c484f50f72 0x2094055826705c2) (w 0x21dc3fc884d10ba 0x2174412842a89e7 0x21f443b87f9109a 0x29d405b82ea9023))))) (q (q (q (q (w 0x194c31388f5053a 0x21b459c81f50c9e 0x16bc03e8001184e 0x30d414482250e3e) (w 0x1fd44f7835f069e 0x1064483883d0156 0x15cc37a885d09ca 0x1fe4426887d104a)) (q (w 0x2dc26487dc816f 0x1bd42f1880d0e8a 0x2134408887d0ae6 0xf454940b78ff2) (w 0x2dc18f8c8509c2 0x20442b986f510fa 0x209442e87f9109a 0xbe438a40b784ce))) (q (q (w 0x10ac16e42f984ce 0x2dc11a88091002 0xed449d855c8b5f 0x200425584af0776) (w 0x16bc27284e11012 0x2de2f180b7046a 0x16be0f381e10f8d 0x24dc1e280c71499)) (q (w 0x161410e85328c4f 0xa14055833506be 0x10fc235828b1066 0x139427088330b5e) (w 0x2dc133828511c2 0xe54141856e8a67 0x24dc34e80c70b96 0x271c27289e709c2)))) (q (q (q (w 0x2dc29985cb8afe 0x17ae2c485ea8a67 0x2de05b85330e29 0xb8414588270f8d) (w 0x178c5c64533850a 0x178c46b45338a66 0x2de05b82f90a66 0x2ac3fb85ff0ff5)) (q (w 0x9661a3825885f3 0x3302299c7f91099 0x1ff23fcc67b112a 0x27a43fc48118156) (w 0x178c2ef82b69053 0x20ae055835f0596 0xa1414582cb0f8d 0x18d2415c82b06be))) (q (q (w 0x172c46b48418202 0x12f45ef88de8b97 0x20ac2e544bd8156 0x177c63882b68b97) (w 0x6ac17942b78156 0x83c63287a3040a 0xb2c11080e101ae 0xb74386835f139e)) (q (w 0x20ac05b80ab056e 0x35e2e585e30b96 0x35c1af85e30979 0x1a8c66d40d78b96) (w 0x37434440e18ba2 0x3760558331056a 0x180440940d781ae 0x9743e342b5900a)))))))) (q (q (q (q (q (q (q (w 0x243433d42b78516 0xbce14e83290cd2 0x412e8b7d0f8d 0x20445c680b705e6) (w 0xa2c12c8815067a 0x14c41ed82b684b3 0x9665c6825910ea 0x96612c8c711719)) (q (w 0x96612c828b0d95 0x162427a87b910e9 0x99c055825900ee 0xadc0fa87fc856f) (w 0x27143f543318156 0x14441e183c90712 0x1fd43f988a70aa6 0x1f1a25ec0770156))) (q (q (w 0x1dc3fc8521178a 0x1afc25e84f3056e 0x9ac326864f0d9a 0x162427a87b90662) (w 0x15cc13380ab00ee 0x2dc12c82850516 0x2454001820c80ef 0x50c204833b0712)) (q (w 0x1a5405588d50792 0x9b432686531262 0x128c509884500fa 0x2ac10e858509c6) (w 0xd7c43e87271066 0x13d412c80b7051e 0xa1414583350bce 0xfb206bc0d704ce)))) (q (q (q (w 0x144442283890872 0x193c36686bf17fa 0x7d433d84e90c9a 0x179c00080d710ea) (w 0x21f44088259016e 0xf9c27140d780ee 0xfda10ec4390a82 0x8744228bfd09d2)) (q (w 0x21d433d864d0d9a 0x204405b82590516 0x235203bc07710fa 0x20cc2518579135e) (w 0x9b4326893109c2 0xa142d780b700fa 0x205443e828f0e4e 0x96403b87bf01ae))) (q (q (w 0x10e41f584e281af 0x96403b80d7108a 0xdac4e2881680ef 0x140406840d786d2) (w 0x87406b842a843b 0x87421540d780ee 0x38652880e084b3 0x31743a481010e15)) (q (w 0xa2c38142b788ea 0xa740708285056e 0x178c2ef82b50002 0xb8449f80ab1286) (w 0x206c300882e81c3 0xade2ef8000856b 0x15141be83b7136d 0x177c06884f51426))))) (q (q (q (q (w 0x99c055821d0516 0xb8406b82b50622 0x99c50940d780ee 0x1f414782ba856b) (w 0x8342c685348577 0x10241c480e10a3e 0xa3c29980ab0792 0x342070c5df09ea)) (q (w 0x3844ad87f90a42 0x2ac4a1853304ce 0x2dc13686530d2a 0x35c15d85df0002) (w 0x34206bc07705c2 0x35a03bc0770b0a 0x201203bc07709ca 0x1ef206bc80f0c06))) (q (q (w 0x9b40558077119e 0x180c62740e1816e 0x180c4d642bb996e 0xc4652780790e2e) (w 0xa0c198c2890575 0xbf42d28828876f 0x576274866102ba 0xf9e425860310dd)) (q (w 0x1b344bd8cc5065d 0x3e407043eb91f2 0x293c0d181a100e2 0x35c14e814302ae) (w 0x1dc2ef80010bc6 0x3e40d2831081c3 0xbf418b82e7076e 0x35c14e835f00e2)))) (q (q (q (w 0x1dc2ef80010bc6 0x199c48688f504da 0xa74070832f0cd2 0x177c00080b701ae) (w 0xa42070c5e300ee 0xc461af82210992 0xede133807701c2 0x574348835907c9)) (q (w 0xa241af8317166a 0x178c07083b70506 0x2ac2ef800109ea 0x38603b80b704ce) (w 0x99c25784450621 0x14cc03b885d104a 0x38429984e101c2 0x1ef4642831081c3))) (q (q (w 0x2ac07087f10fd2 0x27ca070c07704ce 0x13943f5841900fa 0x1f94642870f120e) (w 0x1fc43f487bd0fea 0x3841a580770156 0x177c39b84e08623 0x1dc48384e506b3)) (q (w 0xf962f885d4876f 0x40ae867f10b1 0x2ac42e88090bbe 0x3841a580b704ce) (w 0x146441144758622 0xc74179821b044a 0x99c1db880103d2 0xd2c19e8077016e)))))) (q (q (q (q (q (w 0x177c27a80010622 0x3841a9834f08ea 0x14640f5826a8437 0xf9a179c0b70a72) (w 0x1dc05b82f302ba 0xca4334890d0a66 0x86c06b82bb053a 0x2dc2ef800109ea)) (q (w 0xd3c1a9833d00ee 0x35e18880e10696 0xd3c1a980770661 0x208a10dc0d701c2) (w 0x2dc412880102ba 0x20240ae885885e7 0x2dc1798c8510ba 0x35c18880e10696))) (q (q (w 0x32b464240e18436 0x162427a80e10cfe 0x86c06b82670156 0x79410740d7856e) (w 0x3212070c1e703c2 0x22040cd80f9125a 0x57603b80d701c2 0x574044843b0d75)) (q (w 0x19ac48c8a3d0fa2 0x220405b86f1065e 0xbe415b82dd053a 0x57603b80d7040a) (w 0x7ac0fa84f90f9d 0xcbc33388f505d6 0x68c0d2814301f2 0x162427a80b700e2)))) (q (q (q (w 0xadc2f182dd053a 0x86e03b80d705f2 0x2dc334890d04d9 0x534197421b8436) (w 0x8140ae870d0436 0x178c16e829d016e 0x1dc06b82f9056e 0x1dc06b8881060e)) (q (w 0xfac326867a82bb 0xb743e7829d09d2 0x99c05585e315d6 0x13d437a82f9016e) (w 0x22043ed82b70b12 0x35e0ae807701ae 0x15fc05a826707d1 0x19720aec07701ae))) (q (q (w 0x5bc422807d1732 0x794272841914d6 0x20cc05b815d0ade 0x2de03b80d711ae) (w 0x1dc06b84e111ad 0x2d8c155844882bb 0x57427289e716ee 0x235c05a80b70afe)) (q (w 0x1f1a05bc07701ae 0x5760f381e103ca 0x15bc3e382db06bd 0x1dc06b857f0437) (w 0x27b40b881a280ef 0x1c9c14180768557 0x1c9c14480d7016e 0x124203bc0d7016e))))) (q (q (q (q (w 0x186205bc36d06ea 0x178413380ab0cfe 0x35e2ca80770bca 0x1a742b782830e6d) (w 0x57427084e5072a 0x1dc2f085e501ae 0x178403b40d7938e 0xcfc14c832a82bb)) (q (w 0x4040d7893c85b7 0x205414e809285e7 0xba417e835f068a 0x23d4408807705d6) (w 0x138425189d88623 0xc4407c81a10286 0x1e4c326864f1262 0x15fc147872705e6))) (q (q (w 0xbce06b88110e9a 0x9bc03e88e11089 0x15fc147872705e6 0x17fc3a342f381ae) (w 0xbce0ae82f28623 0xcc62a484571065 0x3e4203864b1855 0x11ac28e847f0712)) (q (w 0x420c843f0b0a 0x2384422807d09ca 0xcc42f485e5102a 0x1d34408830300ee) (w 0x7ac27081e70e4e 0xa3c40881f510ea 0x2222179c15d05e6 0xbce17980d702ba)))) (q (q (q (w 0xcc603b85e10afd 0x1f1a179c0d705e6 0xbcc190815d13de 0x15fa179c0d70156) (w 0x35e17980d70516 0x35a179c3110e95 0x1f1a06bc0770bc2 0xc4614283350da6)) (q (w 0x1274228867514c5 0x436e866b0d4a 0xcf416c89af0bca 0xa3c40886d318ba) (w 0xcc41458311102a 0x1384251815d00ee 0xa2c3e380d7062a 0xcc4142815d0662))) (q (q (w 0x8c4a3813c85b3 0x3141de803f000a 0x20b427084e5129a 0x35c16c831f15fa) (w 0x137c57b8386818b 0xaea06bc2e116fa 0x35c36542d9862e 0x141417088331622)) (q (w 0xb843d885da8623 0xa7429e850e8663 0x17a42ae88150712 0x1484298887503ea) (w 0xe0440880770662 0x1f1c2d980010622 0x1af42c8433185c2 0x11fc1c484510a1e))))))) (q (q (q (q (w 0x205219ac0010aba 0x7d42f48335053a 0x1dc290853110ea 0xe042d282e11022) (w 0x3e42ed80010622 0x1ec43e385b30662 0x17942df433185c2 0xcd61c082e103c6)) (q (w 0xc4419a828b0661 0x1ec42eb431180ee 0xc46142831105c2 0x235a16cc31d05b1) (w 0x1dc06283110bc2 0x1dc0ae8b8c80ef 0xa044404077818a 0x5ba062c0770086))) (q (q (w 0xf2435d89ab1326 0x38403b80430786 0x3e449781a081c3 0x127c35386631856) (w 0x12cc102814d01c2 0xb5c5d083f30946 0x83c17c835f05fa 0xb74062827b04fa)) (q (w 0x42f086f50bc6 0x1dc02182810bbe 0x23d453d8c2a818b 0x1c340808a6d0c62) (w 0xb742ef8001018a 0x83c66982f30bc6 0x9ec13f82f90fa2 0x1dc021828104fa)))) (w 0x18b 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1982578),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(14,10847144907794660253719),(15,7261360160768999016160686343028808),(16,8117508748118953459857),(20,576478346570055694),(21,576477796478664718),(27,905307647808536711),(28,1139544860908814445),(29,7674750842310646415500),(30,9335065932722246852761),(33,1425454),(38,129660024460957366941220875),(45,1040445877025030338),(48,1053956125547126926),(52,4722848400468722704410),(54,8117490716677812420753),(58,465519862299957406928664150155),(59,1056815),(65,8264843990136363687960),(70,1582191371073917348503010435743750),(73,1925234),(74,1040445877024596103),(81,4543650986213738879011223874314264),(85,183),(88,927837191354318991),(89,1026919683100868776),(91,15436726467),(93,91282164170820652770910246),(94,114910240563337),(96,12550602776),(97,1053956125546889354),(98,139104865452161),(99,16309264590),(104,16980517096),(105,8855274878243026100282),(107,9187564041575570358453),(110,1548467),(114,1089987120515678387),(115,599233709661082659456545456166),(116,828749203392045086),(118,100067236438150),(121,86445058939785592957034518),(122,8264852999535111446559),(123,63173790476715710720688274),(132,5111763977949877227739496502763668),(134,157785422118938),(135,7600842272124739649670),(138,12987016787981636984849),(139,576478346570080270),(141,842260551895662620),(142,11437814574651831443511),(145,8486434621845811880075),(147,1085492869622939805),(150,12617851033),(151,810740302507810846),(162,21270102386405180730532719012201644064),(163,1139511871398879262),(181,68915413320611903885770907),(182,66497856892332722047058066),(183,8412728724089973891266),(188,121508115734677),(195,102816686415900),(202,1288047087694594070),(203,8265136751053131653277),(204,1288047087694561294),(205,1288046537603203086),(207,76171182131349388753494155),(223,80273610948643),(228,873790146729820294),(229,873792345753075846),(230,873796743799586950),(231,124804368777350),(234,14905419600110310195234),(235,873791246241448070),(236,873793445264703622),(237,873797843311214726),(239,76473413541212098682552353),(244,107214464712872),(252,86321931640968),(253,1117024664487215270),(254,50180425894264476946815888659252052002),(255,12322934006826255638598),(256,127008761045161),(257,1026919682631073959),(259,12987016787981905428497),(261,7637740263871517638790),(262,8523413684433464967302),(264,579425458483194356600140841094),(265,1035927981531652230),(268,1612345298024603689),(269,9298280541409768702081),(270,16980517093),(271,9187573055923462873261),(277,136355549880457),(280,23879015370781403396653070),(283,2170465435547780508135207559380998),(285,163425616307353245215308726278),(286,10994736874783114616842),(292,1053944579064430763),(293,1053937981860438154),(294,1053944578930204810),(299,1414190210337841178),(300,139104395993282),(305,66498447057536491931697290),(306,51990009038567735256424479),(314,8412557566959477219471),(315,13893132430),(323,8412728728488221728962),(326,96217939026059),(337,11289920813158069854226),(338,14352080331592878678034),(339,13288923274),(340,614085966046773530726624919602),(341,837756952335466634),(343,86441110935733452277014553),(344,8264925057129149480993),(345,74959267587867864047075448),(346,1040455772629549103),(347,2072690),(348,1089971177462849682),(349,8855446060664706367617),(353,112443752355270242096283730),(358,4722911482202137485337),(359,1080987619452698768),(364,9187559535775644483713),(365,11585073224685896048666),(367,711654513233231905),(368,16980582641),(374,927843788423544859),(375,12765628829252417183775),(376,8929260072849483382918),(378,100954604177827254165422094),(379,16309297358),(381,12765628834749975322653),(384,11437526291494759424041),(386,2596396046594157251923786997162013),(387,16980385949),(388,1855545175393804320),(389,827011653689239581708784320526),(390,102815881207961),(391,8855364983772758269967),(393,576493741612023834),(396,136905573703833),(406,11437499272096353927190),(411,932341339932188702),(427,14315123814493904764994),(428,9335133488916687601808),(429,34156102444237646553415709),(430,594281947732747471300585766943),(432,30226244894692669781499910),(433,262473514573395310948597170186),(440,299615645461932311582196629529),(441,14794739153262386675778),(444,10552375365456609140758),(445,4722830383870988599310),(453,70730425516612727025139738),(455,1468216364308684806),(456,1468229558448218118),(458,1135044011537178808),(461,127007553347778),(465,1085454382152228894),(470,111230473491370933253636193),(471,1080994214375129232),(472,2596396037224723877486126872838158),(476,896308694488260742),(479,995412079908864201),(482,126458669940936),(483,8264956583426120613921),(487,14094033031),(488,1058459725644046478),(492,128656552321162),(493,136904768463029),(496,1135020358949396495),(497,69823288434587174737920102),(498,1139547610493198520),(500,1121528260960043152),(502,74962293200719307437891782),(503,113810125013137),(507,15101182066),(513,1504261104783188038),(514,1504246261309063182),(515,1504246261309030414),(516,1504245711217672206),(517,16711590045),(518,113810125045895),(533,1139543212178546882),(534,3383424),(535,9187559508286712832153),(536,114363102224523),(538,125356943507627),(539,10067009607),(541,15101190289),(542,116009685147786),(543,8892357587952331268290),(544,8412728724089973784721),(545,138549136646282),(546,15101141137),(549,1080987069898670224),(550,12987016787981905813536),(551,72543814313632103021019278),(554,13208337187767570735142),(559,133055135768722),(561,1558298802350678045),(564,1117027414004105366),(566,134706416476306),(571,6715331001493094449206),(578,111230473212143908065960033),(580,136129065463146919049809389030130734678022),(582,70730646882074903283318943),(584,126457931743432),(585,70729872118832601561677962),(589,190221686292554),(590,190221686292506),(591,190221686226970),(592,190221015138330),(599,9335079445721964413122),(600,1013422628717961364),(607,871556941077111500176368533536),(609,1558298802887548957),(610,12987052816778052313120),(611,10551974491763392094230),(613,1171591),(614,6862837367098044964922),(619,102815008792711),(620,12987084341976316444704),(621,12987084341976316379168),(622,1302663),(623,16711852213),(629,194620672491619),(630,194621209362531),(631,194621209395299),(632,15705358563),(634,16242262243),(637,32947139713123221101887532),(646,8634112156672665083962),(649,1121530463741853896),(650,76171514204273412019036360),(658,13892763783),(661,13208413748962376736809),(663,128108541395150),(666,10671472775),(667,1504261104783187982),(669,8523332621290513440904),(671,66528037625936),(673,8892357578055988297867),(675,1117024664621220008),(677,1094501168121028786),(679,810742502202245148),(683,87421443227783),(686,16242081990),(688,1010197761372883679792179970073),(689,76171514204273412018962632),(690,10671571079),(691,113810125070475),(692,107214464712849),(693,1135039063399415980),(694,1080994218401956012),(696,1135039063399170220),(698,1026944424125579409),(699,14942159955973921529862),(700,8412728729037172129949),(703,138555110064257),(705,12766281934769792712730),(714,16175120609),(715,576493190044180502),(716,1558296054108479519),(717,16309198998),(719,111611101716619),(720,3506304),(723,2039977),(725,73450656270311162935525526),(726,112443752355270242096021554),(728,1008893188151312417),(730,544997684231733304),(731,594273484292761453870071906392),(732,508960090113040416),(733,1026922431410020487),(734,1117027414004367540),(736,1135043461982617780),(738,932356186829086859),(739,554651545608169671683456901151),(740,1053921482944110608),(742,576527280542253112),(744,837756402578743323),(750,15369183352),(757,138554170097779),(758,1139547611030405333),(759,576514084792041504),(761,576519581544865862),(763,16980385981),(765,44131105699797614385815567),(766,3473536),(770,14351864145614343323654),(771,8633913992245169733770),(772,14499438098204019736582),(773,14647012050793696149510),(774,14315123789751604543522),(775,14942159955973048975366),(776,15089733908562725388294),(777,15089887040847405711394),(778,1121522761589727334),(779,12617949363),(781,3547451),(782,1058442130840871051),(783,95662813470735),(784,3350797),(787,9298280541962813161672),(789,1013431425616298014),(790,708163969013848113975946240032),(793,708169408146739452767197585440),(794,15100739608),(795,3547423),(797,3539072),(798,262474119626695491017844785186),(799,96217939001483),(800,96217939001489),(802,247605539200129040543652315146),(808,13490135175),(810,3547439),(811,8486322025257252274310),(813,576520133112619050),(815,576491542320398358),(817,3547447),(818,576501436381388819),(822,13872496542762679066649),(825,80273610948709),(826,1720455),(827,9298244507118748803228),(828,3187015),(829,1360143716006092842),(830,10671538203),(831,127008962429102),(832,15052993570294320398402),(833,711649014735487006),(835,139100771680409),(837,3025599326898532638734),(838,837755303000948879),(839,107214598815896),(840,1035926881885814886),(841,3481935),(842,3514703),(843,15772074038),(844,34458075586179676921987090),(845,10551749296938616569873),(846,616566683526024983688022450370),(847,8855364983771751915550),(848,747786514375157185347024445454),(850,3514715),(852,1035908187906162790),(854,878288799226003489),(855,3514721),(856,554644290429596191710597341206),(857,10671497351),(858,1080944184179867760),(863,3449191),(864,102815008792718),(865,1026924080610386073),(866,96217938993297),(867,702641815480746012),(868,70376328331344),(870,3416427),(871,3481963),(872,127008761258150),(873,12617949337),(874,12349513885),(875,1116972981198831736),(877,3481969),(878,11585073225236054728730),(879,576524531696025650),(880,3449203),(884,1053922586415644778),(886,13872496542763753201752),(887,16308756627),(889,56523997492568146146705554),(891,10671562767),(892,1914089222441812010),(893,3408000),(894,3440768),(895,12322934001327489499150),(896,1121520016502046865),(899,113810125037703),(900,614090803558139176332473483398),(906,1135035761440448555),(913,1532018),(916,100615985537169),(919,684627416971264024),(920,8264825971883792146456),(923,8929305117096054210704),(924,716158662616424472),(935,1139534415615557660),(937,576527279736946744),(938,1008892084880891931),(950,10201333784),(954,1720343),(955,101716369547318),(967,7600878292668978028559),(970,1288047087694594062),(971,465521978768750508364916793490),(973,819735405792378934),(975,837749804301860922),(976,8412728724086416613404),(979,927821796849270862),(981,123157382692910),(982,87421308977176),(983,1819518574713471015),(986,12080783472),(988,9187564043226314096814),(989,1053956675907190982),(992,126455918223462),(993,12322933991431280402446),(995,138550546104488),(996,711654512695975969),(997,936862535503716487),(998,114363102011527),(1002,4722848401019082498074),(1003,1139547057247461528),(1004,9334840717003998765084),(1005,1117024664621424808),(1006,1121524962492252266),(1007,9150666027836277719184),(1008,72846193301955953345216706),(1009,1008902534402867233),(1038,1558304300445458443),(1039,1843281),(1040,113811198828691),(1043,16711639221),(1046,15100879001),(1056,1013393482733314071),(1081,1085490666103046177),(1094,1135044011537080521),(1095,8486322008206566809616),(1096,1360112928807968785),(1097,9187564039927443767453),(1099,9150666050929376960608),(1100,9150621011629736509529),(1101,9150666047626010296409),(1102,9298244509318241714379),(1103,102815008792729),(1104,1026924630164873355),(1106,127008761045127),(1107,8634112154473641828406),(1108,576514084792107040),(1109,4722722293080878473238),(1110,576514084523606048),(1111,8855473062466563088465),(1112,8855148803293056737310),(1114,4722884455657577693222),(1115,127007486197902),(1116,7600900817820719300686),(1117,9150675063626660593871),(1118,13960339591),(1120,8412670175645416308881),(1121,68916594069877852527411339),(1122,1080949679992873053),(1123,11142315362309506523183),(1125,7158178969948368552070),(1126,12322906979729724809230),(1128,1360145915297783822),(1129,91280762353413126405472270),(1130,1558304301116940314),(1132,14027399318),(1133,136905507012789),(1134,10551974489564368805902),(1136,16175079631),(1137,10671571097),(1138,10671562894),(1139,12550660243),(1140,113811198828698),(1141,614090802635468669987398058016),(1142,103914453311518),(1143,576519581544865806),(1144,16175079625),(1145,6862873421734660751393),(1146,3449143),(1147,2842939),(1148,3416379),(1150,138548264124550),(1151,1008886590141939808),(1152,6862904954082770862138),(1153,1135011022429913244),(1154,70374918864922),(1155,1139536065151492290),(1156,136901814566936),(1157,576519582752784426),(1158,3481903),(1159,67705712620638843091812430),(1160,7158124910807975280774),(1161,11142549551689152978971),(1162,128654538793098),(1163,1053929179525505054),(1164,3514655),(1165,2596396037224760788993072257359898),(1166,113812004135051),(1167,16979828793),(1168,14315123807345938333762),(1169,102816418201768),(1170,139100771524753),(1171,87421510426771),(1172,139104933011640),(1173,73148535509391543813816477),(1174,1597590),(1176,3416411),(1177,1932103069383385102),(1178,114363102470286),(1179,2040037),(1180,576478346570022926),(1184,128102769434758),(1186,100957333674368742474727496),(1188,1000289707918863523600560095266),(1190,121508384153736),(1191,13208413754460270542886),(1192,8633913992245169840270),(1193,8633787858466026315806),(1194,1058459725174530187),(1195,576478346570055702),(1196,4722803380417313579025),(1198,576524531696156754),(1199,100953939941889616323723278),(1200,576493741612089370),(1201,4722848401019082522671),(1202,1080987070167130256),(1203,1116994424628682904),(1204,67705712670180088998838368),(1205,11585037195888675905567),(1206,8117274542246028501131),(1207,127008761307302),(1208,1058459725174284427),(1209,29922832695026112912244742),(1211,6862832853051513225232),(1212,87421510336535),(1213,3416435),(1214,11142315338119445266446),(1215,70371898638374),(1216,1612416773058781282),(1218,8892357580805304344770),(1219,13208332681418425950255),(1220,113810125013127),(1221,8264857500385557954656),(1222,576517380843626510),(1223,8264979077780931534899),(1224,13651108582383788974135),(1226,115462009725075),(1227,896339316432720334320329678878),(1228,990879339733221515),(1229,576514083785015322),(1230,1612398074918617126),(1231,4722722284834474082321),(1232,8523413689381267292294),(1233,10551893412126692392977),(1234,87421711663243),(1235,7140022271288023457899419850735648),(1236,4722884429816101527578),(1240,1368199),(1241,576493190044180494),(1242,837768498012889146),(1244,1026942225236975816),(1245,13892837511),(1246,7140032177226189380179675566579744),(1247,10671538323),(1249,113812742332555),(1251,195),(1252,1974318),(1254,131953543463056),(1255,102266796662930),(1256,10552672604139849646127),(1257,779209057533853835),(1258,9150666051479267647654),(1260,190225578688538),(1261,1116996073896181912),(1262,1040445326396350602),(1263,1843293),(1264,87421510361227),(1265,8117274542246028517515),(1267,1843405),(1269,12322934006825047416849),(1271,1507501),(1272,932353984919879819),(1274,559611466383555490753245397094),(1275,6715398548333900587023),(1277,12987084341975443939360),(1278,10551803340134145040398),(1279,544757393989323757898312097932),(1280,127007620407462),(1281,10403102867),(1283,5866744738157469376545),(1284,1134993977985212441),(1285,127007687565462),(1286,1085494518957596854),(1287,75264524642111064458494120),(1288,114363102093451),(1290,900821639964467334),(1291,73450766869705863225000038),(1292,13577312604388730871887),(1293,8264992619920727711840),(1294,1026924630164873363),(1295,576490992228941846),(1296,66800715464475091397607563),(1298,16980050077),(1299,4722884429266077171738),(1300,1035913683047768091),(1301,6789090952341408063623),(1302,9150269686871960772624),(1303,923349533773119624),(1304,932356186828890247),(1305,115462614106247),(1306,10671472663),(1308,109960827576454),(1309,10067452039),(1311,2089335797133173826439968242941962),(1312,289712427268365160154757873716),(1313,13208413754460270772294),(1314,15369437304),(1315,12322780866295170981919),(1316,8412557568608946045081),(1317,13097638680886774136866),(1318,76171514204273961842016477),(1320,1008893188419747873),(1321,1558296053571608607),(1322,8486511167094544711713),(1323,1121529362283692178),(1324,15503868111),(1325,1080987069696835665),(1326,10671538315),(1327,8929264576999940276363),(1328,113810125045905),(1330,136904500019371),(1331,6936809037162194616460),(1332,14295441555),(1338,11437499272096421175334),(1340,131957033582792),(1341,1540153),(1342,15369625702),(1344,1080987619453108368),(1347,8855450578560132645008),(1348,127558852821199),(1349,15503843478),(1350,1666466560019808338),(1351,499769),(1353,1080965077316993168),(1356,1228883),(1358,10671595667),(1361,66498742345067553988214924),(1362,127558852665510),(1363,680007),(1364,13060772240176380764199),(1367,16242237641),(1370,14094164121),(1371,9335079443521531822237),(1372,1666456664415027250),(1373,111611101692043),(1374,1049439879589732502),(1376,127008760782983),(1378,16242041033),(1379,554645197788273402609268301841),(1382,1228871),(1383,1630361895557636173),(1384,15503376519),(1387,8855450582408893153424),(1390,16242057417),(1393,679959),(1394,1008919573410086987),(1395,15503450247),(1396,10671570959),(1397,8560329705972183711912),(1400,15503794326),(1407,16712007833),(1410,8486511180284925698087),(1413,10671562835),(1414,1612416766616059942),(1416,16712081577),(1417,8412728729037641891997),(1419,113812742193227),(1422,927828394320977935),(1423,13577380161131920351249),(1426,102815008792726),(1429,1135030262004154401),(1431,8634112112688173015079),(1434,837768498281513018),(1435,96217938993287),(1437,56826413423925238221193362),(1438,133055739748507),(1439,810742502202261534),(1441,127008760971335),(1443,138548934877277),(1444,8264857502583775559738),(1447,9150287705671201398812),(1448,1008908581582118970),(1449,91819892392071),(1451,102266325909520),(1452,788217355763310608),(1457,138553566331036),(1458,6936818046562083356826),(1459,56826413423925238221193367),(1461,828755250840281223),(1462,11745353863),(1464,828755250437603476),(1465,138553297805468),(1466,138553498763357),(1467,138553566240924),(1469,905307647808536721),(1470,16712097973),(1471,1896078671618916402),(1472,16980582581),(1481,5829855740962542395422),(1483,1080981022584717456),(1484,138554169221195),(1490,13490110601),(1492,851272699154243614),(1495,1121498023584841758),(1498,136901748301977),(1499,6789158515682003042448),(1500,132503366434870),(1501,8855364996965891448886),(1502,100067638911030),(1503,828761847775830152),(1506,16712007861),(1507,6715331001493094588470),(1508,13208386729564038815782),(1509,102265051635847),(1512,932347937874485393),(1518,9150666051479267508390),(1524,96217938968721),(1528,125356406595726),(1529,87421711687819),(1530,1116991675178483832),(1534,1630361895557521450),(1535,824254949747802251),(1540,124806650757288),(1545,1135041812513841332),(1554,86869069873182),(1555,16711999657),(1557,11437499272096421175318),(1562,1053941280395296874),(1565,1026919682631098536),(1566,927840490828922958),(1567,8486430115490425069607),(1569,1950117466483318798),(1570,8633913996085943459883),(1572,66498447197157976588845200),(1574,8264843986837359870045),(1575,1008905284121591904),(1576,86871888060443),(1578,702645114417979425),(1580,1026944423119003793),(1582,12147990681),(1585,117570471175457090184601610),(1587,103915996782742),(1593,549957784193497929607120731413282958934050),(1594,122406174417886809864421391),(1595,16712106137),(1597,11585037196439035723823),(1600,10551893426971173191711),(1602,1139536065151385745),(1605,932341341542989959),(1607,136905372786872),(1609,139104932503705),(1611,1080949679992332315),(1617,138550947602459),(1618,837769589873172507),(1620,8117526745474831425676),(1621,6789217056979600720008),(1623,8264983604474263158880),(1625,995412625906122888),(1627,1080962878159519856),(1628,14942159969718018203654),(1632,108203104088588605979025455),(1635,128650914431082),(1638,6862837367096501084191),(1641,16980025497),(1642,7600896314764337471503),(1651,711654513232846881),(1654,9150422813660022513722),(1656,810742502202146832),(1657,54408008319310178454085665),(1658,6862837345655286128655),(1668,7600761203479598972961),(1669,8855139800492855271457),(1671,56826155056903920744022156),(1672,113261308289105),(1677,138550546071697),(1679,1080965076914143279)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574694 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10a070c2d906bd 0x81603b815d84f6 0x38606282e101c2 0x139456e8937095d) (w 0x177c18b81e909c2 0x9f4070820506be 0x31606280770086 0xa0413e85f70575)) (q (w 0xd3c1a980770086 0xa042bf40c5818a 0x38606280770086 0x86a102c0771391) (w 0x9f410280c504f6 0x1de07080770086 0xbda018c0310185 0x502062c0010876))) (q (q (w 0x38611585470452 0xa603b80890051 0x2cfa044c1bb0e5d 0x1dc364420584ca) (w 0x97c12e8aa2841f 0x6241fa8c488437 0x1e9a114c2d505a6 0x9a450f422b8bf6)) (q (w 0xaee03b8a27053a 0x68c0d2814301f2 0xb6638882d380e2 0x176a16ec2d31005) (w 0xb6438742f3961a 0xb743f542d98156 0x2c7405582d900fa 0xb765c9879085b3)))) (q (q (q (w 0xbde2f084f515d5 0x16f217cc5a30001 0x162427a43118b12 0xcd62ce80008663) (w 0x117a15cc5890571 0x1dc26c43758b12 0xf9e03b85ce876f 0x21f5c4590001)) (q (w 0x1dc2bd43f388ba 0x115e03b84da87eb 0x24e222cc0770af9 0x1dc454445d80ee) (w 0x11d603b865e88bf 0x10b225ec5890ab9 0x1dc2e6442d80ee 0x136603b863a8993))) (q (q (w 0x1bea26dc0770df9 0x1dc2d044f380ee 0x13e603b85fc89eb 0x2aba288c07712ad) (w 0x162444645338b12 0x14f62c48adc8a73 0xe522a0c5891589 0x1dc45643958b12)) (q (w 0x154e2c485628a8b 0x23ba2aec5891679 0x1dc45a456380ee 0x15ee03b895c8adf) (w 0x17ba2bec077163d 0x1dc4b0457f80ee 0x163603b89628b0b 0x25fa2cec9290001))))) (q (q (q (q (w 0x1dc4c645a180ee 0x16be03b88aa8b47 0xc4a2d9c0771335 0x1dc4cf431380ee) (w 0x16fe03b89a68b7b 0x5122e5c0771351 0x162445d414580ee 0x11a62c484688b9b)) (q (w 0x26f22e7c0771365 0x1dc3a945d580ee 0x16de03b85b68bbf 0x22cbc0770b2d) (w 0x162417845ab8b56 0x31e063800085e3 0x24121bdc07706f5 0x1bbc00045e580ee))) (q (q (w 0x14562c485148bcf 0x1a822f7c07713f5 0x2df400045f180ee 0x17ee03b86b08bef) (w 0x289a2fec5891825 0x1dc08b45ff80ee 0x180646d8000822f 0x196a301c0771215)) (q (w 0x1dc182461980ee 0xae03b802a860b 0x2318c58914ad 0x1624073421f843e) (w 0x1dc36f40e780ee 0x192e2c48a5e8c77 0x23aa236c58908d9 0x1dc034464d80ee)))) (q (q (q (w 0xb3603b82cc80d3 0xeb2154c0770551 0x162452643ad80ee 0x194e03b87d48c9f) (w 0xe2a32dc0771235 0x1dc2b0438b80ee 0x197650b80008ac3 0xec22cdc59b0001)) (q (w 0x162407243b180ee 0x197e03b895881cb 0x24aa330c0770cc9 0x152c00046658b12) (w 0x152e03b85f28003 0x12fa2f9c5890e6d 0x162417b407780ee 0xbac47a84da85ef))) (q (q (w 0x162656b8374897f 0x199e23f84510bc9 0x1ad427a84231265 0x239c00a86e90f4e) (w 0x1904038809d0152 0xa042f48b6d0346 0x19ae2f188fc8cd3 0x19a40b38b6d02d2)) (q (w 0x128449884f28cd3 0x27412386568d13 0x107c107409d8006 0x1a8614e84be848f) (w 0x1be2351c29d08e9 0x20f4353c4f909d2 0x156c30c46b19076 0x8b42aa86b1045a)))))) (q (q (q (q (q (w 0x178c43e46198ab6 0x1aee2aa86190d63 0x55c2ff80ab0fe9 0x28943b446bd8f16) (w 0x30ac0a682fd0d93 0x1af45ff87f50bfe 0x198c2f582f101f2 0xc005805d09b2)) (q (w 0x1aec1268249101a 0x96c2aa822d0c32 0x1aee32a84d88c33 0x146235ec2810ad5) (w 0x15ac365c58104e6 0x96c12486190662 0xa0412446df8aaa 0x1462377c55504b6))) (q (q (w 0x140c53245818b02 0x7ea2fac6df0bea 0xcc437785f504e6 0x155412d82490c32) (w 0xcc4076858083f7 0x15ac12180030c32 0x96c2aa81fb0bc6 0x1b2c12540ed8156)) (q (w 0x178c2b586190662 0x96c2aa80ed049a 0x92415b86bc81db 0x3b4391855504b6) (w 0x20342b7880a81db 0x1e0c45883f483f7 0xb2431d42438f1a 0x136430d829918f6)))) (q (q (q (w 0x92e2918bc88493 0x20344058cc10fc9 0xd7c53c83e4849b 0xf96359896884b7) (w 0x203c40285b91005 0x15ae13f80428aab 0x16060d1814300d2 0x10c08c867d00d1)) (q (w 0x160404780970d8e 0x1d643ab8769053a 0x31543598083036e 0x178415b85e319ce) (w 0x1a22c0c0ab099e 0x280c0b845f5853a 0x239408881a100ae 0x1de42c085e30c33))) (q (q (w 0x7f22c0c757035a 0x1acc3cd41fd8a5a 0x1c3c296ca9d17e6 0x19f60d881bb0ef2) (w 0x116429f829903f9 0x311403486550db6 0x10c26c84f90852 0x93c13d87f70e1e)) (q (w 0x1ddc3fd8bb9177a 0xadc399890918ba 0x1f943cc87ef0bc2 0xd7c33e83550bc6) (w 0x11fa0fec58106aa 0x23041df45818aba 0x1d5c38784b5156e 0x1fa43f681ad0366))))) (q (q (q (q (w 0x77a1dfc7790fe2 0x1fa41df842b190a 0x44446c43bf8fe2 0x89c05e88e48cfb) (w 0xe1c2398cb3027a 0x1fa41df81110cfa 0x1fb21dfc3f10fe2 0x2adc2578757036e)) (q (w 0x1d5a1f8c7e90fe2 0x6dc3bc870f0a5a 0x1c3a296c1b10376 0x12cc3ab81b5088a) (w 0x1ccc1f8852d0fda 0xd7c1a78bbc87e3 0x1fb2296c2830eee 0x1c3c1df81b909ca))) (q (q (w 0x11da1dfc3f10a5a 0x238c3f9811115a2 0xa143fb84290a7e 0x289418f87770ff6) (w 0x1fb41f881b30ef2 0x11de1df87570966 0xd541af83151779 0xefc3ab84770e1e)) (q (w 0x32143f643bf87e2 0x1fa43f88757036e 0x15b21f8c52d0e66 0x17e40c485e107f2) (w 0xa3c5de82d705aa 0xefc1aa8283144a 0xc4415b43f187e2 0x11de27087ec8623)))) (q (q (q (w 0x1fd40c2814303f9 0x1ccc3bb85e104be 0x289427087ed0376 0xfc438783bf06aa) (w 0x1d5c0dc847683fb 0xefc1f8870f03fa 0x155a1dfc7fd03fb 0x25341de803f017a)) (q (w 0x2f6416831f09ca 0xfc60f586bb04dd 0x138223bc07108b9 0x18dc26c452d9626) (w 0x6945e381a28aaf 0x14f4063467d80e2 0x1fa427085790866 0x15fa35dc4e50fe2))) (q (q (w 0x168a35ec80516a2 0x1c42d146cb80fa 0x1b7e03c85a28db7 0x32ca377c14d0edd) (w 0x1bc6239813d142a 0x76173801d05c9 0x1bd63f285cf0ef1 0x4f418a831b0021)) (q (w 0x3ac0bf80db043a 0xa1414785b100de 0x1be600584b706aa 0x1be437dc28f14a1) (w 0xc5418d800c8df3 0x23fc0d980148dfb 0x1c0c14580068e07 0xa3c037817f01de))))))) (q (q (q (q (q (q (w 0xd5425b86f902e6 0x5ce14286fb061a 0x5cc186c6fd06bd 0x21cc14286fb06aa) (w 0x5cc1d1887282e7 0x21720b9c21d0df6 0xadc2f080430bea 0x6cc38d827f02ae)) (q (w 0x21243c385e3166a 0x7f40f381e103ca 0x55c2fa421d8156 0x1be659a8c350747) (w 0x31743a283a30e69 0x9943f146fb8df2 0x7f437d804304fe 0xd541af82210156))) (q (q (w 0xe8c02146fb8362 0xa0c13d871f0e22 0x2ac0fe81b30df6 0x13a454c85928747) (w 0x7ac07c86d10f12 0x198c37082e508ea 0x136426d8387053a 0xe8c3bf877b0f16)) (q (w 0x17841af833105fa 0x2ac0fe85e3056e 0xd5425b84b5043a 0xb9613e8b3e843b) (w 0xd7c11082d50019 0x12de15d802a8747 0x20140ab87e30086 0x1d92368c18b0966)))) (q (q (q (w 0x1e8237dc7410352 0x12ac37d86350352 0x1bee0c582df01ea 0x4040d885e30da1) (w 0x1b4637d80ab03fa 0x1d1c2f180a30e69 0x10c0b984a30da2 0x62c37d84b30fc6)) (q (w 0x5ce47988048147 0x1e7c14e877508e9 0xdd45f986b30bc6 0x289417e84b5153a) (w 0x1bee50388fe8da3 0x1bea29ac535034a 0x12cc29a847f079e 0x1b4425a8a9d06ea))) (q (q (w 0x1d225ac0ab03fa 0x57c4d2804f14ce 0xd5454e8a25096a 0x12d410e8782896b) (w 0x262a25ac4b30146 0xbdc28946d18232 0xcf413f828f13b6 0x2cd40a6829d0b0a)) (q (w 0x141428087650bc6 0x12d40f3837f03c2 0x161614180ab03fa 0x321425583690979) (w 0x14f427243698b0a 0x1c6c38984af0957 0x12ac3a74585836a 0xda631a83690b0a))))) (q (q (q (q (w 0x11d2255cce70f05 0x7f41a7835f05fa 0xa3c2db45858156 0x25c15883b10256) (w 0x6840d2814300e2 0x239c08c875907de 0x4ae0db875b0ec6 0xa742c2828919e5)) (q (w 0x6940b480f90eb2 0x4ac363808f0346 0xa0c05581fd0d66 0xda425584a3036e) (w 0xe2a095c0a3096a 0xfbc0d081430bc2 0xaec1d8438b8da2 0x211c05581fd0562))) (q (q (w 0x3e413f82b19032 0x68c0d281431692 0x4ac359838b011e 0x12d41b484ab0946) (w 0x12d41b480830146 0x1cf40da87608147 0xda40518c550e2e 0xf3c5a440a3896a)) (q (w 0x4ae08881a111ca 0x1eac2f085f51099 0x5e45b84369862a 0xd7c1a9834f189e) (w 0x50c2ae812b06d2 0x7f405181110342 0x5e409e412b8156 0x5e652881110342)))) (q (q (q (w 0xda667881b90a9d 0x28c1af834f02f1 0x1d640dc871082f3 0x1da40dc871e8717) (w 0x50c1c5829d00d2 0x17842f1804311c6 0xc6c18a836904f6 0x2ac0fe812b02f2)) (q (w 0x241a095c0a314a2 0x17c403882d904ee 0x178c26c82f70caa 0x9ec2f087db0086) (w 0x2ac0ee81e5050a 0x6e641680a282f3 0xb4c2f088d110b9 0x7a459a82910856))) (q (q (w 0x5e426c86550372 0x28c09580bd19a6 0x6e605581fd04ce 0x2cd40a68b0b0bc9) (w 0x6e4021827d0a9e 0x2f466981790946 0x5e434380a30256 0x2f609580a3017a)) (q (w 0x77a0bcc3310a35 0x6e609580bd11e2 0x12bc31581ab0e35 0x2f435681b90e9e) (w 0xbdc24840bd8256 0x10ec2f2845104fe 0xf464285010296 0x11143a780ab0946)))))) (q (q (q (q (q (w 0x111431589c70146 0xd3c627403d817a 0x7b4137412b84fa 0x6460c88c630c1a) (w 0xd0419f8233096e 0x13642e585ff0caa 0x20140a4827f0fa6 0x6b43d488471032)) (q (w 0x6e649280ab03fa 0x163a0efc32504d9 0x163411784eb0f5e 0x183c35b81df0652) (w 0x63c0a781f503e6 0x12dc23a82eb02a6 0x186c3318655053a 0x53e26d86e109b2))) (q (q (w 0xb2453a8aa90b1d 0x183c0c886b7058a 0x172c2ff822f0466 0x41c082818d00d2) (w 0x195433186e1029e 0x53e14e84d909b6 0x1d640a787d90085 0x6e43a887630eb6)) (q (w 0x54e49280ab03fa 0xf40a98315028d 0xa2409780a3017a 0x2f4051803d02a6) (w 0x342c2908246817b 0xc5c1af828f07b6 0x51e37084da825f 0xfa01ac0350271)))) (q (q (q (w 0x2efc0bf8181032e 0x14c11f800d01de 0x54e0ab85ca80a7 0x145c41c838903fd) (w 0x140427f885914fa 0xe245218866831b 0x13a41c284bd126e 0x217427c8693031a)) (q (w 0x217c26d86bf0bc2 0x1f1c15b850101a2 0x3460f381e503c2 0x195a0c6c0ab0cfd) (w 0x11440388a891466 0x166405e81170786 0x128c259874f14a6 0x10c19e822d0bf2))) (q (q (w 0xadc37c85cb0bfe 0x55c2f084f31262 0x2cfc43585e31012 0x7841bf84ff03ce) (w 0x140c28081e50a0a 0x34442480ab0fe2 0x172c5478c2a817b 0x6940a180f90323)) (q (w 0xadc3f880a911d2 0x136433185e31012 0x1a420cbc0ab017a 0x63411a82d306f6) (w 0x202442e81970086 0x79c2f185e1056e 0x2ac3f881e503c2 0x19a402140bd817a))))) (q (q (q (q (w 0x13643318190831b 0x79405e87c68323 0xc8205ec1e703c2 0x2ac0f081e7126e) (w 0x83c20085a2832f 0x7d45228523129e 0x10c3f884db0d7e 0x6e605580bd1072)) (q (w 0x3e40efcacd129d 0xbf40cb82e90bba 0x136c33186bf0372 0x10c3f881f509b2) (w 0x1b2c38d41978156 0x140c2808587088e 0x34442480ab0fe2 0x65c42f80bd1072))) (q (q (w 0x2bac42c41978086 0x2ac27f8501032e 0xdfc543419783c2 0x2f406888490706) (w 0x2f60cb827f0ae6 0x217a068c281032d 0x1f8205ec0d1017a 0x34605e85431186)) (q (w 0x65e04888c10821 0x4320dcc07908b9 0x43638880f302ae 0x141c3258a010cb9) (w 0x15402f818083c3 0x65e05e819683cb 0x79e22e8071082d 0x20520fec2b711f9)))) (q (q (q (w 0x3e408680790d16 0x11e401384170786 0x2ac09285b10f26 0x10c2f4845101be) (w 0x22f44b285e10502 0x12f406f80ab024a 0x1272086c4790126 0x20520ffcb750ba2)) (q (w 0xcf43fe8ca30dba 0x23e449881ff02da 0x7fe22880f30c5e 0x7fc021895511f9) (w 0x12f4235846f0bd2 0x91e23b841483ff 0x25b20ffc1ff0f25 0x9de1eb841700ae))) (q (q (w 0x9dc16cc7030d05 0x17840ff427794a2 0x3e4086811304ee 0x11ac23780df0156) (w 0x43623c8093097a 0x44c0ffc5e111f9 0x328c288427781be 0x17843c985e901f2)) (q (w 0x1dec0d8873485ef 0x54e0a98792864b 0xc8c0a9833d02d9 0xd24010415399ce) (w 0x339c0a983250043 0x9dc09287cd08de 0x37c235810d0bc2 0x12f417b80ab077e)))))))) (q (q (q (q (q (q (q (w 0x1a220a9c09308f2 0xca61a481830286 0x55c36e88f70941 0xca40b68805067a) (w 0xf0c0a9878301ea 0x9dc0928027082e 0x37c22882f7077e 0x12f4235846f0156)) (q (w 0x4344b884790126 0x6cc0dc410d88f2 0x30a0a9c71d1096 0x11e406f8683004e) (w 0x18413c41b9821a 0xbde58b849a84ef 0x1e42194c2b70f25 0x92c29082fd0bb2))) (q (q (w 0x10c0fa8cc105d2 0x164c14e877b0246 0x6e4194846d12a6 0x37c22880f90f1a) (w 0x1afc26c86630f16 0x1de43c484db0dc2 0x1e4a0dcc10d0156 0x164c14e877b0bc6)) (q (w 0x136c370845112a6 0x261445e8682867f 0x6e419f83eb01a2 0x11e406f836d0f12) (w 0x2f40558779021a 0x277450083e281a3 0x11e402d8507087a 0xc9c15241b986da)))) (q (q (q (w 0xbac0678357057e 0x198c250849b05d2 0x13d426c86030d4a 0xe941dd8a8909ce) (w 0x22dc1f181eb0786 0x1df43c2845103c2 0xdb41f585070f06 0x7861f88042819f)) (q (w 0x1474107c521041d 0x33c038833703c2 0xfac4c2878d0372 0x2ac3bc80df01f2) (w 0x16c20c810d0f16 0x2f41b680d108f2 0x1e4c6498bf080b7 0x283405e83310b9a))) (q (q (w 0xb409289a1066e 0x34402d833112de 0x16e08680ab01be 0x195a067c3311419) (w 0x84c05080d180c2 0x84a067c2a7019e 0x33c4b2827f1342 0xcc4055802d0f76)) (q (w 0x11e425e8381021a 0x33e0508276805b 0x78607989e306f1 0x6040f2804f082d) (w 0x127415d8b508303 0xefc0c085d10336 0x15c4f8419b83c2 0x13d448c86a50336))))) (q (q (q (q (w 0x114407c80cf0086 0x12f4235846f00b6 0x2ac086802d08f2 0x136c14e8b7e819f) (w 0x1ba4354879f09d2 0x33c1ec8a310f36 0x12f41c080df08a2 0xcc4016896f08f2)) (q (w 0x79a016c0ab021a 0xe041ec805b01f2 0x33e0868479097a 0x10442d8802101e9) (w 0x248a010c0270226 0x840eb81d903b6 0x16c1b683d9019e 0x11ac237838101be))) (q (q (w 0xb40868479097a 0x33e0b281808043 0x29445ba809105ed 0x13d435285e3019e) (w 0x17ec20c87ba819f 0x50c0c085e316ea 0xb401080cf0a22 0x12f41c0846f08d6)) (q (w 0x43423c845101f2 0xec1c3402180b6 0x2440cb83d300aa 0x33e0108722805b) (w 0x65c033803b1371 0x2f41b688c10122 0x24638a88908077 0x10a0c0c0f9048d)))) (q (q (q (w 0x246403880f301a2 0x34600184f508ba 0xf8c1dd83351511 0x230406885070142) (w 0x34605e83eb06da 0x344021855701e5 0x3e406781811182 0x841f5805b021a)) (q (w 0x2f4055836d08f2 0x19540488726819f 0x3bc5f8409189b2 0x2f405085c503ca) (w 0x344048804281a3 0x4344608a51056e 0x11e401083eb00b6 0x37c001812506da))) (q (q (w 0x24605e80ab019e 0x1b7c174891f0e4d 0x344021815303ea 0xb426c866314a2) (w 0x16c07c80910736 0xdb423c802107d6 0xefc06f8003024a 0xb605e80ab019e)) (q (w 0x65c01d83d30975 0x4d41af403b86da 0x17c25c835502fe 0x24652883d300aa) (w 0x2012068c5990e21 0x6cc03c884d11a2 0x1364352865501a2 0x2442e2804309ea)))))) (q (q (q (q (q (w 0x114401684a30076 0x841f5805b021a 0x2ac001812508f2 0x8439180cf01be) (w 0x1c0c08985b0805b 0x117403880c28077 0x11e406f80f90076 0xee016805b021a)) (q (w 0x9c3e58a2f07b1 0x2304016810d0046 0x841f5836d0076 0x1c8c3cf4023817a) (w 0x3e401185970123 0x84016805b01be 0x230423c84148047 0x841f5836d0076))) (q (q (w 0x8d4048405b817a 0x9c37486a906f6 0x37c021805b00e2 0xfac01681b9021a) (w 0x2ac01183bf0042 0x8404d80c28043 0x11e4086802d0076 0x1394235816e8043)) (q (w 0x8e05e836d09c2 0x11e44e140218042 0xee0908020805b 0x1c3c3ab84a9040d) (w 0x2aea02dc7ed0fee 0x37c47e4091813e 0xadc4e18021023e 0x26e0108479097a)))) (q (q (q (w 0x26c1c0809107b1 0xf5c0ff40918042 0x8406f811f0122 0x26e06f81fc8123) (w 0x26a067c02d0041 0x26e01080cf023e 0x10641318c4d0afd 0x2640ce809f121e)) (q (w 0x11bc2358417081e 0x26c1ba811f0702 0x37c1fe809108f2 0x281a048c0230042) (w 0x23fc04880210132 0x1e7a04dc0df0046 0x44467940cf8d42 0x26c06781a302c2))) (q (q (w 0x76401188ff01f2 0x7d41b681db03ae 0x10c01d8091077e 0x26e01080df0416) (w 0x67420b83c30941 0x33e01084510286 0x1c44be80930dd1 0x195423c80cf0346)) (q (w 0x1e7c27a84d90d4a 0x2441df81f50e46 0x37c10580430076 0xec4fa809b0042) (w 0x37c0e780210416 0x840168021023e 0x1ba40fa856e8043 0x32016c79b0d52))))) (q (q (q (q (w 0xee05e828318ba 0x2f41a486c30f2d 0x9fc13e80528123 0x195c02e823f0dfa) (w 0x8400180ab14b2 0x2f4050800f0a5a 0x26e010847a80a7 0xbac14e8ccd1009)) (q (w 0x54c07983bf03ea 0x136c47a84f51232 0x1dec0fa832c8143 0x23d405087890ef2) (w 0x55c25b40a189b6 0x33e3c487f31016 0x2bfc407894f1025 0x143c1758521053a))) (q (q (w 0x165c3bc40d183ea 0x33c06883bf0fca 0x2ac26d86bf11ea 0xa1402b844e81a3) (w 0x97c141817f0312 0x2f41af81350dfa 0x24c27882f881bf 0x2ac4e780d101e7)) (q (w 0x3c42e0834901a3 0x169c14582230282 0xd541a886fd001a 0x26c1c48c5d01be) (w 0x10c007852d01f2 0x8452c812500a6 0x26e05e80ab0006 0x3441c384711951)))) (q (q (q (w 0x24423d83890726 0x3e405e8a590156 0x1541e9805f001e 0x26c09280530086) (w 0x14e05580030042 0xd341a8828b0019 0x150c1c380f102fe 0x17c1e9805500a6)) (q (w 0xc092800f0136 0x502029c0bd0156 0x2f445040558446 0x88c048c35f00bf) (w 0x2ac0018125026e 0x5044e986fc8137 0x2ac00181250136 0x168c35d409b817a))) (q (q (w 0x28629980cf0142 0x612067c0ab16cd 0xe1a068c06b1442 0x8b406780d10142) (w 0x2ac26c865504da 0x28605e800f01f2 0x19542038c3f04dd 0xe5c27a84d90d2a)) (q (w 0x296c1c383c10712 0x614270806b0896 0x2c458e80a1018e 0xa24112827d0086) (w 0x14c00789ef001a 0x3c40778133026a 0x2ac00181250136 0x168c43a406b817a))))))) (q (q (q (q (q (q (w 0x2c741aa80ab0ffa 0xe5c29d40a18086 0x1384225805f0142 0x13d434a82f48143) (w 0x37e0218b1d01a3 0xf5403180ed07f5 0xe1c22580b101be 0xd5400784e10142)) (q (w 0x4cc029827d017a 0x2ac001812501e2 0x1ac0bd817d00be 0x1ac02f82890136) (w 0x5dc37e805480c7 0x15605e835100be 0x1ae3bc83bf08b9 0xac23a829d0ef5))) (q (q (w 0xbf409a816d018e 0x1540a1835f01f2 0x494029806302ca 0x3e403580ab0006) (w 0x9ec186406b8156 0x2c74035409b817a 0x14c02a809b0086 0x2ac001812500c6)) (q (w 0x1ae05e8c5880a7 0x154096803b00a5 0x2ac001812500c6 0x24414286fc8077) (w 0xc092803b0516 0x76201dc0bd0156 0x422029c113138e 0xe1a02ac2d50452)))) (q (q (q (w 0x2f44834063817a 0x26e05e84ae8123 0x10fa050c0bd02dd 0x2f400840b1817a) (w 0x3605e800c8023 0x2ada003c0bd000d 0x2f405940df817a 0x3b605e84408167)) (q (w 0x9d2084c0bd1371 0x2f45f8410d817a 0x49605e816a8243 0x15d2096c0bd1875) (w 0x2f42d54133817a 0x4de05e8578826b 0x49a0a0c0bd1909 0x2f421a4127817a))) (q (q (w 0x5ae05e88c082a7 0x16ea0b7c0bd0405 0x2f4327417b817a 0x60605e8a4882fb) (w 0xa1a0c2c0bd141d 0x2f450e4197817a 0x35e05e80d68337 0x1a720dcc0bd0cc9)) (q (w 0x2f429641e1817a 0x2f605e83a283cb 0x215415b833112dd 0x2c14136807d106a) (w 0x13642d0865503d6 0xa3c0218717046a 0x2014055884d0502 0x25c572830a83cf))))) (q (q (q (q (w 0x213427a869500e2 0x28d417441fd906a 0x136c47a895103d6 0x7f20ffc0ab0fda) (w 0x79c0ff884f0152 0x7f442741ff8cd2 0x19a40ff88e903ce 0xd7a0fec1ff0346)) (q (w 0xbf4095c27b0256 0x286a0fec85503fa 0x7fe13d835f04fa 0xc74101c27b189d) (w 0x84e42a812b062e 0x1fb415b85e3131d 0xc5415488550156 0x80c10980ab03fa))) (q (q (w 0x7ac55241fd8442 0x7f409588548407 0x9ec62e82e48257 0x84e2f1883083fb) (w 0x89652c80211515 0x51c1b283671321 0x20c20a3c2130ffe 0x1f9a0a3c147056e)) (q (w 0x1e520a3c1470156 0xcc2109c08102aa 0x164a114c7230bd2 0x187a11fc50b086e) (w 0x1c43d386831222 0x117c0518792848f 0xaca131c4a305ba 0x290213aca9d0d66)))) (q (q (q (w 0x9de0a384a7094a 0x6bc42a806b0e4d 0x20cc3c98a090362 0x41c10c82e6850f) (w 0x1534129823b0c8a 0x13a42c584990c06 0x1afc47a84f30d9a 0x51c0a8815509b6)) (q (w 0x84c63183568433 0x151422f8919083a 0x152a152c14709ea 0x51c26883570752) (w 0x7e4113813c854f 0xc5465b422781d6 0x2bc0d142a98636 0x2440a080ae8567))) (q (q (w 0xaee0058013000a 0xafe49380e31569 0xb964628d0b076d 0xb9e4d084511571) (w 0x1aa17ac119137d 0xef427242f78026 0x42c0fc8227007e 0x20fa002c00505ee)) (q (w 0x210400981e50b7a 0x1c840d780ab0fee 0xbd43c680050e8e 0x1442002c01300d6) (w 0xbd43c68005192e 0x1e34187802a807f 0x6ac390843b0ad6 0x1464b876b007e)))))) (q (q (q (q (q (w 0x139201fc2f50f1a 0xfc07c82278266 0x6ac03d8116807f 0x1dac41f803f0e42) (w 0x1617a878d000a 0x4c00280911105 0xfe0a38236800b 0x183a03dc1470c15)) (q (w 0x51c3084237828e 0xbe60a3837285ef 0x1a02185c1471241 0x51c302430d828e) (w 0xc760a38608861f 0x8ea196c1470aed 0x51c51f423b828e 0xcde0a38c74866b))) (q (q (w 0x13ea19fc14718c5 0x51c65c4365828e 0x5160a3814486cf 0x232182c1470609) (w 0x51c32d408d828e 0xdb60a3856086d3 0xd5a1b9c1470761 0x51c2444357828e)) (q (w 0x51e0a3814e86f7 0x174207ac18b01e9 0x2c01d414f8316 0x3d607a84aa8077) (w 0x276a1bfc0ab139d 0x78c10d43818156 0x78621c81e08437 0xc121c1c89309c1)))) (q (q (q (w 0x2c03a4305835a 0xa86150806880eb 0x1c421c2c4190afd 0x1a6c4fb871f0bea) (w 0x10c27a89190f2a 0xe2e187830a870f 0x32aa1c9c52908a9 0xa2414187c702f6)) (q (w 0x2cac0d987270066 0x18c4f3879310aa 0x166c41988fd0ca2 0x11fa019c2870e9a) (w 0x101a019c03307e6 0x61c40a4397959a 0x1f1c0218147062a 0x21a4144827f0506))) (q (q (w 0xcc05587fd0f8a 0x1c9c0d8874d035a 0x1e4c4f388550366 0x18c1cc88fc8737) (w 0xe6641980f101b2 0x18c0128a6911f9 0x11fc1cc8b7b0276 0x20cc1cd8b2b0906)) (q (w 0x89e143874d044e 0xed40fc837508f9 0x139409b84ad077a 0x6cc3b8885509c2) (w 0x1d3411387270356 0x1e4c4198033050e 0x1534129823a8067 0x52113c3c917fa))))) (q (q (q (q (w 0xc3c30640898112 0xe665a9820a84a7 0xa1462e828b0409 0x33c2102c4cf0b62) (w 0x72a1cdc351069a 0x3e449641cb938e 0x88416b8b3e8747 0x131419f83568443)) (q (w 0x21a448c86af0426 0x122c1c543b18f8a 0x115c1ee804708a6 0x1e5452984c3076e) (w 0x12a448c86a50d5e 0x1fbc17b836c8717 0xabc07f80fb0f32 0x13d448c82130b5e))) (q (q (w 0x10141ef857e81f7 0x3fe27a86950836 0x117a157c36507e9 0xc2a1b2c30b090e) (w 0x84c19f82a5090e 0x172a152c4f51232 0x9940fe43b5867a 0x9f413f827b0f92)) (q (w 0x1d2c0d8879084cb 0x17842ad89968777 0x16942f185f9064a 0x6c427c82cd0d9e) (w 0x23b405187e30086 0x339c0d884cf050e 0xb7415b80ab077e 0x1e043c981b10776)))) (q (q (q (w 0xa3c1cd42cd8362 0xa3c62a43bd8516 0xe0402a835e8783 0xa1404983bd051e) (w 0x28b424785de80ab 0xc0c2ef43bd8e4a 0x14841de8275091e 0xefc0dd83c100aa)) (q (w 0x15606382cd0156 0x133c5a78b750b6d 0x2fcc35988fc877b 0xf0e54e83c18e4e) (w 0x6dc0dd8055077a 0x15b202ac2b7059a 0x17841fc806f051e 0xb5c4cc81890bf2))) (q (q (w 0xd543eb896705aa 0x1be05580a3144a 0xb340dd8a9d0782 0x8cc12942d780aa) (w 0x10c2e585ff04a2 0x6940d080970286 0x3e408180fd042e 0x178c3ac8c2b14ea)) (q (w 0x177c3b886630b52 0x1dbc18184d90992 0x31545a787510ec6 0x6dc166805505ae) (w 0xba202ac0ab077e 0x13643b3866303ea 0x9fc2cf8043116e 0xc0c07c81190d8e))))))))) (q (q (q (q (q (q (q (q (w 0x1dbc04c86b307de 0x6dc26780f518aa 0x85e02a80ab077e 0x26842d2829301e5) (w 0xc0c35184c908ea 0x73c07c8021091e 0xfbc13a879f0416 0x2a740558bd10d66)) (q (w 0x281c4c440f38ace 0x159c0798275802a 0x2ac1df81bb153a 0x16d4147878c81e7) (w 0x16c45458789059b 0xc0c0d882dd099e 0x15410b80f30776 0xba216bc0ab077e))) (q (q (w 0x198c2908a550406 0x3e426c85df059a 0xb7426785b105ae 0x3cc1dd83030362) (w 0x2ac1df8055042e 0x16c41418bae80ab 0x29d409482ea81e7 0x3cc0744129853a)) (q (w 0x133c074c5b119ce 0x346a079c0550362 0xa240c882b70bee 0xfbc0d180f90286) (w 0x159c13a42038132 0x1d6210bcc55153a 0x80c0d1811b1202 0x3cc10b80990d66)))) (q (q (q (w 0x6dc0dd80ab077e 0x209c67940f380aa 0x80e14487590506 0x4b459a81610de5) (w 0x80c2058a9d0506 0x15414481b70156 0x2e605c8d0e825b 0x107c30a820f15d5)) (q (w 0x302405587b50b46 0x1c4021840b0506 0x80e14481a30c82 0x1a4107c5e10dd1) (w 0x9fc14e8043042f 0x80c0a183c3056e 0x2a741418bf3187a 0x6ec05583bf0816))) (q (q (w 0x4b414486b301e6 0xa0c2a7412d80aa 0x342402a8289025e 0x4b609681b701e6) (w 0x4be0d289a5140d 0x343c1f5819d08fd 0xe6c678825f0436 0x31c2d38a9d0816)) (q (w 0x309c4478128833b 0x1d41a4839b02e6 0x1364044866300ae 0x102c267819d0996) (w 0x4bc54e8b590086 0x1540968c5501e6 0x3a405583bf0376 0x15626781b100aa))))) (q (q (q (q (w 0x3a60558147077d 0x63c37684650bc9 0x107c212801b06c2 0x168c1c984d509a6) (w 0x7d4291853f0a1e 0x136c35f842d0dd6 0x16c4398873481e7 0x4b63918055099e)) (q (w 0x1cb439f80e90ad5 0x1cac267812d0b62 0x304192412d80aa 0x3152060c055025a) (w 0x1d32041c4cf0106 0x169c02f406f80de 0x132c044805700ea 0x4bc54e806f0816))) (q (q (w 0x30402a80830e72 0x159c052808880df 0x26644ff847a825b 0x2241c4804f00ae) (w 0x13d434a84cb080e 0x4b439d80c70842 0x1c14097807100de 0x3040418a9d0e72)) (q (w 0x2a741f2405580aa 0x13c533807480df 0x28940d081a30da2 0x132c29a404f86aa) (w 0x1bc54e815f11fe 0x13c42a408380aa 0x23fa027c0550106 0xc8c4738b4913c2)))) (q (q (q (w 0xac415b40838d66 0x154402875510aa 0x1d840da871704fe 0x3e404180550eda) (w 0x6d438b808f034a 0x1543b6804f0ec2 0x30615b88548113 0x2134096c5e110a9)) (q (w 0x25c02180c10bea 0x1d5404486d1034a 0x6d438b8083100a 0x2ac1df804f0ec2) (w 0x1832027c0550eda 0x8cc2c7830f09fa 0x2260e1829d045e 0x2fc272412f92e6))) (q (q (w 0x3f418741478556 0x17fc0c882330206 0x6fc31c843b07ee 0x5d454e8901037a) (w 0x2ac1df8143028e 0x13c0c580550eda 0x138a0a3c6b3016a 0x2fe04c80c7017e)) (q (w 0x1b5403582830ad1 0x11d40a682fd0d8e 0x3e405f829d0322 0x68c08c86b30f3e) (w 0x2ac1df81470342 0x185c15c40bf809e 0x1acc473866a828f 0x64440a40bf817e)))))) (q (q (q (q (q (w 0x5a407c84e1018e 0x50421d81a50286 0x2fc007808f13c2 0x2fe02780ab077e) (w 0x5ce38881b50eb1 0x89400080a109c9 0x5cc0c884e1018e 0x57c02b81a501f2)) (q (w 0x1db405583bf0286 0xdfc00780bf00aa 0x13a005c04f0016 0x2c0d1809f07ee) (w 0x63c0a68190831f 0x2ac1df817502e6 0x3e405f80550eda 0x2a4a0a6c00b0342))) (q (q (w 0x7d42d38767191e 0xbf418181290ede 0xa7426c84750cc6 0x2ac1df826702e6) (w 0x4de29e81368253 0x63c09484e109ca 0x2fc02a876d029a 0x13c0d080f9001e)) (q (w 0x1b6c38e400b8016 0x1d9a094c2250556 0x6d411282ab0db6 0x1db405583bf0252) (w 0x4a600580bf00aa 0x5363ef89cd1205 0x15920b9c4cb015d 0x4a415580af1796)))) (q (q (q (w 0x2e00580bf04ce 0x12b406380b10be5 0x271c0f284e109ca 0x2e05f804f0016) (w 0x2c639381b50ee1 0x170c3ef83490696 0x1db405f800b04ce 0xd24058412980aa)) (q (w 0x16423a82930676 0x43c12c81a301f2 0xc007891d02d2 0x2ac1df830304ce) (w 0x6762b282b2831f 0x46a0b9c26702e5 0x69408f8015036a 0x239c133819d02e6))) (q (q (w 0x1db4094818f11c2 0x13c00580bf00aa 0x1dbc0da87248237 0x2dcc31384488253) (w 0x279c27285e303c2 0x1543b6812909c2 0x46c027800b017e 0x1645b280748237)) (q (w 0x135c0f2835f015e 0x46c36081610692 0x2c05f8267009e 0x4dc063400b938e) (w 0x79427080bf89ca 0x31c05180b08237 0x1543b689c70236 0x82a051c04f09c2))))) (q (q (q (q (w 0x2a44748211033e 0x24411289bb1042 0x13c05580a311c2 0x271c00580430cd2) (w 0x2e005804304fe 0x1c4a027c09b09c1 0xe6a051c77f035e 0x14fc38e40b184fa)) (q (w 0x312420c80c70372 0xb5439284b109ca 0xa046788721062e 0x6bc058835f04fa) (w 0x1db405181e504f6 0x2c13f82df00aa 0x312425987928163 0x9f459f82d50962))) (q (q (w 0x2ea2094c27b06be 0xb7c058812904fa 0x4aa058c00b04fe 0xbf40ff41298126) (w 0x17a440281290d46 0x3d43c1812b0202 0x1db405583bf0162 0x12fa058c00b00aa)) (q (w 0x1a3c0354129960a 0x2f40bf41378156 0xcea033c34d00ce 0x23fc15685e9122a) (w 0x313c1a68caf00ce 0x151a05ec2830512 0x2c141d0851d0a66 0x136433182e903d6)))) (q (q (q (w 0xc0c3c181010156 0x2f4391876d10a6 0xa3c09b8c4f104e 0x2f614182890086) (w 0x201453d86a30181 0x313c080834d017a 0xa2414181370f06 0x1543b680ab077e)) (q (w 0xf12058c0b10016 0x18aa05ec4e1088a 0xa1a060c4e1088a 0x3040d4875d0136) (w 0x1543b6800b01ea 0x3d422284e10162 0x2fa058c00b0162 0x1543b680a303ca))) (q (q (w 0x2c05885b105be 0x28e18e868480ab 0x2c42d8805509c1 0x271c08d400b8016) (w 0x1dc40d5872680ab 0x138401e8b730c56 0x1c8c1bf403d80aa 0x284112810b0002)) (q (w 0x139427080c7026a 0x154356803d0003 0x9fc575403d8016 0xaa058c0ab0452) (w 0x53c2b584b719aa 0x314060882d0162 0x4cc07c843b078a 0x11cc2388c7701c2))))))) (q (q (q (q (q (q (w 0x139422384e101da 0xf44e3802b888a 0x2c605583bf0016 0xf405889c700d5) (w 0xa0c62e81e8807b 0xec0eb40b18512 0x27540c340bf8226 0x2fd433980f30d22)) (q (w 0x34003816f189e 0xefc3da8b3f1812 0x10c141828f0156 0x44c51540c784fe) (w 0x76c0b2806681c3 0x31c18a80ef01c2 0xa2401e80b102ea 0x19e0058bb50506))) (q (q (w 0x58c00882ad0301 0xa0c144800b00ce 0x3bc085813c80cf 0x76c01d813c818f) (w 0xc5407780e1018e 0x3a415b87c6818f 0x1c0088673037e 0x31c59a8b3f001a)) (q (w 0xa2400580b100ce 0x19e13f80430506 0x153c59f81ad189d 0x77c07c82e88163) (w 0xa0c05840c783ea 0x2c6033803d0512 0xf4058834f1655 0x2c418a835f00ce)))) (q (q (q (w 0xf41e380678016 0x1c0c3bf40b18016 0x386004800f0026 0x44c0bd8035000d) (w 0x42c01d82d8806b 0xf40338a510016 0xc6c2e38ba881d3 0x4ea076ca5106a2)) (q (w 0x2dc2077c1131476 0xee44ca40f38636 0xb6407180f303f2 0x62402880ef01d2) (w 0x19c528800b0306 0x88c0cd4051807a 0xf40338a5100a2 0xb64111805e81df))) (q (q (w 0x1441a8803501de 0x2c401e806714a2 0x3b409c40ef8016 0xd4401a80e901de) (w 0x19c528800b00a2 0xda01ac0b1007a 0x2e9451c40378226 0x313a028c0e900ce)) (q (w 0x3b65288285040a 0x2c07480510275 0xdc06f803280a3 0x19c52880e1006a) (w 0x1440898003007a 0xa2c07640338016 0x1c00682d8806b 0x19c0588034806f))))) (q (q (q (q (w 0x6cc3c94035807a 0x2af2028c8550e4e 0x2fe57f831f017e 0x4fc24180251281) (w 0x3a401d805281d3 0xc7c57f80bf006e 0xcc07580b101c2 0xf40338a510016)) (q (w 0x14e2f0812a806f 0xf403385e100a1 0x201462184d8817f 0x4ac0218079109a) (w 0x178c3c180bf0e2e 0x1e601e806700a2 0xebc10e83110bf1 0x3c4058835f0636))) (q (q (w 0x99401b80350066 0x144528835500f2 0xce005803d00ce 0x73c4d085a30d51) (w 0x4201ac0430156 0xd201bc0d501e6 0x239402b80710e0e 0x2dac003403591c6)) (q (w 0xdc01a80af02f6 0x238c47280570222 0x11a41d785f8800f 0x7741a98285085e) (w 0x160401ac111000e 0x44447180ab077e 0xadc005803319a6 0x2b1c2b1820e807b)))) (q (q (q (w 0x289414082a9060e 0x9ec13e8cf100e2 0x5c405487a719a6 0x19a413d8b37006e) (w 0x239402b8111007a 0x2c0198cd311c6 0xadc14e8216807b 0xa0c02180370f3e)) (q (w 0xf45f486b3124a 0x44405583bf19a6 0x238c0a188e500ae 0x239201ec00b0066) (w 0x5dc09e40518996 0xafc019406786be 0xf447e40798016 0x238c472805700f2))) (q (q (w 0x2394265800b0066 0x682005c00b0066 0x1ad2019c47f0aba 0x1724204403d800a) (w 0x38c03640798f86 0x3ac534847f00c6 0x50c1da406d8216 0x2e45b2835e8163)) (q (w 0x2fcc0d181cb0692 0x239c44f8161023e 0xadc1e140b9964a 0x1b5c18186a3017f) (w 0x2d453087a70406 0x2a743cf87290f36 0x2fcc3d680f90d66 0x2d40c880be81ab)))))) (q (q (q (q (q (w 0x2a743cf87290f36 0x50c5f980f90d66 0x95403240bf81aa 0x8cc1e5804d0626) (w 0x40c07e862105ee 0x13627a80ff06da 0x196144828f085d 0xda41288487055d)) (q (w 0x9b42dc841f089a 0x1b643da826f11a2 0x131426c8655085a 0x317436b84f50d5e) (w 0xdcc026873900ca 0x1e6c05a81750016 0x2fcc0df86730e52 0x1e9c02186b3153a))) (q (q (w 0xfbc0a18071012e 0x1e7c05f81a1034a 0x1363598a9d17e6 0x124a032c0b900de) (w 0x1be0018095073e 0x256254800b0afd 0x1ba204bc2851869 0x238c265805701c6)) (q (w 0x21f202bc8e5156a 0x18ea05cc31f0b3a 0x203414e859715c6 0x2fe2d280ab0fea) (w 0x12a42888ae30bc9 0x2fc5da87690296 0x175c02b878b0016 0x1ba205cc0b9063e)))) (q (q (q (w 0x11fc33a810b0076 0x2fe512887c8077 0x183432483010479 0x1141a0833f046e) (w 0x4142ff85cb05b6 0x131c4fe8149020e 0x31c31e40d5853a 0x9ec43b80430602)) (q (w 0x30d42d4824f050a 0xc6c18a863b0b26 0xec05f845105fa 0x203414e80d50ed2) (w 0x1fd4005885b0f6e 0x18dc02b878b0156 0x21ec26c861b0cc6 0x1afc279897b0172))) (q (q (w 0x21f415b86b109b6 0x15e20f857e8077 0x1c7c214828110ed 0x2e6005854504fe) (w 0x2e0413e827b1869 0x1d14247887b10fa 0x96a05cc0b90076 0xadc2a08a7505fa)) (q (w 0x7d417085e3101a 0x136433187f510da 0x2ac11280b90086 0xbf41c482f2817f) (w 0x3e401082e908f6 0x2fe05f887c8043 0x17e02f815f00e9 0x17c3b48d110129))))) (q (q (q (q (w 0x2ac07d878b03ba 0x2fc41e803b0e8a 0x1d605c80430016 0x2c2268b1110ed) (w 0x2fc21686ab107a 0x21f425486c8812b 0x1d43ee8c35012a 0x12a42268cc680eb)) (q (w 0x1aac2e1840b0ed2 0x2c05f883d085a 0x25404b8876818f 0x10b435584a9089a) (w 0x31c00580bf107a 0x108408f8396812b 0x2a7438f86e900fa 0x1d404a876900ca))) (q (q (w 0x3ec34a878b018e 0x133c05f883d09ea 0xec3a280ab0016 0x21f203ac0b90086) (w 0x1da401d80750fae 0xecc3518276812b 0x4c41db866d07ce 0x10b431486ab0dd6)) (q (w 0x1fd4181800b10b6 0x1d443d848f0156 0x25415e803b0e8a 0x254358880c812b) (w 0x26ec32f883c812b 0x68438f815f0dd2 0x4043c58a9d00ca 0x133c3b4809501f2)))) (q (q (q (w 0x21ec24780ab0fea 0x25601d874500ea 0x123c00584a908bd 0x1d1404a807510f6) (w 0x544288403b8076 0x6400d856e812b 0x12402586028037 0x1d603a884c8093)) (q (w 0x9c204bc4270a89 0x1ae205cc1c30382 0x1d5a05fc4ef05ee 0x1fbc3cc87e5060a) (w 0x15fc1ff849e818f 0x31e06387ec81ab 0x204c3f284c50549 0x13d435785ef100e))) (q (q (w 0x22241d887fc81c3 0x24643ca851101aa 0x38440240eb89ea 0xa8c19b865881c3) (w 0x3be16080cb01db 0x1b41ba846f02d9 0x100a036c47f0a66 0x8dc32440f1954e)) (q (w 0x41c0cc40f3847a 0x1a940ab80ea81eb 0x12a406a40eb89ea 0x18a06ac4f50d4a) (w 0x166c031c16b126a 0x3e4496871d07a2 0x3f640e833e81f7 0x3fe61a854b1879)))))))) (q (q (q (q (q (q (w 0x3d2069c0d31005 0x84c1874087810e 0x2464153838d0cc2 0x15142a5857f0792) (w 0x200c069880d09ea 0x3d6403879d1016 0x2052081c2b71089 0x14bc2e9410b856e)) (q (w 0x144c2288a8c8227 0x271c02741318922 0x11ac260404f8a66 0x11fc27089e70236) (w 0xde2099c9c701f2 0x24644e381330236 0x26a027c04f09ea 0x1e3c27087fd088a))) (q (q (w 0x13e02783f6826b 0x1a9423f845105dd 0x1d442280f909ea 0xadc08585970126) (w 0xadc6514075809e 0x4ac02141378a22 0x3aa09dc6330273 0x62c055813b056e)) (q (w 0x40c27a89190126 0x200a09dc075009e 0x4dc09d879d01c2 0x1d603a804f0156) (w 0x173c014856b0f1d 0x4de3f58ca50fca 0x16942eb831f0e99 0x1b8423f84510b22)))) (q (q (q (w 0xd0a09dc0f909b6 0x3543378121057a 0x70c1288053067e 0x17fc2e580710086) (w 0x55c2e782131902 0x4ec029c4f51232 0x3a206ac29d0202 0x1d7c19e80df00da)) (q (w 0xc142e5831f0bb6 0x20d43d282ed0e76 0x2bc409d80d5106e 0x165c07c8101138e) (w 0x1d4027818b053a 0x268c5ab804280db 0x13d448c80d58b5e 0x4f406c863081bf))) (q (q (w 0x40439a831f08fe 0x1b440180df01f2 0x1524095406d80ea 0x14c021823d01d6) (w 0x13d448c80ab1902 0x1ec32385cb04a2 0x41408385cf008a 0x14e0ab85ff0386)) (q (w 0xbfc63985f50039 0x20d4182834303a2 0x190c0298843106e 0xcfc18e82370cde) (w 0x172c0e18251008a 0x141c0ab85cf0bfe 0xa7426d86e111ea 0x13c2cb8107020a))))) (q (q (q (q (w 0xd9200ec06d00ea 0x38404a830f06ae 0x13142f780870426 0x1e7440988051006) (w 0x2464036801d100e 0x2ac21684f50d56 0x2ac09b401d809e 0x22200ec225003a)) (q (w 0x1b8413688d109d6 0x13e26c865509b6 0x213200ec00b0039 0x7d443a403b8076) (w 0xd0c11b867080a7 0x21403f80cb0532 0x165c4b5865304ae 0x329437a86a702ea))) (q (q (w 0x62c3f98799018e 0x2c26c861b046a 0x25aa036c01d0156 0x136430d806d053a) (w 0x3bc329406d8076 0x62c37a859700d2 0xec0558ca50f32 0x1682036c04300da)) (q (w 0x1a41718075846a 0x1b4044c1570a22 0x1b600580430076 0x334164852704a5) (w 0xcac2c9858f047e 0x186c26d86e10d7e 0x482066c0f909b2 0x1cc1bd873318ba)))) (q (q (q (w 0x5c13f870f022a 0x165c2d986ab00e2 0x62c21680c70dea 0x1e643f7806d0256) (w 0x1ce0558ca50fee 0x332063c0e90bb5 0x94411c858f09fa 0x172c14e85ff09d2)) (q (w 0x144408384db0dc2 0xc7c13f80c6819b 0x3f418540c781f2 0x51424584870d32) (w 0x1d342d980c71112 0xec3e280cd10d2 0x41427a86a50256 0x21d444185110202))) (q (q (w 0x74039806d02ae 0x1d9c62e87c0818f 0x215c3d98743060a 0x16b41c58342819b) (w 0x13f4164866f0dc6 0x70c11c858f067e 0xa742ff84e904a2 0x13d426d86e10b96)) (q (w 0xadc2888107020a 0x55c2888101019a 0xec00e8073018e 0x1b6005806d0256) (w 0x1ce14e81010275 0x70c022825101e5 0x5c2e585ff020a 0x13d448c87950d2e)))))) (q (q (q (q (w 0x2ac2a482670a22 0x1b4049815700da 0x31e0c985a2808b 0x33603685e100e5) (w 0xd0a06cc3010c19 0x4ba06fc865060a 0xb1406680df0602 0x9a41878a750cde)) (q (w 0x41c03f81c3045e 0x1e542e585ff020a 0x10c14e81570a22 0x1b8447a84f51232) (w 0x19ea06fc04509b6 0x2fa070c2eb064e 0xa408140bf838e 0x120c0fa899c81d3))) (q (q (w 0x1fc05f80e901f6 0x3e4082810700e2 0x55c34d85110f2a 0x10c036854901be) (w 0x136c35f84f51232 0x214a05fc01d008a 0xcfc066860d0602 0x17fc03f82c5045e)) (q (w 0x4a40ab87950b96 0x13d448c829d14ea 0x1ea442384db11ea 0x11402180bf160a) (w 0x1b404980ab003a 0x17b42fe8512817f 0x3361be84df08fe 0xbda04bc48b012d)))) (q (q (q (w 0x25c18683630cc2 0x18c23080cd0ff6 0x21403f83d10b66 0x1fac38780f900e2) (w 0xa434d85110f2a 0x152427a8919194a 0x1fbc3f4801d0086 0x18e05587f70f32)) (q (w 0x2ac03fc2b70ff9 0x1b402287ed00c6 0x11600580ab017e 0x112031c0ab1949) (w 0x224021406d8502 0x18c14783868113 0x18a05fc0ab0112 0x3b43ca40638112))) (q (w 0x144448c80cb0582 0x18c27a80690ca6 0x10c0448799017e 0x114055803b00da) (w 0xc7 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,123708078497906),(2,131956496031856),(3,54408082124302521136709687),(5,33),(6,98967590600843),(8,98967590600851),(10,657604719695413264),(13,517972787932028935),(14,15503671327),(15,7261360160768999016160686343028808),(16,886458769066763287439075631142),(17,15101223119),(20,355810211233259546),(21,68009235401678003683598391),(22,4746653354684074017435684610555951),(24,8634008563437687357575),(25,121506706407539),(26,5131994377749240250332037031813175),(27,6641602570893766344851),(28,1139544860908814445),(29,15705309290),(30,1080987614889164912),(31,264949393471234821048244518918),(33,1425454),(34,1080987068353962015),(36,58830448975883),(38,837756952402600033),(39,481858941281440145551566187240923917828102),(40,10671562887),(41,1135033553625931815),(42,1843357),(43,508960090381475872),(45,871582331471045677205097463840),(47,6641584558694548570251),(48,1053956125547126926),(49,8634085135071142215711),(50,123155973906577),(51,828748653502079126),(52,481917599077490714),(53,123708078530705),(54,1008908582856908831),(55,8634116671819178164359),(57,76171513632216741795061783),(58,58827831894054),(59,106391228158818840012849184),(60,100953939662628506208616462),(61,1787947744971800582),(63,12214747190),(65,1008909131539685472),(67,10551893424771143294983),(70,193132550029904561722414415878),(72,139103322104002),(73,1925234),(74,17594266599443),(75,544997683828957216),(77,1139534415615557826),(78,8671005642625087955083),(80,1013426478418354370),(81,1472695771055865862),(85,183),(88,851265549442179127),(89,98968060395688),(91,15436726467),(92,166029410197518),(93,91282164170820652770910246),(94,126458938376337),(96,123705662513182),(97,1053956125546889354),(98,15100682354),(99,3800277003004276858903),(102,9187559539076058234995),(103,6936818043812565958807),(104,9298240005718077456398),(105,8855364999164914704442),(106,86445058647057664491905046),(107,1121528812058198197),(108,64473845642157266535594521106070208546),(110,1548467),(112,6288294724047763019710906524459030),(114,950359589014364275),(115,70730646958599258543751206),(120,1504261104984522831),(122,4868357730335621983838399877087263),(123,63173790476715710720688274),(127,70729761316756677257199686),(132,121510196502728),(133,12483182650),(134,842269347921682575),(135,7600842272124739649670),(137,1121530463070601422),(138,12987016787981636984849),(139,17594266656782),(141,15101083805),(142,11437814574651831443511),(144,12081029262),(145,8486434621845811880075),(146,6641602578040927518875),(147,132506252230813),(149,128657894269024),(150,15772418144),(152,916150893558925510649477750882),(153,16913276951),(154,68009678285679646304624655),(156,128657893621806),(160,139103321997457),(163,846776797517463667),(166,623996742055922686137247924368),(167,102265050619931),(169,12617941163),(174,1417262),(183,98967590600871),(188,8634121188616502034547),(190,9298280541963484373107),(194,9187564043223227007144),(198,12550660142),(200,517946396431826966),(202,1288047087694594070),(203,1013430876666192066),(204,1288047087694561294),(228,873790146729820294),(229,94018043199622),(230,873796743799586950),(231,124804368777350),(234,14905419600110310195234),(235,873791246241448070),(236,873793445264703622),(237,873797843311214726),(242,123708951249053),(243,1085496168090648672),(253,70730646787462470421659686),(254,788216806745776158),(256,127008761045161),(259,12987016787981905428497),(261,7637740263871517638790),(262,8523413684433464967302),(264,579425458483194356600140841094),(265,1288072926284996619),(268,1304750141783338864898553801314531415012139035),(271,9187564043226246914162),(272,1103483625075359774),(274,1892559),(275,7342497225311909192203862630547462),(276,1859771),(277,62265066808017147323080719),(280,23879015370781403396653070),(283,1823976541990764550),(285,17531121683048928624328710),(289,111230030850594452271890462),(291,62266837758503016538882063),(292,4243233067197262110767),(293,108203325485551235583762470),(294,7261682063565781206096727329161263),(299,1414190210337841178),(300,139104395993282),(305,74961554988639900180160542),(326,96217939026059),(336,4243233054552072863763),(339,117269752556264099083395151),(346,1040455772629549103),(347,2072690),(349,1139534412461006991),(353,112443752355270242096283730),(359,1080987619452698768),(361,5866582561836069412879),(366,9150296712870456139806),(368,16980582641),(370,106394327265887860229415000),(371,7505063545427742659016489777913906),(376,8486430097902803140723),(378,1302675),(379,1841990940500246534),(380,1805998431794724936),(381,12765628834749975322653),(388,1855545175393804320),(390,1837523629186318408),(391,1751918947952836614),(396,136905573703833),(398,1769933346462318598),(404,10604134430),(406,1823976542863319046),(408,15705333875),(410,255045873156951779398740230154),(415,14351814606019314769930),(427,1747451637511462984),(428,9335133488916687601808),(429,34156102444237646553415709),(430,594281947732747471300585766943),(432,30226244894692669781499910),(435,1823990286959992838),(440,299615645461932311582196629529),(444,10552375365456609140758),(448,136352059785368),(449,1121528813467484317),(450,114905475416096),(451,4746544415961649948650768055918618),(455,1468216364308684806),(456,1468229558448218118),(458,1135044010127589491),(460,62568368277671416878448778),(465,1597463),(470,13577938658613609168993),(496,1135020358949396495),(500,1121528260960043152),(502,74962293200719307437891782),(503,113810125013137),(507,15101182066),(513,1504261104783188038),(514,1504246261309063182),(515,1504246261309030414),(516,1504245711217672206),(517,16711590045),(518,113810125045895),(534,413),(536,114363102224523),(541,15101190289),(545,138549136646282),(550,12987016787981905813536),(556,202317723664464),(558,17594266599438),(559,53332488683552),(561,1558298802350678045),(566,134704335569011),(570,30790016974870),(578,111230473212143908065960033),(582,70730646882074903283318943),(606,14228701299),(613,1171591),(614,6862837367098044964922),(620,432),(621,420),(622,1302663),(623,16711852213),(629,194620672491619),(630,194621209362531),(633,416),(634,428),(636,424),(646,8634112156672665083962),(648,17594266632214),(650,76171514195260714602004595),(658,13892763783),(661,13208413748962376736809),(667,1504261104783187982),(668,1135044009322422387),(672,13893181555),(674,53332220182560),(677,58829241442374),(681,76171514195260713998024819),(682,72543814246066556087255072),(686,121510196109427),(690,10671571079),(691,113810125070475),(693,1187886),(695,517972787932479526),(696,1135039063399170220),(701,63779392733266),(702,1657386792259280913),(703,53332488618016),(705,12766281934769792712730),(708,72543851162083700652507251),(714,16175120609),(715,32437740757014),(720,3154460710),(721,56628540203022),(723,2039977),(732,508960090113040416),(735,871584749913088801011032358944),(741,517946946456313882),(742,9150666051479267827827),(743,32437740757006),(746,871585959134056320822714048544),(754,6174687258),(755,10671513714),(757,138554170097779),(758,1139547611030405333),(760,91282533493061179851268110),(761,8855432565811024363635),(762,4243233054552609906714),(763,16711590002),(767,517946396431958042),(768,136904768397426),(769,58830449360938),(771,8633913992245169733770),(777,15089887040847405711394),(779,12617949363),(780,102265252970649),(781,3547451),(782,1058442130840871051),(790,708163969013848113975946240032),(794,15100739608),(795,3547423),(799,96217939001483),(806,74962256181087482048905248),(810,3547439),(811,8486322025257252274310),(815,436897547668365329),(816,40684077965331),(817,3547447),(819,10067083290),(827,9298244507118748803228),(828,3187015),(829,1360143716006092842),(830,819742553892372495),(833,711649014735487006),(838,837755303000948879),(842,3514703),(843,15772074038),(845,10551749296938616569873),(847,8855364983771751915550),(850,3514715),(851,517973337956999210),(852,1035908187906162790),(855,3514721),(858,1080944184179867760),(861,123707273224246),(862,8264979100319846187040),(863,3449191),(866,96217938993297),(870,3416427),(871,3481963),(873,12617949337),(875,1116972981198831736),(880,3449203),(884,1053922586415644778),(887,1116978477548396571),(888,66801010747487710352638086),(891,10671562767),(895,12322934001327489499150),(896,1121520016502046865),(900,614090803558139176332473483398),(913,1532018),(950,10201333784),(954,1720343),(955,101716369547318),(967,7600878292668978028559),(970,1288047087694594062),(973,819735405792378934),(975,837749804301860922),(979,927821796849270862),(982,87421308977176),(988,9187564043226314096814),(995,138550546104488),(1007,9150666027836277719184),(1039,1843281),(1040,113811198828691),(1043,16711639221),(1056,1013393482733314071),(1099,9150666050929376960608),(1100,9150621011629736509529),(1101,9150666047626010296409),(1102,9298244509318241714379),(1106,127008761045127),(1107,8634112154473641828406),(1111,8855473062466563088465),(1112,8855148803293056737310),(1116,7600900817820719300686),(1123,11142315362309506523183),(1125,7158178969948368552070),(1126,12322906979729724809230),(1128,1360145915297783822),(1129,91280762353413126405472270),(1130,1558304301116940314),(1134,10551974489564368805902),(1136,16175079631),(1137,10671571097),(1138,10671562894),(1140,113811198828698),(1144,16175079625),(1146,3449143),(1150,138548264124550),(1151,1008886590141939808),(1152,6862904954082770862138),(1158,3481903),(1159,67705712620638843091812430),(1160,7158124910807975280774),(1161,11142549551689152978971),(1163,1053929179525505054),(1164,3514655),(1166,113812004135051),(1174,1597590),(1186,100957333674368742474727496),(1188,1000289707918863523600560095266),(1192,8633913992245169840270),(1193,8633787858466026315806),(1199,100953939941889616323723278),(1211,6862832853051513225232),(1212,87421510336535),(1216,1612416773058781282),(1219,13208332681418425950255),(1220,113810125013127),(1232,8523413689381267292294),(1240,1368199),(1242,837768498012889146),(1245,13892837511),(1251,195),(1252,1974318),(1256,10552672604139849646127),(1258,9150666051479267647654),(1260,190225578688538),(1263,1843293),(1264,87421510361227),(1267,1843405),(1269,12322934006825047416849),(1281,10403102867),(1285,127007687565462),(1288,114363102093451),(1292,13577312604388730871887),(1298,16980050077),(1300,1035913683047768091),(1315,12322780866295170981919),(1317,13097638680886774136866),(1325,1080987069696835665),(1326,10671538315),(1328,113810125045905),(1332,14295441555),(1338,11437499272096421175334),(1344,1080987619453108368),(1353,1080965077316993168),(1358,10671595667),(1363,680007),(1370,14094164121),(1376,127008760782983),(1382,1228871),(1383,1630361895557636173),(1394,1008919573410086987),(1395,15503450247),(1396,10671570959),(1407,16712007833),(1410,8486511180284925698087),(1416,16712081577),(1422,927828394320977935),(1431,8634112112688173015079),(1434,837768498281513018),(1437,56826413423925238221193362),(1439,810742502202261534),(1441,127008760971335),(1443,138548934877277),(1448,1008908581582118970),(1457,138553566331036),(1459,56826413423925238221193367),(1462,11745353863),(1466,138553498763357),(1467,138553566240924),(1472,16980582581),(1483,1080981022584717456),(1484,138554169221195),(1495,1121498023584841758),(1499,6789158515682003042448),(1501,8855364996965891448886),(1506,16712007861),(1508,13208386729564038815782),(1509,102265051635847),(1518,9150666051479267508390),(1554,86869069873182),(1555,16711999657),(1557,11437499272096421175318),(1570,8633913996085943459883),(1574,8264843986837359870045),(1576,86871888060443),(1582,12147990681),(1587,103915996782742),(1597,11585037196439035723823),(1605,932341341542989959),(1625,995412625906122888),(1641,16980025497),(1654,9150422813660022513722),(1656,810742502202146832),(1658,6862837345655286128655),(1679,1080965076914143279)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574694 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xa3c392871901b1 0xcfc1348a75058a 0x8cc117869b0f2a 0x172c48c88f50386) (w 0xa7427a84db0bfe 0x1142f0804300e6 0x1444031806d02ae 0x1a5c031809302ae)) (q (w 0x11600580630156 0xe3a031c0f51009 0x202c0fd8bc90756 0x8ec301406d901a) (w 0x164c10c849903a6 0xff403682e30b1e 0x41418e868500c6 0x202c3ce8807020e))) (q (q (w 0x136c37086bf0fca 0x1b6406850d0092 0x18e00e804500c5 0x12941ab848b0585) (w 0xc3c08a8207092a 0xcb404a86e7011a 0x117400d806307fa 0x201c286804900da)) (q (w 0x2034402880b0f3a 0x136c370842d0d56 0x114407801d0156 0x11440a404984ce) (w 0x7ea024c049056e 0x8dc4a44063959a 0x8b402082bd0d4e 0x7c413c86070242)))) (q (q (q (w 0x1e74403806303d6 0x3e4407880d1016 0x1f942888105020e 0x2464024879500e2) (w 0x74055804509ea 0xfa020c0450216 0xbac042829f052e 0xfe26d88f508ba)) (q (w 0xfc0808aff0e69 0x148429388130b42 0x2034403824d0496 0x1f940fa84db0d7e) (w 0x42c00e880b0156 0x11440780410086 0x33d42f8403f8016 0x2ac26c8655051e))) (q (q (w 0x2724022803f003a 0x12c37f403f807e 0x332020c0810f2a 0x178440a40498042) (w 0xfe022803f0097 0x11602180c70051 0x2ddc031c39d0de1 0xac5b180230902)) (q (w 0x210404881e509c2 0x200401f818b01f2 0xde2036c0ab0fca 0x200401f806d03ca) (w 0x1b4a036c4f51232 0x9f413d8b3518ce 0x2ac3f2884101f2 0x744058045007e))))) (q (q (q (q (w 0x200c06a80ab0fca 0x7627a891900da 0x1202022c30305d1 0x24b421980a100c6) (w 0x10ec27284e10046 0x8e07c803f1082 0x742cb80ab0d2e 0x26c00880f680c7)) (q (w 0x4cc036ccd30966 0x3e4496827d04f6 0xaa039c84109ca 0x55c014862d00d6) (w 0x24b427080730086 0x7401f818b1082 0x18c27a891901f2 0x1fa409a85ce8053))) (q (q (w 0x7401f80ab0052 0xfdc01f402980c6 0x74014859680c7 0x79401f401d8016) (w 0x8e01185108053 0x2ac01180910ff9 0x2c014814f007e 0xa602a803e8047)) (q (w 0x62c288802b1081 0xae014814f007e 0x13d435289df11a9 0x2ac01587f50fd6) (w 0x53c011801d007e 0x9ec036402b8052 0x279c13e8b970982 0x21041c384e109ca)))) (q (q (q (w 0x2ac28880f900c6 0x53c011801d007e 0x1faa02ac02b0052 0x2ac015805506ba) (w 0x2c0148023003a 0x1bc4012847c803b 0x9645b1846b1966 0x3e442084e111e2)) (q (w 0x74014814f0a22 0x173a011c02b007e 0xac01187e50f1e 0xfc00e88e10156) (w 0xe8c288401d8016 0x74005880102ae 0x22c18e8622803b 0x10c2d180170047))) (q (q (w 0x1dec3c4815b04fe 0x3e406481a10ee6 0x50c05a83fd003a 0x10c0fa80e0802f) (w 0x29843bd878904fe 0x13643318655003a 0x25dc0d140258286 0x92014c01d0ef6)) (q (w 0x14941734017802e 0x9614e80f91416 0x22c2c782c7009d 0x1ec35c862509d6) (w 0xbac10a81f305ee 0x9fc02180251856 0x309414e815902b6 0x2ac2a480170a0e)))))) (q (q (q (q (q (w 0x136c37084d90cc6 0x1dcc1fe80b50052 0x5e00e814314c2 0x7426c865511a5) (w 0x8c0f9826a804b 0x9fc0218235004a 0x5c3c5815902b6 0x2d401484d90caa)) (q (w 0x50c530877307fa 0x17843c94017803a 0x6440494025803a 0xfbc07c80170096) (w 0x17d41944029804a 0x15ac01d801d0ef6 0x2cd41a788148057 0xfe1af82890506))) (q (q (w 0x24045088b510709 0x7d4405806f0f3e 0x201401f82fd05d2 0x2642b584d90cc6) (w 0xfbc53080db01f2 0x13b412b8a4a807f 0x11c301855109ee 0x168400c802303da)) (q (w 0xa5414d88c711a2 0x17d411a8069038a 0x742b5802b007e 0x136430d865507fa) (w 0x5c05a84f30d9a 0xb7200bc0290076 0x2cfc2a2879319a6 0x9ec13e88b1175e)))) (q (q (q (w 0x10c19e835f0502 0x254200cc5f50b96 0x23a405488210732 0x68408e835e8047) (w 0x17d463d8143067a 0x98c01c4029853a 0xa045d782210486 0x7f43c1835506be)) (q (w 0x742f5804304f6 0x1e240fa85a08057 0x1dec1128039846a 0x64628802b003a) (w 0x1e0c3bd842d0db2 0xca200cc03b003a 0x5c0128019003a 0xc11282108033))) (q (q (w 0x64440a85e10046 0x2a40a181a501f2 0x682001c0ab11d2 0xbf407c835f0162) (w 0xae14e8a7505d6 0x1364331881500a6 0xc112803f8086 0x1a023c0190bc2)) (q (w 0x10642a28ced19a6 0x92c407828507da 0xd82003c80b1026 0x81c184801b094a) (w 0x1c170880f04de 0x261c28483890756 0x2ac286824d1016 0x13d4357842d07fa))))) (q (q (q (q (w 0x201c26d86bf0caa 0x186c02180290e22 0x201411284d90cc6 0xc021803b0052) (w 0x205426c86630c36 0x10c023803b0052 0x136430d86630006 0x24c001c019002e)) (q (w 0xe00182b6800f 0x23a4246805d0045 0x20544638874802f 0x10c01d84d90caa) (w 0x692011c0ab002e 0xbf41f440478042 0x1c40d280f905d2 0x8a027c04304de))) (q (q (w 0x640038003044a 0x208404e820a8007 0x660558696800f 0xa641248499065d) (w 0xa82011c4d90c36 0x1560ea833506ce 0x8c02a891304ad 0x7dc32a861b079a)) (q (w 0x1d426c860303de 0x1e643f788a70d4e 0x311403f80ab0fe6 0x6401d80170086) (w 0x2ac00e87790fca 0x296a001c2250006 0x8e326857f0d8a 0x1aa43cf81f50055)))) (q (q (q (w 0x136433184dd05ea 0x176676855480ab 0x18e5a38a9d11f9 0x18c2bf827f14b5) (w 0x154021406996da 0x1784012806900ab 0x27401f40698006 0x9405585e100d2)) (q (w 0x743c9403f825a 0x1340fa8a2880d3 0x20542ea802b0322 0x136433184f50d5e) (w 0x102c02f406b8086 0xac0c881f51452 0x444035828b102a 0x10c02a8a5d01f2))) (q (q (w 0x178426c86630502 0x178442a85e100d2 0x2d1a01fc003007e 0x4442ea85bf00ca) (w 0x50c03189d880d7 0x1abc03581a114ba 0x1e4c26e84f50d4a 0x1ae00e80030bc2)) (q (w 0x2a4a036c2f511f9 0x64417e814313c2 0x297430e80f908ea 0x198c01581eb00da) (w 0x1e4c40a84d9053a 0x743c984dd003a 0xfc2f0806b184e 0x2762035c5e110aa))))))) (q (q (q (q (q (q (w 0x23f408c81a10286 0x1b627a86a500c6 0x444037c28f0ba9 0x1abc26e806d14ba) (w 0x742f0879309ea 0x612036c00300d6 0xa2c2988285178a 0x1cc036885480e7)) (q (w 0xfe01f806b0bc2 0xc342d4855f0c25 0x2b3c2c784671432 0x113429180970a56) (w 0x1e4414e89530b72 0x1dec3c087890f1a 0x13d435787850ee6 0x1b8435f842d0db2))) (q (q (w 0x1ae27986cd09b6 0x34c02e86f70a6d 0x25c00f405d9006 0x13a429184a7094a) (w 0x20ec41b883f1086 0x1eb200fc4db0d7e 0xbc435486d706e2 0x740358b6d05ea)) (q (w 0x1b417a86b480db 0x1b600e806b16da 0x18fc07c81430321 0x7c036807b94ba) (w 0x17401480430046 0x186c33184f50d2a 0x7401d806b09b2 0x10a00fc03f0006)))) (q (q (q (w 0x114408940238052 0x1762c785930b4a 0x1dec3c4829d12a6 0x172035c4db0dc2) (w 0x200c41d829d09d2 0xb0a02ec4db0dc2 0x1b62e1811308a2 0x1b42d280f10af5)) (q (w 0x4c41d282f90dca 0x34c2268467159e 0x201c407850d0aaa 0x1b8427a86af0d2a) (w 0x1b627986cd09b6 0x9ec25e838901fd 0x18a03fc5ed1702 0x169c03f8b47051a))) (q (q (w 0x13d4357841f089a 0x1fe00e806b16da 0x1fc17a807b0d69 0x1b4014804316da) (w 0x136430d866300ba 0xfc01d801f00d6 0x1d200fc01d0006 0x20140958043160a)) (q (w 0xfc00f803b0156 0xa9c33c8944803f 0x1e1427a8695122e 0x14dc4808ae880bb) (w 0x13d434a8ae70d7a 0x743bd80d31006 0xea4201406b8076 0x1a7c2dc844d00ba))))) (q (q (q (q (w 0xec00e87810f1a 0x141c27a86af0d2a 0x1b622c883e80bb 0x101c03889510345) (w 0x14841c48a5b00da 0x7ac28c851f04fe 0xec014802b0086 0x198c27a86950662)) (q (w 0x10b436c84d90c36 0xfc001806b00ba 0x4ac011401f803e 0x186c00f8783100a) (w 0xec00e84d90cc6 0xe44e4401f807e 0x8e01d801d0ef6 0x128c1478c5d0069))) (q (q (w 0x15fc35e881519da 0x17c201ac1e70a8a 0x10c4c380350802 0x136432a80ab0502) (w 0x200c01184db0d7e 0x272201ac50d1016 0x8c01a80398052 0x136430d86630076)) (q (w 0xd617080688047 0x10c01482e11029 0x186c01180350502 0x8e01d84d90cc6) (w 0x10c1478b1d11a1 0x1dec26c86550502 0x133201ac03b003a 0x8341c4854b051e)))) (q (q (q (w 0x200c14080ab09ba 0xd40f383310076 0x198c30d80390046 0xc01a803b09b2) (w 0x24c00fc01f007e 0xd600f82b68047 0x23940af84cb00c5 0x2dd402685d511c6)) (q (w 0x220c27a86af089a 0xe600e8793108a 0xc7c471811100cd 0x17c26e8062807f) (w 0x296c2bf85a7007e 0x220a01fc40b009a 0x13d43578b47089a 0xe40348845007e))) (q (q (w 0xd442a80350006 0xa0400680ae806b 0xa2c4728c5d00a2 0xe6142804d0baa) (w 0xfe471868d11c9 0x1abc01c85e700de 0x79c15b806909ea 0xa1420587c68073)) (q (w 0xa3c678404d8516 0x211421085f7050a 0x1345a3828b0afe 0xd40f382b70072) (w 0x7e00f80030046 0x19f43ab40238032 0x13d434a835b12be 0x743bc87eb0fca)))))) (q (q (q (q (q (w 0x1fb45dd87f70076 0x123c32f40358156 0x1ddc14787330e1e 0xf242318757144a) (w 0xa143fd84f50d4a 0x1fb43f2803505c2 0x7c011803b0fd6 0x7c3fe80ab0006)) (q (w 0x1dc17240038156 0x8e1128898803f 0xfc4718111006d 0x1c5e588e8806b) (w 0xa4597802a800f 0xde26c861b0cc6 0xfc01a827b0575 0x93201accd311ca))) (q (q (w 0x203c40588130a46 0x136c35f80ab006e 0x13940a08358806f 0xfe04880b70073) (w 0xb3a026c003138e 0x207c22c40518222 0x10b436c852300bb 0x2db401e888910ea)) (q (w 0xf603480ab013a 0xac17483031025 0x4443b6805300bf 0x10c02a8a5d01f2) (w 0x198c03484cf007a 0x134001809309b2 0x15641308570807b 0x4c1b583770396)))) (q (q (q (w 0x261b78009001e 0x40f2843b0299 0x1a400b8043006e 0x157455a40018156) (w 0x14447184e1018a 0x46c5bb8a80801f 0x1e4c01b804304fe 0x41fb801d0002)) (q (w 0x134001803d1066 0x168c03880468003 0x1afc26c866303ea 0x1c021887509b6) (w 0x1e03480ab03ca 0x4e27285f309c1 0x1c1fb8007017a 0x195402740078012))) (q (q (w 0x2ac00b84d90cc6 0x5c21d804300a6 0x2603480070156 0xfdc0048013017a) (w 0xc02680010012 0x42ca80028003 0x2609386188003 0xb841c1867709c1)) (q (w 0xde0488792802f 0x152c1c484bd056d 0x13940608419172e 0x7401b87810f16) (w 0x1c2201bc01d0f26 0x68452e8a03039e 0x22241818c2b01f2 0x3c26e876d0096))))) (q (q (q (q (w 0x198c2f08225099e 0x10a007c09309b2 0x29c021403d848a 0x1361048042808f) (w 0x10a027c267015d 0x9f4021405184f2 0x18e139804280ab 0x10a033c2670521)) (q (w 0x244402140698cae 0x1b6133820c80d7 0x10a037c2671341 0x4840214075821a) (w 0x1ee645804280ef 0x1ee203fc267021d 0x2294021408184ce 0x2261008042810b))) (q (q (w 0x1f7a045c1230085 0x232c021409584ce 0x10e4a88042812f 0x2001c00b0005) (w 0x204cc00b044a 0x2400740018016 0x2601280010006 0x64461583030ddd)) (q (w 0x18d426e807f01f2 0x27240018099024e 0x136433180090096 0x40078093051e) (w 0x1a004c003004a 0x1e0018017007e 0x4c38084df1369 0xe52007c0990006)))) (q (q (q (w 0x3c2708033023a 0x1cc61384d90cc6 0x2400385e10126 0x1e4e38003004a) (w 0x1cd2004c0370005 0x13402f8901006a 0x69402180f903d6 0x108c29b80710346)) (q (w 0x13d434a856b0e22 0xc00084d90cc6 0x2644018007101a 0x27ac0a08710801f) (w 0xc27a8695001e 0x2644018007101a 0x1c004880f056e 0x402a8bdc801f))) (q (q (w 0x5e2012c0070662 0x1e42be83890a42 0x20f443b81410e3e 0x7ac01282d30052) (w 0x10b436c80990056 0x186c33184f50d2a 0x1c000800909b2 0x615b800f0006)) (q (w 0x600082590005 0xa40f589c90049 0x1dfc41282b70056 0x186c33180011002) (w 0x6003801d09b2 0xc04c85eb07ed 0xe2000c0070002 0x1c2f580030132)))))))) (q (q (q (q (q (q (q (w 0x1e001809907ee 0x14c410f86010309 0x240be84e08013 0x1c00b82e10516) (w 0x64e380010006 0xbec3f540078032 0x138425187fd0122 0x1fd435d87570fd2)) (q (w 0x1f9427a86a50156 0x1c00180010156 0x138429c85148003 0x2274209400389ca) (w 0x261918000800f 0x2007c7230001 0xab400040178bc6 0x761a280008033))) (q (q (w 0x2012c5e90001 0x5a40004029807a 0xce0b280008057 0x201ac1610001) (w 0x59c00040378672 0xf61a480008073 0x201fc1630001 0xccc00040438676)) (q (w 0x17e1a380008097 0x2039c2410001 0x2cec000407996ce 0x1d603a800080ff) (w 0x2048c8b90001 0x209c000408b8116 0x25e04b80008127 0x204cc0cf0001)))) (q (q (q (w 0x2474000409b831a 0x29e1148000813b 0x2004c009044d 0x121443a40018106) (w 0x1b64444856b1106 0x20e00b8855085a 0x154a054c0250271 0x2be3a688fd14d2)) (q (w 0x117446e80f90a4a 0x81a058c4d90c6e 0x6c301808d092e 0x1aac3e2887d09d2) (w 0xe74034822d085a 0xff405880710186 0x5442a080250116 0x220c43a87fd02aa))) (q (q (w 0x149408080ae8037 0x6c0ca80f90ffa 0x136431b808b0a82 0x3c00b80830f26) (w 0x2633080088037 0x2e642748041010e 0x220c43a887d108a 0x1a5426c8637004a)) (q (w 0x1ff427c86cf09ea 0x5c00d800f0f26 0x6e4e480a90016 0x21f45cc84e90011) (w 0x84c27c86cf10ea 0x6a004c4d90c6e 0xfc0ed401b8156 0x260420a40418066))))) (q (q (q (q (w 0x6a003c4e9000e 0xe74030401b8136 0x4242094061808e 0x1dd422d80a1032e) (w 0x45c0a580710a22 0x6c0f285410ee2 0x18400b80970f26 0x21c0044061804a)) (q (w 0xd72004c4f51232 0x21142b580090d76 0x9400b879300c2 0x23f2004c9c90036) (w 0x22c00b806900ea 0x11c018807a80c3 0x11fa018c08b00c2 0x3e403a856b0b12))) (q (q (w 0x246403480710332 0x26c4028404789ea 0xc43c980470996 0x6c0128009002e) (w 0x11b2004c00f1392 0x4cc288403181c6 0x5c00481430036 0x26c00580170f26)) (q (w 0x18c4ea40098156 0xcc42e680088037 0x6c1af4047804a 0x9419880090096) (w 0x17c0b7401b801e 0x29c0448bdd003a 0x6e004801b0086 0x51c00c815d0021)))) (q (q (q (w 0x3c02a801b01ba 0x6e01b80199392 0x4e42ea8315176d 0x1abc2b580770266) (w 0x22403880f909ea 0x14443ca807100a2 0x6c00c81430012 0x11c27a89190662)) (q (w 0x5c3c98017004a 0x6e056806a8033 0x3c00589c90031 0x89400440198156) (w 0x100c2b58a5a806f 0x1b641d68877107e 0x13d421688550d2a 0x1b6402e40478052))) (q (q (w 0xdc0238005085a 0x146428f85210712 0xcc404b801700c6 0x22002c0090052) (w 0x140148331010a 0x1e4072847e800b 0x3400d40298086 0x4200dc56b00be)) (q (w 0x224014801b04ba 0x9400280090662 0xb2c2eb4011806e 0x4400e804305a2) (w 0x8c2008c0050032 0x1ba412383c91686 0xcc04881c90d06 0x6e0a18009007e)))))) (q (q (q (q (q (w 0x22400d815d0249 0xdc00480250662 0x2dd42c1401b8022 0xc62019c4f50d4a) (w 0xcc23f86350062 0x50c28880f90202 0x10401287fd0f26 0x5c00880370036)) (q (w 0x29c56040118032 0x4200cc04d00a2 0x2400280190016 0x26c05589c9001e) (w 0x260258152800b 0x10c14482830165 0x17c14487c68023 0x2742008c0170022))) (q (q (w 0xa427a8919007a 0x1400480170022 0x4630b80428013 0x13e4486867b045a) (w 0x6600b8875003a 0x6400dc0170ff9 0x2c72004c009000a 0x740084019851e)) (q (w 0xec566856e8023 0x14440fa80f90266 0x2401288750286 0x6c00b8793000a) (w 0x117409980d08013 0x14012801707c2 0xe9c05183908037 0x2e6452384050426)))) (q (q (q (w 0x1405c86950a0e 0x41c08284d90caa 0x211427a891908ba 0x5c004801b0032) (w 0x1e4a00cc025000a 0xad200cc019002e 0x6400280250662 0x2ac00b87fd0012)) (q (w 0x110c0d340098016 0x660048005009e 0x6e0e581cd0085 0x1200ec0250185) (w 0x2b3401640298102 0xce61380668063 0x23c35a80570f4d 0x19400081a316ea))) (q (q (w 0xce03980328003 0x24c04c805f0019 0x17c03f40378342 0x19c01fc0ab03c6) (w 0x2152019cc270066 0x13d435780418baa 0x5c00080190066 0xce00488e3000a)) (q (w 0x1c5c572807d0811 0x1abc14785d5106a 0x5c1c484f50d2a 0x2ac019806d0052) (w 0x9401d80050662 0x22014c00911c6 0xda000c0170002 0xce0d180590b4e))))) (q (q (q (q (w 0x15fc02980bb1069 0x13d43578b7500b6 0xde52d84d90caa 0xdc01e80330129) (w 0x1400b80010032 0x2ac014800911c6 0x8ac46680148003 0xec01987a711fe)) (q (w 0x414784f50d2a 0x1040028009004a 0x1abc0008017051e 0xbd400488e309ea) (w 0x159400440018012 0x5c3e340018002 0xac0eb81db03b2 0x5600480010072))) (q (q (w 0x47c00b8b750ccd 0x2400080350286 0x1242a94001802a 0x1364331857f115e) (w 0x21542a084db0d7e 0x1abc02d805316ea 0x1c9200ac0ab09ea 0x8c44d82070496)) (q (w 0x225c0734019803e 0x16c02980150032 0x1afc27a86af16ea 0x56055803b09b6) (w 0x662b3803d0035 0xcc403780170029 0x9447180ab000a 0x4206801914c2)))) (q (q (q (w 0xf4c06b40158012 0x6e04f800d0826 0xc435481f50041 0x136c35f84d90cc6) (w 0x7e206833100de 0x6e218803f0035 0x106400d801f0f35 0x2420680050afe)) (q (w 0x69a00dcb110156 0x243c582884b0042 0x198c1fe801b0fda 0x2dd426d86bf09b2) (w 0xcc403780170032 0x103401280ab000a 0x6e00a80090002 0x1c1c4809f0059))) (q (q (w 0x15fc011841907da 0x1bc26d86bf08be 0x25e402240078662 0x243c58288530e7a) (w 0x5400d80070fda 0x198c1fe801916ea 0x1bc00b803b09b2 0x103405580050662)) (q (w 0x24000802511c6 0x1792003c00905ea 0x50c626802d154e 0xad401c80350056) (w 0x1c01289bb0662 0x40558009000a 0x5c22140018016 0x1e00481a113c2))))))) (q (q (q (w 0xf45bb828b1501 0xfc0088381001a 0x9c027803300b2 0x68c0d08119002e) (w 0xc1908d1e8017 0x1bc47081d703b6 0x46400b800b013a 0x68c01380ab000a)) (q (w 0xcc400080090342 0x244718007004a 0xe401588fc8007 0x50412c8012800f) (w 0x1374003400b8002 0x1e00480030016 0xac0ec81d700cd 0x2400180050072))) (q (w 0x2624017801c800b 0x10ec0158005014a 0x240018001000e 0x3c003800111c2) (w 0x138e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  intro h31 h45 h55 h59 h61 h62 h80 h88 h95 h96 h107 h108 h109 h111 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574694 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4052,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z950,Z1965,(R u63 Z3270 63)⟩,⟨⟨Z315,Z4163,Z315,Z315⟩,(R u96 (R u88 Z1217 88) 96),(R (R (R u107 Z2220 107) u108 108) u123 123),Z3641⟩,⟨Z518,Z1403,(R u98 (R u82 Z2583 82) 98),Z3885⟩,⟨(R Z719 u80 80),(R u98 Z1739 98),(R u88 Z2898 88),Z3969⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4090,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u88 (R u82 Z1007 82) 88),Z2020,Z3380⟩,⟨Z342,Z1254,(R (R u45 Z2302 45) u61 61),Z3735⟩,⟨(R u107 Z557 107),Z1444,Z2647,Z3914⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u107 Z1792 107),(R u125 Z2957 125),Z3990⟩⟩,⟨⟨⟨Z194,Z4111,Z194,Z194⟩,Z1057,Z2052,Z3498⟩,⟨(R u88 Z391 88),(R u18 Z1293 18),(R Z2380 u109 109),Z3789⟩,⟨(R (R Z617 u80 80) u108 108),Z1508,Z2695,Z3933⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1850 u108 108),Z3017,Z4013⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4147,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u88 (R u82 Z1115 82) 88),Z2117,Z3577⟩,⟨(R u65 Z449 65),Z1341,(R (R (R (R Z2484 u80 80) u108 108) u111 111) u128 128),Z3837⟩,⟨Z647,(R u34 (R u1 Z1663 1) 34),(R Z2778 u62 62),Z3952⟩,⟨(R u82 Z909 82),(R u34 Z1911 34),(R u127 (R u125 Z3152 125) 127),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4058,(R u65 Z27 65),(R u65 Z27 65)⟩,Z962,(R Z1984 u55 55),Z3319⟩,⟨⟨Z320,(R Z4167 u62 62),Z320,Z320⟩,(R u96 (R u88 Z1225 88) 96),Z2236,Z3661⟩,⟨Z539,Z1424,Z2604,Z3897⟩,⟨(R Z723 u80 80),Z1746,Z2912,Z3975⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4097,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1011 82),Z2031,Z3432⟩,⟨Z346,Z1264,(R u45 Z2333 45),Z3756⟩,⟨Z571,(R (R Z1469 u31 31) u61 61),Z2655,Z3918⟩,⟨Z778,(R u34 Z1801 34),Z2969,Z3999⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4134,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1071,Z2060,Z3524⟩,⟨(R u1 Z417 1),(R u18 Z1306 18),(R u63 (R u45 Z2396 45) 63),Z3799⟩,⟨Z621,(R u96 Z1529 96),Z2700,Z3937⟩,⟨(R u82 (R u65 Z859 65) 82),(R u45 Z1866 45),(R Z3092 u59 59),Z4017⟩⟩,⟨⟨⟨Z281,(R Z4151 u62 62),Z281,Z281⟩,Z1141,(R u34 Z2134 34),Z3594⟩,⟨Z459,(R (R Z1366 u31 31) u59 59),Z2499,Z3854⟩,⟨Z658,(R u98 (R u65 Z1689 65) 98),Z2799,Z3956⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1932 98),(R u127 (R u125 Z3165 125) 127),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4062,(R u65 Z31 65),(R u65 Z31 65)⟩,Z967,(R Z2006 u111 111),Z3327⟩,⟨Z330,(R u88 Z1231 88),(R Z2247 u43 43),Z3683⟩,⟨(R u107 Z545 107),Z1429,(R (R Z2620 u55 55) u59 59),Z3902⟩,⟨Z729,(R Z1770 u43 43),(R (R Z2935 u59 59) u61 61),Z3979⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4101 u62 62),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1027,Z2041,Z3463⟩,⟨Z350,Z1274,Z2370,Z3763⟩,⟨Z590,(R u125 Z1480 125),Z2678,Z3922⟩,⟨Z784,(R u34 Z1813 34),Z2994,Z4004⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4138,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1081 18),Z2064,Z3540⟩,⟨(R u1 Z424 1),(R u82 Z1323 82),Z2446,Z3813⟩,⟨(R u45 Z631 45),(R u96 Z1540 96),(R (R Z2724 u55 55) u61 61),Z3941⟩,⟨(R u18 Z891 18),Z1881,Z3112,Z4022⟩⟩,⟨⟨⟨Z300,Z4155,Z300,Z300⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2160 98),Z3603⟩,⟨Z498,Z1375,Z2537,Z3866⟩,⟨(R Z669 u109 109),(R u34 Z1723 34),Z2805,(R Z3960 u62 62)⟩,⟨Z926,(R u98 Z1942 98),(R u125 Z3210 125),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4085,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z985 18),Z2011,Z3337⟩,⟨Z335,Z1242,(R u45 Z2294 45),Z3697⟩,⟨(R u107 Z551 107),Z1436,(R (R Z2642 u119 119) u123 123),Z3910⟩,⟨(R Z749 u31 31),(R u107 Z1781 107),(R u125 Z2945 125),Z3983⟩⟩,⟨⟨⟨Z184,Z4107,Z184,Z184⟩,Z1043,Z2045,Z3469⟩,⟨(R u88 Z382 88),Z1285,(R Z2376 u109 109),Z3774⟩,⟨(R Z612 u80 80),(R u125 Z1493 125),Z2682,Z3927⟩,⟨Z792,(R u98 Z1829 98),Z3004,Z4008⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4142,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u88 (R u82 Z1103 82) 88),(R u107 Z2093 107),Z3560⟩,⟨(R u65 Z441 65),(R u82 Z1331 82),Z2458,Z3826⟩,⟨(R u45 Z637 45),Z1546,(R Z2749 u119 119),Z3945⟩,⟨(R u82 Z902 82),(R Z1903 u109 109),(R (R Z3121 u108 108) u123 123),Z4028⟩⟩,⟨⟨⟨Z308,Z4159,Z308,Z308⟩,(R (R Z1181 u95 95) u119 119),(R u107 Z2211 107),Z3633⟩,⟨Z512,(R (R Z1392 u95 95) u123 123),(R u34 (R u18 Z2557 18) 34),Z3881⟩,⟨Z704,(R u98 Z1732 98),(R (R Z2881 u24 24) u55 55),Z3964⟩,⟨Z937,(R u98 Z1950 98),(R Z3229 u128 128),Z4047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4053,(R u65 Z24 65),(R u65 Z24 65)⟩,Z951,(R Z1979 u55 55),(R u63 Z3272 63)⟩,⟨⟨Z316,(R Z4164 u62 62),Z316,Z316⟩,(R u96 (R u88 Z1222 88) 96),(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3642⟩,⟨Z520,Z1404,(R u98 (R u82 Z2586 82) 98),Z3886⟩,⟨(R Z720 u80 80),(R u98 Z1740 98),(R u88 Z2901 88),Z3972⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4092,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u88 (R u82 Z1008 82) 88),Z2021,Z3384⟩,⟨Z343,Z1259,Z2329,Z3738⟩,⟨(R u107 Z558 107),Z1447,Z2652,Z3915⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z1795,(R Z2962 u123 123),Z3992⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4112,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1063,Z2054,Z3500⟩,⟨(R u88 Z395 88),(R u18 Z1297 18),(R u63 (R u45 Z2385 45) 63),Z3792⟩,⟨Z618,(R (R Z1526 u32 32) u62 62),Z2696,Z3934⟩,⟨(R u18 (R u1 Z836 1) 18),Z1852,Z3071,Z4014⟩⟩,⟨⟨⟨Z244,Z4148,Z244,Z244⟩,(R u82 Z1119 82),(R u34 Z2119 34),Z3579⟩,⟨(R u65 Z450 65),Z1355,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3842⟩,⟨Z650,(R u34 (R u1 Z1666 1) 34),(R Z2779 u62 62),Z3953⟩,⟨(R u82 Z910 82),(R u34 Z1916 34),(R u127 (R u125 Z3154 125) 127),(R Z4033 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4059,(R u65 Z28 65),(R u65 Z28 65)⟩,Z963,Z1985,Z3321⟩,⟨Z322,(R u96 (R u88 Z1226 88) 96),Z2240,Z3670⟩,⟨(R u107 Z542 107),(R u96 Z1425 96),(R (R Z2615 u55 55) u59 59),Z3899⟩,⟨Z724,Z1752,Z2922,Z3976⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4098,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1012 82),Z2034,Z3437⟩,⟨Z347,Z1265,Z2367,Z3758⟩,⟨Z572,(R (R Z1470 u31 31) u61 61),Z2656,Z3919⟩,⟨Z779,(R u34 Z1802 34),(R Z2990 u62 62),Z4000⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4135,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1072,Z2061,Z3536⟩,⟨(R u1 Z420 1),(R u82 Z1316 82),(R u63 (R u45 Z2398 45) 63),Z3801⟩,⟨(R u45 Z622 45),(R u96 Z1530 96),Z2707,Z3938⟩,⟨(R u82 (R u65 Z862 65) 82),(R u45 Z1867 45),(R Z3093 u59 59),Z4018⟩⟩,⟨⟨⟨Z282,(R Z4152 u62 62),Z282,Z282⟩,(R (R (R Z1151 u24 24) u31 31) u55 55),(R u98 Z2148 98),Z3595⟩,⟨Z486,(R (R Z1367 u31 31) u59 59),Z2511,Z3858⟩,⟨(R Z666 u109 109),(R u98 (R u65 Z1692 65) 98),Z2801,Z3957⟩,⟨Z917,(R u98 Z1936 98),(R u125 (R Z3175 u109 109) 125),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4063,(R u65 Z32 65),(R u65 Z32 65)⟩,Z969,(R (R Z2008 u111 111) u119 119),Z3328⟩,⟨Z331,Z1235,(R u45 Z2281 45),Z3684⟩,⟨(R u107 Z547 107),Z1430,Z2623,Z3905⟩,⟨Z735,(R u107 Z1777 107),(R (R Z2938 u59 59) u61 61),(R Z3980 u62 62)⟩⟩,⟨⟨⟨Z172,(R Z4102 u62 62),Z172,Z172⟩,Z1037,Z2042,Z3464⟩,⟨Z351,Z1277,Z2371,Z3764⟩,⟨Z593,(R u125 Z1482 125),Z2679,Z3923⟩,⟨Z786,(R u34 Z1815 34),Z2995,Z4005⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4139,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1083 18),(R u45 Z2070 45),Z3542⟩,⟨(R u65 Z434 65),(R u82 Z1325 82),Z2450,Z3816⟩,⟨Z632,(R u96 Z1541 96),(R (R Z2726 u55 55) u61 61),Z3942⟩,⟨(R u18 Z894 18),Z1882,(R (R (R Z3118 u108 108) u123 123) u128 128),Z4025⟩⟩,⟨⟨⟨Z302,Z4156,Z302,Z302⟩,(R u88 Z1156 88),(R u98 Z2161 98),Z3613⟩,⟨Z504,Z1381,Z2538,Z3868⟩,⟨(R Z670 u109 109),(R u34 (R Z1729 u2 2) 34),Z2859,Z3961⟩,⟨Z934,(R u98 Z1943 98),(R u125 Z3211 125),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4086,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u88 (R u82 Z997 82) 88),Z2013,Z3339⟩,⟨Z336,Z1247,(R (R u45 Z2297 45) u61 61),Z3703⟩,⟨(R u107 Z554 107),(R u96 Z1437 96),(R Z2644 u123 123),Z3911⟩,⟨(R Z750 u31 31),(R u107 Z1789 107),Z2948,Z3984⟩⟩,⟨⟨⟨Z185,Z4108,Z185,Z185⟩,Z1044,Z2046,Z3488⟩,⟨(R u88 Z385 88),Z1286,(R Z2377 u109 109),Z3784⟩,⟨(R (R Z613 u80 80) u108 108),(R Z1494 u95 95),Z2683,Z3928⟩,⟨Z795,(R u98 Z1837 98),Z3007,Z4010⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4143,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1109 82),(R u107 Z2094 107),Z3572⟩,⟨(R u65 Z443 65),(R u82 Z1332 82),Z2459,Z3829⟩,⟨(R u45 Z638 45),Z1551,Z2753,Z3947⟩,⟨(R u82 Z903 82),Z1905,(R (R (R Z3122 u108 108) u123 123) u128 128),Z4029⟩⟩,⟨⟨⟨Z309,Z4160,Z309,Z309⟩,(R u96 (R u88 Z1210 88) 96),(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3635⟩,⟨Z513,(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2560 18) 34),Z3882⟩,⟨Z714,(R u98 Z1735 98),(R (R Z2883 u24 24) u55 55),Z3965⟩,⟨Z940,Z1955,(R u63 Z3235 63),Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4056,(R u65 Z25 65),(R u65 Z25 65)⟩,Z952,(R Z1982 u55 55),Z3317⟩,⟨⟨Z317,Z4165,Z317,Z317⟩,(R u96 (R u88 Z1223 88) 96),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3644⟩,⟨Z524,(R u96 Z1421 96),(R u98 (R u82 Z2587 82) 98),Z3895⟩,⟨(R Z721 u80 80),(R u98 Z1742 98),(R u88 Z2904 88),Z3973⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4094,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u88 (R u82 Z1009 82) 88),Z2025,Z3385⟩,⟨Z344,Z1260,(R u45 Z2330 45),Z3739⟩,⟨Z559,Z1455,Z2653,Z3916⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z1799,Z2965,Z3993⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4113 u62 62),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1064,Z2055,Z3517⟩,⟨(R u88 Z398 88),(R u18 Z1299 18),(R u63 Z2390 63),Z3794⟩,⟨Z619,(R u96 Z1527 96),Z2697,Z3935⟩,⟨(R u18 (R u1 Z838 1) 18),(R u45 Z1854 45),Z3085,(R Z4015 u62 62)⟩⟩,⟨⟨⟨(R Z273 u2 2),Z4149,(R Z273 u2 2),(R Z273 u2 2)⟩,(R u82 Z1121 82),(R u34 Z2125 34),Z3591⟩,⟨(R u65 Z452 65),(R (R Z1363 u31 31) u59 59),(R (R (R (R Z2486 u80 80) u108 108) u111 111) u128 128),Z3847⟩,⟨Z652,(R u34 (R u1 Z1668 1) 34),Z2793,Z3954⟩,⟨(R u82 Z912 82),(R u34 Z1917 34),(R u127 (R u125 Z3161 125) 127),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4060,(R u65 Z29 65),(R u65 Z29 65)⟩,Z964,Z1991,Z3323⟩,⟨Z323,(R u88 Z1227 88),Z2241,Z3680⟩,⟨Z543,(R u96 Z1426 96),(R (R Z2616 u55 55) u59 59),Z3900⟩,⟨Z725,Z1765,(R (R Z2933 u59 59) u61 61),Z3977⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4099,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1023,Z2039,Z3460⟩,⟨Z348,Z1267,Z2368,Z3760⟩,⟨Z573,(R (R Z1471 u31 31) u61 61),Z2665,Z3920⟩,⟨Z781,(R u34 Z1810 34),(R Z2991 u62 62),Z4002⟩⟩,⟨⟨⟨Z218,Z4136,Z218,Z218⟩,Z1074,Z2062,Z3538⟩,⟨(R u1 Z421 1),(R u82 Z1319 82),(R u63 Z2402 63),Z3803⟩,⟨(R u45 Z628 45),(R u96 Z1538 96),(R (R Z2721 u55 55) u61 61),(R Z3939 u62 62)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u45 Z1872 45),(R Z3094 u59 59),Z4020⟩⟩,⟨⟨⟨Z288,Z4153,Z288,Z288⟩,(R (R (R Z1153 u24 24) u31 31) u55 55),(R u98 Z2151 98),Z3596⟩,⟨Z492,Z1369,Z2512,Z3860⟩,⟨(R Z667 u109 109),(R u98 (R u65 Z1694 65) 98),Z2802,Z3958⟩,⟨Z922,(R u98 Z1937 98),(R u125 Z3208 125),Z4041⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4064 u62 62),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z972 18),(R (R Z2009 u111 111) u119 119),Z3333⟩,⟨Z333,Z1236,(R u45 Z2283 45),Z3686⟩,⟨(R u107 Z548 107),(R u96 Z1432 96),Z2630,Z3906⟩,⟨(R Z747 u31 31),Z1778,(R u125 Z2943 125),Z3981⟩⟩,⟨⟨⟨Z175,Z4105,Z175,Z175⟩,Z1038,Z2043,Z3465⟩,⟨Z353,Z1282,Z2374,Z3765⟩,⟨Z594,(R u125 Z1483 125),Z2680,Z3924⟩,⟨Z788,(R u98 Z1826 98),Z3001,Z4006⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4140 u62 62),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1093 18),(R u45 Z2083 45),Z3543⟩,⟨(R u65 Z437 65),(R u82 Z1328 82),Z2453,Z3817⟩,⟨(R u45 Z633 45),(R u96 Z1542 96),(R u125 Z2735 125),Z3943⟩,⟨(R u18 (R Z900 u2 2) 18),Z1888,(R (R Z3119 u123 123) u128 128),Z4026⟩⟩,⟨⟨⟨Z303,(R Z4157 u62 62),Z303,Z303⟩,(R u88 Z1158 88),(R u98 Z2163 98),Z3620⟩,⟨(R Z509 u66 66),(R (R Z1389 u95 95) u123 123),Z2539,Z3875⟩,⟨Z671,(R u98 Z1730 98),Z2871,Z3962⟩,⟨Z935,(R u98 Z1944 98),(R u125 Z3212 125),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4088,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z998 82),Z2016,Z3341⟩,⟨Z340,Z1248,(R (R u45 Z2299 45) u61 61),Z3725⟩,⟨Z555,(R u96 Z1438 96),(R (R Z2645 u119 119) u123 123),Z3912⟩,⟨Z761,(R u107 Z1790 107),(R u125 Z2955 125),Z3985⟩⟩,⟨⟨⟨Z187,Z4109,Z187,Z187⟩,Z1046,Z2047,Z3495⟩,⟨Z386,Z1288,(R Z2378 u109 109),Z3786⟩,⟨(R (R Z614 u80 80) u108 108),Z1500,Z2690,Z3931⟩,⟨(R Z801 u32 32),(R u98 Z1838 98),Z3015,Z4011⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4144,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u88 (R u82 Z1113 82) 88),(R u107 Z2106 107),Z3574⟩,⟨(R u65 Z446 65),(R u82 Z1334 82),Z2460,Z3830⟩,⟨Z645,(R u96 (R u88 Z1643 88) 96),Z2756,Z3948⟩,⟨(R u82 Z906 82),(R u34 Z1906 34),(R (R Z3123 u108 108) u128 128),Z4030⟩⟩,⟨⟨⟨Z310,(R Z4161 u62 62),Z310,Z310⟩,(R u96 (R u88 Z1213 88) 96),(R (R (R u107 Z2218 107) u108 108) u111 111),Z3637⟩,⟨Z515,Z1394,(R u34 (R u18 Z2561 18) 34),Z3883⟩,⟨Z716,(R u98 Z1736 98),(R (R Z2884 u24 24) u55 55),Z3967⟩,⟨Z941,Z1958,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z4049 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4057,(R u65 Z26 65),(R u65 Z26 65)⟩,Z961,(R Z1983 u55 55),Z3318⟩,⟨⟨Z318,(R Z4166 u62 62),Z318,Z318⟩,(R u88 Z1224 88),Z2235,Z3651⟩,⟨Z529,Z1423,Z2594,Z3896⟩,⟨Z722,(R u98 (R Z1745 u66 66) 98),(R (R Z2906 u119 119) u128 128),Z3974⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4096,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1010 82),Z2028,Z3397⟩,⟨Z345,Z1262,(R u45 Z2331 45),Z3741⟩,⟨Z565,Z1464,Z2654,(R Z3917 u62 62)⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1800 34),Z2968,Z3994⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4133,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1065,Z2057,Z3521⟩,⟨(R Z401 u80 80),(R u18 Z1303 18),(R u63 Z2392 63),Z3795⟩,⟨Z620,(R u96 Z1528 96),Z2699,Z3936⟩,⟨(R u18 (R u1 Z840 1) 18),Z1855,Z3086,(R Z4016 u62 62)⟩⟩,⟨⟨⟨Z275,Z4150,Z275,Z275⟩,Z1129,(R u34 Z2128 34),Z3593⟩,⟨Z455,(R (R Z1364 u31 31) u59 59),Z2488,Z3848⟩,⟨Z656,(R u34 (R u1 Z1669 1) 34),Z2794,Z3955⟩,⟨(R u82 Z914 82),(R u34 Z1922 34),(R u127 (R u125 Z3163 125) 127),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4061,(R u65 Z30 65),(R u65 Z30 65)⟩,Z966,(R (R Z2005 u111 111) u119 119),Z3325⟩,⟨Z328,(R u96 (R u88 Z1228 88) 96),Z2242,Z3682⟩,⟨Z544,(R u96 Z1427 96),(R (R Z2619 u55 55) u59 59),Z3901⟩,⟨Z726,(R Z1768 u43 43),(R (R Z2934 u59 59) u61 61),Z3978⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4100,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1025,Z2040,Z3462⟩,⟨Z349,Z1273,Z2369,Z3762⟩,⟨Z588,(R (R Z1473 u31 31) u61 61),Z2673,Z3921⟩,⟨Z782,(R u34 Z1811 34),Z2992,Z4003⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4137,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1076,Z2063,Z3539⟩,⟨(R u1 Z423 1),(R u82 Z1322 82),Z2435,Z3806⟩,⟨Z630,(R u96 Z1539 96),(R (R Z2722 u55 55) u61 61),Z3940⟩,⟨(R u82 (R u65 Z866 65) 82),Z1875,(R Z3096 u59 59),Z4021⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4154,(R Z296 u66 66),(R Z296 u66 66)⟩,(R (R (R Z1154 u24 24) u31 31) u55 55),(R u98 Z2152 98),Z3598⟩,⟨Z497,Z1370,Z2513,Z3861⟩,⟨(R Z668 u109 109),(R u98 (R u65 Z1695 65) 98),Z2804,Z3959⟩,⟨Z924,(R u98 Z1938 98),(R u125 Z3209 125),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4080,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z974 18),(R (R Z2010 u111 111) u119 119),Z3335⟩,⟨Z334,Z1239,(R u45 Z2285 45),Z3690⟩,⟨Z550,(R u96 Z1433 96),(R (R Z2641 u119 119) u123 123),Z3909⟩,⟨(R Z748 u31 31),(R u107 Z1780 107),(R u125 Z2944 125),Z3982⟩⟩,⟨⟨⟨Z176,Z4106,Z176,Z176⟩,Z1039,Z2044,Z3467⟩,⟨(R Z378 u24 24),Z1283,Z2375,Z3773⟩,⟨Z599,(R u125 Z1492 125),Z2681,Z3926⟩,⟨Z790,(R u98 Z1828 98),Z3003,Z4007⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4141,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1094 18),(R Z2088 u43 43),Z3553⟩,⟨(R u65 Z440 65),(R u82 Z1329 82),Z2456,Z3823⟩,⟨(R u45 Z634 45),Z1545,(R u125 Z2743 125),Z3944⟩,⟨(R u82 Z901 82),Z1894,(R (R (R Z3120 u108 108) u123 123) u128 128),Z4027⟩⟩,⟨⟨⟨Z305,Z4158,Z305,Z305⟩,(R u88 Z1161 88),(R Z2166 u108 108),Z3632⟩,⟨(R Z510 u66 66),(R (R Z1390 u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),Z3880⟩,⟨Z703,(R u98 Z1731 98),(R Z2880 u55 55),Z3963⟩,⟨Z936,(R u98 Z1948 98),(R u125 Z3213 125),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4089,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1000 82),Z2019,Z3368⟩,⟨Z341,Z1251,(R (R u45 Z2300 45) u61 61),Z3733⟩,⟨(R u107 Z556 107),(R u96 Z1439 96),(R (R Z2646 u119 119) u123 123),Z3913⟩,⟨(R (R Z771 u80 80) u95 95),Z1791,(R u125 Z2956 125),Z3986⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4110,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1052,Z2051,Z3496⟩,⟨(R u88 Z389 88),(R u18 Z1290 18),(R Z2379 u109 109),Z3787⟩,⟨(R (R Z616 u80 80) u108 108),Z1506,Z2691,Z3932⟩,⟨Z830,(R u98 Z1841 98),Z3016,Z4012⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4146,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u88 (R u82 Z1114 82) 88),(R Z2115 u109 109),Z3575⟩,⟨(R u65 Z447 65),Z1337,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3835⟩,⟨Z646,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z2757,Z3949⟩,⟨(R u82 Z907 82),(R u34 Z1910 34),(R u127 (R u125 Z3151 125) 127),Z4031⟩⟩,⟨⟨⟨Z314,Z4162,Z314,Z314⟩,(R u96 (R u88 Z1216 88) 96),(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3639⟩,⟨Z517,Z1398,(R u98 (R u82 Z2577 82) 98),Z3884⟩,⟨(R Z718 u80 80),(R u98 Z1737 98),Z2897,Z3968⟩,⟨Z948,Z1962,(R u63 Z3269 63),Z4051⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
