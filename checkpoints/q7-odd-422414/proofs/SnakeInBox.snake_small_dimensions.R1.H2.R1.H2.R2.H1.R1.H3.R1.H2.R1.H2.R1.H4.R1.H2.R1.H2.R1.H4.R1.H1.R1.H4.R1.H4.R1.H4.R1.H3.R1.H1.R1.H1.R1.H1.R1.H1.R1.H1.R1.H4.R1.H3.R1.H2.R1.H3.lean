import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s2576540 : Store4 := (node (node (node (node (node (lf 155655) (lf 3288719401) (lf 16443416725) (lf 3211569)) (node (lf 96216999387275) (lf 101167352135846) (lf 1859683) (lf 128653061865496)) (node (lf 1286173) (lf 103916399665309) (lf 62129722712141) (lf 126456051843126)) (node (lf 7046766631) (lf 981896882577490058) (lf 136905641320629) (lf 136355548954736))) (node (node (lf 1543626759) (lf 63225878470707) (lf 14564270233) (lf 3342675)) (node (lf 14161240211) (lf 8120639513) (lf 1892455) (lf 131951865233436)) (node (lf 10537345169) (lf 811075) (lf 9298240007367613317292) (lf 138550948364346)) (node (lf 1400875) (lf 15906480269) (lf 136905641238745) (lf 1400875))) (node (node (lf 92919001325703) (lf 8929043885775664726162) (lf 121510733373595) (lf 3342709)) (node (lf 100615582834823) (lf 33539064487963) (lf 66527500754985) (lf 1876131)) (node (lf 1482915) (lf 1876181) (lf 62129386946608) (lf 16912449603)) (node (lf 8633913990596238000266) (lf 16174948497) (lf 139104664395965) (lf 8633913990596238000266))) (node (node (lf 13624500363) (lf 16443220149) (lf 121510733455517) (lf 128652524994576)) (node (lf 50031738724379) (lf 1548349) (lf 1925227) (lf 13087653934)) (node (lf 88858040197222780681601030) (lf 14027399367) (lf 134156727894226) (lf 16241279077)) (node (lf 8707709976289488486540) (lf 8929206032956583854226) (lf 3211543) (lf 8707709976289488486540)))) (node (node (node (lf 1138823) (lf 3288670225) (lf 118761350283414) (lf 3277107)) (node (lf 1812111379) (lf 1515577) (lf 133606435250403) (lf 138548666662936)) (node (lf 12684861595) (lf 139100906021021) (lf 68727060930637) (lf 136351656640566)) (node (lf 7046897705) (lf 6241755211) (lf 139104933028021) (lf 138555109113976))) (node (node (lf 4764917767) (lf 92487031301390908245950482) (lf 136903762026649) (lf 3309923)) (node (lf 86321931657363) (lf 136901614297269) (lf 56631426072614) (lf 11677319203)) (node (lf 10470228112) (lf 1859779) (lf 1925351) (lf 1597541)) (node (lf 58827026554891) (lf 5369282574) (lf 136905574121656) (lf 58827026554891))) (node (node (lf 1812062219) (lf 4094074931) (lf 990912328639266970) (lf 83572547584016)) (node (lf 12282159239) (lf 32989308665882) (lf 108807751456828358694338600) (lf 15704809578)) (node (lf 1482925) (lf 6912794631) (lf 1085497268139327664) (lf 126458467762266)) (node (lf 4094009387) (lf 63227623530515) (lf 139104060407996) (lf 4094009387))) (node (node (lf 1140973575) (lf 31339772796951) (lf 16980353237) (lf 138548129792016)) (node (lf 6107127819) (lf 8389107771) (lf 59380809351210) (lf 126455514972206)) (node (lf 96218610196615) (lf 14564335817) (lf 2007157) (lf 16912449637)) (node (lf 26941189316623) (lf 7852433491) (lf 3227941) (lf 26941189316623)))) (node (node (node (lf 1204363) (lf 132503030833297) (lf 1777753) (lf 3350935)) (node (lf 3422773267) (lf 3825655833) (lf 827491) (lf 102265050841116)) (node (lf 14832345237) (lf 4094107697) (lf 110016824881924623227781164) (lf 119859250413626)) (node (lf 15637749927) (lf 7315628109) (lf 9298276040562678857908) (lf 15637749927))) (node (node (lf 10134610055) (lf 133602945179827) (lf 1794139) (lf 3309929)) (node (lf 1237015) (lf 136901614182553) (lf 15504007367) (lf 12482723875)) (node (lf 417827) (lf 1646787) (lf 1974385) (lf 15704342595)) (node (lf 102816082665643) (lf 7583965257) (lf 2072701) (lf 102816082665643))) (node (node (lf 5033385995) (lf 4094074901) (lf 68725718605853) (lf 95667175669776)) (node (lf 396347555212083208) (lf 103916399648923) (lf 136904835915945) (lf 16241680498)) (node (lf 1368103) (lf 1035937878814244998) (lf 64329148424243) (lf 136354072559706)) (node (lf 7315267629) (lf 14698586323) (lf 3195139) (lf 7315267629))) (node (node (lf 3154255887) (lf 30790016974870) (lf 16980353181) (lf 100065759117336)) (node (lf 120407060603027) (lf 68723570860077) (lf 15906726059) (lf 136351119769646)) (node (lf 127005875364007) (lf 1663051) (lf 68727329415253) (lf 133056342933606)) (node (lf 26391433494542) (lf 7852433429) (lf 3162407) (lf 26391433494542)))) (node (node (node (lf 1597587) (lf 63225610018867) (lf 1777865) (lf 3342661)) (node (lf 10403111059) (lf 3825639449) (lf 1876195) (lf 10469810204)) (node (lf 213014) (lf 458800) (lf 139104396091565) (lf 128655343566906)) (node (lf 12416524425) (lf 14832771277) (lf 66528238960728) (lf 12416524425))) (node (node (lf 13356032135) (lf 133603213631667) (lf 50583642390554) (lf 3342701)) (node (lf 3691175955) (lf 1116994424628641944) (lf 1908841) (lf 1597603)) (node (lf 1466531) (lf 1745097) (lf 62129454063665) (lf 16241279043)) (node (lf 129205167055019) (lf 132505178579089) (lf 68727262249020) (lf 129205167055019))) (node (node (lf 10403045515) (lf 12148170901) (lf 14832853197) (lf 119856431841296)) (node (lf 1946378251) (lf 103366643826842) (lf 9150666052579048063176) (lf 16912769148)) (node (lf 30239724199943) (lf 7047028807) (lf 63228495937586) (lf 15704342629)) (node (lf 12685025453) (lf 16309248211) (lf 3293443) (lf 12685025453))) (node (node (lf 3154239495) (lf 101717107957911) (lf 14832836817) (lf 119856968712216)) (node (lf 120409073868947) (lf 4094009373) (lf 15772442795) (lf 13087719478)) (node (lf 8486322021408760414342) (lf 99740291233316286277107722) (lf 112434528969722038816768052) (lf 133056611369066)) (node (lf 11745452175) (lf 14295916693) (lf 3162411) (lf 11745452175))))) (node (node (node (node (lf 548871) (lf 3288719377) (lf 9003002018649834406036) (lf 3309873)) (node (lf 96216999387271) (lf 101167352135830) (lf 63229100089443) (lf 131951596797976)) (node (lf 270231922305826828) (lf 139100906021045) (lf 62129722712109) (lf 128655075131446)) (node (lf 3825606697) (lf 1053954476615417994) (lf 139104664576213) (lf 138554572243056))) (node (node (lf 2617368583) (lf 63225610002451) (lf 16711884953) (lf 3342685)) (node (lf 14161436819) (lf 66524279021593) (lf 57181517660230) (lf 133051376877596)) (node (lf 1286297) (lf 1630403) (lf 1974507) (lf 14630469699)) (node (lf 58827026571307) (lf 5436432399) (lf 136905641107641) (lf 58827026571307))) (node (node (lf 900812294115631238) (lf 8929061900174174208146) (lf 120960977617098) (lf 3252619)) (node (lf 10268893319) (lf 33539064422427) (lf 66528037642313) (lf 15435874339)) (node (lf 1417385) (lf 1026937276964864194) (lf 16175177937) (lf 16913031292)) (node (lf 8633913991695749628042) (lf 1080978823225868432) (lf 139104597410012) (lf 8633913991695749628042))) (node (node (lf 918828892453707914) (lf 16443154581) (lf 139103053766861) (lf 131951059927056)) (node (lf 3959644179) (lf 4094124085) (lf 59930564976683) (lf 119858445107246)) (node (lf 88859811084653856798556166) (lf 14564270279) (lf 134156727894194) (lf 16242221170)) (node (lf 1433647) (lf 1744981) (lf 3244315) (lf 1433647)))) (node (node (node (lf 1204359) (lf 7583703081) (lf 14497235094) (lf 3309875)) (node (lf 1812127763) (lf 3825655861) (lf 8634112179769926238370) (lf 10469269532)) (node (lf 14832345243) (lf 139100905906333) (lf 68727060930605) (lf 138550679928886)) (node (lf 11879653543) (lf 7315497035) (lf 9298276040563618513076) (lf 11879653543))) (node (node (lf 4765048839) (lf 92487031319405306755432466) (lf 16711885001) (lf 3342691)) (node (lf 117108525703317) (lf 136901614297257) (lf 128108608643271) (lf 11678277678)) (node (lf 1335331) (lf 630857) (lf 1925295) (lf 1876163)) (node (lf 90067113590792198824411146) (lf 4966629390) (lf 136905573990584) (lf 90067113590792198824411146))) (node (node (lf 2885804043) (lf 7852171315) (lf 120410617757850) (lf 85771570872336)) (node (lf 819738705199775878) (lf 32989308600346) (lf 108807751488355205353373736) (lf 16107044899)) (node (lf 1876141) (lf 15503794375) (lf 1990771) (lf 128657491050586)) (node (lf 3020251149) (lf 63228026183699) (lf 1139544861982818492) (lf 3020251149))) (node (node (lf 1140973575) (lf 31339772698647) (lf 14832803997) (lf 85772107743256)) (node (lf 6107389979) (lf 33539064504349) (lf 59380809154602) (lf 128654538260526)) (node (lf 100616656707719) (lf 15638077641) (lf 68727597867123) (lf 16913309820)) (node (lf 25841409253391) (lf 7852466261) (lf 3260709) (lf 25841409253391)))) (node (node (node (lf 1335435) (lf 132503030800529) (lf 66526426865689) (lf 3178821)) (node (lf 5570256915) (lf 8120639543) (lf 860261) (lf 10469531676)) (node (lf 14832607389) (lf 4026990640) (lf 139104127639757) (lf 12483076154)) (node (lf 12416589993) (lf 14027432139) (lf 2039929) (lf 12416589993))) (node (node (lf 13355835527) (lf 102816485367955) (lf 51133398278219) (lf 3342697)) (node (lf 1677910035) (lf 833265998702641304) (lf 15504007335) (lf 12483584058)) (node (lf 811043) (lf 1679555) (lf 62129722695761) (lf 15705071722)) (node (lf 102815948431499) (lf 7583965201) (lf 68727329366077) (lf 102815948431499))) (node (node (lf 5033517067) (lf 7852236853) (lf 68725718491165) (lf 100065222246416)) (node (lf 12416393367) (lf 103916399583387) (lf 136905372803273) (lf 16643981347)) (node (lf 30239724216359) (lf 1646665) (lf 63779392733266) (lf 138553095848026)) (node (lf 7315365933) (lf 16309199059) (lf 3227907) (lf 7315365933))) (node (node (lf 3154239499) (lf 30790016876566) (lf 139103053717661) (lf 102264782405656)) (node (lf 102814874558603) (lf 68723570860061) (lf 130307900334283) (lf 138550143057966)) (node (lf 127005875298439) (lf 6107537483) (lf 68727329415221) (lf 136354877866086)) (node (lf 25841342136334) (lf 14564368595) (lf 3211559) (lf 25841342136334)))) (node (node (node (lf 873787397950750854) (lf 63225878454323) (lf 2040025) (lf 3293515)) (node (lf 12013723795) (lf 8120639541) (lf 1908965) (lf 15369207836)) (node (lf 213006) (lf 581699) (lf 139104127393965) (lf 131953878499386)) (node (lf 15637881001) (lf 15906513101) (lf 66528238960696) (lf 15637881001))) (node (node (lf 7305658333200028598407) (lf 133602945163411) (lf 50033282596890) (lf 3285391)) (node (lf 3691175943) (lf 1116994424494424216) (lf 66528037642343) (lf 14630469667)) (node (lf 1859747) (lf 1876169) (lf 62129655578704) (lf 16241942642)) (node (lf 129205167022219) (lf 16174948553) (lf 68727262117948) (lf 129205167022219))) (node (node (lf 13624270987) (lf 16443154611) (lf 16980353243) (lf 9664503824)) (node (lf 3959660571) (lf 103366643761306) (lf 8855486620552901755048) (lf 100067235512366)) (node (lf 56628540203047) (lf 5973352521) (lf 134706483716307) (lf 15705350250)) (node (lf 15906250925) (lf 14698569875) (lf 3326211) (lf 15906250925))) (node (node (lf 122887) (lf 101717107859607) (lf 1810649) (lf 10201374744)) (node (lf 120409073868939) (lf 8389107757) (lf 1062978719843958954) (lf 119858981978166)) (node (lf 1384489) (lf 129207314784459) (lf 112434676557187076642734132) (lf 136355146301546)) (node (lf 792729753094504590) (lf 14832836821) (lf 3244331) (lf 792729753094504590))))) (node (node (node (node (lf 548883) (lf 7583703087) (lf 14564352151) (lf 3162419)) (node (lf 7674638247921714299016) (lf 101167352037526) (lf 106993846205060452603936802) (lf 133051108442136)) (node (lf 414364153013288980) (lf 103916399599773) (lf 68726792478797) (lf 131953610063926)) (node (lf 3288670217) (lf 1679437) (lf 139104664576181) (lf 136355683172466))) (node (node (lf 4764852231) (lf 63225878437907) (lf 16711885013) (lf 3318163)) (node (lf 7748434236364146507923) (lf 94300641405253634983526424) (lf 57181517660198) (lf 136349911810076)) (node (lf 1286289) (lf 1663171) (lf 1974503) (lf 14631329882)) (node (lf 58827831877675) (lf 5369315398) (lf 136904835801273) (lf 58827831877675))) (node (node (lf 900812294652502150) (lf 1482805) (lf 120960977617050) (lf 3187075)) (node (lf 12282175639) (lf 32439015923739) (lf 66528037642281) (lf 15436374118)) (node (lf 1482921) (lf 1630279) (lf 16175145169) (lf 14630559834)) (node (lf 1417261) (lf 1728595) (lf 139104597409980) (lf 1417261))) (node (node (lf 1171471) (lf 1499191) (lf 121510733389981) (lf 133050571571216)) (node (lf 6107127827) (lf 4094124077) (lf 58830516477995) (lf 11677769774)) (node (lf 88859811120682653817520134) (lf 15638012103) (lf 134156727763122) (lf 16643981413)) (node (lf 26941189349415) (lf 5973385299) (lf 3178789) (lf 26941189349415)))) (node (node (node (lf 1335431) (lf 7583703057) (lf 14497136790) (lf 3211577)) (node (lf 3422740499) (lf 66524279136309) (lf 8929260084949279064226) (lf 95667980976156)) (node (lf 121508719730843) (lf 851282596235411612) (lf 110016382146554406048989228) (lf 12482797626)) (node (lf 12416524455) (lf 6241787981) (lf 9150688575524852891828) (lf 12416524455))) (node (node (lf 11208302727) (lf 102816619602099) (lf 14564270233) (lf 3178857)) (node (lf 954862087250813074) (lf 136901614297241) (lf 15638257863) (lf 12214255651)) (node (lf 319523) (lf 696397) (lf 1892527) (lf 15435874371)) (node (lf 90068884478223274941366282) (lf 1712209) (lf 1121530463204868280) (lf 90068884478223274941366282))) (node (node (lf 5033287691) (lf 4094107701) (lf 1810525) (lf 9663963152)) (node (lf 1253401) (lf 32438948806682) (lf 136905372803303) (lf 16107462768)) (node (lf 1876149) (lf 13490512007) (lf 64329148555347) (lf 131956025983066)) (node (lf 7315234859) (lf 12470404363979179180050) (lf 3162371) (lf 7315234859))) (node (node (lf 3154255887) (lf 30239992635415) (lf 16980353229) (lf 10200834072)) (node (lf 85232590957988797898440714) (lf 68723570860085) (lf 58830449360938) (lf 131953073193006)) (node (lf 127005875314855) (lf 15638143177) (lf 66528306159701) (lf 128658296356966)) (node (lf 26391433527334) (lf 7852499029) (lf 3309861) (lf 26391433527334)))) (node (node (node (lf 1597579) (lf 1466419) (lf 1777877) (lf 3227973)) (node (lf 5570453523) (lf 66524279136297) (lf 893029) (lf 13087506460)) (node (lf 8117414155484147122316) (lf 491576) (lf 139104127639725) (lf 15369453626)) (node (lf 11879653513) (lf 14832738507) (lf 66528306077753) (lf 11879653513))) (node (node (lf 11208417415) (lf 133603213615283) (lf 50583642456138) (lf 3178861)) (node (lf 1677910023) (lf 1116994424628740264) (lf 127008828350631) (lf 548899)) (node (lf 1368227) (lf 1745091) (lf 62129722695729) (lf 16107044931)) (node (lf 129205167038635) (lf 16174948557) (lf 68726792364093) (lf 129205167038635))) (node (node (lf 10403029131) (lf 12416622771) (lf 12839352759550854397980) (lf 102264245534736)) (node (lf 7969822186296669536392) (lf 102816351084699) (lf 136905372803241) (lf 16644333688)) (node (lf 56628003282983) (lf 5436416071) (lf 63779392733234) (lf 15435874405)) (node (lf 12684992683) (lf 14295916691) (lf 3260675) (lf 12684992683))) (node (node (lf 122891) (lf 30239925518358) (lf 139103053652125) (lf 10201096216)) (node (lf 120407060603019) (lf 4094074909) (lf 130307900334251) (lf 102266795671606)) (node (lf 6715398561535624495238) (lf 7181393995) (lf 68727597867093) (lf 138553901154406)) (node (lf 11879702699) (lf 14832804051) (lf 3309863) (lf 11879702699)))) (node (node (node (lf 1105927) (lf 63225475784723) (lf 1777817) (lf 3162451)) (node (lf 14161207443) (lf 3825541145) (lf 1941733) (lf 126454307012636)) (node (lf 180238) (lf 614467) (lf 9298240007368016167116) (lf 133053390143546)) (node (lf 15637749897) (lf 15906611405) (lf 66528238829624) (lf 15637749897))) (node (node (lf 92918464454791) (lf 133603213598867) (lf 121510733439179) (lf 3277173)) (node (lf 10256632912558071889926) (lf 1531963) (lf 62129454243913) (lf 14631067738)) (node (lf 10773348927599370633250) (lf 1745101) (lf 62129655578672) (lf 16643981379)) (node (lf 6862972516324592599178) (lf 14027399313) (lf 68726725247036) (lf 6862972516324592599178))) (node (node (lf 11476885643) (lf 12685090997) (lf 14832853149) (lf 15369109520)) (node (lf 6107144219) (lf 846779546229620890) (lf 9150634525732254580904) (lf 102266258800686)) (node (lf 56628003266567) (lf 7047094345) (lf 134706483585203) (lf 16107044965)) (node (lf 15906349229) (lf 16309182611) (lf 3350935) (lf 15906349229))) (node (node (lf 3154239495) (lf 100617327796375) (lf 1810641) (lf 15369175064)) (node (lf 837755303000948874) (lf 8389107741) (lf 1941613) (lf 12214640694)) (node (lf 3288670247) (lf 120410282221707) (lf 139104933028083) (lf 138554169589866)) (node (lf 1450033) (lf 16443449557) (lf 3309867) (lf 1450033))))) (node (node (node (node (lf 9518817198302440800262) (lf 7583703085) (lf 14497235142) (lf 3195187)) (node (lf 1204243) (lf 100617260679318) (lf 106994141370980030466244642) (lf 136349643374616)) (node (lf 414364153013288972) (lf 139100906021037) (lf 68726792478765) (lf 133053121708086)) (node (lf 7046832169) (lf 5436448843) (lf 139104933028053) (lf 138554706460786))) (node (node (lf 2617434119) (lf 92484965266054652776169490) (lf 14564368537) (lf 3162467)) (node (lf 10182981059645284720658) (lf 101717107974297) (lf 57181517430822) (lf 138548935098396)) (node (lf 1253521) (lf 1728707) (lf 1974447) (lf 827459)) (node (lf 58827831894059) (lf 5369315342) (lf 136905574121688) (lf 58827831894059))) (node (node (lf 1138699) (lf 3825639475) (lf 120960977551514) (lf 3219847)) (node (lf 12282159251) (lf 32989308665898) (lf 108807456308923179341512744) (lf 15704342563)) (node (lf 1876137) (lf 6912811079) (lf 132507057856721) (lf 15369715802)) (node (lf 3288703019) (lf 63228026200147) (lf 139104597278908) (lf 3288703019))) (node (node (lf 1140973579) (lf 31339772796967) (lf 139103053766813) (lf 136349106503696)) (node (lf 3959644171) (lf 4094124061) (lf 59380809351242) (lf 15369355310)) (node (lf 100617059377319) (lf 13490512009) (lf 133605831098546) (lf 16644874360)) (node (lf 26941189349391) (lf 6241820755) (lf 3195173) (lf 26941189349391)))) (node (node (node (lf 1597575) (lf 91882494582086001678942224) (lf 14094483606) (lf 3277117)) (node (lf 5570224147) (lf 3825655849) (lf 8929278099347788546210) (lf 100066027552796)) (node (lf 12684861589) (lf 1135011022027194524) (lf 110016824868412175078228012) (lf 13087752250)) (node (lf 11342766217) (lf 7315529805) (lf 9298262528114529304756) (lf 11342766217))) (node (node (lf 13355786375) (lf 100617462112403) (lf 16711884953) (lf 3228009)) (node (lf 954862087519248530) (lf 136901614280857) (lf 15638257831) (lf 12215148598)) (node (lf 352291) (lf 11953940565911115726914) (lf 131957100691630) (lf 15436636262)) (node (lf 90068884532266470469812234) (lf 7583965261) (lf 136904768684216) (lf 90068884532266470469812234))) (node (node (lf 2885902347) (lf 7852204085) (lf 68725718605909) (lf 10939924496)) (node (lf 396347555212083220) (lf 103916399648939) (lf 136904835915977) (lf 16241279011)) (node (lf 1026919682631073954) (lf 15503777927) (lf 64329148555315) (lf 133055537627226)) (node (lf 4094042157) (lf 12470512450370236071954) (lf 3187075) (lf 4094042157))) (node (node (lf 139279) (lf 30790016974886) (lf 14832738461) (lf 95667712540696)) (node (lf 102814874558611) (lf 33539064438813) (lf 15906726115) (lf 133052584837166)) (node (lf 100617059360903) (lf 15638012041) (lf 66528306159669) (lf 131956831289446)) (node (lf 26391433527310) (lf 6241820693) (lf 3326245) (lf 26391433527310)))) (node (node (node (lf 1335443) (lf 32439284441139) (lf 14564368537) (lf 3293509)) (node (lf 12013707411) (lf 66524279136281) (lf 958565) (lf 119857237147676)) (node (lf 1812127759) (lf 491568) (lf 139104396091597) (lf 126456320278586)) (node (lf 15637815465) (lf 15906480331) (lf 66527500640313) (lf 15637815465))) (node (node (lf 13355901063) (lf 102816619585683) (lf 50583642456090) (lf 3244397)) (node (lf 3691192343) (lf 1116994424628740248) (lf 1044962122311188646) (lf 1597475)) (node (lf 1400995) (lf 1679561) (lf 62129722499121) (lf 16107724912)) (node (lf 102816082649227) (lf 14027432081) (lf 68727262249052) (lf 102816082649227))) (node (node (lf 13624254603) (lf 12685058227) (lf 14832853205) (lf 13087408144)) (node (lf 1269787) (lf 103366643826858) (lf 136904835670185) (lf 16912449571)) (node (lf 56628540153895) (lf 5973286983) (lf 63779392602162) (lf 15436914790)) (node (lf 15906218155) (lf 133605361361107) (lf 3285391) (lf 15906218155))) (node (node (lf 3154239499) (lf 101717107957927) (lf 9298154428528259072156) (lf 13087473688)) (node (lf 120409073885339) (lf 8389107765) (lf 130307900137643) (lf 12214362166)) (node (lf 8486285992611741450374) (lf 6107521035) (lf 68727597867061) (lf 131957099724906)) (node (lf 11745452199) (lf 16443416787) (lf 3326247) (lf 11745452199)))) (node (node (node (lf 1006706695) (lf 32439284424723) (lf 16711885001) (lf 3293523)) (node (lf 12013756563) (lf 8120639529) (lf 2007269) (lf 128653330300956)) (node (lf 1745010702) (lf 680003) (lf 8855504637150434525356) (lf 136351925076026)) (node (lf 8560118009301034123400) (lf 14832738445) (lf 66527433523256) (lf 8560118009301034123400))) (node (node (lf 110510650499207) (lf 6863008549520194945170) (lf 121510733439131) (lf 3309941)) (node (lf 10268893331) (lf 33539064487979) (lf 66527500755017) (lf 1335397)) (node (lf 1417379) (lf 1876173) (lf 62129655382064) (lf 16644595832)) (node (lf 8633859947400709554314) (lf 132505178546321) (lf 139104664527069) (lf 8633859947400709554314))) (node (node (lf 13624369291) (lf 16443187381) (lf 139103053766869) (lf 126453501706256)) (node (lf 50029725442067) (lf 102816283967642) (lf 9150666052578913616040) (lf 11677491246)) (node (lf 56628540137479) (lf 7047159881) (lf 133605898215603) (lf 16108003440)) (node (lf 15906218125) (lf 133605361344659) (lf 3178773) (lf 15906218125))) (node (node (lf 385039) (lf 828762948696850582) (lf 14765719760) (lf 126454038577176)) (node (lf 981870491076804746) (lf 95509714816837451367415836) (lf 68727060930667) (lf 15369420854)) (node (lf 3825541159) (lf 129207314768011) (lf 136905641320661) (lf 133057014022256)) (node (lf 3288719405) (lf 16443482325) (lf 3178801) (lf 3288719405))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x19423c5c3d9080d 0x128a3c6c20d040a 0x199a3c7c31b0642 0x1e342a04791841a) (w 0x1e5603681ee8f27 0xb623cbc0eb0231 0x35c16c47998132 0x108621083428f37)) (q (w 0x1c5a3cec4bb0b31 0x17b23cfc74901d6 0xcbc09e86170c4a 0x1e8e0c682828f43) (w 0x46a3d2c3d90885 0x190c31b47a781d6 0x143e09e850f0bd2 0xa0a3d4c15b03d9))) (q (q (w 0x8e416b47ab8472 0x1ebe10283188f5b 0x10323d8c2e70d41 0x5b438247b38186) (w 0x12ec3c947b58ede 0x4e411e801a8f27 0x181632286048f6f 0x8a609e82290bca)) (q (w 0xc4a3dcc29304dd 0x97c2c847bb85d2 0xd841b4840c8f7b 0x1e6e170879a8f7f) (w 0x17123e0c255047d 0x16ba3e1c1d503ae 0xc2416c47c58846 0x1c9435e801a8f8f)))) (q (q (q (w 0x1b643a1801a8d7b 0x1c3c359801a8f93 0x1f2e2ee86188d67 0x1f3623684690685) (w 0x1712210c4170841 0x53424e849f061a 0x6407e47cf8296 0x1b0400d47d1802a)) (q (w 0xc9c22146c18686 0x127c2e147d3864a 0xe6c2e147d5893a 0x6a3ebc3430b1a) (w 0xd0a357c6f90d5e 0x108c2d547d988c6 0x183432385e68fb7 0x175c304460d827a))) (q (q (w 0x17122ebc5eb0456 0x53a3eec49d093e 0x17ba36cc76b0db2 0x16aa2eec13d0bba) (w 0x127c2b145ef8afa 0x1f8602e82d68fbf 0x1f8e09a8139050d 0x1f961918327081d)) (q (w 0xb623f3c57d0ac5 0x15f42d347e9842a 0xba417386a68fd7 0x1fbe17e83168fdb) (w 0x1fc638b82e70d39 0x1fce35182e70e39 0x1fd634682fd0de5 0x1fde34f82fd0ef9))))) (q (q (q (q (w 0xa923fcc4bb094d 0x6a152c7650c1a 0x6a306c6ab0dc2 0x2ba3f1c7e50fc6) (w 0x127c2b0425984b2 0xf5420547fb8932 0x5de09a81768ffb 0x1ffe38b80db0d39)) (q (w 0x200624d849f0b51 0xbcc401c1a70595 0xae40a282b6900b 0xae61018318856f) (w 0x201e12a825d05b1 0xb6416f81d5037d 0x202e32285cc9013 0x203609e80070bca))) (q (q (w 0x1672407c1a30352 0x69c0f948118ada 0x2056149877a9027 0x1a13fc21504fd) (w 0x155a2e6c5cf0b9a 0xb8418a45cf8ad6 0xa441498686902f 0x1c7c0d386f09033)) (q (w 0x207614986da9037 0x16ea40fc15b03e5 0x56c25448218ad6 0x4ec24c848c9047) (w 0x20961498318891b 0x209e2b482e10b8d 0x1f62414c2930e7d 0x20ae22187d988be)))) (q (q (q (w 0x171a416c3fd0b19 0x15a42e3482f84b6 0x172413085c29063 0x20d611082c89067) (w 0xb8441bc4fd0b91 0x20ee1ff85c89073 0x20f619283270895 0x202230ec6450c39)) (q (w 0x198a404c2df026e 0x81441fc6ed0406 0x1e3441f484183c6 0x210e27f85bc907f) (w 0x14fa422c3d90895 0x11ec205484789fe 0x1e8e3d181769093 0xd0a425c459088d))) (q (q (w 0x1164221484d88b2 0x21461fd8342909f 0x1112429c0390819 0xd8c20548499092) (w 0x215e1ca844490ab 0x216620a84190685 0x216e1a183fb0889 0xaea42ec42b0685)) (q (w 0xfd41a1485f8286 0x16bc12f858e90c3 0x115c42648638b4e 0xa2425c85ae90cb) (w 0x21a612a82b290cf 0x169c2d5819b09b5 0x21b63d1828690d7 0xcbc003880b0c25)))))) (q (q (q (q (q (w 0x14b4295848a8c27 0x85c10f880c9017 0x1704130859090df 0x21ce1dd834290e3) (w 0x21d62d3849f10c5 0xa1a43bc4810ac5 0x8e416f48798472 0x21f617085c890f7)) (q (w 0x150c1a183fd0b85 0x1264245487f876a 0x22061ec840a8917 0x1582441c4210f65) (w 0xf5c222888587fe 0x222622d85c6910f 0x222e26b841f0b4d 0x22362d3819b0b55))) (q (q (w 0x4f242ac855081d 0xe7c04245d78bae 0x215c22543998732 0x27c16880fc873f) (w 0x223e11c856690af 0x184a448c56b0b39 0x102a1b9c37306ee 0x17c1c143778836)) (q (w 0xc52449c4450886 0x15742c6489585fa 0x4941e1489784b6 0x226619e833908fe) (w 0xb1627682c50ab1 0x217244dc4ff09cd 0xed4439485d884a 0xdd406e843890e7)))) (q (q (q (w 0x96c13082d6913b 0x228606d8118913f 0xc62451c07f0235 0xa842cf48a58f1a) (w 0x8e42b148a78cde 0x22ae06e81189153 0x1944456c06f0239 0x22c60dd887a915f)) (q (w 0x1942459c0b10f2d 0x186419748b5810a 0x22de06b81188c33 0x1bb445cc4bb0945) (w 0x22f6062866e9177 0x1ba245fc3ad08fd 0x151c2d348bb9176 0x230627785608a8f))) (q (q (w 0xd4420388c387fa 0xeb41d248c58dc2 0x2326179868c918f 0x232e20380370815) (w 0x13bc2b348c39186 0x230e46188c489df 0x1b72462c7f50629 0x233617082f305ae)) (q (w 0x101a461c5291185 0x21aa467c8cb06a2 0x106c23f48d18836 0x1b9c12d859111a7) (w 0x144c1ce839b1182 0x230c37386e10686 0x230e01a81769183 0x13ba46ac2810506))))) (q (q (q (q (w 0x51446144ef9182 0x21aa460c2810506 0xe6c23f48c387ee 0x106c1a188d7873a) (w 0x217446148d987a6 0x236427748c38686 0x229a46cc6e70dc2 0x1bc425d88a7883a)) (q (w 0xe6c1ce847f0822 0xa84093866e91b7 0x237629e859f0f1a 0x1ba446c88db0dd9) (w 0x236e1e9834291b3 0x13bc37086e711b2 0x64c14244ef8a46 0x237e04e828291b3))) (q (q (w 0x23862c082310ac5 0xb6230ac615065d 0x14a427748e384c2 0x239626685a689df) (w 0x170a473c3f70b4d 0x106c46748e98afa 0x16ea476c6e111d7 0xdec42748ef8fea)) (q (w 0x6460c884da909f 0x49432848f18b5e 0x1bc32848f38766 0x23de075843891eb) (w 0x167a47cc617065d 0x12042b048fb852e 0x1e74251856911fb 0x96c2c848ff8976)))) (q (q (q (w 0x1bc2480c5610ace 0x23fe37486ed11fe 0x58419787cb0bed 0x167c25285750546) (w 0x1aa436f88fb0f3a 0x120437884bb0dca 0xd2437385b11202 0x1ba437688ff068e)) (q (w 0x233c208841d0cde 0x1b9c3708343070a 0xa8418a45f791da 0x23ee20885988f97) (w 0x1f342e18569119e 0x12ec37386e109de 0x1ba437688ed0de2 0x1e4a2fbc5f70de6))) (q (q (w 0x1e4e23f83ad076e 0x128c25481810995 0x17de29185f691ff 0x16aa481c06f0751) (w 0x3ec22544298852 0x1ba43ce86ec920b 0x242637088ce920f 0x49c33782a11189)) (q (w 0xcf444c83c3118b 0x10542fb490b88fe 0x2ac20145f79212 0x100e20a88ce8157) (w 0x22f640e82a11179 0x10da486c4690b85 0x1f342e1490f81c2 0x17de29485f69223))))))) (q (q (q (q (q (q (w 0x37c1b9491387a6 0x16ec21a84370aea 0x1b7c45d83470692 0x233437486e50d52) (w 0x116423786e30d1a 0x157c24083c5089a 0x156c48886f309f2 0xd0c29184ef0bee)) (q (w 0x37e37386e11226 0xb5c16f810901fd 0xd14459840c919b 0x1b8c46686dd1176) (w 0xa5c2fa8160919b 0x167c25286250546 0xd1c2ba832f0c2e 0x107433788bb120e))) (q (q (w 0x6c00e88cd0822 0x1b9435586a90dbe 0xd0c1c286e90976 0x2444379891307ba) (w 0x1b9c37084ef0ab6 0x157c27c85230dda 0x22ba151c5f70902 0x11fc20683b70162)) (q (w 0xa5c14186da865f 0x1074337859f0512 0xd441978411080a 0x17dc2af82a30012) (w 0x1ba429186ed0976 0x1b9c37089130686 0x37e2fb83d901be 0x156c06f88d10de1)))) (q (q (q (w 0x37e29185f70dce 0x10da151c411120d 0x1a34226832f81ba 0xcbc34644ef88de) (w 0x11341e2832e8c2f 0xf4c1a1846f0d1a 0x17dc37186e70dc2 0x1aae037811a865f)) (q (w 0x104445348af81ba 0x234437884bb0f26 0xd0c37686e90aba 0x229e37386e107a6) (w 0x2c420683450751 0x194445dc06f023a 0xeb4489c3b7119b 0x1bc248bc47f122b))) (q (q (w 0x245c208841b120e 0xcbc45385630ad2 0x1b8437383d30686 0xf6406f85230bee) (w 0xca424640df8bee 0x25e04b8258865f 0x90a12cc13b0915 0x4d40ba42438272)) (q (w 0x122e24f858c82eb 0x123a246c49f0b1d 0x4e4120448f8276 0xf8619383e08483) (w 0x7020dec1370379 0x4dc0df41c1826e 0xe061928380837f 0xd420bcc13502f1))))) (q (q (q (q (w 0x127c2c543518646 0x8fe09c823e8b17 0x16422c6c49f0f79 0x4dc0e1458f893e) (w 0x147e24e851e8387 0x13621c1c3250705 0x126c26d44d98936 0x137e24d84de89b7)) (q (w 0x1472290c49d0a41 0x126c26e451d893a 0x164609c87c089bb 0x202a3dec49f1059) (w 0x127c44b47c18276 0x20b61ff88709017 0x131a0d6c12f0359 0xc741bc44c78926))) (q (q (w 0x6be09781ae86f3 0x132a264c4930991 0x125c2bd44cb8926 0x15e624b85788af7) (w 0x89a115c1310455 0x4b40b042278262 0x144624a851082c3 0xf32286c4950a19)) (q (w 0xc7c1e743cd863e 0x6ae09781aa879f 0x58a0b2c12d02c9 0x4cc2424163825a) (w 0x121e0998486890b 0xa92114c1310451 0x11ac44c42a58da6 0x203e097880e90e3)))) (q (q (q (w 0x21fa1b9c31d06e5 0x1f543eb447988f2 0x17662ec80068faf 0x1a2edc5db000d) (w 0x174c00345d18ba2 0x1e2ea80068ba7 0x4f22eac5e50279 0x17a409e45e58bce)) (q (w 0x17a62f5813c8bcf 0x189a09ec5ed0279 0x19142f845eb8c8a 0x17c632285f88bdb) (w 0x17422fcc6470c0d 0x191c2f245d18c8e 0x181e321862e8bcb 0x179a2e9c6430ba5))) (q (q (w 0x190c30a45e78c86 0x1e31d80068c2b 0x186a2f4c63b0bd1 0x189430f461b8c4a) (w 0x176631285d88c3f 0x176a312c62511f1 0x4d400d45db8c22 0x5060a0801a826b)) (q (w 0x6a09dc13b0035 0x4dc00d412b8256 0x4e609c801a826f 0x6a09fc13f0035) (w 0x1b1400d46118d7e 0x18be368801a8c4f 0x6a31dc6cd0035 0x1b2400d46438daa)))))) (q (q (q (q (q (w 0x6e327801a8c8b 0x53a006c00d029d 0x5c0a740138026 0x53e35c814e802f) (w 0x121a242c3210909 0x124424244878642 0x121e2488486890b 0x123a323c32904b1)) (q (w 0x12643e0448f8932 0x1ae61fb880a8c9f 0x4ea35fc49f1059 0x1adc095413b8652) (w 0x184639486108257 0x189a0a7c72b029d 0x1cec31746278e5e 0x18ee39b863a8c5f))) (q (q (w 0x1912321c73f0c85 0x195c00d46458e66 0x11e61dd84788037 0x233a06fc52901bd) (w 0x1b8412c856107fa 0x244437946b781be 0x12ec29d84fd09fe 0x37c37586e70dc2)) (q (w 0x1b8437388da8d8b 0x1b8437383430d6e 0x1b8412c85608d6f 0xc442cd46c981be) (w 0x1b4629e85b90d9b 0x4e2016c02d02ed 0x1bb236ac013001a 0x1b161d683b50d8a)))) (q (q (q (w 0xf1436284ef08fd 0x1b1605b827089df 0x10ea394c6db103a 0xc523e0c0eb06ea) (w 0x20b6150880b85ce 0x1ca411c87c10db9 0x13bc20e866f042a 0x1bac37082590ac6)) (q (w 0x1ba437186b701be 0x2252277c6c9078a 0x13bc37847298542 0x21fe1ba843489df) (w 0xed423f8897889a 0x1adc373886b078a 0x1b2420d80df0dd6 0x1bb2277c6e309de))) (q (q (w 0x11b423f83b50f26 0x1bc419e86e71202 0x1e4e1ad87a08d93 0x1ba437082590d91) (w 0x14ba364c0df0d6e 0xed44834899876a 0x236e1508318914f 0x152447cc1fd062d)) (q (w 0x172417085990972 0x11b445382a30a2e 0x1b8412c86e71202 0x15a406f86b7067a) (w 0x13bc36484110de2 0x12fc26087a08547 0x229e17e85ba8d93 0x16ea151c8ed0545))))) (q (q (q (q (w 0x2326226846f1192 0x524476c05d037d 0x1afc2c782d905ae 0x27443649078f9a) (w 0x1b9c48349198016 0x232436e49078dc2 0x1f3437989071193 0x37c19e86e70dc2)) (q (w 0x11fa483c55d0ad2 0x37c48388999132 0x241e35b84ef0546 0x1b8c2dd879b086d) (w 0x232422686f3078a 0x241c2be88990de6 0x15742b480df0d6e 0x207244cc4ef0546))) (q (q (w 0x10142ce82890506 0x1bc4151855d0822 0x106c27785691132 0x176430542a39132) (w 0xb4408480fc89df 0x27c37389010b92 0xe5c1c988d30ace 0x9641cf844306fa)) (q (w 0x42622c833d0dc2 0x207617380db0591 0xa8c06f83d90211 0x82c09e41098d6e) (w 0x1ade1fa88848547 0x22162b183f70acd 0x226644d85250dd9 0x1b8c24086f306ea)))) (q (q (q (w 0x115c23486b70dd6 0x243444c86f29193 0xdd424084e709fa 0x424292890a9133) (w 0x160c483c57f0de2 0x224c371889907fa 0x1b9c1a188c90dd6 0x226606f81090dc2)) (q (w 0x242e375889b0dd9 0x101c48dc3450749 0x23241fe8906923b 0x42444c85610b06) (w 0x37c37086e70686 0x23260ee851e9133 0x243648689078b8e 0x1b9c1a183d31131))) (q (q (w 0xbec2ee48998dc2 0x1e343fa8316923f 0x248e2bf88e49243 0x1a34492c4511139) (w 0x23d647a83a6924f 0x227247ec3c511f9 0x14fa494c68d089a 0x1bc1d3492b841a)) (q (w 0x1e341d9853e925b 0x1a32497c1250ca2 0x49447a493191e6 0x1bb4492868d11e6) (w 0x23ce06f86eb06ea 0x42247ac1fd0631 0x1592479c8f30a4a 0xdd44964933878a)))))))) (q (q (q (q (q (q (q (w 0x24d61d683b70ca2 0xb6416b851b11d9 0x1672476c46d0b92 0x24d43754937852e) (w 0x172249ac89901be 0x1bcc2368939902e 0x24ee150889911e6 0x1b72476c23911d9)) (q (w 0x24dc36d88ed1016 0x1a3440b85c70ad2 0x104449d84fd125e 0x107433786f10542) (w 0x2264236893508fe 0x37c37688f30de6 0x23b428b893891db 0x11fc20e866f0542))) (q (q (w 0x1bcc23686f1126a 0x234a476c89911e6 0x11b447688e90736 0x23b644c88f30de6) (w 0x21da479c1a50f41 0xa2440b4877842a 0x24d61c987a4925f 0x226447686e308b2)) (q (w 0x1204292890a9277 0x24e437386f31202 0x110c1508371072e 0x11fc20e83d90cde) (w 0x116419e810901be 0x1bc444c88ed0dc6 0x62c14040df9276 0x116449a88d28213)))) (q (q (q (w 0x23b437180df0903 0xd3c20740df9132 0x23b621289229133 0x1ae03583490751) (w 0x23ba49ac3cb06e5 0x1bbc2b5846b089a 0xd0c23486f301be 0x24ee37886e10dce)) (q (w 0xd0c1ff83fb10d5 0x24f649d86e10dce 0x24f42d384ad080d 0xd0c1ff83f507f6) (w 0x12b649d86e10dce 0x12b447283f511d5 0x1b9c1a183ff07f6 0x171a256c93b0dc2))) (q (q (w 0xb843fa88e587ee 0x46405883150816 0x49c33780dd0542 0xd0c43883c30d1a) (w 0x12b423f86e10dce 0x15ac22888a68feb 0x24f605881189277 0x1bc249fc2e1062d)) (q (w 0x4943c647f58fea 0x250e40b85c69283 0x1b9c1a184150fe9 0x15a42a947f58dc2) (w 0x251e4a186f2928b 0x154a4a4c2a11121 0xfdc2e186f30ad6 0x1ba44678483078a))))) (q (q (q (q (w 0x148c29285430dd6 0x11fc06f86ef0dc2 0x252e06e811a8a87 0xd0a4a6c525119d) (w 0x12b437086e70a86 0xa844a489468a87 0x104421383fd0cde 0x1b9c1a187f50a86)) (q (w 0x1bbc37884ad0dc2 0x264306442781be 0x17c2a1c40b1196 0xf44306c443088a) (w 0x1b8437383430feb 0x109e21386e3095a 0x109a4a3c0d70d55 0x1b843738343082a))) (q (q (w 0x142c28487a0884f 0x169c1fb8908929f 0x11fc1e185250a8a 0x1b843738343084a) (w 0x15162a288e69213 0x148c29488c311d5 0x230e21386e10dce 0x249a473c2891129)) (q (w 0x109c2568909024a 0x171c2a388c89213 0x242437985870b86 0x109c21284ad08fe) (w 0x1bac37086e70686 0x170a2a3c6e31186 0x23262c388c3920e 0x109c21287f50a8d)))) (q (q (q (w 0x1b843738343095a 0x12b61e2840a884f 0x10da2a3c2e9062d 0x24623fac0dd08a2) (w 0x24ec37949078146 0x1b8423787cd0d1a 0x1bbc37184270dce 0x236c337490981be)) (q (w 0x1f5a3c6c1230f1a 0x1a3449d86f31066 0xe6c1da86ed0f1a 0x109c19e86e1076e) (w 0x1f5e06f86ef0de2 0x11fa419c2610915 0x1b8c37889090fae 0x1e36092878c8faf))) (q (q (w 0x103a46dc0d70fd1 0x20cc2e449098066 0x11d41a148338b86 0xf1421a491988e6) (w 0x160c1e980aa924f 0x24ee2ee86388157 0xf824a8c4ff0b6d 0x254e2068407013a)) (q (w 0x1eca286c6370a19 0xf4c2b047b3869e 0x31420649558b06 0x16162c2856292af) (w 0x89a4acc3970705 0xf142b0495b84d2 0xe94026837892bb 0x32444c43798752)))))) (q (q (q (q (q (w 0x257e1a2840c9133 0xe261c8838909cd 0x18da306c3d90c19 0x177431946078c0e) (w 0x258e1a5840692c3 0x111a07ac0f51089 0x3524b2c0fb06fe 0xc1c0df4967812e)) (q (w 0x1634460496985be 0x3dc16c48c18b1e 0x25b6130858e92d7 0x9024b7c34f0819) (w 0xb7c16d897184ae 0x25d610a827092e7 0xb6a4bbc06105b5 0x25ee0dd897981e6))) (q (q (w 0x1eea4a4c9490cdd 0x15224bec20b053e 0x1174477497f89fa 0x24824c1c44d1303) (w 0x81c09e48c5918a 0xa7c10583129243 0x16ec2bb8575129e 0x1e3446249858b7a)) (q (w 0x142429d478d8dda 0x10744a448c5875e 0xed421349498822 0x1e341dac47f0776) (w 0x1bcc3778949130f 0x15ac4c189498de2 0x260e37886f30dde 0x262619c836112a5)))) (q (q (q (w 0x262e19c834b12a5 0x16dc0fe84b912fd 0x19bc15083190b36 0xcdc19c84770246) (w 0x15ac23d847d0fae 0x113437886f30dde 0x1bc44c189490f1a 0x10644c386f08faf)) (q (w 0x22524a4c7d701be 0x1174205868d117a 0x106437986f107b2 0x22f64a487d701be) (w 0x21fc256c0b10959 0x1bc29186eb023a 0x1b8c23b81250ca2 0x106419c8337117a))) (q (q (w 0x252422687d701be 0x155a3c6c6f10f1a 0xdc422347d7878a 0x2526058811c917b) (w 0xc64312856f1241 0x131426188110b3a 0x1b7c37288dd0542 0x104420e866f0d52)) (q (w 0x145c1cd86ed08fe 0x1bbc3c6883309fa 0xe6e1c2833d0de2 0x109a408c5171065) (w 0xeb445d439b8736 0x11fc1de865111bb 0xe6e1cd84191243 0x116c37184711251))))) (q (q (q (q (w 0xdca494c78d0736 0x4641e383cb016a 0x19bc06e84370872 0x1aa635486e5024e) (w 0x25fe1d9820d0a81 0x1ba425d86a90ca2 0x1bac29186ed1316 0xd4c34686e31252)) (q (w 0x1f34238845b08f6 0x1b9c370839b089a 0xe6e37886ef0f1a 0xc52494c2390501) (w 0xa84413c59d104e 0xe6c49080de9307 0x10b44c1866e9243 0x37c37889210822))) (q (q (w 0x10da1cdc78d0736 0x113406e8119095a 0x1b8c238868d08f6 0xe6e3c6839b08b6) (w 0xd0a216c2890629 0x6b2232c46508c2 0x1032256c5e70bf6 0x145c2e146f1869a)) (q (w 0xa1412a82428f1b 0x3244b74921850e 0x26361ff8862930f 0x263e19c84d310c5) (w 0x24724c8c4cf10c5 0xc5221ec371087a 0x9ec0ba491d85d2 0x103425b8035031a)))) (q (q (q (w 0x162415485a89327 0x145418385c8932b 0xb6c04f8240932f 0x14ec376499985ae) (w 0x22d24cdc4b909a6 0x6ec032806f00c6 0x13ec0fe811d036a 0x103427e85410162)) (q (w 0xdbc1b5899b0dda 0xe6c25c84d306ca 0x2676294832e916b 0x267e19c836b10c5) (w 0x1b9c4cf8913084d 0x244e1cd847f075a 0xbf43f785370b79 0x22d445086dc8a6f))) (q (q (w 0x14dc206843d0162 0x218c4c783650dda 0x1174346844d0de6 0x11642138991065e) (w 0xe6c371891308ae 0x17c40d5432f8dce 0x13fc4cd48b58baa 0x218c4c786ed0a6e)) (q (w 0x1a3422686f30dd6 0x115c22c842708ba 0x1b9c1cd86e31226 0x116c48b432f865e) (w 0x233229bc6e3065e 0xeb429b8427077a 0x1b8c197845b08fe 0xa1a197c39b0836))))))) (q (q (q (q (q (q (w 0xaa42d54537846e 0x986130848c9227 0x134448bc2ab0b5d 0xce419e842689a3) (w 0x136c0a2848c9323 0x148c29488d11337 0x1b9c431895306ca 0x26441cd832f0862)) (q (w 0x1f3448a88d29343 0x1b9c3708365084e 0xcbc21889531342 0x24e248ac39b1322) (w 0x1b8421387cd0a26 0x22ea213c2890dce 0x1aa432889398766 0x234c22684710d1a))) (q (q (w 0x10c421383531312 0xe6c2d786ef065e 0x268448a85230dda 0x1aa61d6891a884f) (w 0x16da48ac4511261 0x14ec48a887f0a9a 0xcbc1ba86ef1216 0x109c37586ed09fe)) (q (w 0x1b9c43184b9099a 0x153637989910736 0x21d2485c34512a5 0x242c25189158972) (w 0x10c42a686e90906 0xcbc21386eb0dde 0x254a2a6c9910736 0x10c41cd88d30d52)))) (q (q (q (w 0xcbc21386eb06ea 0x1b9c2a687cd1322 0x1aa61cd84cf0dc2 0xd14463c8c711a5) (w 0x1b9c4c589930f9a 0xdd4370848f0862 0x153419784270dd6 0x123e1cd86a90b5e)) (q (w 0x73447f86070a21 0x13b41ae838f0a66 0x242c1d284a309ce 0x16c424786e90906) (w 0x1bac1ba89910a9a 0xe6c2c986e5084e 0xcbe377832f0862 0xe6a213c3c71269))) (q (q (w 0x101a197c32f0836 0x244a247c5f706ca 0x6d416b454d8b02 0x10b414145f78472) (w 0x181e1ef8566885b 0x462354c1dd0b8d 0xe5c22146e5816e 0x8e416c46e7873a)) (q (w 0x9644ae887e8dd3 0xbdc18a42598dd6 0x23fe28c85c48dd7 0x1504469894108ed) (w 0x12e419b89910862 0xe6c19780df06d6 0x244e44a868c9217 0x242c371847f08ba))))) (q (q (q (q (w 0x16ac144836b0de6 0xe6c19780df0856 0x234c09284769237 0x194409289129263) (w 0x16ac144891b0766 0xcbc06f86f30856 0x24c4328491b8736 0x2644218890b0766)) (q (w 0xcbc06f836b066e 0x260423f490b8736 0x246c2b4890b0dc6 0x37c1b586f30856) (w 0x2352485c39b065e 0xba436e491b8472 0x157421b80d705b2 0x37c2158407078a))) (q (q (w 0x16ec17086e30736 0x233249ac32f0ad2 0x264449a83611262 0x10ac48585a7066e) (w 0x1bcc1cd832f01be 0x1a3417986dc919b 0x112c22e854301f6 0x16ec1ec860d087a)) (q (w 0x169c2b486f3119a 0xcbc06f842b1216 0x494477443d8736 0x1bcc21e83b30ca2) (w 0x10ac48585a70ad2 0x10f61cd832f01be 0x85411c86c50db5 0x16ec17486dd05b2)))) (q (q (q (w 0x48c08581130cde 0xa241da8913065e 0x134c2d385af0ad2 0x37c215843d0dda) (w 0x10f6379839b065e 0xcbc06f836b11a5 0xef445245438736 0x150c2d7828908fe)) (q (w 0x37c226839b0856 0xed22a1c43d065e 0x1bb21dac0df0856 0x10f422683b50a86) (w 0x185a1dac39b065e 0x11fc22d86e308e2 0xed42be85a706d6 0xe6c19780df0856))) (q (q (w 0x15f42d3848f078a 0xe6c19780df0856 0x116c3718259076a 0x133c1b586e108fe) (w 0x10ac1da857d0b4e 0x11341cd832f01be 0x15f42d3836b08fe 0xcbc06f842b076a)) (q (w 0x35c08d42598736 0x83c2f28600865f 0xce42c3886a8737 0x10ae4648342876b) (w 0x20ca21ec36b0b4d 0x172a247c3430a26 0xf1420745438d72 0x81c10585dc8c03)))))) (q (q (q (q (q (w 0x13040ab84a48c1b 0x8a612382288c2f 0x18fe312863f0af1 0x102a328c39510a1) (w 0xb7a35cc3dd018e 0xe5443046dd847a 0x218630482268de7 0xf82452c35d0945)) (q (w 0xcf440848c987e6 0x233619e851e9023 0x123a477c7b705b1 0x1f34408448f8f9a) (w 0x244e2c485aa9217 0x4d2498c3fd0919 0xb6a49ac035013a 0x6840f74941836e))) (q (q (w 0x260620e840c92bb 0xb7a4c8c2a10e11 0x17409b49a18372 0x269617e870a9347) (w 0x269e26184c5129d 0x26a607180e70bb5 0x17524d5c29b0dd5 0x17624d6c1ff0402)) (q (w 0xd0a4d7c0e501d2 0x11fc4d8c46f08d6 0xb8c14c83149367 0x7fc100813c936b) (w 0xb6c12b82de936f 0x5c00986ae9373 0x269434749bb8dfe 0xb6a4d2c46f08da)))) (q (q (q (w 0x344dd49bd81ee 0xff41f985609377 0x270618485c8937f 0x21324e1c1b905b5) (w 0x1bfc4dd43fb87f6 0x26ee11e82d8909b 0x27160ec81db0b91 0x1be435787b70c0d)) (q (w 0x8d42c085628c0f 0x23f647e889a938f 0x272616d809f05ad 0x7c24e5c7d90889) (w 0x26342d349cd82a2 0x218c4cd886a931b 0x16b62b485ac90c7 0x216a4cdc25b0481))) (q (q (w 0xa4418a485b873e 0x274612b830e939f 0x9f416f49d383b2 0x2326464840c93ab) (w 0x8fa4ebc09b0271 0x27662b3856104b6 0xd424edc5070b71 0x2776207840b06c6)) (q (w 0x159a4efc3d90acd 0x27861ec856104b6 0x159a4f1c1c91019 0x27961ec89e1047e) (w 0x151a4f3c1b712e5 0x5c414249e9841a 0x14861ce852093d7 0x20324f6c34b0685))))) (q (q (q (q (w 0x14f24f7c15d02aa 0x1d9a4f8c5af0972 0x88413749f39002 0xc84248880c93eb) (w 0xdb41b2840c93ef 0x223412e82b293f3 0x170413049fb8b56 0x1706208895e84c3)) (q (w 0x103c205834b10b5 0x15f42b0485b8fca 0x25a64b482d892bf 0xce422f88e51395) (w 0xbb416348e5907a 0x146c2e44217842e 0x146e241874a85db 0x22a24fec4830aa9))) (q (q (w 0xb3c11f49ff8afa 0x17141ca825709f6 0x2172500c5130b86 0x15840518a01064e) (w 0xaca500c57d0ac6 0x5340a389f3083a 0x17124f9c5931402 0x126c36a8515060e)) (q (w 0x22342d3859104aa 0xc9c05189f30b56 0x27ce2be85630ac2 0x7c2500c07f0239) (w 0x19408d4a0382b6 0x212e1bd884a940b 0x1a82503c3d90ac1 0xe02504c71b01b6)))) (q (q (q (w 0x11da505c2db00be 0xb6c506c47f0216 0x234a507c59103ba 0x283c0f0830508ee) (w 0xdac19c833713e6 0x148c294886b07b2 0x95436a8591036a 0xc9c051888d0b56)) (q (w 0x169c24d85630ac2 0x282c27d4a0f8836 0x282e0da81db03b2 0x77c27d80570701) (w 0xcdc1ec8a0b141e 0x6d4291852910d6 0x16ac12a86d50b22 0x158419380a3111a))) (q (q (w 0x106c2d3849b0ac6 0x77e17482c680af 0x16460d585d90bf9 0x1d8c009800d0c5d) (w 0x4c00686b29417 0x14b40bc4a0f8e2a 0x5c507417983f6 0x17141ff848a941f)) (q (w 0x22142c64a118b92 0x97416b458d8ac6 0x285605085649427 0x122a50bc3071331) (w 0x149c28f483b9076 0x171c2e281bf073a 0x1aa42e147c38f86 0x95612a8a128d53))))))))) (q (q (q (q (q (q (q (q (w 0x284e0c9818d03f5 0x158a2c5c83b0b15 0x168c2b0483b8c9e 0x14b44ee4a198816) (w 0x28761ba83a49437 0x277250fc375074d 0x284c0bc4a2187ba 0x112c1cf83829427)) (q (w 0x28960b782869447 0x289e29185250c8d 0x1c02514c57d0b89 0xe7428f4a2b8906) (w 0x24ce2b48932945b 0x28be19b833908ed 0x171a50aca151375 0x32a516c5c5145a))) (q (q (w 0xd0a518c40b1196 0x642519c3b7077a 0x28d62d485ab06da 0x12341fe833911e1) (w 0xe343c948f1946a 0x14ec0e78183049a 0x1e4e29e85b90b6e 0x14f251bc05d05b1)) (q (w 0x28ee1028a398976 0x256a4dec3091379 0x15224adc247011a 0x1f342e44a3d89a6) (w 0x3f602f80fc947f 0x13762a4852509b9 0x10e2520c87308fd 0xefc1a14a4386ea)))) (q (q (q (w 0x291607b8444877f 0xf844a9800b06a1 0x292627f853a948f 0x16940cd836d09bd) (w 0x16960d384e88337 0xd0a525c6050ba9 0x120c2544a4d899e 0x29460708438949f)) (q (w 0x1df2529c3c50acd 0xd944674a5586ea 0x26c1214a57880e 0x16ba52cc2850502) (w 0x275a52dc40706ca 0x297616c82db036e 0x193a1fdc41907f5 0xc9c49a464f8652))) (q (q (w 0x9861ff8260926b 0x19420c8c49b0321 0xc9c3794651864a 0x1b5600b86d48de7) (w 0x2aa512c0c91449 0xda44c440ab882e 0x263e19d898e9313 0x296a4fbc13313ed)) (q (w 0x3c4414a5b883e 0x297e3e988929107 0xed2480c7fb1201 0x125c31f43b58682) (w 0x164609785908c7f 0x28d2472c34111c9 0x12544a74a359002 0x269e24989a6929f))))) (q (q (q (q (w 0x1b224f7c12d13dd 0x53c36a46c98926 0x2ae23980aa8dab 0x279a50ac23d1429) (w 0x75c28f49e78022 0x283e38a8a0e94c3 0x298e442858f0ac5 0x2482484c0311211)) (q (w 0x120c2524a6582de 0x90c005817694cf 0x29ae1a8840c94d3 0x29b63ba84bb0f11) (w 0xcf41fa83c308fd 0x17cc0b043c38672 0x13264b084c894df 0xa0a056c4010159))) (q (q (w 0x1e12200c5a904b6 0x1dea4b0c7710976 0x171a538c76d0976 0x5c3214a73861a) (w 0x29d63b3800d0026 0x102a53bc37509d9 0xdbc0224a7987ee 0x29ee13b82d686df)) (q (w 0x163253ec0c50505 0x14642e44a7f8472 0x298c0b686469503 0x23fa541c2391252) (w 0x17222c5c5190b16 0x11bc42c4a8588b6 0x1d8c2b5876a950f 0x15ac5054a898ece)))) (q (q (q (w 0x4c00b86430f92 0x7ea544ca89001a 0x5c09d4a7b94f6 0x2a2e24c800d0026) (w 0x4d2546c22d0da9 0xfdc2464a8f802e 0x1e0c2b5877e9523 0x2a560e488b49527)) (q (w 0x1c22307c5e90c1d 0x17c07f4a978ad6 0x28c254cc9c905b6 0x12ec2cd4a9b8aba) (w 0x2a7e2958702953b 0x2842b34aa189fe 0x2a961ec88ca9547 0x2412553c0f7088d))) (q (q (w 0xc1416d490586fe 0x13ea554c2df151a 0x26416f499d933a 0x24a401a82829557) (w 0x2a341414aad8472 0x214201ac03502d6 0x102c20787e506c6 0x2844466848a90a3)) (q (w 0x2abe12f88cd945a 0x16ba220c4411531 0x284254cc36b06d2 0x29ba558c8cd03b6) (w 0xdc42254ab38bca 0x2ade0638282956b 0xa0c142816d1519 0x10dc49985ba9573)))))) (q (q (q (q (q (w 0x2aee1d683a89267 0x16ba55ec5690b75 0x9c255fc5a91262 0xaac5454ac18442) (w 0xfdc4654ac38552 0xb62246c931091a 0x238c45449318606 0x174030884491c7)) (q (w 0x2b1e03787a6958b 0x4da564c1b11391 0x1a5a565c017001a 0x46c3d38acd81b6) (w 0x2b462418748959f 0x962566c0eb1599 0x3743484ad38a4e 0x56c05b867e95ab))) (q (q (w 0x2b6650f870295af 0x189a00dc0130035 0x1d5c0098017001a 0x282e00b8a0a95b7) (w 0x2b76384815b0ee5 0xf641cf88510889 0xd941b6878a95bf 0x1e2c2558a5695c3)) (q (w 0x2b841a186510d6e 0x11141cf883d108a 0x1fc1d5465187b2 0x7b402589e295c3) (w 0x36c3724ae383e2 0x12942b4887695cb 0xc5a43bc59b0f72 0x30c09b4ae7840a)))) (q (q (q (w 0x1cc2ec4ae9817e 0x2bb6036811c95d7 0x2bbe24f849b0b4d 0xca419383351201) (w 0x2bce11c856495e3 0x6fa57ac09b0815 0x217a57bc64f09f2 0xbdc48f485f8292)) (q (w 0x15e43068640923f 0x6ec44f4af9849e 0x1eac4948a63126a 0x29fc4548239111e) (w 0x24d62a58a588f57 0x14f257dc02702c5 0x17322d9c59b0b66 0x179c2864afd81ce))) (q (q (w 0x179e27f84e88a1b 0x9d4032815103f5 0x2c0617482c895ff 0x2c02581c0bb0b99) (w 0x83418b4b0181b6 0x4641608270960b 0xfa61f4857a960f 0x29a584c5ed0ba9)) (q (w 0x95c41740a787de 0x1f5e2b487d687df 0x472417c57d0b8d 0x1fc0f74b0b8176) (w 0x2c3e1028546961b 0x129425483590995 0x7cc08b82749623 0x5640a989f69627))))) (q (q (q (q (w 0x2bf60718afc93ef 0x5640a98b158baa 0xb1c10b8b1305e2 0x2e45814159859a) (w 0x2c5e0d382c69607 0xfa62aa83e90ab1 0x17742f58641090a 0x15bc2aa45eb8baa)) (q (w 0x18a6314813d090a 0x8fa575c07915d5 0xee41df423f8146 0xb1c04882288773) (w 0x120c2f342298596 0x28d412d88f0877f 0x136c1b685aa91e3 0x28b24cac9950b12))) (q (q (w 0x95e0a4858904ae 0x14422c2c2310b09 0xe2c288493b9276 0xe2c31c8510946b) (w 0x16962d284ed0bba 0x2c422c4c5891459 0x2c6e2ee8b198c66 0x26da58ec07f0f4d)) (q (w 0x1b3451c4b1f95d6 0x59c52c46cd8976 0x2c8e05882849643 0x20c2592c4710b91) (w 0x80c3ca483188e2 0x2c9e149868e8f2b 0x2092277c4ef0455 0x6dc4bc4b298406)))) (q (q (q (w 0xb7c0ea830e92f3 0x178c0764b2b85b2 0x135438240ed8ba6 0x24427745d3909a) (w 0x280412c44ef8262 0xa3c10483188bc7 0xbfe30782fe965b 0x3b2307c28b0ba9)) (q (w 0x15a076c07500f6 0xc5a597c55d0abe 0x1fc12c4b318406 0x20644c886709667) (w 0x2cd614488f49323 0x2b2e0a780131595 0x2cde00b801301fd 0x282a59cc06d0cc5))) (q (q (w 0xc1c5404a0b8ec6 0x199c14986529503 0x2cf614983149677 0x18603084f712b1) (w 0x280227bc1350501 0x1fc1d449598162 0x1a8417e8782967f 0x1a8406e874c9683)) (q (w 0xb6c4e480fe9687 0x2d1e17a8314968b 0xc7c391887f0e61 0x27364e682849693) (w 0x2aea5a5c371074d 0x2c1c18a4abb868a 0x47405889cc969b 0x2d3e10a82c8939b))))))) (q (q (q (q (q (q (w 0x27325a8c1a70599 0x36c08d49cd80da 0xb2c0f387a696a7 0x2d5607582e90a8e) (w 0x2d5e0a882890509 0xc62161c2c303dd 0x19825abc1f116ae 0x13342d74b5986ea)) (q (w 0x2400580fe899b 0xc543d78b4096b7 0x3400b801a96bb 0x1a9417e87888037) (w 0x2d8607586f496bf 0x13da5b1c5870b55 0x206c3bd44f78272 0x2f62f080bc9037))) (q (q (w 0x178628a830b1451 0x8c6153823114f9 0x2092153c35d0c7d 0x17b40b2463f840a) (w 0x64c15a4b65935a 0x10e42138436856b 0x2d9e02585d8884f 0x29d2593cb270d49)) (q (w 0x18ea426c84d0526 0x29d6009800d002e 0x1b2c3ae87350f41 0xb60c7802c8f43) (w 0x63e1b8844d0891 0x252a5b4c15b14cd 0x2a7438f4b6b80fe 0x1dda5b6c7170e36)))) (q (q (q (w 0x1c825b7c71b034e 0x259c53e4b718f4e 0x36c3254967818a 0x3435e4b738caa) (w 0x29d200bc0170026 0x1d1c00b4a758ebe 0x6e32e801a802f 0x1a9a32ec9590505)) (q (w 0x1b543f34b7596d6 0x1eae24487aa96ef 0xa14207803913b9 0x2dee4df890096f3) (w 0x1d4a5b8cb710ea5 0x1dfa5bec72101d6 0x1df25bfc7831122 0x228a5c0c721034e))) (q (q (w 0x2dfc3c04b8381ae 0x53c0068a8e96ff 0x12ec2cf40138026 0x1ef453c848a951f) (w 0x1a4406e87108917 0x29e601c81768f7b 0x296646a8a6914b1 0x1dfc3bb8a9313f9)) (q (w 0x22843cb869694d3 0x2e1e421874c970b 0x16325c4c56b0f39 0xdba2c6c2870966) (w 0x126c328419d833a 0x1006154840086df 0x238a328c09b0f31 0x11a44864799845a))))) (q (q (q (q (w 0x243619d899e91c7 0x162a264c4930991 0xfcc1e1458b8292 0x22d609788b48787) (w 0x14324cfc12f1529 0x125449d450d892a 0x21be098886e9277 0x2a0a220c44105b5)) (q (w 0x20044784a83828a 0x160e2c188e291e3 0x1dba1b4c3691219 0x2322471c78114d2) (w 0x1582019c9090066 0xe044ce48c9864e 0x242607086a68703 0x24362cf889114d9))) (q (q (w 0x1d22534c4ff1471 0x96254ac69d01c2 0x8dc09c4b8b8a5a 0x21860038860971b) (w 0x24362cf890d12c1 0x2dfa5c7c52b04b1 0x15d430c490d921a 0x20604081fa9723)) (q (w 0x22d25c9c4830ef9 0x22843534b9580a6 0x2e660378668972f 0xf644278859119d) (w 0x2c860a28b209737 0xd0a3c9c94f0f25 0x42446a494f92c6 0x235603786668213)))) (q (q (q (w 0x227a4b1c237156d 0x29fc531892903ee 0x2bc411c864f1076 0x191c3cc8a629077) (w 0x21e23ccc2391162 0x21b23d1c2390f46 0x13da5cec237018e 0x2e7e578813b14fe)) (q (w 0x248614380a31241 0x4da5d0c9d705bd 0x2e8e16d82d9046e 0x14da5d2c2a10571) (w 0x119c2224537818e 0x2ea61848ba2974f 0x1a0a4a4c0651291 0x845b34bab8242))) (q (q (w 0x119c3524b67827a 0xce41f98a6a975b 0xa244e643f387c2 0x27724e6c2030572) (w 0xdd457043f387e6 0x241e48389dc94d7 0x237a4a0c9411745 0xd9c06a48df8146)) (q (w 0x1e645cf4ba386c6 0x2a8e04f8aa28f33 0x294a5d7c48314ed 0x31c56f4a53842a) (w 0x29ce3548a729763 0xca53fca7f1559 0x144c48840338016 0x6dc16f4911866e)))))) (q (q (q (q (q (w 0x2ed62bf88d09767 0x8ee11d83dd0acd 0x2bba4b4c23712d1 0xdf42214bb78836) (w 0xc9c19184069773 0x2ef613d85ae9777 0xdf61be80fb088d 0x297a5dfc20503e1)) (q (w 0x1cfc1a14bb99772 0x2f0620d84190ece 0x28ba5e1c0d31461 0x2f1609180d30bde) (w 0x123c42c83d9109d 0x210a5e3c4150faa 0x2eec4f64bc985fa 0x21a42b149ed8f16))) (q (q (w 0x2002434c5ab111a 0xace0a681470566 0x2f2e329897f0e09 0x1c6c5e6cbc90e41) (w 0x23aa5e7c6910e32 0x248e20d892307a6 0xe0a5e8c361080d 0x644ec43938726)) (q (w 0x15a5e9c329064e 0x290c3a940578aba 0x24243a94bd58efa 0x2e1e5c3874a9213) (w 0x19f25ebc0c50251 0x10da5ecc6ff016e 0x2dc4564bdb81d6 0x494339865517bb)))) (q (q (q (w 0x3ac5214bdf8246 0x2f8e1d9884697c3 0x1db45f2c07f1405 0xdd45284be78e06) (w 0x2fa61748b8694a3 0x2fae46783c5121d 0x2252499cb4f1265 0x3ac4994bed8526)) (q (w 0x2b344024bef85d2 0x1a7c1798932900b 0xbce22680eb17c2 0xbcc3a588050d2d) (w 0x1df2179c52704b2 0xbcc3a9844d17c2 0x69c3ca42f38a46 0x49458e874b0cb2))) (q (q (w 0xbcc291852704b2 0x201643f866085e7 0x233c499c3c510fd 0x2fc6144891c97c3) (w 0x84400b4bf38b56 0x135448b40178426 0x84e3fd894e8423 0x2fa45f7c44d17dd)) (q (w 0x298a5fac2f3089a 0x9ca5fbc14d0932 0xde25fcc29502ae 0x4f43a4861b068e) (w 0xec428585770a52 0x26142de85bb0656 0x1c8c270844d12fa 0x1d3417486bb0e8a))))) (q (q (q (q (w 0x2fbc1798bf50ea2 0x2bbc52685a686f3 0x264a30dc46b08de 0x2fca4c9c5af0a5a) (w 0x29f2526c5bb0ad2 0x2bbc43542ad855a 0x169c255856090d7 0x2fce05b868e8957)) (q (w 0xfd41ff84ab080d 0x11342948be887ff 0x21aa5f4cbef05e6 0xbcc2268a2f157a) (w 0xde61bc8be905d2 0xde409289e90cb1 0xbce5f782f30e9a 0x1134294890917a9))) (q (q (w 0x14a43be437985e6 0x11bc10983c510fe 0x1d4c226837908d6 0x2fac353437985e6) (w 0xde43a9844d145e 0x494334437985e6 0x49456386689213 0x11ec179875306f2)) (q (w 0xde6573825885e7 0x24025f4c3751135 0x2fae3be86471266 0x243e43f890f0d3d) (w 0x102c5f7c0b11709 0x1a5a487c90f078a 0x243c3a88679105a 0x196456686aa905b)))) (q (q (q (w 0x11344168127121e 0x220a416c2f308e2 0x26c2b3490f869a 0x102a5fac40b13b2) (w 0x3ac21b83c51166 0xde43a648b3889a 0x1a5c17385230a56 0x20b445982f308e2)) (q (w 0x1bc606486f086f3 0x21a2416c2050625 0x191c5e2856304f2 0x17bc3e684cf13f2) (w 0x22ce2be85a715de 0x2bbc3e68bef13f1 0xde4238857d0b4e 0x84c323437985e6))) (q (q (w 0x1fc08f4bef97ea 0x2fd620c87cc823f 0xde415e87cf8f9e 0x24cc3ad437985e6) (w 0x11c41bc47fb8ff6 0x264418c42f385e6 0x24ce23d8bba86f3 0x2ca438142f385e6)) (q (w 0x96443f877b0cc2 0x28045f9866a97f7 0x96421b80dd17e7 0x1c642928be097fb) (w 0x8e44604bff889a 0x149c5fe88c19152 0x14944678647078a 0xbcc5178bff089a)))))))) (q (q (q (q (q (q (q (w 0x1c6444e869097fb 0x149c4608bfa97ff 0x14944678647078a 0x11345fe812717fe) (w 0x25325fdca2f05e6 0x11ec5178bfb07ea 0x2fee4c88314929b 0x2d044d2863f16bd)) (q (w 0x1a0a5a0cbfb134b 0x2b9c3c086a10e52 0x28dc3d6472996ea 0x8e45cf872905c2) (w 0x11dc5a086b9130e 0xbcc5e7852d01be 0x253423d8a2f089a 0x28de43f869e8e53))) (q (q (w 0x23025afc43701ba 0xf145af483b9076 0x1ca43238901173f 0x269418b4729889a) (w 0x3142c68a7c934b 0x37c42089a50472 0x233a2c6c1270a5a 0x11dc517858d173e)) (q (w 0xbcc5e78729083a 0x23f22c6c44d129a 0xdd44a8887f0ad2 0x101c25888ce8e53) (w 0x16341fa86b7082a 0xf143fa458d945e 0x14a4517847b119e 0x23f617986910e42)))) (q (q (q (w 0x16321fac3f50805 0x214c3d1440391fa 0x157c16f485390f2 0x21040f781a109f6) (w 0x35c5a0812700fe 0xe541e2844d086e 0x35c21b4395873a 0x230427c887b11fb)) (q (w 0x14ac06f844d072a 0x233c1e28a2f08ee 0xfd4201852308f6 0xe56517858d0a52) (w 0xfd441d8bed0df5 0x1d4c51785250c8e 0x1a5c3a882f30e22 0xbf42268b87072a))) (q (q (w 0x100e1ca87530d2e 0x1d342958ae701bd 0x1a5c17e84030a46 0xe5651783950ea6) (w 0x1b92201c7f5146d 0x1a94384858d81ba 0x21fc38c494d8d0e 0x1df251bc711134b)) (q (w 0xf1420d840317c2 0xa4433c440391d6 0x196444a81271683 0x1bec17e83170406) (w 0x37c20187530d2e 0x6742a444038a4e 0x16447e80170732 0x214c064812901fe))))) (q (q (q (q (w 0x100c11c82ad1656 0x149c4e38477073a 0x23ac1e283dd146e 0x2bbc43985250c8e) (w 0x1134179841b1246 0x192a00bca2f072a 0x1fbc34f86a117c6 0x1c120cecb751082)) (q (w 0x2b9c44a86830522 0x2dc08e42ad85fa 0xab45f9440380fe 0x7643d642ad96ea) (w 0x2cdc02c805d0732 0x261c595804501fe 0x13442a682390d72 0x2f3c0ce8127055a))) (q (q (w 0xbcc226852d01be 0x11dc00b8aef145e 0x1161ca841b07fe 0x1a5c3a58bc90e99) (w 0x5c22680450ea6 0x136c5de8178808b 0xc3c0ec814303f6 0x16402e840d05ae)) (q (w 0x2cac5ad80ff06a2 0x1604297841b179e 0xf7420d886b0aba 0xbcc226804511d6) (w 0x5e00b8395145e 0x207a022c9250eed 0x148c00b40df80fe 0x197c0ad8652833b)))) (q (q (q (w 0x6ec07f8b2a855b 0x1a443fa8720861f 0x13ec179830f0e22 0x21ac2c0855d0ab6) (w 0x1bcc23b839d033a 0x23ac1fa83c507ba 0x106c57780170a52 0x1b5200bca2f072a)) (q (w 0x28c20cec2350362 0x25e4477430f95ea 0xb6c0ce82d8872b 0xe66493840a833b) (w 0x5ce0b980c910f1 0x1ba402e80ef026d 0xae4402439d8f5a 0x48c09282591322))) (q (q (w 0x149c4d280171076 0x191c35b8901078a 0xffe22682f30a4a 0x19541cc80b115d9) (w 0xdd4226841b024a 0x5c179871904b2 0xb6223bc52707fe 0x48c37489bb1536)) (q (w 0x134c50685a70226 0x106c57789b110e6 0xffc23b84d188de 0x149432386b7002e) (w 0x13040e98a4a87ff 0x166c2db85bb0456 0x158c5318569048a 0x1ee41398215011a)))))) (q (q (q (q (q (w 0x230437d829302b6 0x11343a885270dc6 0x1aec3a286b70a96 0x13443a487110ea6) (w 0x191c35b83ff0e22 0xffe00b82f30a4a 0x11ac2378a870425 0x1c5438c887f078a)) (q (w 0x1fc4ae4477889a 0x42c09282db1082 0x134629682590226 0x11da27dc0ef0275) (w 0xffc00b82f309a2 0x133c1a5899288ef 0x84c577855b1362 0x11ac237841b0c36))) (q (q (w 0x3bc09b82d68427 0xe564bc83950f6e 0xa02268c0f309f5 0x13ee11c8ac302da) (w 0x156e38284030d05 0x1bc42c0c63f0df5 0x1d441ce85808c37 0x160417088428b03)) (q (w 0x26c429686e30c36 0x1d4c3a3844d150e 0x1c443a8874d0e96 0x5c17984770426) (w 0x11344d2447787fe 0xbec17b82a28b03 0x10dc4c285b3135e 0x26c425d829306a6)))) (q (q (q (w 0x1dec3b687030eee 0x2fac5a486c70eb2 0x7453f887f0ff6 0xf142c0844d072a) (w 0x11dc32386b71202 0xa8e179801707fe 0x21fc5f382050eed 0x113415188c104b2)) (q (w 0x24041e285810226 0xffc23b86470d6e 0x247a151c01705e6 0x2c45c3861917f2) (w 0x1bec2068575075e 0x29fc1a685b71492 0x1aec3a28723072a 0x12ec3a5875309fe))) (q (q (w 0x16061a987510e9a 0x16ce22682e1170d 0x1fc1028a030df5 0x16cc2c086e31182) (w 0x1adc2268a871362 0x1d343a987470c8e 0xbcc15187110e92 0xa8e23b83ff002e)) (q (w 0x1c6c38c844d0e51 0x23f416c45818e42 0x220c1e288690aba 0x191c1ca834d1196) (w 0x11bc226811315de 0x14bc20d8aef1362 0x11dc15182f30b02 0x4da1cac01707fe))))) (q (q (q (q (w 0x43443d85b3836e 0x1bc411d839d0a5e 0x2bbc4d883950c8e 0xbcc15185810836) (w 0xe5600b83ff08ee 0xb840ce836b1419 0x15a45c3888b0b4e 0x11bc20d89b112a2)) (q (w 0x1d343a586b7089a 0x191c3a3875307fe 0xbcc1ca871108ee 0x11dc29780170546) (w 0xdae29582a387fe 0x4943398ba50ca9 0x96400b871f0246 0xa8a1cac36b05e6))) (q (q (w 0x2eac42043ff8a46 0x1fc1398a03016e 0x1dbc382829302b6 0x48425d8bca88ef) (w 0x81431f83790e02 0x1fc5df447788ee 0x11de23b878115ba 0x9622c0c29310ed)) (q (w 0xdac1ff852908ee 0x16021ffc0170546 0x1e6223bc4bb02b6 0x26c435c86f109a2) (w 0x1eac5fb88c1150e 0x5c23583ff0472 0xdae1b583950546 0xe561388ad704dd)))) (q (q (q (w 0x2f921ffcb350b5d 0x964291871b040a 0xbcc38b86f50a56 0x84e00b82130546) (w 0xb6427c80571461 0x42c09182db1376 0xdac109841b0226 0x195202bc0170546)) (q (w 0x14ac12c8125139a 0xbcc02b80170546 0x21ec45881368427 0x1bc4109839d021a) (w 0x2bbc4d880570d72 0xdac15180170836 0x1dbc0ad8704802f 0x1dbc06f870480af))) (q (q (w 0x84e1028b0c821b 0xf1438c88970e21 0x2fd4236846917de 0x12ec2c042a38e2a) (w 0x1c5c0ad85230e36 0x1c7c29582590a52 0x1634339436b8dea 0x15f42d389f9178a)) (q (w 0x1f3437a871106d6 0x11c4348871517ea 0xa8e17980170546 0x197a1b5c7fb0e8d) (w 0x294c1ca439d8572 0x7c21cac64716be 0x158c2df854903fa 0x16043dc84b9042a))))))) (q (q (q (q (q (q (w 0x49c03f839d02b6 0x149c12c844d072a 0x19621cac2930c8e 0x2dc33c81271652) (w 0x149c12c83951402 0x1a9444e877a872b 0x21cc1ca8751073b 0x1134292836b08d2)) (q (w 0x22743814395802e 0xe54235c6fb0d1e 0x14b42f14395889a 0xd2c20680b109a3) (w 0x11341b587cd17ea 0x2c44ba44f9802e 0x21fc1e288510ace 0x25fc3304581889a))) (q (q (w 0x12ec3728681024e 0x1a7c3b6877701ba 0xe7432382930b02 0x13ba1b5c44d06d6) (w 0x474138807b168e 0x19e405b86e501b2 0x19621cec7510526 0xe74093858192fe)) (q (w 0x1d443a4874d0976 0xbcc2a5836b0d2e 0x13e41ca8b4908da 0x11342358017089a) (w 0x9645b586a086d7 0x18fc5b586a4872b 0x1d321cac259072a 0xe543a8874908ee)))) (q (q (q (w 0x14a4291852b04b2 0x2dac347439586d6 0x9641ca839d8df6 0x5c238836b0a56) (w 0xe5620d88b286d7 0xdaa235ca8b16ed 0xb7223bc017072a 0x28a406584f516b6)) (q (w 0xf745978bc513f6 0x1f342d38a5713f2 0x14a42be82a30836 0xdac23b89f30932) (w 0xa8e00b8471002e 0xbcc388844d17fd 0x268a1b5c01708e2 0x2fd437487ad0de2))) (q (q (w 0x22a424f86bf0f9a 0x256412c423b8476 0x2fd41a5840d08ef 0x1264323864f0f9a) (w 0xdac15180170476 0x1ba402e87ac86d7 0x1a445b5871080bb 0xbcc1b5852b04b2)) (q (w 0x214a27ac01708e2 0x14ac24c8bf508ee 0xdac00b823b0a52 0x17da11dc2a309ea) (w 0xe5411d436b860e 0x25644fc4395802e 0x15f43e787cd0b4e 0x14ac12c82f30e2a))))) (q (q (q (q (w 0x11de00b823b072a 0x2174445854d141d 0x15f423a85e11232 0xbcc1ca84770e2a) (w 0xbce00b823b0546 0xc0c18384fb1515 0x27fc0b9813b00ba 0xe562be8af307ba)) (q (w 0x2b0c2f784050505 0x2bcc1ca864706d6 0xbcc2be89ff0472 0x24cc00b82a30476) (w 0x233c1fa8a46802f 0x2a1c4c5423b802e 0x31c09b42a39362 0x10ea179c287144a))) (q (q (w 0x49c342436b81ae 0x8ee432823a872b 0x1f3223ac3291191 0x106c57785a709a6) (w 0x20f223ac57d08ea 0x1e5c56a44778fa2 0xc401944f58232 0xce22e82a28063)) (q (w 0x2e2a151c45b11a5 0x49435144f995ce 0x8be1178ab689f7 0x7ea2a6c0c70ff9) (w 0x16360db80fb13aa 0x199226dc9f909b5 0x3dc55445bf841a 0xf9c04986128bc3)))) (q (q (q (w 0x9c0bf89e28bef 0x7c40f7808b009e 0x186e126811d0236 0x241a371c2ab1415) (w 0x62426446f38016 0xc6430d83168e53 0x33c04481188c37 0xbf457340898166)) (q (w 0x1106220899c8f33 0x288a3d5c2371555 0x4d23e7c0f9013a 0xa14141816f046e) (w 0x274c0a18178826b 0xd1459f417993a2 0x1fd609386668fdf 0x198a3fdc4830ef5))) (q (q (w 0x49c33147fd80de 0x29042a2847e900b 0x151629288cf0476 0xabe15882af1595) (w 0x144241dc2d70e35 0x11b440848518c6a 0x21a616885c890a7 0x110a43bc587148d)) (q (w 0x13d438848839696 0xc1c176488b970a 0x225e226843685db 0x22c605889eb04b1) (w 0x13a2459c4ff0b71 0x2022460c89b172a 0x28c12048c9842a 0x23be03f861a91d7)))))) (q (q (q (q (q (w 0x175a47ec15b04dd 0x9bc1398249011a 0xc641058207062a 0x16260a48588920f) (w 0x1b362b484fd0d99 0x2466181889f0b89 0x186a491c2671621 0xdd4275492780e2)) (q (w 0x25761dc85489267 0x12c01081a51019 0x25d608c811b0596 0xebe1d883af0c31) (w 0x264e1ed83d90481 0x268e07082e70595 0x7c0e782511019 0xc6404480cf030a))) (q (q (w 0x16f200fc11d01a2 0x15ac2db408985d2 0x34620c8bc6819f 0x3f622180fd0889) (w 0x616469841b0475 0x120c2ac83c51435 0x8543bf852b0eee 0x5c43b782d70f5a)) (q (w 0x97c4b1425182de 0x2b2c0db8a2d0c76 0x1d7c12881b90362 0x29d2128c16f02ce) (w 0x944221c303060e 0x974141425182ce 0x59c3af8a8d14ea 0xb4447382828b6f)))) (q (q (q (w 0xc1435082510f06 0x23c447145bd8b6e 0xc541448283042a 0x16f443d852b05c2) (w 0x9440b885b703aa 0x5bc39b89408b6f 0xd1430045bd8b6e 0x1ddc2288a4f086e)) (q (w 0x3cc3a6852b0d42 0x54404f863b01f6 0x16f406b87830ede 0x1eb40b8877f02de) (w 0x18ea0b8c2510b6e 0x5c221bc0ef01e6 0x16dc0d882d70362 0x1e0454988a682e3))) (q (q (w 0x1e0c12f82a9142a 0x1d3422881350d42 0x29d43f0863b01f2 0x1d7c39b8171151a) (w 0x16dc128878302ce 0x5bc2de84370d42 0x24bc128c28502e3 0x250407d83f2886f)) (q (w 0x2443c87370a5a 0x10de21b81710022 0x23322dbcab111c5 0x944144822d102e) (w 0x21e4295852d11c6 0x7ea2dec21502e2 0xb6c2db80d7140a 0x238c2de81b1060e))))) (q (q (q (q (w 0x5c443c852d0a56 0x198a2dbc22d042a 0xb8404182db128e 0xc640fe831503f6) (w 0xaac53a81b10512 0x18ec11682510b6e 0xa1c0b88437046e 0x7c18a417182e2)) (q (w 0xbca128c049003f 0x47403281fb036e 0x9e413d80b10e6e 0x10de53a819302e2) (w 0x9522dbc1b704a9 0x1cdc21b85b705e6 0x9560b8827904f6 0x9540d8892f05ad))) (q (q (w 0xb7a12ac17104f2 0x9ee0b880b1116e 0x288c0fe80650b19 0x4645a18317023a) (w 0x156447183c50612 0x120c17081710162 0x1dfc29587770ede 0x8e416882150a5a)) (q (w 0x22dc16d443784f6 0x5c405884370b6f 0xa0406489d6886f 0x5c412a8737036e) (w 0x258c31d45bd886e 0x9540db85bd02de 0x32431d4437886e 0x18060b885bd818e)))) (q (q (q (w 0x1dbc29589fd0eed 0x15a414082150efe 0x23423f0c2551252 0x1f842d585a906da) (w 0x95421b875f0a5a 0x18040db827a84ab 0x5c612a817104fa 0x1c6a12ac2930e3d)) (q (w 0x111213dc74d01d6 0x884166436d8d7e 0x10de10281ec859b 0xc7419084e70e61) (w 0x15e61f685788c03 0x1afe17480890b72 0xa3c1728b150235 0xc6418b80bb0516))) (q (q (w 0xb8c2ea47e1823a 0x203608b8b030592 0x4641388afd0c1d 0x1d3a307c86f101a) (w 0x183a406c0d7117a 0xb94147807500f6 0x1f8618b83190fc2 0x2a9a437c1270cc9)) (q (w 0x2d3c14148a788ce 0x164c5e08bba917b 0x8dc09c8333066a 0x116022874c91c7) (w 0x1bb60b88a010dd9 0x238a176c46d05d9 0x14ac2f1446d8192 0x238e4fe869e8bc7)))))))))) (q (q (q (q (q (w 0x16a442e826106f9 0x76436a81970b5e 0x3ec4a089490b1a 0x54004822d0472) (w 0x65e13c880108da 0x295a130c3f707c1 0x16ac2d782610a5a 0x9e411c81970836)) (q (w 0x96411b846d002a 0xdf60dd8440832f 0x1e0a0d9c1b303c1 0x35c49e41e1840a) (w 0x65e4ac81968883 0x192a2c6c42516c5 0x21409445a985fa 0x22f605888bc91cf))) (q (q (w 0x1163c180450d41 0x1ca2494c3b30751 0x201c565472986ba 0xd6429d4807831a) (w 0x22f408c492f86aa 0x250622d80fe917b 0x21e24a3c1970509 0x194201bc039006e)) (q (w 0x1f7a4a4c7ab03aa 0x21ec0ea88071516 0x63612e818d0472 0x4dc09d8327111d) (w 0x19463d686510fbf 0x2744a48af7111d 0x1ba204ec0110f56 0x8e41418287031a)))) (q (q (q (w 0x193c25987a2831b 0x274143818d1546 0x21204ec2390016 0x52450b403f807e) (w 0x118e2318810810b 0x12ce22d88591481 0x147e53080850a3d 0x19823d5c9470501)) (q (w 0x814101877712ba 0xf444e548078e66 0xaac3d548118672 0x224a4a4c16b128f) (w 0x2576519889387a2 0x25aa328c05d0ca1 0xcf42c1496b8612 0x26960058b9c8b07))) (q (q (w 0x2942488c33f1221 0xcdc487445188a2 0x1f3e00887ce921f 0x20424b4c01112d1) (w 0x2eec46748118682 0x2636577898c919f 0x28fa4e6cbbb14ad 0xce45da49d18fba)) (q (w 0xfd619c83f493a7 0x1472256c12f0959 0xc7c2fb451d8a3e 0x17de57788628a3f) (w 0xdf211dcbbb0475 0x7f4403437d92f6 0x218e2d08876900f 0x244243bc7d91105))))) (q (q (q (w 0xcec48748838666 0x24461a089d2921f 0x265219ac33507e9 0x106c06843f58552) (w 0x1bce06386f281a3 0x218a403c75b100d 0x164c48648638afa 0x25ee20e8aa4921b)) (q (w 0x2eca4cac4231549 0x8c27749d381f6 0x124c25240238092 0xbc617889da93ab) (w 0x962259c3d10965 0x15fc25549db82ce 0x278e5be8bd48957 0x27ae33982a10e3d))) (q (q (w 0x27ce56787bd0235 0x27e61ee823d0acd 0x1d4a0c5c18b11b1 0x77436a48d994aa) (w 0x27ee3f3882f11d2 0x1e0212ac2550de9 0x19c24fec7050526 0x23a247ec67f11fa)) (q (w 0x24724ffc82f03ba 0x283e3a88a0d8526 0x1c82052c0bf0149 0x1fb63f6869105fa) (w 0x1f54520878d10b1 0x4fe378813e8f1b 0x7ac37f01e9 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(9,1026919682631073959),(11,16309264602),(13,810742502202146832),(15,247614606660330014823837515786),(17,282270278373146871829478203407),(22,126455515504777),(24,133055537864839),(25,8929264588548503781533),(26,68915671629080378624761991),(27,1094484123408851079),(31,62871559003791606865297543),(34,9298240005717674393712),(43,8855473083357954695207),(46,1094478076094898315),(48,15906463915),(53,56630217678855),(64,6494042137350181625995),(66,9335142475223409205418),(68,68726725247035),(75,116560246309013),(78,133603213631635),(82,7748434236364347834515),(83,10183021592041931055122),(85,1139544310682984601),(86,1103480874954039442),(94,14462490561363849658374),(103,563016481593196636),(104,9335110968170442858690),(111,56628540203050),(118,222849156487367541195838472207),(122,1094503916765421707),(126,8117553796211801292946),(132,8486331036855090684078),(134,8855473083357954695210),(143,3154329622),(149,80273610948643),(154,58639802162356030840946826),(155,873792345753075846),(156,873796743799586950),(157,124804368777350),(158,14905419600110310195234),(159,65289410724106551308730506),(160,873797843311214726),(167,107214464712872),(172,2535548808413768866215935795871778),(176,10846928735012546469894),(177,10847144907794660253702),(178,10847144912192706764806),(184,1080966727188471920),(185,1094501715594895495),(186,819750800968704134),(187,1035923583082487942),(188,5111635216467800335646038409986182),(194,9187514501979937767618),(197,100617193595030),(198,1094477526070411414),(199,986403777450582091),(200,1080992019110232231),(203,1121499123834839191),(205,131957033476281),(206,73450656103665879947215002),(213,10994520702001000833034),(214,10994736874783114616842),(215,10994736881380184383498),(217,71333560175304735051579531),(222,837765199746654346),(223,1053937981860438154),(224,1053944578930204810),(225,1053944579064422538),(239,68723436568618),(240,1135039055814598703),(264,1121528812863414441),(265,7583686698),(267,562982392705753130),(275,11289668611578937106450),(276,2312442300960211771139970346336296),(277,11289920815357093109778),(279,101167352160403),(280,133602945179801),(285,1035953273453609160),(287,950361788171845811),(288,1089971177462849682),(289,1089973376486105234),(296,2028458857761423481437976642371599),(298,1116994974383554617),(299,9335174029561348661427),(300,1425454),(304,1103514964244193426),(317,1080983769819512859),(319,828762947891413043),(337,139104932815056),(338,614054529363309102598229131288),(339,2434178864865653283477311055216692),(342,8486322008206566809616),(343,9187505471138766872729),(345,136904567079064),(346,1116994424628740273),(347,136351858475160),(348,3758481425),(353,2250768515762013560846),(354,34760565358550211042435099),(358,517946396431958042),(374,139101979762861),(376,563013732276854829),(377,58639654561377445085495434),(383,2515266397298923014271456770277404),(391,972892980448223384),(407,1269774),(410,15436849365),(424,126457260597382),(436,1135044011537080521),(437,85218258731082),(438,9150688562879261024410),(439,133606300934298),(441,247615514018863101733507317766),(443,16711827606),(444,136351656902704),(446,73148720008355277063020683),(448,73148720008353628869181578),(449,128656552321162),(452,58830449516621),(457,128656887865482),(458,133050638680088),(460,972859989058871370),(461,2271877479334687806636249575604240),(462,981884784794320943),(463,120410617782426),(471,15053052125886106181698),(474,9335174029561080512725),(476,8892357580805304238225),(479,4612203994514123972650),(481,131955691249808),(486,1522266157712302098),(487,1522279351851835410),(496,1089990970819895442),(500,112434676557185976996626482),(503,139102986346675),(505,8929260079446553149574),(506,76473745650164369345388712),(509,1026942225773961410),(511,136904768684209),(512,1121523862846480534),(513,3691372569),(528,1026940025743884441),(531,284756435575738605669514952710),(532,1121530461929537689),(533,5132066196407620016681475903127746),(534,100617260548156),(539,62125561430054),(542,1121530462131069129),(544,1269911),(545,9335133469124001595504),(552,563008783400787997),(561,9335169527061702992077),(562,8412710713539151020189),(565,76473745663674068514472104),(566,9187320822455002652810),(570,1139547611231822045),(571,120409610993820),(572,9335137994166119309506),(576,136905506906317),(578,194620672491619),(579,194621209395299),(581,1117027414004105366),(582,1135041812513587335),(583,626472622208501129054197973186),(597,75264598429080764441837767),(598,262473513392659557448776220682),(601,76473450448209949029400770),(611,13282160193960348811304),(612,297137347494716228791800496162),(613,13282196226605859799080),(614,1121528813870317752),(616,1892374),(620,1117024664621465800),(621,1080992019109970070),(622,74962293209714411527602344),(623,1117024664621220008),(631,282270278373146871828672757766),(634,102265051111446),(635,7158165463545855164550),(636,15503073340),(637,133050638680092),(646,277331515939561726010775109666),(647,2515288693821595256373964144181282),(648,13429788193594314162220),(653,8634058074443668545626),(654,73148867591322213893497014),(655,2028471242300489109506482273075206),(656,1135039063399309484),(667,102816619479187),(673,76473708738656327737770163),(674,9187564041576375713986),(675,8389091376),(678,118761551487123),(685,1080963976328511535),(700,13724918087124272259124),(701,13724936103172250435636),(704,981863891188121690),(705,1139544312495554773),(706,1139544311555612853),(708,9335174029561348718773),(709,9335169527061702738093),(710,139104932765880),(711,1135043461982617780),(712,163425616307353245215308726278),(722,1382798666589732142444542366306068702817484834),(724,702640715096104976),(726,1121523865061097589),(729,7158178969948368552070),(731,103366643761174),(734,1080964526017429616),(735,1089950282312196145),(736,10067058759),(742,14351864145614343323654),(743,563016481592983602),(744,14499438098204019736582),(745,75264229273503114548084790),(746,14315123789751604543522),(747,2312442300355490579888528234397714),(748,14942159955973048975366),(749,15089733908562725388294),(750,15089887040847405711394),(752,68916852234211894783967389),(753,1925142),(754,14499591230488700059682),(755,563012083009732650),(756,14794739135668052885538),(757,168799994745461830155495944966730982686754),(758,3186983),(759,1139547611231617208),(760,3186987),(763,623997044361407791259610415304),(764,3219763),(768,15704358979),(770,3186995),(771,601707171482019217629267410998),(774,15089945614031377539106),(775,16616688732438838410733783525577801734),(776,80273610948709),(777,2028448957264014187361744988487686),(778,14647165200672710262850),(779,544992186337779753),(780,15052993570294320398402),(781,3689646078708750237710),(782,3187027),(783,3318099),(786,14942313105852063088706),(787,1035908187906162790),(788,67128468243458542767206983551720685602),(791,1089951383434608754),(797,1080944184179867760),(799,66528037232687),(801,1116972981198831736),(802,1053922586415644778),(803,15705358563),(807,1859759),(808,8965964399369407094918),(814,101167352135727),(852,139104597278893),(853,213009),(855,819735405792378934),(857,837749804301860922),(859,133605831188693),(860,133605159788691),(862,981864992377716826),(863,112434713450673575331061812),(864,64080595611984007657504902),(866,30790016974873),(868,2454431560583041301546289728946210),(870,9039972015757404725309),(872,4612231017761558331496),(874,1026919683100868776),(876,1135006073687965820),(878,1094477525197996179),(881,75264561328408890006929522),(882,3691200537),(883,130306826453197),(884,1094478076094898330),(885,8389066805),(886,1080966727187955734),(888,118760746180743),(889,126456119541907),(916,297137347494756763937762803746),(965,133605361385670),(966,9335151512112028352706),(967,6980165699),(968,1116971880479072305),(969,11419275138694105665279225301307527153371190722594),(970,3154460689),(971,6107389974),(972,68727060422685),(973,102816283074587),(974,544999334170386520),(975,1035947773545725979),(976,594245071879327059109264850984),(977,73450729886136376067539078),(978,133605428519114),(979,6107389966),(980,463901001410535466),(981,1121499123901980838),(982,1094478076094898346),(983,7583760431),(984,1080949679992578107),(985,127008089776263),(986,8855198355534348337206),(987,8965991420966902775942),(988,66524144877606),(989,68723436617776),(990,981886983817609243),(991,14027399318),(992,58829979664443),(993,9335151508261589835914),(994,136904768422041),(995,1139513522008596634),(996,1134987379708313724),(997,8120664089),(998,1139536064882999490),(999,1053962721878532243),(1000,107214867234971),(1001,14765744323),(1002,16980418780),(1003,134704335314994),(1004,9335079443522806939842),(1005,136905573728409),(1006,16980418748),(1007,73449143448125039587704966),(1008,3689646084756601176098),(1009,824241204979908742),(1010,1597590),(1011,1139547611231699122),(1012,103366643630131),(1013,1139547611231748312),(1014,138550948626493),(1015,13355319343),(1016,1035930179346415677),(1017,1089973374874959933),(1018,136349710483472),(1019,1135035759427665981),(1020,544997684231585830),(1021,9150638968851158327395),(1022,131951059927055),(1023,1035930179346415643),(1024,16711983288),(1025,481918149437284378),(1026,131951663906832),(1027,71335257478441286274261039),(1028,8633918497494601515146),(1029,3959881757),(1030,8929214986271647686683),(1031,2170465435547780508135207559380998),(1032,1139531116543754394),(1033,481917598876090382),(1034,1117021357562339383),(1035,1548344),(1036,136349642858551),(1037,9150639005139001606187),(1038,3959832605),(1039,463901001343385614),(1040,563016481593065532),(1041,463924642386993199),(1042,8120623152),(1043,1139531660124684344),(1044,136352528539703),(1045,76472970792326687528386754),(1046,62126433959983),(1047,1139547611231649980),(1048,139100838666357),(1049,9335169527061367455956),(1050,517946946456313882),(1051,139102986403949),(1052,139102985756733),(1053,8855283929978474725434),(1054,14698438810),(1055,131953073455153),(1056,131951059410991),(1057,563012083009683516),(1058,133605361270938),(1059,563012083009585200),(1060,120410617364630),(1061,129207314784410),(1062,9150404814659709632569),(1063,129207314825421),(1064,14315231909132372639788),(1065,1139547061408899277),(1066,14094508182),(1067,851278746333962378),(1068,125358889861314),(1069,8523422703179470684310),(1070,1121521666105114818),(1071,136351858401432),(1072,1338782651207984607975840436797446),(1073,626472924550627491054408589512),(1074,1026942225773822146),(1075,136903694032953),(1076,9335115471767922434203),(1077,9187577558973267247304),(1078,8486326530506415587462),(1079,133051175550992),(1080,131955892592797),(1081,1085492868750647490),(1082,9298280542513307254996),(1083,626466576730740223132629073934),(1084,1094477526070509718),(1085,1094477526070542490),(1086,139104060407869),(1087,58830046847058),(1088,133605361385622),(1089,139104597401805),(1090,133605831123122),(1091,1094498968963555482),(1092,139104597270716),(1093,119859250954262),(1094,136905573990569),(1095,1094498968359362743),(1096,563016481593032760),(1097,8634067138824910766274),(1098,8389066781),(1099,121502142447642),(1100,127007687368839),(1101,563012083009732682),(1102,58830046847005),(1103,134702725243050),(1104,3959660566),(1105,385050),(1106,463924643125338182),(1107,1139531115805499549),(1108,1099011914909311159),(1109,6107144214),(1110,180241),(1111,6107144209),(1112,1040432681273638935),(1113,563013732679901244),(1114,247605539200129040543652315146),(1115,1269782),(1116,544997684231815238),(1117,14496170001),(1118,828762940777127962),(1119,14765719633),(1120,170159960996674880257940860597287334019112),(1121,9335151511563212128460),(1122,68727060889677),(1123,136903962214470),(1124,8633918495294235951155),(1125,14497235079),(1126,626472622208523650349258932396),(1127,126458334429384),(1128,9187577558973267345608),(1129,16711909584),(1130,136349106503695),(1131,15906570445),(1132,1135035763588563019),(1133,103366642786331),(1134,14497226769),(1135,116010826260627),(1136,1121529913046130869),(1137,70727916354087589706612764),(1138,1139531116543705242),(1139,62870636576519777131004040),(1140,1139547611231781084),(1141,1089987120515678387),(1142,1121529914053157077),(1143,450396249842376738),(1144,623997044361407791257462661287),(1145,145657470096019569166547312004427082432546),(1146,1450040),(1147,50583642390587),(1148,1450044),(1149,119305132736616),(1150,69519949927261940864114712),(1151,1139544862318100653),(1152,9298276039463033012434),(1153,5369282577),(1154,1058466323049701515),(1155,282284484801080870261500461090),(1156,138549002207248),(1157,626472622208528150651492434114),(1158,76171255940843675956478008),(1159,13490135175),(1160,1121529913986040021),(1161,1139547609419415733),(1162,9298280542512233480297),(1163,1121523865061089449),(1164,1139540460647653546),(1165,73450729886136926427529384),(1166,8389091384),(1167,15089999657227509891106),(1168,8929174493463661822102),(1169,7301964596777753263759890567290920),(1170,68726658129949),(1171,3689646078708750237713),(1172,62127104729102),(1173,62129655382033),(1174,5369315345),(1175,62129655324743),(1176,1139513522210095258),(1177,59380809293866),(1178,6863017558368784269427),(1179,544999332492271641),(1180,14496440337),(1181,307042983687456028022492430370),(1182,1237018),(1183,1548336),(1184,9335047882586992033930),(1185,139104597278776),(1186,134697892724818),(1187,1121499123834757286),(1188,1121499123834757255),(1189,6107144206),(1190,9150404801464227528795),(1191,69823878770936528233922754),(1192,563013732679901276),(1193,1089990971088339142),(1194,139104530219221),(1195,118760544854169),(1196,1237039),(1197,1378133375638200343),(1198,579424855274829798179002138769),(1199,1139547611231699154),(1200,9150675058121249792105),(1201,102816686727315),(1202,1058466873409495179),(1203,65289816507440175504367752),(1204,76473192009125538680750227),(1205,1139531114798792861),(1206,1135043461982617789),(1207,127008089751687),(1208,1089975025887764626),(1209,8929066404872709161106),(1210,17780452848009836217045239751548026898),(1211,914334090999840907),(1212,846779546028187787),(1213,133605360869511),(1214,563016481458577449),(1215,7584153617),(1216,13288808598),(1217,1139531660124684313),(1218,2535600816101810032318700660949026),(1219,127008090022023),(1220,133055538405577),(1221,1089998118048170185),(1222,9298280542513307295960),(1223,9298280542513911234761),(1224,136351656902713),(1225,986404329086156979),(1226,1121529912576123015),(1227,1139539913106481325),(1228,8929070911221921120426),(1229,1103514961828012178),(1230,1090000867967975594),(1231,247606446115881703097323814922),(1232,1058448728716075162),(1233,50031738830877),(1234,1035930730914758803),(1235,2535600816102142132265419658395682),(1236,15089733922307694616582),(1237,8389599285),(1238,14315123789751940145186),(1239,14942272563556993163270),(1240,1026942224498704541),(1241,8412688189493700214941),(1242,3959857177),(1243,14905419600110645796898),(1244,102816485294234),(1245,1094478076094660755),(1246,1139531114798727325),(1247,133605831155925),(1248,1139540462862295197),(1249,1058449279075868826),(1250,139102986313901),(1251,1121529913046163637),(1252,103366643761299),(1253,76472970792326687394119834),(1254,128108541444306),(1255,4026982425),(1256,1139540461520175292),(1257,986391134678147211),(1258,56631627628582),(1259,873796744135131270),(1260,8966135548799832473746),(1261,100616656707630),(1262,126457931284614),(1263,133605831172274),(1264,133605831172277),(1265,9298212975321669402716),(1266,8966135553747634798738),(1267,8929066404873044705419),(1268,68727060520977),(1269,1116994972370288697),(1270,73450766964291902237212876),(1271,2089335797133173826439968242941962),(1272,9187451427389522673712),(1273,119859250954254),(1274,517946396499173414),(1275,245128752427198072621331791882),(1276,133605830910099),(1277,626472924476817994562544238760),(1278,1117024661197946937),(1279,1139547611231649965),(1280,385046),(1281,463901001410535438),(1282,1171482),(1283,134156727894235),(1284,1080966175620202523),(1285,1089970077414260850),(1286,68727597391927),(1287,9150566914004221386807),(1288,9335169527061367193780),(1289,55919534564749182701256838),(1292,9187573047675716051094),(1293,115460466196614),(1294,58829979648070),(1295,58829979648014),(1296,1094501163355758726),(1297,1053962723422060682),(1298,100617260753031),(1299,1974499),(1300,1139547611231781052),(1301,8486321992267675230262),(1302,9335151511563211866284),(1305,1026937277300359313),(1306,13429788193594314154028),(1308,544997684567400496),(1309,544997684567400495),(1310,9187564045973885362352),(1312,8892357585203820658882),(1313,58830046847002),(1314,990912328639144093),(1315,73148498570862451714842824),(1316,563012083009781840),(1318,9187451394952519974971),(1319,517972787932479526),(1324,599232499111769452597506064552),(1325,136903292166328),(1326,58639839069350577686372486),(1327,1053963273782313164),(1328,1080994218401956011),(1329,9298276039463032750258),(1330,73146875099735434166681735),(1331,517972787999858726),(1332,4612231016111888195632),(1333,58829979566127),(1334,9298276032309361516649),(1335,14462490573459618586630),(1336,9150639029324163661929),(1337,9335151500564874297500),(1338,1080962878159519856),(1339,58830449500202),(1340,1035937327380496551),(1341,465521978879489530049099808910),(1342,101167352135833),(1344,1139543211641364653),(1345,623996742166819330510323900585),(1346,139104060399804),(1348,76171477310752275358351477),(1350,8412557571359201657000),(1351,544997684231733304),(1352,1135041812513841332),(1354,8486484144393913065499),(1355,9150404784419448447030),(1356,136903225057464),(1358,544999334170386488),(1359,100067303047222),(1360,6715403041492127555638),(1361,133605830647955),(1362,133605361385607),(1363,990912328102273181),(1366,1094477526137757831),(1367,5132063722038993922395282962063532),(1369,2028374673607142817089751238328326),(1370,120410617364555),(1371,101167352135827),(1372,69823878640316744065187990),(1373,14027382798),(1374,134698563764284),(1375,9298280542513306992820),(1376,517946396499173398),(1378,133605361016971),(1379,6107389969),(1380,846779546028318867),(1381,1026919682631098536),(1382,119857236893723),(1384,8486484121854260568154),(1385,1974318),(1388,8633895931661399801870),(1389,1035926881885814886),(1390,9150620988537844391975),(1391,1094500068474699926),(1392,4966629423),(1393,136123914136696357036982884273683326713862),(1394,32439284244505),(1395,7583793199),(1396,873792346222944394),(1397,14942159963120948363279),(1398,3154296849),(1399,16711983320),(1400,138555110088899),(1404,2434178864865948503441732438204450),(1405,10847144907794660253719),(1406,14351864159359312551942),(1407,53199193189111658608508943),(1408,68723436568605),(1409,14351864157160289263626),(1410,7583793169),(1411,274752016621166614),(1412,10884029392041627942946),(1413,3691102215),(1415,68727060521007),(1416,108807751488354105707266086),(1417,2029367053930761338907),(1418,2028404386283927211470834052063238),(1419,481918149437308975),(1420,123314861323729655803740198),(1421,19940691821695221934719340174572306466),(1422,6107389999),(1423,247607957051781782249547120655),(1424,8929061902373466005673),(1425,101167352037399),(1426,139104060145821),(1427,1116992773615460380),(1428,66524144853009),(1429,9298001285247925452954),(1430,3691323409),(1432,4026916881),(1433,1425423),(1435,68916815309192502525001883),(1436,1080943082922696719),(1437,1116992772810154000),(1438,8120664119),(1439,5369282607),(1440,981868287690743863),(1441,1080983767806246939),(1442,8043627195683057139850),(1443,3758530589),(1446,32439351566358),(1448,481917599077490714),(1449,3959660558),(1450,68725584125999),(1451,824241198402494478),(1452,1053921483749416976),(1453,119857237680263),(1454,1135039057962139695),(1456,837769592356388891),(1458,16949685320931284633034605010952142854),(1459,16616688715104353277841031299877453839),(1460,4243233079294842822703),(1462,74962256289192566078259256),(1463,8855491099955487432747),(1464,1135026965348057102),(1465,837755302261776400),(1468,1035943375365660822),(1469,9298276039463033053394),(1470,1135026965348057115),(1471,76171477310785256679997496),(1472,9298212957725321977899),(1473,1269807),(1476,4612231017211802476632),(1477,1892398),(1478,7158178974346951868550),(1479,1925166),(1480,1010196855453372303454191026242),(1481,9298212923639857995875),(1483,1134992876326314006),(1484,138548129792015),(1485,73450914547256639171920066),(1488,58639802099289691528446086),(1489,7416487435122425118868),(1491,1139531116342124698),(1492,626456299680560257235109888134),(1494,9335169515515353694236),(1495,517972787932651562),(1496,8966144560946687983763),(1499,2040037),(1500,1053963273782313099),(1501,1769667),(1505,7969939297481314721938),(1508,563012083009683485),(1509,1080963975791575094),(1510,76169189333482645899132957),(1512,118761350373577),(1513,133603750527158),(1515,100615784161424),(1516,125906296438807),(1517,50583642456123),(1518,3691192337),(1519,102265117950007),(1524,563012083009732699),(1528,12416163899),(1530,1139536064883138754),(1533,136351656902716)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576540,get4 s2576540 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576540 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x102a50ac85d0b5d 0x4ec2b34a178846 0x102c22289d70132 0x1e941ec88cb06fe) (w 0x13c0e384ac945f 0x1e8a518c2c9058e 0x20943bd47a3955a 0xd944a94a378e06)) (q (w 0x52c5dd87cd147f 0x7640ed8a2908d2 0xffe1ff89c508b6 0x11c434d86950f99) (w 0x1ef656687bc938b 0x2232267c4cf0f99 0x2c7412c488d8afa 0x292e14488bc9453))) (q (q (w 0x1962266c42f0999 0x2d8437d4a51824a 0x1dfc4bf866494a7 0x295e420831694ab) (w 0x1d7439a88410c35 0x2d0c08c4a7f8d96 0xc5457389fc950f 0x1a943ce869c9517)) (q (w 0xecc4954a938d42 0x1aa413083769537 0x75c16b81971392 0x4fa554c3070b92) (w 0x1f4c07d842b10ba 0x265c176814b1552 0x75c16d89c90a32 0x122a09fc3070b92)))) (q (q (q (w 0x1aa40a4813f127a 0x17240eb82db01ae 0x5dc3d5413f860e 0x50c42e85a3001e) (w 0xdf41c0448b8296 0xc1c1768515036a 0x6ca0dac13f08b6 0x5402a885d07fe)) (q (w 0x3fc18382ed0296 0x14bc56481b105b6 0x11c418381491422 0x1560da813f08b6) (w 0x7ec53d827d16f1 0xb6c02c82d70a5e 0x11a44e483e1168a 0x6d402a81db03ae))) (q (q (w 0xc1c09f847108b6 0x16642c898a80ab 0x6ce3f289590dc1 0x14b40d980590f99) (w 0x116c176814b00aa 0x21cc51e4055827e 0xffc5dd84690f9a 0x23fc29285270916)) (q (w 0x4fc02a858b0a32 0x15618382ed0296 0x75c2e484711281 0x1eb402e86e9013a) (w 0x288202ac30700aa 0xa8433540598016 0x4fe2a5898e813b 0x6ce1c3838f09cd))))) (q (q (q (q (w 0x5fe0c4817f0949 0x2234577825d08d5 0x102a0dac82f0bde 0x1c5a0ebc3d3082e) (w 0x1c0a0edc7190906 0x69c3d4425d9456 0xe0631984ca86fb 0x26821c3c5fd035d)) (q (w 0x27fc0da43ff8f6e 0x13c1a48612836b 0xd541e583c714ee 0x120c52183ab0366) (w 0xd561ba8a1f10fe 0x10ea20bc1230c91 0x13fc3ba446b81d6 0x1ce449386648917))) (q (q (w 0x145610189268997 0x168e3ba82fd0d39 0x19fc309c1230d39 0x1e1c53487788dc3) (w 0x16da3d6c7710f0a 0x29922dbcae705c2 0x29e44c0482f8016 0x259c182897890ff)) (q (w 0x4c1a8833906ce 0x59c0b78a7d045a 0x3141918135050a 0x223419d8350911b) (w 0x2604062828502de 0x25dc553488d818a 0xf84079810f0222 0x102c3f183f912ce)))) (q (q (q (w 0xb443f80d502d6 0x3141428963111a 0xc52016ca7d0472 0x83418c40f38fda) (w 0x4465bd88ca821f 0x1e4a1fcc1270c95 0x165e14d829f0b2e 0x13144d382490c51)) (q (w 0x142c2b5859b153a 0x33c28486250b2e 0x1a4c34586991042 0x253a262c56b12a2) (w 0xf1c34b884f0842 0x18ac2428553078a 0x142c4d385dd07c6 0x1a6c41080cf049a))) (q (q (w 0x1a4c34586990d2a 0x2742b589510d3e 0x1e742ce85990312 0x15ac2988a930ad6) (w 0xc442a044858d4a 0xd6e261835b0b36 0x192c28a852b0d19 0x1314209866b024e)) (q (w 0x1a7c242882106b6 0x1a4c345869912a2 0x2a6a1adc6a50ad6 0x192c10683170b6a) (w 0x1a321adc35b024e 0x2a7434e8b5d0a5a 0x16c4298835b013a 0x234a1adc6a50ad6)))))) (q (q (q (q (q (w 0x8343304413875a 0x130e5e888ce890b 0x101a262c9e90c91 0x12ae42e83430956) (w 0x153c284c6410d7d 0x85c27481df0c1a 0x142e17488b309fe 0x2472284c60d0a11)) (q (w 0x3ac22a45978516 0x188c11088351602 0xe34174860d0a12 0x14f222ac5970112) (w 0x77c285854f054e 0x22cc1f6821709d2 0x13fc044838d05d2 0x85c1ae88f2842f))) (q (q (w 0x211c29e828f071a 0xba445983ed0f76 0xe9210bc4ff0112 0x24c1e642a789ca) (w 0xa9c2ac889b0866 0x1d9439e861906b2 0x22417488b307da 0xa9e310871f09fe)) (q (w 0xcac1c484830991 0x18340448539054e 0x81c38f84ff0a12 0xa9e3b2820b0da6) (w 0x20d415384551491 0x85c28585090442 0xfb43b2873d0da6 0x13fc04482e91166)))) (q (q (q (w 0x1c7c2cb871f0ef6 0x4640348afc8113 0x23d40fd4217823a 0x43c3fa42a78512) (w 0x1e0415381c110be 0xa1443c82890a4e 0xa9e004816f0192 0xf141ec87c10ea1)) (q (w 0x1fc12c82a713ba 0x46405880650ef6 0x60c4ba42a78236 0xc5c18a821b044a) (w 0x1b4c15387850592 0xa9e3bd87650e7a 0xb9c352812511a9 0x221c5d389008657))) (q (q (w 0x3ac352875107b2 0x46a1aec0d701b6 0x191c1ae82a70656 0xcae09285be854f) (w 0x2d1a1aec9b51629 0x3642e689ad0532 0x2cc05a81250d46 0x1fc500861b0236)) (q (w 0x1ce43b085150cca 0xe3637786850d9e 0xe34377820310dd 0x1b3c09384ca8867) (w 0x10cc1c686ef0ec2 0xbf409186a2871b 0x464047843a8867 0x14ac1c640e581ca))))) (q (q (q (q (w 0x1326296838c88ab 0x2c1a1c7c38f0a1d 0x20452a44cb816e 0xb844b0831703fa) (w 0xb6c3bf819704fa 0x149c29689e705be 0x206220838d036e 0x18bc04c873b1741)) (q (w 0x5ec10741978102 0x282c27f8507062e 0x1a8c18483010f0e 0x1ec4d780dd0c06) (w 0x1b3c08e88ad0232 0xb841c681e30e72 0x2c43e7874f1266 0x6c40d084550ef2))) (q (q (w 0x2641c68a5d032e 0x20639d80810c5e 0x1ce408e80230231 0x96c23688cc8047) (w 0xb6c0d887c31336 0x1e120cbc52705b2 0x282c15087071292 0xc0c1838315139e)) (q (w 0x49c342819705c2 0x241c688ad0cca 0x2c408c80d70016 0x1a120cbc4550102) (w 0xa4c15087070182 0x29241e8891484b7 0x1d3c1d18a230836 0x1e1c27f893309d6)))) (q (q (q (w 0x11b416f427d8ef2 0x2413e81a112e6 0x46406b811d0016 0x65c22a80810162) (w 0x9f61c685270efe 0x1b4430683eb075d 0x26ac12d890d1492 0x9f43c287ad12c2)) (q (w 0x149c296877f09fe 0x1de404081970f0e 0x1d8439c86cf08aa 0x1540424081871a) (w 0x59c4a341978362 0xb5c44f8a8d119a 0x1cec09a425b945a 0x1b8c466427d871a))) (q (q (w 0x96c0db827d04be 0x14c4516838d0ec6 0x2dc011827084b7 0x65c12d8707120e) (w 0x1fcc17382f50102 0x49c19586850d46 0x115418c820d0cca 0xb841c687610d9e)) (q (w 0x22cc12783148047 0xe3212dc60d123e 0x9f63bf825f8a4e 0x282a1d1c5270efd) (w 0x11062d7891309ae 0x9c438e82e111b5 0x1b941488ae5139e 0x49c3518685016e))))))) (q (q (q (q (q (q (w 0x2f74342446d824a 0x252c40683a689d7 0x48c351806f0d56 0x11f4236866509d6) (w 0x10bc342446d875a 0xc6441282910f0a 0x1a8c5e4878688fb 0x11fc4d9844d0f9a)) (q (w 0x11b43bc873b0ec6 0x942236c25f0efe 0x2dc372811d0522 0x83433281270d0a) (w 0x1b3c236841108fa 0x97c3bf87610e72 0x1e1c44a84fa84a3 0x1a1414883150046))) (q (q (w 0x65c220446d824e 0x10cc3c381230fe6 0xa2414887850d0a 0xc5c18c882508fa) (w 0xe342368665041a 0xe34295827d04a2 0x13f454c89d084a3 0xc5c29f828905c2)) (q (w 0x9f61d6873b0632 0x199451984250769 0x1cec3b1827d041a 0xc5213ec5310992) (w 0x1a1415080238046 0x1e144b08a55024e 0xe8c264853104fa 0xe5452a427d871a)))) (q (q (q (w 0x13243b884bb0542 0x116c51f44258a62 0x106c23f85af0f9a 0xa2421287850b1a) (w 0x9f439d87630046 0x1992011c38d0746 0x243410682a1072a 0x104401187850f5a)) (q (w 0x22ca13ec4c90efe 0xc4432088430af2 0x1e1c3b086cf04b6 0x100455f43958046) (w 0x14f438e84b90102 0xa6414e83950a8e 0x13fc12887070512 0x2062c980230f0e))) (q (q (w 0xc6444a832b0d45 0x9f421786850102 0x1e1c3bf84550ef2 0x27c2040c25f0046) (w 0x14ac3bc87ad09fe 0x1e1c1c683190512 0x97c3bf80810046 0x2f2435142518992)) (q (w 0x1e1c23f844d024a 0x83433280810046 0x1de412f877f04a2 0x2f2213ec38d0a56) (w 0x12f4351861908a6 0x28cc52483e310e2 0x1de412d827d075a 0x834105852b0cca))))) (q (q (q (q (w 0x20412f877f04a2 0x13243b880230f0e 0x1d843b1873b071a 0x1562011c6cf0e72) (w 0x173430a821d0792 0x144449d86350c6e 0x940e881870a6a 0x7cc0f68359009a)) (q (w 0x120c276838b14ce 0x14ac51d8258804b 0xeba040c68709fa 0x247c3ce85410aea) (w 0x19b417085c90d12 0x81425d867b0cea 0x8143d7829f062e 0x1044040852b04b2))) (q (q (w 0x2e6c00b841b0d0e 0x19fc33e86770832 0x123c5c486888103 0x1a1c33b867d0046) (w 0x105420c84110102 0x1a0a040c41b0cfe 0x20629480810a46 0x19ec33a866d11dd)) (q (w 0x1494341866f040a 0x494324421d8a5a 0x11443ca866b04a3 0x97e0408681034e) (w 0x28e213ec56b1165 0x93c2ba86190c1a 0x29242cf879d0762 0x19ec33a866d09fe)))) (q (q (q (w 0x19dc42c83850822 0x12ec04086810cfa 0x87433f841b0d0e 0x19240928a728657) (w 0x15a44bf88a90b0a 0x1f342cf879d1322 0x1064208832b0d12 0x204323867d0cee)) (q (w 0x106c34386830976 0xc5a195c21d0cfe 0x28b430c82e10c1a 0x22e4344834705da) (w 0x93c2b4856b0ada 0x19d4336859f0f3a 0x21641c284110cf6 0x1a0c25d867d0cee))) (q (q (w 0x8c241841b0d0e 0x1a0410e867f0656 0x69427442ed8102 0xd1c30c85dd0a06) (w 0x93c0bf856d1172 0xbb4339859f0f3a 0x12ec19580230906 0x19ec33a866d0d06)) (q (w 0x19dc42c83850822 0x19fc04086810cfa 0xbb620d8687043a 0x1b2417483e70b75) (w 0x166417885550436 0x242c344856b0aa6 0x19d433680230906 0x19fc1c286770cfa)))))) (q (q (q (q (q (w 0x69c569432b8d0e 0xbc414982e90452 0x19ec2ce85990312 0x2164176832b0a96) (w 0x104420c867d0cee 0x87404086810ce6 0x2b4a0c4c41b0d0e 0x15a4503867904be)) (q (w 0xcac32386890312 0x1a0410e82ed0ce6 0x19f433b88590102 0x626208841b0832) (w 0x159c20282831321 0x2c5c2ce82150512 0x19bc2b482e10822 0x145c293878d0b92))) (q (q (w 0x19cc19581890f9a 0x1a0442c84190822 0x1a1c10e80810c8e 0x19dc20a82ed0836) (w 0x10143d141898cfa 0x16744c88289111e 0x242c293878d0ad2 0x216420c84110f9a)) (q (w 0x1a1c10e80810c8e 0x19dc20a82ed0836 0x246a114c1890cfa 0x25645bc425f9506) (w 0x8c2418553078a 0x19bc2ce828904be 0x149c34386810cfe 0x97c4c8859c84bf)))) (q (q (q (w 0xbb410e84110d0e 0x106c11480810312 0x19bc4c888fc84bf 0x22a42b18527042a) (w 0x97c2b4856b0046 0xbb40c482290d12 0x1a1c040821d0c8e 0x5c52040818836)) (q (w 0x8c503856107a6 0x19dc33e85690ad6 0x62632386870102 0xf0418b82030c91) (w 0x2042dd844d08fe 0x19d43368514843b 0x19ac09286490cf6 0x149c337821d05fa))) (q (q (w 0x62629186890312 0x11fc52083d30985 0x234c1dd8544843b 0x62404086770cfa) (w 0x149c500866e8453 0x204440825f8162 0x8a411d898f002e 0x14940c480810cfa)) (q (w 0x8a622d80168313 0x19f40c48525043a 0xe62176c0810cee 0x148c340837504be) (w 0x290422d8679089a 0x62433b867d0102 0x19ac4e0867284bf 0x139c06e80eb09fa))))) (q (q (q (q (w 0x1a0424183750236 0xbb401186790a46 0xf04324806f0cfe 0x62412f846908fe) (w 0xf4443b42ed8102 0x19f403782ed05e3 0x19241d683390cee 0x97c234847f0782)) (q (w 0x62629280810312 0x97e0da84cf0fd5 0x2a7433582e11061 0x624341880b062a) (w 0x49406d866a85db 0x83432488bd0657 0xe360c48683062e 0x19ac2a08471117d))) (q (q (w 0xe341cac2e70622 0x12ec17682891322 0x62434180810d0e 0x1a0c040839485db) (w 0xcac41a43958312 0xe3410686710c92 0x16bc25c8395062e 0x62434180810512)) (q (w 0x19ac10682508657 0x624341880b0632 0x85c28a88b084a3 0x175433f81250c92) (w 0xb9c17284bb0cd6 0xa6c14f838d072a 0xa2419586871322 0x19ec33a866d04a2)))) (q (q (q (w 0x94601181890d06 0xa2441a838d0ce1 0x494335880b01b6 0x1a2417489e90c92) (w 0x8c0c4868304a2 0x12244aa42518ce6 0x1454324432b8b06 0xcac114847f1466)) (q (w 0x19f433d86750cda 0x19bc04082510cee 0x1a22114c1890a5a 0x19bc10282290a8e) (w 0x62434186730a5a 0x19fc17686728453 0xba452642ed8452 0x1a2451984c48657))) (q (q (w 0xe3648881b511a6 0x1a0c04086770cfa 0x8a412886730312 0x22cc3068b90872b) (w 0x231417489ab0762 0x12ec34485471492 0x19b41ca868705da 0x1a0c339867b0cea)) (q (w 0xe56114867f0312 0x81c03a84ad0595 0x1e9c17489ab12fa 0xbb43448b0f0a8e) (w 0x624341867b0d0e 0x1a04517867901d6 0x19dc0408251072a 0x19dc33e838d0ce6)))))))) (q (q (q (q (q (q (q (w 0x19cc0c486830102 0x2be2176c22904a2 0x36c082898507e2 0x1fb42a3891d0b76) (w 0x116c22e86890cd6 0x113411d801706a6 0x9442a5822905da 0x19ec33a866d0ce6)) (q (w 0x62434180810cfa 0x8a62958680820b 0x1a0c57382591086 0x8ee344844d0312) (w 0xbf4335845d002d 0x2fa2128c6890476 0x26bc21342ed8906 0x7c40aa815d027a))) (q (q (w 0x14ac337820500fe 0xcc33f82ed0d02 0x19e41a982510046 0xbdc335845d1362) (w 0x1a2411d82fd05f6 0x19f433d86750cda 0x11340c486830cee 0x464010842682ab)) (q (w 0x19ec33680231296 0x19dc3e68353089a 0x116c33c80dd0cfa 0x5c0aa84710cd6) (w 0x19e20aac15508b6 0x19dc33e894b05e2 0x130c1fb88c28477 0x1fc12c852d0a56)))) (q (q (q (w 0xef41db866b0476 0x19dc33e81251466 0x55423f83ad0312 0xc2441b423b8102) (w 0x192409483ad1256 0x4140aa823b08fe 0x41604081890d06 0x1454423822904b1)) (q (w 0x19ec33a866d041a 0x249444986788453 0x1e6412c852b0d02 0x49451983b70cd6) (w 0x19dc33e82290c92 0x41434481890d06 0x554040847f075a 0x27d40f282c68103))) (q (q (w 0x69c0ac41058442 0x5664ef802282ab 0x194a0c4caaf1459 0x2dc040422980de) (w 0xc6c18e8ae08477 0x2e8c017804284a3 0x1112017c40901aa 0x159c011404388b6)) (q (w 0xd4e2a58a1085e3 0x14ba1c6c45b0fa5 0x106c467439583c6 0xe8e19383310733) (w 0xec6175821b0591 0x8a1dbca630045 0x287c3a843bb8ac6 0x264c1b643c98ef6))))) (q (q (q (q (w 0x1074065436d940e 0xfc650d84070197 0x374200c1250d49 0xd141f883c50876) (w 0xdd41e48a1d11aa 0x37629587510ef6 0x199c09381251299 0xdb43a880dd0766)) (q (w 0x1b7429387810c9e 0xb6c43d89b905be 0xb845fd40dd8012 0xf2657f811c86db) (w 0x149c04187910f01 0x2602041c1fd03f6 0xf2405880830072 0x1c24170831703fa))) (q (q (w 0xb6c16f821506da 0xb7c06e87b710f6 0x20c49f40398e7e 0x2c01c897102de) (w 0x275c4ee408385b6 0x20c32180a30e7e 0x37629387808107 0x14ac3bd436d85da)) (q (w 0xdb63a8878906da 0xf2c2c8807b1295 0x29dc2ac84e7039a 0x14ac3bd848306ea) (w 0x1d441b683090d4a 0x11c0f182bd0e7a 0x1dcc011821505b6 0x226a041c0830072)))) (q (q (q (w 0x1e2406e8843031e 0x120c2ac83c50086 0xb84041852b0ef6 0x8c3b9821505b6) (w 0x229450e40398072 0x16442fd83490c2a 0x20e1ba84ed0356 0xeaa01cc03905bd)) (q (w 0x48c11d40dd86ea 0x6ae36e8022831f 0xc5a02cc0590045 0xc521b6c71b0f62) (w 0x2b1c33143c99496 0xfc653887768797 0x101e38d88b90e2d 0x90a1ecc3d90045))) (q (q (w 0x8d401142438a96 0x10262b08022846b 0x8a20ac5650045 0x157c01144198f6e) (w 0x9062a58240884b 0x8a1f0c54b07c1 0xf4c01144278afa 0xf5e1eb802287a7)) (q (w 0x8a1efc3df0045 0x157401143dd87ba 0x8e611c80228867 0x8a220c57f0045) (w 0x2114011423d847a 0x114e2a5887488a3 0x8a22ac88f0045 0x24040114469910e)))))) (q (q (q (q (q (w 0x11f6474802288db 0x8a244c8790045 0x120401144c58b06 0x13262a588328903) (w 0x8a267c54b12a5 0x255401144eb91da 0x2ae055802289f7 0x8a284c6b70045)) (q (w 0x1e2c011450b910a 0xda62a583688a1f 0x8a288c54b1311 0x152c247452f8d72) (w 0x14d64df8022891f 0x8a29cc9e50045 0x152c2fb454593c2 0x15764e380228a9f))) (q (q (w 0x8a2afc54b13cd 0x152c4c645618c0e 0x159650c80228ac7 0x8a2b3c9bb0045) (w 0x2a9401145798fce 0x15fe50380228afb 0x2a222c1c54b0b15 0x22a4011458b8a96)) (q (w 0x165e57880228b1b 0x2332246c54b0919 0x276401145b58a96 0x17de56280228b7f) (w 0x8a1b7c36f0045 0x152c4ce45fb95be 0x181e47080228c07 0x8a2f7c5ef0045)))) (q (q (q (w 0x152c47845858b0a 0x8c611880228c2b 0x2432311c54b1331 0x152c5bf46258a96) (w 0x18be2a58a588c53 0x2c8231acb9b0045 0x244401146378a96 0x118e2a584628ccb)) (q (w 0x2482018c54b0061 0x152c1f9466b8a96 0x19be5d8802287e7 0x8a33bcaa30045) (w 0x5cc0114017802e 0x1a163d2802282e7 0x8a02ec05d0045 0x152c4b8419d833a))) (q (q (w 0x1a4e4f680228d1b 0x214a34bcbd30045 0x21ec01146a38a96 0x1ae62a58a468d6f) (w 0x8a35fc95f0045 0x152c4cd447588ea 0x1b462a58a908d9f 0x147236ec6e90045)) (q (w 0x152c55f451d8a96 0x1ba63ef80228dc7 0x8a0c6c18d0045 0x152c4b946518ca2) (w 0x1c1e4ca80228ddf 0x8a130c54b04c1 0x152c0424037806e 0x1c764ff8022810b))))) (q (q (q (q (w 0x8a39cca2f0045 0x3d4011473b93f6 0x1d3e4fc802281eb 0x8a255c4ab0045) (w 0x152c41742a7854e 0x1d8e4bd80228ec3 0x8a0dac1b50045 0x220401143ff87fe)) (q (w 0x75e0eb80228ee3 0x8a3bcc54b11d5 0x152c0cb41118222 0xce2a58032832f) (w 0x8a10ec21d0045 0x152c0c4402384be 0x97e3d8871a8313 0x67a1e1c3c307c1))) (q (q (w 0x16cc16d403d807a 0x15ac2cd454b8ace 0x1dfe24184e88acf 0x1e164998ad109d1) (w 0x1c5a3c3c9330e05 0x299a3c5c719149e 0x1ca429e478d8976 0x5141fa47298a7e)) (q (w 0x1c5c5b486f487eb 0xa4456047918e32 0x2d423c9c6830e0a 0x10744c847998442) (w 0x1e8e38484111122 0x1c2c20e8991104d 0x11ec20887090f46 0x20e429f447b8836)))) (q (q (q (w 0x1b6c4c882b88f47 0x1e9609286530a56 0xe7a3d6c37b0d09 0x1bfc42c83d9065e) (w 0x1b6a197c47b0df2 0xecc38285270a2a 0x1ab437e87a515b2 0x1bec09286530dee)) (q (w 0x494329806f065e 0x97427f88c0865f 0xc5c17d852b0e06 0xc6414e82990db6) (w 0x194c28a820d13d2 0x1c2c09181250ce2 0x1c1437b86ad0dfa 0x8343d18316853b))) (q (q (w 0x49423f8653075a 0x11ec382829d08e2 0x20441b986fa853b 0xe9c1d480d7068e) (w 0x47405a80b30d56 0x29041d6822907c6 0x1ab437e847108fe 0x49432986f90dfe)) (q (w 0x237423f43478ce2 0x2b621d4c65306e7 0x20a1f1c06f0a56 0x9740d984e70a0e) (w 0x3a41e389c30e06 0x39421c84350dea 0x1c0437b86fd11ee 0xdd454f40838db6))))))) (q (q (q (q (q (q (w 0x145436d83e30106 0x194c37b86ad0dfa 0x117408581130df6 0xd1c38583a9089a) (w 0x494380847b0246 0xcc1b94083853a 0x1be437f81250ca6 0x5a019c08308f6)) (q (w 0x13ac10e408388ba 0x1bfc20d80831482 0xcc041410b8df2 0x14b415c86da8227) (w 0x44c37c86ff043a 0x194c019832f1322 0xcc0858123024a 0x1ab437e85148217))) (q (q (w 0xde2089c6530dee 0x42c382820d0246 0x2f2a14ec1250ca6 0xa7420d831910ce) (w 0x194c0858705041a 0x19dc222410b824a 0x2a0451383d90b7e 0x20d214ec45b04ca)) (q (w 0xc94387844901ae 0xf144e54325864e 0x88441a855701ae 0x134c29382590f22) (w 0x15a40a582650972 0x1aa42928523064a 0x2a0428c85c905c2 0x201a197c29d08b6)))) (q (q (q (w 0xd1e1108317162e 0x9641a38b310ca9 0xcbc2a483b90a4e 0x7642c38523064a) (w 0x172454086a905c2 0xa7428c814b08b6 0xc9612a831483b3 0xa740ec88170b05)) (q (w 0xcbc06d8b26865f 0xc2c1708265106a 0xc9414e81d90b06 0x160c18382e104ca) (w 0xd4a0ecc29d03b2 0x172a14ec149060e 0xc2c5924325938a 0x248c1f4430b8a32))) (q (q (w 0x17a42ee863d0c66 0xd52197c28b051e 0x149c12c8a7703ce 0xc5417085c9089a) (w 0x1c64388832f0632 0x14c4389870d0d62 0x76428c81c50b62 0xd561008b1a868f)) (q (w 0x9640ad89d502b6 0x71429883190a4e 0xcbc13389d486e7 0x1554098821906e6) (w 0xd1c18385c50ad2 0x14640e285b10a62 0x168443189cc868f 0x6840f6880709a6))))) (q (q (q (q (w 0x161c12c815b010a 0x76c18385c50a4e 0x146413283470906 0x2160ec85230b26) (w 0x160c14e8255102d 0x22743a4429d8a32 0x1a7418385c9089a 0x148c04287170eda)) (q (w 0xc2c28c8265053a 0xb9c41a408583b2 0xcba14eca950d3a 0x4bc3a285230a36) (w 0x20d4163829301c2 0x16c429882e71016 0x21414e8221038a 0x1a7a070c1d90616))) (q (q (w 0x148c47143078906 0xd1e28c85c50ad2 0x148c1498307065d 0x1a641a382e1062a) (w 0x88414e80e10d16 0x7142d88531010a 0x21629281d90616 0x2cea070c4750e39)) (q (w 0x99440c81270a2a 0x1b4c39e8765062a 0x3842938259167a 0x76400b40e1810a) (w 0x38417085c9010a 0x2bec13740858a32 0x26c2fd40e184e2 0x76629c81590cee)))) (q (q (q (w 0xe7c37f86f910b1 0x2f0c50a429d87b2 0xe7c14e845b08da 0x1be41b78469088a) (w 0x7640ac823d07b2 0xe7a14ec6ff0c8e 0x11b422c86e710d2 0x5641ec841b10b2)) (q (w 0x241414e43078a6a 0x21742be86930d5e 0xf6437c85fb073e 0x1bfc0ec8159047a) (w 0x1584183857c847b 0x76437c829d81f6 0x116c236430b8dfe 0xc2c1ec8509047a))) (q (q (w 0x8f414e8444847b 0xf6437f86f903b2 0xd3c31a8646847b 0x1bfc37c840f069a) (w 0x35c49e823d07b2 0xd4214ec3d9088a 0x103c3b883630962 0x17c14e86af0132)) (q (w 0x8f41ec8685088a 0x1be437f83fa853b 0x2284347430b853a 0x1abc48280f50dea) (w 0x1dc4058857d0132 0x1bd21a3c3d90616 0x280436d83ff1142 0x11441bf810b0d1e)))))) (q (q (q (q (q (w 0x2c42be86f9068e 0x21921a3c30b0ee2 0x143c11e86470696 0x1be414e86ff0616) (w 0x2c45ab423d868e 0xc2e13e86d8853b 0xd1e09188950d35 0x1daa1a5c45b0fa9)) (q (w 0xb8417482e7064a 0xc9624e849f0676 0x17143ea84710619 0x12740a5849f029a) (w 0x1d7c144882c861b 0x148c29482590c5e 0xd360a681470a56 0x6a189c2890625))) (q (q (w 0x7f410185490782 0x126c0a58147029a 0xd8e102875f093a 0xeea1b7c3ad0a75) (w 0x12641648373842a 0x4221cfc0eb093e 0x137429381fd0626 0xcec355801b0782)) (q (w 0x52c0a68147093a 0xc34185875a8037 0x51c38a8325069a 0x6c3af814b029a) (w 0x1d9c1cf82c9042a 0x6e38a80eb064a 0x1d1a084c27d0eb5 0xa1200dcbb70036)))) (q (q (q (w 0x103c20e8a790576 0xaee0a3814d0816 0x32436081bb0b6d 0x26941f082bb0162) (w 0xcfc19d852b04b2 0x16345db872b0682 0xaee24c849f0036 0x10742cf82a10cf9)) (q (w 0x22e41a284cf0822 0x12ec15d875b0906 0x16345db87670682 0x2b6c24c849f0036) (w 0xaee0a681470296 0xb2185c36315a5 0xa24150867d083a 0xaec3af830b0632))) (q (q (w 0x6e5db87670036 0x14a41a28a6b0eb5 0x1fc0f88151096e 0x9641b1849b0932) (w 0x6e3a3801b0a5a 0x2132016c52d1665 0x51c0a682891002 0x10bc57742bb8296)) (q (w 0xb406e42b38566 0x209206ec7470eae 0xacc3b386ff0616 0x374294875a861b) (w 0xaec1a38bd881bb 0xdcc13843138036 0xaec24f84990626 0x372189c01b0dfe))))) (q (q (q (q (w 0x2a742678757068a 0xc4c448858b0822 0x51c15d83410db2 0xacc3b3814b029a) (w 0x37600d830d0ebe 0x6c15d88170fb9 0xc9418a401b81ba 0x2edc3b382930e2a)) (q (w 0x29f41ed824281bb 0xa84226867d088a 0x1d9c18a88210512 0x126424f857f176e) (w 0xd2c36c8715064a 0x5340a581470036 0xc5406b8a4a8487 0x90e38a83250486))) (q (q (w 0x9643af852b0211 0x1d9c18b83630616 0x15fc1a586d9176e 0x53424c801b093e) (w 0x155a084c14b028e 0x291416c83c5042a 0xbf434d845d01ee 0x1b642c5810905c2)) (q (w 0x5340a382430696 0x127c2bf8bb70296 0x2a9a084c4990036 0x14ac4bc845d0706) (w 0xb8417e82590d36 0xcfc412831506c6 0x2edc36c82bb0ece 0x42437f80dd0696)))) (q (q (q (w 0x52c0a3814d0036 0x37622e8a448037 0x1f4a084c0c90ec1 0x1c6a0a3c7d108ba) (w 0x524120414b8f5e 0x5363778809037e 0x5a121c2890501 0x13543e242b387c2)) (q (w 0xbf600d83428577 0x1082185c01b0f99 0x6c3ec430d8036 0xc9600d84788627) (w 0x21ca19dc01b10b1 0x6c468433f8036 0xd0e00d885c8683 0x10aa006c01b0019))) (q (q (w 0x6c23243478036 0xd3600d848e8697 0x20aa1b1c01b0da9 0x6c42d43738036) (w 0xea600d8a32873f 0x2a321dcc01b1481 0x6c01a43c78036 0xf8e00d8ab8806b)) (q (w 0x2cda210c01b0bf5 0x6c565442b8036 0x112600d8634886b 0x2fd2232c01b0cdd) (w 0x6c0ce44698036 0x11e600d8692833b 0xaba247c01b10c9 0x6c2f042af8036))))))))) (q (q (q (q (q (q (q (q (w 0x61600d81848933 0x4a24dc01b12b9 0x6c25940138036 0x127e00d873a893b) (w 0x12aa258c01b1429 0x6c01144ab8036 0x87600d821c8047 0xc1a0ecc01b03b1)) (q (w 0x6c1fd43078036 0xc5c1f68af88037 0xfee4598843062a 0x52415480350f55) (w 0x137613583188967 0x11ae18f831d08d5 0xc6c29388230dbd 0x13ae292872d0642))) (q (q (w 0x1802128c2510dbd 0x128c1d285330a56 0x944190831d0636 0x14b427587350e5a) (w 0x14b412843a584a2 0xc8418d88b889d7 0x1802287c5270e6a 0x1d0422d847d09fa)) (q (w 0x1cc4190831d1136 0x149c39a850f0e7a 0x94429584eb0e5a 0xd1e22f834688fb) (w 0x231a22fc46b0e19 0x11f400b831d0636 0xc741b5818c88d7 0x1c8c1d286f7063e)))) (q (q (q (w 0xb843e5431d88fa 0x31406486510cea 0x1cf41d286f7063a 0x11f4391845f08d6) (w 0xc7c1908558863b 0xb9418a436b863a 0x17cc2fc85e5044e 0x1e3c0c081610b2a)) (q (w 0xdac2a9824b0952 0x1ad439383210636 0xe9418f80050006 0x1cb418e825103c6) (w 0x169a001c4eb0e7a 0x15a43c784b90836 0xc84275872d0aa6 0xe001831d063e))) (q (q (w 0x1625989490869 0x2b608a81230159 0x45603a80e90235 0x172a0c0c3a911a5) (w 0x32125c3fd08e6 0x1aac32f400d9292 0xc6e0b8871a84a3 0x1bcc1ed80c7073d)) (q (w 0xf4419a8444863b 0xc861f78240863f 0x247219ac3a908fd 0xa3c18c436b8522) (w 0x80449d43a58416 0xcea1fec1d1040a 0x117e1ec8739109e 0x1c143c08a0d0e35))))) (q (q (q (q (w 0x1bf430d446b8f06 0x1fc0f8812d09ba 0x2f2a239c0031402 0x209438084bb024e) (w 0x264410281f115ba 0x49c4c8447d8f5e 0x11f40388b3b09d7 0x1dc2e6447d8f5e)) (q (w 0x20ea03bc00300fa 0x1dc0f981a1057e 0x8540468249135a 0x27f4139826f104a) (w 0x1b2c38280570f02 0x2a2c170847d0eba 0x1f6092866280ef 0x12fc25183570b31))) (q (q (w 0x36259800c88fb 0x96225fc0610991 0x5cc264c52d0ab6 0x1094404450f8186) (w 0x10ec25c80d7096e 0x1e0434182970b3e 0x1c14004841b083a 0xf144b7841102e6)) (q (w 0xdd41a7850f081e 0x14b429487770e9a 0x9bc06b88c88a33 0x1e0434182970876) (w 0xdd4382841b083a 0x14b428c81510eee 0xf144b781730012 0x1d341a7850f081e)))) (q (q (q (w 0x3ec31d40098a52 0x14ac599417381f2 0x97c18a42978236 0x14660f38b528a1f) (w 0x1a8438d836d0596 0xa24405451b84be 0x1c6c04f80990506 0x27e07886a101f2)) (q (w 0x71c0c18b6716a5 0xb2c287836d0436 0x1d7436581190592 0xc12f86a10e36) (w 0xa5450b878086db 0x17342ea815713ea 0x4645a980bb0096 0xbbc17586e50d06))) (q (q (w 0x21c11082c9059a 0x26406b875d0d96 0x1a8407c871b0142 0x27c382876f01e2) (w 0x26402c409f8006 0x2d4a04cc09f00b3 0x1a8407c871b005a 0x288a016c09901e2)) (q (w 0x4421080b10bc6 0x212204cc3df005a 0x2c008801913ae 0x2e3a04fc0a3005a) (w 0x28241b640f180ee 0x204c58f81ec859b 0x68408641ed8006 0xb41cf831d05be)))))) (q (q (q (q (q (w 0x43650080b103c6 0x43412c89a11445 0x27c1ed802d0022 0xbae2418776821b) (w 0x2e9c55b8bf10f05 0x27c0168087059a 0x43438d809907b6 0x1a0c05b879285df)) (q (w 0x2a4166431d8e0a 0x21c177831d014a 0x264086871b005a 0x273a016c3db013e) (w 0x24f4141409985c2 0x29626589ce813f 0x1c6c13d82e90791 0x145403e40a9805a))) (q (q (w 0x964001875d0d96 0x2ea203ec0a902e2 0x4400c800b01de 0x96459c811a8153) (w 0x436016827b0a5a 0x442de88df16f1 0xb9410485d485df 0x26d418a83190b9a)) (q (w 0xbbc01080670512 0x21c08687970f4e 0xb43a6875d0d96 0x1f43c180a90e36) (w 0x49400186630d06 0x2643f4407d8246 0x46204cc29104e2 0x3bc04c40a984f6)))) (q (q (q (w 0x48c11d86830152 0x1f6016807d0e0a 0x8ea04cc02d150e 0x26604c80a9824e) (w 0x1d3404c88af0cc5 0x266016807d0d42 0xb45a182970089 0x260c3c040ef80fa)) (q (w 0x64208841b08d2 0x1d32077c68301de 0xb403e8b43112e 0x442de840b078a) (w 0xcd4086c0990e0a 0x6409380ef0a9a 0x4a2077c0990e0a 0x240a03ec0ef00fa))) (q (q (w 0x4341a2847f075a 0x198c03e841d1302 0x26438285bd01de 0x2fc20540118022) (w 0x266001880e80fb 0x1762003c003000d 0xc2ed40ef8006 0xbbe0018618821b)) (q (w 0x174218ec0030b99 0xc4d743358006 0xe7e00189a886db 0x27ba1efc0030b21) (w 0xc36444698006 0x14d60018ae28a67 0x2c0a29cc00315d5 0xc57e454d8006))))) (q (q (q (q (w 0x13be00184ee8ab7 0x186a076c00301d9 0xc4ba45618006 0x161e001860e8b07) (w 0x1f8200fc003003d 0xc1d7458b8006 0x14560018514875f 0x21821aec00306b9)) (q (w 0xc10b45918006 0x960018024842f 0x9ca001c00302a9 0x556382825900ae) (w 0xc6412481cf0735 0x56c0ab88ad139e 0x1b2c3ae827304e2 0x2dc38282910ede))) (q (q (w 0x5ac53c41578e0a 0x2564143840d10da 0x55c0b8823904b2 0xc54144865c82af) (w 0x96431d805d05c2 0x5c411c852f130e 0x5ce0b9842082d7 0xd3c2248647060d)) (q (w 0x152a183c855081e 0x96435b89d302f2 0x18ec50085f700b6 0x1114021801b0afa) (w 0x37401687370896 0x16e05888b707b2 0x16c0b983070ee1 0x1b1202dc73707b2)))) (q (q (q (w 0x16341dd8705042a 0x1044323859d0ad2 0x2d0c14b41738542 0x15d417d853282f3) (w 0x167c2ce83150aee 0x14a43b788270f06 0xcec1c284110d96 0x106c3c082a10e6e)) (q (w 0x1e02183c41d0d06 0x2dc382417382e6 0xc54170801f00ba 0x18ec02386cb0eba) (w 0x4402d81730012 0x106c3c082a10822 0x5e200fc41d0d06 0xcec00f830708de))) (q (q (w 0x55c00fc05b0e6e 0x11c0b584c8808f 0x112023c01f0d06 0x16c39b80230246) (w 0x14b4093883e808b 0x55e3c08705104a 0x1ed425a8443076d 0x8e4118828700ba)) (q (w 0x14a4022815704ca 0x11c00f840d0942 0x11fa022c0110c76 0x5c02283510f7e) (w 0x11600f840d00b6 0x49c1d688bb0cc5 0x22fc50e405d91a6 0x5c02e80f10eee))))))) (q (q (q (q (q (q (w 0x11c0228009006e 0x10341a2805b0e9a 0x1e6c18a4009803e 0x7e13882150232) (w 0x1c1400480b113fa 0x24058801e806f 0x16c00b805c803f 0x1141488682808b)) (q (w 0x106c01b8705003e 0x2405886ed006e 0x7e00d80d08013 0x127201bc3a30309) (w 0xb0c18b4045871a 0xb2a02dc11b008f 0x83459d405d81b6 0x1dea068c317062a))) (q (q (w 0x1df43818719141a 0x55e111827481e3 0x1b5c3b485830ef9 0x5ce1ec844482d7) (w 0x1fe20bcc74f03b1 0xf7a0c2ca8f0b82 0xdd453b84e7039a 0x191c2128898839b)) (q (w 0xbec14f85d48463 0xa1e4d583170632 0x1752161ca090a35 0x9a408c42cb8a9a) (w 0x12c25643078592 0xe1627f8932869f 0x109629685290385 0x2eec26f819b0f55)))) (q (q (q (w 0xc8c19884b70a4a 0x66c0a881f28337 0x4ec296825900fe 0x112e5c1883c8337) (w 0x10940d081430335 0x14a40df419b826e 0x6fa0cdc52d0336 0x11be0a485290a5a)) (q (w 0x50c0ba84df096d 0x14a42968525037e 0x4dc19183310276 0x113421c449d8336) (w 0xdd40ea80d70b92 0x298429681bf1012 0x1afc12085290c8a 0x4ec35e849d0a4a))) (q (q (w 0x66c09b8333064e 0x4dc1c6846f084a 0x1f940658bba8873 0x47c05486568197) (w 0x53452480d70766 0x1f2432282590d5e 0x288c49986bc823f 0x12e408f82f105aa)) (q (w 0x50c27f8175096e 0x149432281bf0c76 0x10e43e485290a5a 0x4ec0d084250336) (w 0x47e09b8323064e 0x56c13a80b10fc9 0x19141c2863a829b 0x53412c852b0a4e))))) (q (q (q (q (w 0x166a0bac83d0d7a 0x149c31d84bb1052 0x1afc39f84090ad2 0x85416a81750e86) (w 0x189c37486af05e2 0x4ec19381a1023e 0x53412c4175826e 0xbc4357821502ea)) (q (w 0x4dc193813b0dd2 0x1dfa0bac11f0c4e 0x84c31d4025804a 0x112c392419b8a46) (w 0x191424184ed06ea 0x5d412c86270336 0x66e0d08137023e 0x1d0c1ba838d0e49))) (q (q (w 0x18ec24183bf09da 0x66c29585270c8a 0x189c09b81a102ea 0x116c3924175823e) (w 0x13b43a183750b92 0x189c0d08483077e 0x298431d8645023e 0x75409b83330a4e)) (q (w 0x66e0ba852b0382 0xb1c2e482e71389 0x85419881df0e86 0x7540cd832705e2) (w 0x14ac29381c114c2 0x4dc199813b0342 0x1af20cdc1750d66 0x17241c689c51346)))) (q (q (q (w 0xbc410a81df0e86 0x1acc19383310276 0x24d414487ae837f 0x1abc110814c8383) (w 0x18ec0bb81bf0382 0x13c40a4814303aa 0x9640e181bd0a46 0x6840ba86b30336)) (q (w 0x47e08f8627026e 0x11da09bc1471079 0x47a0a1c7d308ce 0x51e1798a250032) (w 0xa640a6c2490629 0x94c18a4175844e 0xeaa0cdc57b0532 0x2f20dec07b0692))) (q (q (w 0x1e5c03d80bd866a 0x1a820dfc1150f4e 0x1eb20e0c6a706b6 0x4e41db41c38696) (w 0x191c23641d58276 0x1f9442a82fc84a7 0x2260448788858f 0x6d2179c0a107c1)) (q (w 0x7ec12c43338846 0x24a45ac83aa866b 0x90612082dc8697 0x52a0a0c14103a9) (w 0xd6e14889cf0996 0xe7a1c2c2050ac1 0xce423c439f80f6 0x13b21d5c3430956)))))) (q (q (q (q (q (w 0x962028c04f00a2 0x14408d41b18362 0xb6016863a876f 0xc6a204c31d0c59) (w 0x158218dc74d0796 0x1fc1c243cb9082 0x10e609187bc884b 0x112e097812d03e5)) (q (w 0x3821fdc2e907f5 0x434315446f9612 0x49c32a4477890e 0x1c2405488d4890f) (w 0x49c4c8880a893b 0x19ca255c2290d1e 0x12d628a84ad890e 0x19c034824909dd))) (q (q (w 0xc5408e811904e2 0x12de2968a2880d3 0x2e2a264c8a31715 0x13242688117070a) (w 0x149438986b10e36 0x49427a44b7896e 0x2942265c1270476 0x11c42e484fd1536)) (q (w 0xb8417487bd0ea6 0x1d3438884f90992 0x199a25bc525096e 0x201411d44018802) (w 0x43431083ce8993 0x134607283e7079f 0x137e24984950a79 0x17f2278c07f00b5)))) (q (q (q (w 0x11ba0d6c1ad01de 0x13d617282e30416 0x82c03a807b0b0d 0x13e62c5811d040e) (w 0x34606884eb0629 0x13ae347870505ce 0x2072076c22301d9 0x1c7c38486a50442)) (q (w 0x13d627a8b3c8a37 0x14e429a85f502c9 0x16e02d831700f2 0xa6c02d8b6503d9) (w 0x202a02dc1a7053e 0x14be06d82e7060e 0x4e609c813b02b1 0x228c05880d70841))) (q (q (w 0x10dc365453d9402 0x50c2cb4575825a 0x4741cf81188aef 0x15ee03f8ad2873f) (w 0x1d9436984250f01 0x1ac4212871a8b1b 0x1fbc20645958e26 0x116c23f8597875a)) (q (w 0x209c15080808b33 0x2c42cc8411083a 0x9642c6845b1402 0x166625b85250a5a) (w 0x247402d80271025 0x8140f0875d0eee 0x46c023844b01c6 0x16542cc8a0100fe))))) (q (q (q (q (w 0x149429682590b1a 0x11e29482650942 0x115c22c801b08f1 0x49c297822880b7) (w 0x9544c88b2716a6 0x3b20f0c047062a 0x9c408e81190d62 0x8ec076c1011582)) (q (w 0x40601981231322 0x104423f88d70935 0x95454d88270caa 0x13f412f80470a36) (w 0x14940f082e10b92 0x12dc22d838d0a52 0x13e4054864a88f3 0x13ac54d868b0d32))) (q (q (w 0x172427e847905ce 0x14940f082e104be 0x40425b845b008e 0x2a602384b70862) (w 0x40659e827d0e15 0x3b20f0c7ed0a36 0xcc0448293031e 0x2a423580f103c2)) (q (w 0x14a425b84310a4a 0x41154033808e 0x17b430280e102c6 0x26ac17d820b0baa) (w 0x1c844128b3d120e 0x1c7c37a82550a7a 0x12dc25087130d62 0x11c292846b0066)))) (q (q (q (w 0x2342c140018b32 0x228437e86ad048e 0x60c06d852f103a 0x1fb418a8317164e) (w 0x8ec20e87708153 0xa4c5a680e18162 0x4054810b0112 0x14942cc846b01e2)) (q (w 0x11c29484b70066 0xce173805c8003 0x35c06d8bad088d 0x13f41d7853a808f) (w 0xa4c31f84f480bb 0x1b0c3808221104a 0x13a2044c76f0eaa 0x7b2076c1a50a0e))) (q (q (w 0x39c071821b08d2 0x96440d8803162e 0x58e3bd86d30eca 0xafc2748a3509d9) (w 0x177431c864107d2 0x1d420f0c2e305ca 0x160c06b80eb0086 0x15541e282250436)) (q (w 0x7b636987650aa6 0x6960d281d109d1 0xc5c0d2852702c5 0x1b4c3b2817f03c2) (w 0x1dcc3bd84830a62 0x299a115c71f0a46 0xc640f0818702fa 0x1dec1158483062a)))))))) (q (q (q (q (q (q (w 0x1b4c3b285310a46 0x78638f80010ee6 0x14fc1d6833b08fd 0x11c42e484fd0a26) (w 0xb8417383110d4a 0x2e3a115c71f0e7e 0x1002115c22b15ce 0x1c7c115810f1016)) (q (w 0x8402680ee8457 0xafc08c811b09da 0x19041f482250582 0xb8c17285dd027a) (w 0xdc40238750809b 0xfb42c182c517b6 0xfa40cd82250aa2 0x183409386410d0e))) (q (q (w 0x7b4106824f0cce 0x1d940bf804d062e 0x11e24187890da6 0xc5418c820b0099) (w 0x8ac3bd8483008e 0x1c7c3c481e10f02 0x43b286d30ee6 0x3bc033811a808f)) (q (w 0x85c05a80b306ba 0x13609e85d50736 0x2422059c2091211 0xc64059804d0a2a) (w 0xb9409186890542 0x1c8429887ed05c6 0x2b02059c6d70ed2 0xc341dc40b58476)))) (q (q (q (w 0x35c231845b11ca 0x48c03786ab13e6 0x116c0228a5e8337 0x1fc4f9804588c6) (w 0x96428a8655024a 0x78635887130a4e 0x7b632a851515a5 0x192a0f0c52303c1)) (q (w 0x48c34a81270336 0xb9c17082a10102 0x120c0d385a48337 0x1a743458699042f) (w 0x196c10b422b8d3e 0x494330865f0c9a 0x96410182010456 0xb940cd83190a4e))) (q (q (w 0x14c402382e705c6 0x66e0f080010a46 0x7fc11585190065 0xc5c298852704b2) (w 0x85e18a829f0536 0x149c12c8203082d 0xc5c1508217024a 0x40f0819b062a)) (q (w 0x5aa0cdc523008e 0x1a9c06d881d044a 0xa8414f86890246 0x1c8405983150536) (w 0x2ce02385230336 0x28e42a081d3071d 0x12ec14d829f0622 0x177402e85c482d7))))) (q (q (q (q (w 0x82c2b4856f0ada 0x5ac18c8b6d040e 0x12ec358871305c2 0x1c5c02380b30e36) (w 0x121a02ec4e10002 0xc5c4f5819b841a 0x145455941d3862a 0x49c51c86550a06)) (q (w 0xa4c14d829f0622 0x74c358871313d6 0x1c44265816083c3 0x19542f288890be6) (w 0x81c10585690ade 0x52c18c8b6d021e 0x1e34203802b03c2 0xb8402e871903b6))) (q (q (w 0x1ac438b871b03a6 0x405980470e26 0x19b40b5867e80bb 0x52e15086830cf6) (w 0x97c345869902d5 0x13840a586130246 0x786092865e8297 0x85e3b7869d021e)) (q (w 0x8ae12f87af171d 0x1a0c26088410099 0x166c09286cb0eba 0x11c42e38569153a) (w 0xb9c17082170456 0x85e18c82e505c6 0x48c12f810f07f1 0xb9c0a582170457)))) (q (q (q (w 0xcc1a78b528297 0x93e27e836e842f 0x192410b81250139 0x19ec1068205040e) (w 0xa7c150829b0d06 0x1a8410683f8813b 0x8411281ac857f 0x4bc0f381c70096)) (q (w 0xcc4508b53103a 0x6b409182be835b 0x52c18a8317013a 0x4059804709c2) (w 0x14540b0409d80ba 0x22e4015864b0be6 0x120c3c681270bca 0x1fc434f868b0d32))) (q (q (w 0xa7c040829304be 0xa8404081230542 0x52e17282e305ce 0x128c162c02b14dd) (w 0x82c3c684830bca 0x1a2c34c84bb0f5e 0x97e12f87f10d3e 0x210433182090099)) (q (w 0x1b2c3ae8683024a 0x11fc12785ca8413 0x2a3c54e84110ad2 0x82408781e10976) (w 0xb8405a825f08e2 0xc6417282e305ce 0xb9c0a5822b0296 0x179416288b8816b)))))) (q (q (q (q (w 0x120c3c681a5040a 0x1a0c33d866d0cfe 0x1e343aa414b8d02 0x7ec166858302a2) (w 0x684032822504b2 0x20740d68803025e 0xafc06d803316a6 0x7f418a829f0536)) (q (w 0xa7c0a58123062e 0xc5c59e829b0542 0x17404e80b5062a 0x17600080b3008e) (w 0x1fb40b5810f1211 0x1e0c36b87690eea 0x4840e0409d89c2 0x8340d686890cd2))) (q (q (w 0x27418a83170542 0x1c84000804709c2 0x276059805d0f06 0x17cc2ad88a302c1) (w 0xa4c14f85e50baa 0xb8c01586d70ed2 0x14ea05ac72105ca 0xbba0a5c1b30a02)) (q (w 0x2a7430683eb06ae 0xb8c05a83190c4a 0x1e3436b87690e42 0x1dd43be84831172) (w 0x81c55940b58f06 0x2cf4573829b053e 0x52c05a8315062e 0x120c3c688b90056)))) (q (q (q (w 0x1e0c536809d0efa 0x1743ba87690dae 0xae05980470002 0x11e0c182990099) (w 0x99406d83b10549 0x1a1c09180a90d4a 0x6940b181e3008e 0x151c24183150306)) (q (w 0x1dcc38f877b05d2 0x16c400087650da6 0x11e29185310056 0x18242dc85070bd1) (w 0xa7c09182270fda 0x1c4c2d889eb0526 0xe24067404d8d62 0xbec1f285330a0a))) (q (q (w 0x13418a88910b36 0x154c4d58555012a 0x1ac438b871903b6 0x12e447d404d8ad6) (w 0x2f202ec54908fe 0x1a2c32580e700d6 0x2d4c08d808b0dc2 0xeb4000857b023a)) (q (w 0x20402e81230782 0xa8422685b909fa 0xc5441081fd0526 0x134174856b0a8e) (w 0xac0008523008e 0x6b409281c0808f 0x27a433385b109c2 0x1363c0871f0a8e))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16644890810),(1,309517352276634317415055220770),(2,9187320822454533054599),(3,1805962143481282566),(4,131953945624688),(6,1121499123834781831),(8,16107331696),(9,98967590600871),(11,14832844914),(13,121510733488322),(15,1139539913039618242),(17,9335174024612338483314),(18,20605366676720917908702815054700265506),(21,136351925108851),(22,1080984316354281584),(23,534853572365972554773314044048),(24,119856365101171),(25,3959767069),(26,6899911046515666509959),(27,136904634400968),(28,74961887160650264221007992),(30,70124486732194071538966663),(31,62871559003791606865297543),(33,139102919475354),(34,9335169526511477416051),(35,136355616604275),(38,74962256311710564819599475),(40,58830448975883),(42,139100771770541),(43,8855473083357954695207),(44,126454240272498),(45,1040453024655884402),(48,15906463915),(52,4206118888374182002705),(59,1117024664419745839),(62,118761349914771),(64,1245208),(65,14832345202),(66,139104395567159),(68,72544035498873317229379643),(75,116560246309013),(76,264949393471234821048244518918),(79,101167352135706),(82,32439351566361),(83,10183021592041931055122),(85,1139527814250438770),(86,606657117106701645274896547980),(94,16321753051493542756696070),(101,107214598717574),(103,563016481593196636),(104,136351656583228),(110,120410617634973),(111,56628540203050),(112,120404174102551),(114,6107512851),(118,563008783870550061),(119,1823976541990764550),(120,9298276034512546087018),(121,138550948626488),(122,1058466319492538482),(126,8117553796211801292946),(128,76169041795563252697882684),(130,34758831188952601950822447),(132,837770147750010995),(133,12215099446),(134,1841990940500246534),(135,7583760401),(136,9298276030116109803634),(137,100065222246447),(138,745483),(143,94018043199622),(149,80273610948643),(154,58639802162356030840946826),(155,14698438842),(156,8080547682886104432754),(157,124804368777350),(158,14905419600110310195234),(159,9298280541962477576307),(160,76171477094560799264915570),(161,139102919352506),(163,6752310067930112245898),(166,3758530611),(167,107214464712872),(170,72544035498902454085812246),(171,517944196267687955),(172,124259512238194),(178,10847144912192706764806),(184,1080966727188471920),(185,120960977158258),(186,11289668611578869784594),(187,1035923583082487942),(188,1017933924523991154),(191,56631425966121),(192,1121517267722977425),(194,5534568219797096955942),(196,626472622134709627167687671923),(197,100617193595030),(198,842273745968218226),(199,10536542231),(200,1080992019110232231),(203,1139513521807401075),(205,837753650914213937),(206,6936818041063652671602),(213,842266599142613106),(214,517972235223703581),(215,10994736881380184383498),(216,102815948431406),(218,1139547609688113266),(222,6912819207),(223,3357573163482249101330),(224,9298276037809067155484),(225,71032472499611636591730802),(230,264948790447220592726694248454),(233,1116994969753059386),(234,623996740358795194363834056818),(235,117108257243250),(236,1017933924792713330),(237,8634112156672665083962),(239,68723436568618),(240,126454374121488),(246,8892168392230243352610),(264,1121528812863414441),(265,7583686698),(267,262473513650940997178052902941),(270,8892366592403075252338),(275,11289668611578937106450),(276,100065222246415),(279,101167352160403),(280,8634098644228810793074),(282,102816485367922),(284,102816619585650),(285,10200997911),(286,120408737988662),(287,950361788171845811),(288,465521978768795551508016021619),(289,100617260679225),(293,9335115470120399896733),(296,126453501706266),(297,76171477274750968814780530),(298,1116994974383554617),(299,9335174029561348661427),(300,1425454),(301,1012672735236750122826550542370),(302,8634112154473641828406),(304,1103501769634365555),(317,1080983769819512859),(318,4612231017211802509372),(319,828762947891413043),(323,14315236417679198126114),(331,1925146),(334,824185123242172430),(337,139104932815056),(339,74962034928262032565092411),(342,8486322008206566809616),(343,1121498023584948377),(345,995415378645115026),(346,1116994424628740273),(347,136351858475160),(348,3758481425),(349,1121528810715816089),(353,1080966175620202543),(355,116562327077014),(357,247604632505755320172889169930),(373,8855491060922825105507),(374,4612203994514123972699),(375,1837523629186318408),(376,124258908258418),(377,981901281160552563),(382,116561924391106),(383,2515266397298923014271456770277404),(387,270248417060904986),(389,139103053611202),(390,119310703411353),(391,972892980448223384),(393,1139532216458084546),(397,8855419040716410716272),(398,1751918947952836614),(399,126458535780506),(400,9335043393282626437235),(402,1139543211440218306),(405,1121515062860415035),(407,168799994745476685738199031603118953824290),(409,1139547609687597170),(410,792727004046802990),(413,14564294850),(415,132505379938498),(416,1121530463741853896),(417,136903761952962),(419,5132066196407619976145230966096066),(421,8633724806970925957134),(422,76473708734148329325740147),(424,126457260597382),(425,9335169523759611019379),(426,163354147403327258089220857231943164805154),(429,1080966168841674777),(433,98968060395688),(436,1135044009322422387),(437,68723436609561),(438,1824007879146037254),(441,9335038905077705801922),(443,16711827606),(444,136351656902704),(446,3948067134974747607087),(448,15053083657681976754216),(449,128656552321162),(450,508961736628649998),(451,14905446625006609326090),(452,58830449516621),(454,16980336835),(457,128656887865482),(458,131957100691503),(460,136904634417352),(462,981884784794320943),(463,224854087581718),(465,16711991491),(466,7583752233),(468,116562259886225),(469,75264155653176500745158770),(474,9335174029561080512725),(475,58830448869387),(476,1085488470972596418),(477,134155586650226),(479,4612203994514123972650),(481,8855419056107627348083),(483,842273747646120104),(484,100609340956698),(485,8855085728705661911054),(486,1522266157712302098),(487,34457485285838776661262342),(489,14295916658),(491,120410819158130),(492,14698569842),(494,14161174642),(495,17531121683048928624328710),(496,981901281160478835),(497,8523238036351483216022),(503,139102986346675),(504,9150666053128802877545),(505,8486484141098331586675),(506,9335174029561080242357),(509,309521281802300121994276331554),(510,37480722140563735369343010),(511,581890458266250536891381235826),(513,3691372569),(516,1625818158386462726),(521,16711909457),(522,134154512908402),(524,7158178972145177116786),(528,120406859235442),(530,62129118240802),(531,139104933027954),(532,1121530461929537689),(533,8043591158639566749851),(534,100617260548156),(537,134704335839346),(538,98967590625448),(539,62125561430054),(540,119859250929691),(542,1121530462131069129),(544,136905641074802),(545,9335133469124001595504),(548,8671005662967731077234),(549,3154403342),(552,120410080493682),(553,9298280537014675341427),(554,1017928977057505394),(559,1058466873409552498),(562,986388934044049522),(564,255045873156951779398740230154),(566,9298276030116244635762),(567,16949685325883951595234815622439567394),(569,12214206511),(570,1139547611097440370),(571,34458297014635613919461382),(573,119309226369078),(574,544999333499256905),(576,136903896178802),(578,1053921485226065969),(580,842273746773524594),(581,9298194903193631940710),(582,1135041808352469107),(583,121510733349058),(588,8080516178031825715357),(590,1116992771199262735),(591,76473745587108476802629746),(597,9150404801457985863695),(598,102258473893904),(600,1121523864255873208),(601,1121499123834855559),(602,6862639187271681851416),(607,76473708666594335116320883),(609,126458334429393),(610,1139542662825287794),(611,13282160193960348811304),(612,1080925486911250448),(614,1121528813870055577),(615,981903480251269235),(616,282278439840054003673734397958),(620,1117024664621465800),(621,1080992019109970070),(622,30239791308823),(623,7584129072),(631,34456525915544701768908806),(632,3959816239),(635,7158165463545855164550),(636,4169414553060380000278),(637,139103389261938),(644,124259646742642),(645,124259109585010),(646,277331515939561726010775109666),(647,1080966175620202552),(648,119860794826867),(650,54978735783953),(654,72544293987523164351414387),(655,2028471242300489109506482273075206),(656,1135039063399309484),(663,3959873565),(666,16616587303057544092882480982233595910),(667,102816619479187),(668,1823983689890152463),(673,76473708738656327737770163),(674,124259512262770),(675,8389091376),(677,58639839069350577686233202),(678,1751930493898776586),(679,623997044287575771271648575603),(685,1751932692922064902),(686,1121520564580032626),(687,6899902034917157068915),(688,450386354170511374),(689,9298280537015010918515),(690,9187496477684279722098),(691,563016481593163832),(698,131944549793827),(699,1117013117198876786),(700,1139547610090455154),(702,120411019862130),(703,134155586986098),(704,981863891188121690),(705,2170465433734650055646644197867538),(706,1139534962821079154),(707,2028387053914156230609478617219078),(708,9335174029561348718773),(709,450392402021449762),(710,136355548954671),(711,1135043461982617780),(712,143617366974359995321851920390),(714,131953878057007),(715,118761282781231),(721,1135033560404377661),(724,702640715096104976),(726,1121523865061097589),(729,7158178969948368552070),(730,626472622134709627167352127603),(743,563016481592983602),(745,75264229273503114548084790),(746,14315123789751604543522),(747,2312442300355490579888528234397714),(755,563012083009732650),(757,168799994745461830155495944966730982686754),(758,3186983),(759,1139547609419415666),(760,3186987),(769,1062978718233084019),(770,3186995),(771,1121520564311597170),(776,80273610948709),(778,623997044287575753677247668339),(779,544992186337779753),(782,3187027),(783,3318099),(785,6936818044912748806259),(788,76171477301709337948520504),(795,6863017558368448749683),(797,1080944184179867760),(799,66528037232687),(801,1116972981198831736),(803,15705358563),(807,1859759),(818,1121528264047370354),(821,7785363769252576936051),(834,120960977551474),(838,851280397144834163),(843,107214867447922),(849,1139547061341495411),(853,213009),(859,842273747041992818),(860,69521278381151396816289907),(863,1139547610090717298),(870,9039972015757404725309),(871,1103481976277581939),(872,1135041810433212531),(878,846779546565034098),(880,126450682527768),(881,9298280537012527595635),(882,3691200537),(883,130306826453197),(885,8389066805),(887,6899902032168378056819),(888,118760746180743),(899,1121516714007257202),(916,2434168959531839468935591106019362),(935,124257364500594),(945,120406792003698),(952,120411019985010),(956,950359589014364275),(959,517973337956999210),(962,8486484121854327742506),(963,8633895941007986835498),(965,70730646787462470421659686),(970,3154460689),(972,4243233054552609906714),(974,544999334170386520),(975,1035947773545725979),(976,594245071879327059109264850984),(979,6107389966),(980,463901001410535466),(981,1121499123901980838),(983,7583760431),(984,1080949679992578107),(985,127008089776263),(988,66524144877606),(989,68723436617776),(990,119859250954267),(991,14027399318),(992,58829979664443),(993,9335151508261589835914),(995,1139513522008596634),(997,8120664089),(1001,14765744323),(1003,134704335314994),(1005,136905573728409),(1010,1597590),(1014,138550948626493),(1016,1035930179346415677),(1019,1135035759427665981),(1020,544997684231585830),(1021,9150638968851158327395),(1022,131951059927055),(1023,1035930179346415643),(1029,3959881757),(1034,1117021357562339383),(1035,1548344),(1039,463901001343385614),(1040,563016481593065532),(1042,8120623152),(1043,1139531660124684344),(1056,131951059410991),(1057,563012083009683516),(1059,563012083009585200),(1061,129207314784410),(1064,14315231909132372639788),(1066,14094508182),(1067,851278746333962378),(1075,136903694032953),(1077,9187577558973267247304),(1078,8486326530506415587462),(1080,131955892592797),(1086,139104060407869),(1089,139104597401805),(1093,119859250954262),(1096,563016481593032760),(1098,8389066781),(1101,563012083009732682),(1105,385050),(1107,1139531115805499549),(1109,6107144214),(1110,180241),(1113,563013732679901244),(1114,247605539200129040543652315146),(1121,9335151511563212128460),(1125,14497235079),(1127,126458334429384),(1129,16711909584),(1130,136349106503695),(1131,15906570445),(1132,1135035763588563019),(1139,62870636576519777131004040),(1146,1450040),(1148,1450044),(1154,1058466323049701515),(1159,13490135175),(1163,1121523865061089449),(1164,1139540460647653546),(1166,8389091384),(1167,15089999657227509891106),(1170,68726658129949),(1174,5369315345),(1175,62129655324743),(1176,1139513522210095258),(1177,59380809293866),(1179,544999332492271641),(1180,14496440337),(1181,307042983687456028022492430370),(1182,1237018),(1183,1548336),(1185,139104597278776),(1186,134697892724818),(1195,118760544854169),(1197,1378133375638200343),(1201,102816686727315),(1202,1058466873409495179),(1203,65289816507440175504367752),(1204,76473192009125538680750227),(1205,1139531114798792861),(1206,1135043461982617789),(1216,13288808598),(1224,136351656902713),(1231,247606446115881703097323814922),(1234,1035930730914758803),(1237,8389599285),(1238,14315123789751940145186),(1243,14905419600110645796898),(1244,102816485294234),(1246,1139531114798727325),(1252,103366643761299),(1254,128108541444306),(1255,4026982425),(1261,100616656707630),(1262,126457931284614),(1265,9298212975321669402716),(1268,68727060520977),(1269,1116994972370288697),(1273,119859250954254),(1274,517946396499173414),(1275,245128752427198072621331791882),(1278,1117024661197946937),(1280,385046),(1281,463901001410535438),(1282,1171482),(1286,68727597391927),(1287,9150566914004221386807),(1289,55919534564749182701256838),(1293,115460466196614),(1294,58829979648070),(1297,1053962723422060682),(1298,100617260753031),(1302,9335151511563211866284),(1304,2150183024130998385228195511517224),(1307,1117021362663014448),(1308,544997684567400496),(1313,58830046847002),(1319,517972787932479526),(1321,981886985562406939),(1323,131951059501103),(1325,136903292166328),(1327,1053963273782313164),(1328,1080994218401956011),(1331,517972787999858726),(1338,1080962878159519856),(1342,101167352135833),(1343,1080943082922696718),(1346,139104060399804),(1351,544997684231733304),(1355,9150404784419448447030),(1357,7584186385),(1360,6715403041492127555638),(1370,120410617364555),(1373,14027382798),(1374,134698563764284),(1382,119857236893723),(1385,1974318),(1389,1035926881885814886),(1390,9150620988537844391975),(1392,4966629423),(1395,7583793199),(1396,873792346222944394),(1398,3154296849),(1410,7583793169),(1413,3691102215),(1415,68727060521007),(1416,108807751488354105707266086),(1417,2029367053930761338907),(1419,481918149437308975),(1420,123314861323729655803740198),(1421,19940691821695221934719340174572306466),(1422,6107389999),(1425,101167352037399),(1427,1116992773615460380),(1428,66524144853009),(1429,9298001285247925452954),(1430,3691323409),(1437,1116992772810154000),(1438,8120664119),(1439,5369282607),(1440,981868287690743863),(1441,1080983767806246939),(1443,3758530589),(1450,68725584125999),(1453,119857237680263),(1454,1135039057962139695),(1460,4243233079294842822703),(1463,8855491099955487432747),(1464,1135026965348057102),(1465,837755302261776400),(1468,1035943375365660822),(1470,1135026965348057115),(1472,9298212957725321977899),(1473,1269807),(1477,1892398),(1478,7158178974346951868550),(1479,1925166),(1481,9298212923639857995875),(1483,1134992876326314006),(1484,138548129792015),(1489,7416487435122425118868),(1491,1139531116342124698),(1495,517972787932651562),(1500,1053963273782313099),(1508,563012083009683485),(1510,76169189333482645899132957),(1515,100615784161424),(1519,102265117950007)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576540 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbbc25e892f0945 0x22cc12d83890ae2 0x1dec27f84831086 0x151c18a8183009a) (w 0x1dcc38f878105d2 0x9fa026c7650da6 0xf143fc85cf02a2 0x3144ab840b068a)) (q (w 0x166c144825513d6 0x1c6c3ce84bb0822 0x29f202ec56b0e2e 0x1ae5878a31042a) (w 0x42c03586cb0a19 0x60c2d881ad0382 0xc5414d82930512 0x7444108391092a))) (q (q (w 0x1342b582e90b72 0xf9c3d0406b8a8e 0x1dbc241855308fa 0x744040806b09fe) (w 0xa6c15085b90722 0x151c18a88210306 0x13402e82e90ad6 0xae0158001008e)) (q (w 0xb24046821b0b05 0x104410e40478232 0x1c3c09189eb104e 0x171a026c4710e3e) (w 0x17617085c90d9a 0x13413d806b83a6 0x438f871708e2 0x1360158b7d0f7a)))) (q (q (q (w 0x49412c85150cb1 0x2763a286bb0a4e 0x1d3425d81250b01 0x3ac3a88749013a) (w 0x13600087bd009a 0x27601583d90085 0x148c32340a98e42 0x35c04e40b383b2)) (q (w 0x1a9c22e8172813b 0x35c05480db013a 0x2b4a026c02b009a 0x5c035409d9146) (w 0x27438d87210e2e 0x4026802b0e3e 0x96429582a680d7 0x1a92054c09d0b1a))) (q (q (w 0x464384852f031e 0x81c2c340a98152 0x2d62c580750416 0x13401580010151) (w 0x49c32f40a980d6 0xa84287414b8cfe 0xc6c09381250d06 0x94402e83c882c3)) (q (w 0xa84208882682c7 0x49c1d4808108fe 0x1f9400b816102c6 0x464058864709f6) (w 0xac4518259013a 0x1ac05482970002 0x13243824161809a 0x5ae08584aa82c7))))) (q (q (q (q (w 0x1aac0b1805d0295 0x5ac59e8119016e 0x40b0811b002e 0x1ac054809d0056) (w 0x13443e0405d809a 0x14ac3be89e311b2 0x1b5c451825900ea 0x4643a987a70042)) (q (w 0x174015804d00d6 0x10441448a8e80bb 0x1ae1ec877116f2 0x1c6c05887170e3e) (w 0x1340008119013a 0x117a054c02b00ba 0x21f4164416188b6 0xe0c0ac86e7042a))) (q (q (w 0x17c18982970c8e 0x10841ec885506e6 0x17e2bb81190162 0x1e0c058806b0ee9) (w 0x17c3c48119013a 0x13401580010152 0x1044547405f80ba 0x95405987710e36)) (q (w 0xac000871f0e2e 0xdec323406b8162 0xf640ec8685058e 0x1a9434384670156) (w 0x2c4384852f016e 0x13cc12582c6813b 0xdcc17080fd06f6 0x16459e86470626)))) (q (q (q (w 0x764210877110aa 0x2740a183d9047a 0x2c4015805d00d6 0x134000805f0232) (w 0x191c0e1830c80b3 0xf640ec877110aa 0x14bc05b86a70d12 0x16439087430e16)) (q (w 0x402f81190162 0x13602e804d0056 0x1c7c3a88b1d171d 0x1c4c09281ec80b3) (w 0x16545c7405d8d62 0x19e202fc7bd00ba 0x3ac18a82a10246 0xa5c3de805f05d2))) (q (q (w 0x22d202cc04d00b2 0x28e449982070416 0x17413d859509fe 0x26ac38c87170e26) (w 0x1c4407487bd0e3e 0x10ec22783ce80bb 0x1d41ba8a4301ca 0x17408c811b0042)) (q (w 0x435887110e32 0x1660158059009a 0xc5415084390cf1 0xf2417480eb0ea2) (w 0x176026805905d2 0x17e52980eb141d 0x4c404681bf0df5 0x17c08c82c9060e)))))) (q (q (q (q (q (w 0xba448e8991019a 0x16602e804d00b2 0x3144f5845d01e5 0x16c406b81730842) (w 0x1760158059009a 0x44412c852b0c8d 0x2154207835100fe 0x26dc143405f87b2)) (q (w 0x26ac0398539063a 0x46c058805e80d7 0x1342d8805d0232 0x17600080590056) (w 0x190c230837f04a5 0x1f2c040405f8d4a 0x5cc06280c900be 0xf64232842108a2))) (q (q (w 0x12542dc405f81ae 0x36c02f4075892e 0x16401585b10002 0x17e026805d05d2) (w 0x15a422f844d0b75 0x8540ac84150c8e 0xba42bb83d90592 0xac000805d00be)) (q (w 0x2cf202ec059009a 0x16c40b9845d0fda 0x1c7c0158059009a 0x46406b805d0dea) (w 0x1dc420e867280bf 0xac02f80b1016e 0x17e02e86f500b2 0x108406180bf0c85)))) (q (q (q (w 0x191c59380d701ea 0x7642978a0d060e 0x26441748315047a 0x17402f82e9062a) (w 0x4015804d00b2 0x1362268abc8057 0x1661ec88550891 0x8342428a1d0cb1)) (q (w 0x112c2b0405d8a82 0x276102847280bf 0x2c2a054c0170665 0xaa411740ab80f6) (w 0x59c20282848167 0x6d424f86bf0556 0x30e20f813e817f 0x17fa066c2ab0c6d))) (q (q (w 0xf240c1820f0ab6 0xba42a3891d01da 0x1b2c3bb87830906 0x854160842c81d7) (w 0x2c44ee83c50ab2 0x169a076c11d0236 0x77c3ba40f3939a 0x1e4172858681eb)) (q (w 0x1e641c28ae701ce 0xf144a240fd874a 0x50e467886b027f 0xf1446186e70b85) (w 0x59e2aa85590ad2 0x4cc36385e70dad 0x12041d5416b825e 0x110421441a587b2))))) (q (q (q (q (w 0x4ce0998476835b 0x9d4139824709dd 0x126024815b00f2 0x13c0e380ef070d) (w 0x2ec08b881f1406 0x12408e404f8172 0x4dc02c40498232 0x22b45b940598162)) (q (w 0xf6c03e41b38232 0x15e411f86be837f 0xf1455a84ec8387 0x6e412c41d18ab2) (w 0x5be0b782588373 0x9620b4c16904b1 0x7e412c41b7836e 0x7660fb825883a7))) (q (q (w 0x5da0efc1f504b1 0x193c12c417783c6 0x7d60f1886c83db 0x9620fbc55f04b1) (w 0x284c12c41f99436 0x826512825883f7 0x2692107caa104b1 0x67412c421b83c6)) (q (w 0x51e0a38258833b 0x25a209ac13504b1 0x5c412c422583c6 0x8ae1ff825882e3) (w 0x9620cbc19704b1 0x16cc12c40398072 0x8fe2a58258845f 0x9620aac1e302a9)))) (q (q (q (w 0x33412c41e38636 0x2fe05f8258819b 0x103a084c10904b1 0x1f5c4e6424b8162) (w 0x1552127c5af0b56 0x222a129c4970922 0x2dc09283a90546 0x1c6c49c84ad0caa)) (q (w 0xd6c25a42558836 0x93a12cc6b10e26 0x1ebc127c2890836 0x14540b1425b8056) (w 0x96c365805704ea 0x99412c822104a6 0x143a12fcb8f04b7 0x6d414484710f5e))) (q (q (w 0x1a5c44183430bde 0x9945c7825f084e 0x12e42d6427f8056 0xd141e284a70aae) (w 0x9d4058840d0816 0x1cc03c858684eb 0x9d62118274850f 0x273c18b819b0ce5)) (q (w 0x66e38d8bdf0fda 0x1d427c429784fe 0x4cc58c429985d2 0xa643b780ab073e) (w 0x99c098830701ce 0xa2c518821f04d2 0x1d448e85470306 0x13e43c1413185d2))))))) (q (q (q (q (q (q (w 0x16409886d70ed2 0x9fc015859309c2 0x2d202cc29704be 0x1da43c18b710156) (w 0x164c27081310dae 0xa5c015825f04fe 0x384500405980b2 0x48c3f68a568157)) (q (w 0x164500823b024e 0x29202cc52304fe 0x162052c6890522 0x4b423740598a52) (w 0x27d417282e302fa 0x88412983150632 0xba408287ba816b 0x41619c834681c3))) (q (q (w 0x1dca096c423037d 0xed412a40898112 0x4c6387802b0836 0x22d2099c2f7133d) (w 0xc5418b828b040e 0xefc44d80530266 0x1c6c1d281310e42 0x1c4c38b81db0e32)) (q (w 0x48411d405380b2 0x162c27c869f090a 0xbac3b741318a5e 0x2d412780888267) (w 0x22611082650906 0x1dda05ac41b01e5 0xaa079c6c70262 0x15541e28569016a)))) (q (q (q (w 0x94c07980890ab2 0x14e02c80530442 0x56c1be831113e9 0x3d4044c221162e) (w 0x14a05ac221034e 0x3ce5c5805384b6 0x5ac58780fd0ef9 0x1dda07ac22104a6)) (q (w 0x3ca001c7830006 0x4bc2ba413184b2 0xb9407e85ea82d7 0xe943d78ae70516) (w 0x88412985b10b26 0xb944fb816681fb 0x39c071827b05c6 0x1e6458b84711626))) (q (q (w 0x3f43bb82c316de 0x425081310442 0x3cc02c816b00a6 0x94c07a80028003) (w 0x5ac00081310442 0x1ca2000c05901e6 0x14e27f800385f6 0x38e3bb8205146d)) (q (w 0x9942bc82570385 0x7b4073c00100b2 0x106c01140f38056 0xac07380f58c8e) (w 0x3f602c870f0002 0x14d2098c0f30335 0xa2c14780790172 0x2b9c1c2815b0092))))) (q (q (q (q (w 0x1c4c35887170f5e 0xa2c0014049840a 0x18fc10287af15ce 0x1c8427f80490942) (w 0x1ac4000813101fa 0xe38d80590e32 0x1c41d984e3074d 0xfea024c7951536)) (q (w 0x1a7c35086990d16 0x429781230d4e 0x3cc01585930006 0x19b41fd407180b2) (w 0xdac03a86810d06 0x1c403ac0a505d2 0xc079802b0b26 0x24b2038c0590002))) (q (q (w 0x3d2052c66911b2 0x413280e70d2e 0x1a9a073c02b00b2 0x1a7c350869907f6) (w 0x3cc091807481e7 0x4073816b0a5e 0x164c02c80710006 0xe56980018056)) (q (w 0x73c100821905fd 0x1c618a831904de 0x1d60d181ff0f51 0xc6403882f506a9) (w 0x14c40ed832f062a 0x1ac42c985b10002 0xac03a815b0e26 0x39e02c87190e2e)))) (q (q (q (w 0x56c04482750d01 0x22614882890442 0x1fc2073c0e70005 0xc54079c65f024a) (w 0x27d400182b902b6 0xb9c58b40f581ce 0xc044876d0dc2 0x39c11080f50522)) (q (w 0x70a073c02b00b2 0x39c23a857907de 0x402c82650c8e 0x39e00085250056) (w 0x9c2033c067076d 0x57c077854d0446 0x4f42ea86331622 0xc5417b82fb123e))) (q (q (w 0x15542b487da81eb 0xc6417b835481fb 0xa3c58d4131862a 0x1db404480e082bf) (w 0x2cb403380f48113 0xc543f681250caa 0x1c4c35880010a62 0x39c39080590e32)) (q (w 0x3f2033c02b0b26 0x48c09381b304d2 0x19c14482910ce6 0x1c5c02c81db0056) (w 0x1df404480f080cf 0x39c1328067016a 0x1952033c00300b2 0x48c092823b00d2)))))) (q (q (q (q (q (w 0x39c03383150fda 0x1fb402683b880d3 0x48c21787db035a 0x1a414482910ce6) (w 0x1c8438780670056 0xa1a026c00101ce 0x1ea440f80750402 0x1b5c3b48b810eea)) (q (w 0x13402c80e70efa 0x19c05540598006 0x48c5a040678006 0xba45aa8307159a) (w 0x13402c8067123a 0x149400040038006 0x5fc02340018006 0x11e19e81048007))) (q (q (w 0x71c1058247042d 0xcc18b82c9062a 0x14a019c0db05ce 0x219c2a0404d849a) (w 0x822029c2050f5e 0x27742b28b8f0462 0xa02cc3d916f2 0x36c40582e70906)) (q (w 0x42c380868f0066 0x437a86ad0dfa 0xd8415184528007 0x136c20683d106a2) (w 0x2f32033c41b06ee 0xef4469844d08b6 0x76c09281430d22 0x22b45c786550e32)))) (q (q (q (w 0x42403380b10836 0x1a60158003019a 0xce3ac80330d3d 0x113422d832b172d) (w 0x120c0a183bd11a6 0x22620d81250066 0x230a055c8ad0cc1 0x11fc1b484c3027e)) (q (w 0x2d620d8143066e 0x120c05a845d0365 0x2c403480890156 0x2e3c066810900ce) (w 0x1ffa034c02b0006 0x1a408c88ad03c2 0x42406680670162 0xca033c02b0006))) (q (q (w 0x234c3c58a4f08e2 0xd141b08151171e 0x19ac1ea86b908a6 0xddc26d83f3081a) (w 0xc084841b019a 0x114a019c0670056 0x49443883c3139a 0x222a034c41b1116)) (q (w 0xf8426188d308e2 0x2c40638069076a 0xac20d80030066 0x3cc1e4403380ce) (w 0xcc3cf87170d56 0x3aa001c00300ce 0x2d403d806f08b6 0x1dbc38d810901da))))) (q (q (q (q (w 0x43828b8f0266 0x1ec2019c0030056 0x9ec0f183c9024a 0xc382871b0066) (w 0x411e40038002 0x273413c84b08067 0x1641ec848102b2 0x4dc01581ed0836)) (q (w 0xa02019c0030066 0x5c0c0405982de 0x2c1432980678cca 0x42c015868f05ce) (w 0x437a86f90e0a 0x211a000c0330006 0x1a632a8719041a 0x27a432c87c10cc1))) (q (q (w 0x29426183c500d2 0x19c05f88d30826 0x181c20d80170746 0xcc0018b8f0c8e) (w 0x46a000c02b0002 0x9ec39b80670ffa 0xcc001802b0002 0xe26f84248003)) (q (w 0x21042784033840a 0x1a60008595024a 0x5ac03480330585 0x130c46940018002) (w 0x1eba019c41b07b2 0xa8434140698486 0x65c5800080df 0xe102816b0005)))) (q (q (q (w 0x49453f407b8002 0x403d807f0586 0x3040b782848003 0x226292800080f7) (w 0x872052cad30001 0x134c2b140ab802e 0xdc0418471017f 0x20e20d800111a6)) (q (w 0xee401b845b017d 0x106c00083d1067e 0x27cc1d68082817f 0x10341a2807f167e) (w 0x106c0528a010162 0x2fc1ec40838056 0x280405883770106 0x20e04480a50056))) (q (q (w 0xaa044c29b07f9 0x20c19383310732 0xaf4000c0010a4a 0x20e3678a2c8057) (w 0x13b41c582f51275 0x185c3bf8b3d05f2 0x1e0435087770266 0x29638286cb0ede)) (q (w 0x119c5d380610a85 0x3dc18488a712d6 0xefc3c440618002 0x20542b340bf8ee6) (w 0x1c0c3bd877d07e2 0x2fe05f87808183 0xb7c0fb87791445 0x1dd2066c0011372)))))))) (q (q (q (q (q (q (q (w 0x8b400040db8906 0x39e119800081c3 0x2075c2350001 0xc0400040ed8606) (w 0x3ce0dd800081e3 0x207ac1b90001 0x3ec00040fd8832 0x3e607c800081f7)) (q (w 0x207bc0f70001 0xb44000410585aa 0x4de16b80008213 0x209fc2db0001) (w 0xb64000414385ba 0x5f6184800082cf 0x6ba0bfc2df0001 0xac11341818056))) (q (q (w 0x66e11c80008307 0x20d3c1b10001 0x8dc00041ad836e 0x6c61678000835f) (w 0x20d9c3050001 0x115400041b785a6 0x6ee24480008373 0x20e1c9650001)) (q (w 0x272400041ab8356 0x73e2ae8000838f 0xf7a0edc1f70001 0xac4ad41e18056) (w 0x7de4de800083c7 0x2103c3c70001 0xd4000420b920a 0x8361f18000806b)))) (q (q (q (w 0x210bc9310001 0x258c000421b8436 0x6760ce8000843f 0x2110cb2b0001) (w 0x1adc00042278a6e 0x4d609a8000845b 0x2118c6230001 0x89400042338932)) (q (w 0x8d648c8000844b 0x20b8c1710001 0x147400042378dba 0x91e3d580008473) (w 0x20c6c18d0001 0xac2eb424d8dde 0x15602a8000849f 0x212ac74f0001))) (q (q (w 0xac2c8422b8456 0x65e0cb800084af 0x201cc0390001 0x8bc00042599372) (w 0x8fe11f8000845f 0x206ec0dd0001 0x2e34000425b8966 0x16002800084bf)) (q (w 0x2006c00d0001 0x2400042678886 0x73601581cc8013 0x2134c7c70001) (w 0xac0ba40018482 0x13e015804e82eb 0x1562015c02b00e1 0x2e4046808f04ba))))) (q (q (q (q (w 0x15e40d88a2c80e3 0x4440ea4241884e 0x5e61ec81790a8a 0x5e42c785091771) (w 0x5e62a2857f07b2 0x75650288f50669 0x9d615589db048d 0x154a13cc615048d)) (q (w 0x9ee12e870b152e 0x1dd213fc7fb0ee5 0xa0613f856b1726 0x16d2143c2e1026d) (w 0x1c12073c1b101ce 0x1c2a080c101167a 0x4fa148c701077e 0x2ebc37d429785c2))) (q (q (w 0x2ebc3a642998e02 0x20c09b429f8ede 0xed417942a3838e 0x3940e642a58816) (w 0x1dd43be88d90906 0x2c415240e5822a 0x1411742a58232 0x6f40e64005834e)) (q (w 0x9020dec3750906 0x10d20e6cad3034e 0x3c611980f10366 0x3d411783db1445) (w 0x6cc5c780cc8367 0x12fc223423383b6 0x173c06d424188b6 0xb840b3821503a2)))) (q (q (q (w 0x2b4c06080bf0202 0x288c1e283d10482 0x2c12681a101ea 0x111205fc1db0466) (w 0x8aa06dc45707ae 0x232c23686470416 0xf640b980430036 0xe4c23f401b81b6)) (q (w 0x25b41dd4043888e 0x2fe05f801a81b7 0x342080c1b10b69 0x8ae0b381d185c2) (w 0x8bc569801101ce 0x292073c1a7171e 0x2962d882690456 0x2b4c052868d0105))) (q (q (w 0x6845c780e70016 0xefc3a54083834e 0x122a052c7490ea6 0x2943a640e7975e) (w 0x1e14073829e814b 0x2e3c0d080a50182 0x20e05f808315a6 0x4fc008c1d10021)) (q (w 0x20e5698083049a 0x8ba060c20f0f0d 0x85a008c23f0022 0xf409440e781d6) (w 0x107426c80ad056e 0x298446b83370742 0x240e887c30b92 0x5a40d6800b002e)))))) (q (q (q (q (q (w 0x10d405f80f50022 0x77c0d3808301ce 0x1bec060870a8017 0xf612a822e8023) (w 0x11fa056c1b101b5 0x8ec20e89811576 0x172060c11d0162 0x9c408b82510976)) (q (w 0xd140cf83ad0512 0x10426c847f11aa 0x10740938ae91302 0x8ec1384041921e) (w 0x6b406080411322 0x854008816901ea 0xf4c056819d02ce 0x68400b80090222))) (q (q (w 0x3d4323800b007a 0x8fa008c0bf0106 0x48c04b403d927e 0xde420e8ae901aa) (w 0x6740b381950326 0x6b408883d3015a 0x440fe803d03fa 0x3d432380830016)) (q (w 0x344004400b95a6 0x2494385401185c2 0x1bec08587030d1e 0x2c008813e807b) (w 0x1c12005cad30106 0x9fa008c7030522 0x10742a98081126e 0x235c1e2841108f6)))) (q (q (q (w 0x17242b482390dce 0x197a020c45b145a 0x2e643318661077e 0x8ec041c12700bb) (w 0x4408d81190d56 0x2b4c020c041012f 0x6dc0d381a101ae 0x98205fc0f50016)) (q (w 0xa6438140a18142 0x2840a2802e8183 0x6242da812704c6 0x20a017c41d145a) (w 0x2c408d802f0d56 0x35c08c80c10476 0x69c0db80bf15a6 0xbe00581a101ea))) (q (q (w 0x1272041c0d10e09 0x20c08d8119167a 0xb84569800b01ae 0x3e422d8321026e) (w 0x2352050c00b005e 0x49c05fc2e1167a 0x1c12060c11b0476 0x1c24381870b04fa)) (q (w 0x30617080c101a3 0x41c08186e5014d 0x177c0e481cb01a2 0x4bc025831d03c2) (w 0x8c40a482450082 0x46403880210182 0xbc5c780d70236 0x2c07b80a10382))))) (q (q (q (q (w 0x2cf4041402195a6 0x46408d849d05c2 0x2c06b81970546 0x102a020cb8f005e) (w 0x49c05f81c70786 0x46c058823b083a 0x2c06b803d0232 0x1040108b8f005e)) (q (w 0xe5c52f402195a6 0x215c22d85c90d0a 0x3dc1ec815902f2 0x845c7864701f6) (w 0x63c08c402f8016 0x35c12a80ff0216 0xbc3238021035a 0x4da020cb8f0016))) (q (q (w 0x24dc040404b83a2 0x2d6c208841d0216 0x15a421981f90816 0x127402581090b8e) (w 0x46c5698009002e 0x12e06b81190162 0x7ea041c0db026d 0x2bc1a88ba3056a)) (q (w 0x20c075812316b6 0xf411d898103ae 0x46c05880650096 0x10400580d70232) (w 0x2e3c3238255005e 0x296c1cc400b8042 0x8ec114402187b2 0x15f2017c1190236)))) (q (q (q (w 0x19c017403d8836 0x123c48781b2805f 0x3340ed842f0086 0x77c01f4041971e) (w 0x19402e83a90366 0x10411d811d115a 0x116c0088457091e 0x69c22e80630342)) (q (w 0x106c0218459019a 0x2b4c0058b8f03b6 0x8e420d88d68023 0xfc5428096807f) (w 0x2e3c06b81a1036e 0x121201fc00b0022 0x4cc12883170906 0x35c46980b50752))) (q (q (w 0xa8c170845b008e 0x2c0088b8f032e 0xda42a7403f807e 0x102c21f83d111a6) (w 0x35c08c841b0162 0x2b4c008800b007e 0x144435c84c28023 0x18c15788e6807f)) (q (w 0xd941b384710b5e 0xfc01b88d3066e 0xed40e981df099e 0x4400581970836) (w 0x28c1bb404183b6 0x104126817f0136 0xfdc1a040418016 0x106c28884c3007e))))))) (q (q (q (q (q (q (w 0x158c1b284ce807f 0xfc01b88d30672 0x2c020803f8836 0x106c15240418022) (w 0x104008800b01ae 0x2b4c008800b007e 0x84069830e8023 0x106c1ec842102b2)) (q (w 0x2c00881ed0043 0xbc401e80fc8083 0x3ec0f68033087e 0xce00580110082) (w 0x13140da81ab0565 0x2e3c56981cd0d7e 0x273c040403d83da 0x59c11082e10246))) (q (q (w 0x10e21e83408083 0x10cc11080410215 0x5c46984c30086 0xf40f681cf15a6) (w 0xf600580110066 0x1efc0918b5b06a1 0x5c05888d3081a 0xf406b802f0232)) (q (w 0x4456980330836 0x29f4040400b8016 0xb8418a82890542 0x81c0bf40118286) (w 0x15641408556805f 0x288c10483c5042a 0xc7c0d681b30482 0x259a00dc00b0036)))) (q (q (q (w 0xd444ed836701e2 0x31420e8981050a 0xa24150808100f6 0xe409f82e1062a) (w 0x2e3c005831f0036 0x384080819a8037 0x276c12183148067 0x85c1708435007b)) (q (w 0x2e3c005803302ce 0x1741a54033834e 0xec0e08345024a 0xa240cc8895021e) (w 0x3240728207026a 0x740b780310412 0x2c5c780a502e2 0x199c0c2865e8077))) (q (q (w 0x1fdc0de85a28083 0xc540878041024a 0x87c06381510512 0xec1178087044e) (w 0x5c45c780a5022a 0x6b40d381a10036 0x2b201dc00b0066 0xec0cd82370a16)) (q (w 0xcc5c786470016 0x19447c83348067 0xee05882e1023a 0xfcc0c580310669) (w 0xfca018c9db0076 0xa84040807b018a 0xa5c18a403b8512 0x440d7803b0083))))) (q (q (q (q (w 0x6c019822d0072 0x2cc21a40118016 0x2c13a81a7000a 0x6e02a802e800b) (w 0x5fc13c82890081 0x9d4002822d0036 0x16569800b0022 0x6b400581d9028d)) (q (w 0x13da008c005020a 0xb8418a828900b2 0x3e40058011026e 0x16d200dc00501f6) (w 0x6c017c0e10212 0x2c5c7800500aa 0x6c01e842a8037 0x4dc17080ed02fa))) (q (q (w 0x2e3c0088005005e 0x6ea00dc00b00aa 0x276c009402f927a 0x15400d8585005e) (w 0x2c00280d70c8e 0xa2404f4013971e 0x1406b8287062a 0x46200dc00b0022)) (q (w 0xbe0ea82891646 0x3ec1f9403382de 0x464058803304be 0x140d7801101ae) (w 0x20a019c00b0036 0x4c019819b0a16 0x445c786470016 0x9dc017401395a6)))) (q (q (q (w 0x66c103805504f2 0x1406b80110036 0x2b4c005801304ea 0x2e03b80059716) (w 0x4608e804f0235 0x6e270801380fe 0x7ac00080870a69 0x27400240018342)) (q (w 0x1c143658012805f 0x138401780050ede 0x2ec17a80988027 0x55418a820100e2) (w 0x1d4197802b0632 0x4cc3bb8a4f004a 0x1c143b780570026 0x16c401786cb0eba))) (q (q (w 0x4e0058593000a 0xe1403c80010425 0xe9426f82e10516 0x81457387af02d6) (w 0x1ab437e84248003 0x17c40c040018002 0x1db402687748057 0x864145826e805f)) (q (w 0x6e365801a8067 0x1ddc03a815f0261 0xcc00d80398266 0x1c143b7878300ae) (w 0x4c00086cb0eba 0x60058593000a 0x2dc0a5400b8a46 0x2ca441281e9023a)))))) (q (q (q (q (q (w 0x4e0028add02b6 0x80453384930131 0x280c00880710176 0xee0978033023a) (w 0x7243b2827f065d 0x79c18c8317104a 0x14c406f812f0076 0x26429c81f2807b)) (q (w 0x9cc11189b70176 0xa4c3dc882502f6 0x1d543b9876d15b6 0x4c019803d0d86) (w 0x4e00285b1010a 0xb8418b80890629 0x13b427e838b06a6 0x17a020c5b10efe))) (q (q (w 0x1552021c1eb03ca 0x2f42b7860902ea 0xa4023c099000e 0x1ab40f3811d00e2) (w 0x130425487030352 0x97437e8043094a 0x1c0c02084730e02 0x1ab4380825d0e12)) (q (w 0x400580050026 0x37c03f803a8027 0xac415d404182b6 0x10456d84030cfe) (w 0xc744284041810a 0x1dfc276815d0716 0xd24204404383e6 0x10c0f28a4f1622)))) (q (q (q (w 0x22c028820103fe 0x228c500807f08e6 0x1ab4380825d0e06 0x164c2d885310082) (w 0x400280130a46 0x4622580108027 0x10610c828d04dd 0x3bc30b84930279)) (q (w 0x6a40d1848316d2 0x207c00880710176 0x56c020811d0896 0x2c62025c00500fe) (w 0x2ec0c381a9021a 0x474501881f00e2 0x1fc026c15b094a 0x12c369827f0ef6))) (q (q (w 0xf32025c0050a62 0x18b4318861d06da 0x155c1f2835f098e 0x9ac13688910b36) (w 0x13e05d856b02a6 0x26414a81870b35 0x13c02081f103e6 0x47408d80710176)) (q (w 0x15ac3b687550d86 0x12c3b9877500fe 0x147a020c531000a 0x92441085b90722) (w 0x293a025c09504ae 0x144025815d0052 0x11f42aa811d0236 0x2a5c381807f0097))))) (q (q (q (q (w 0x9ec385825d0e12 0x10435686fd0e02 0x4c00080050016 0x44241804c809f) (w 0x164c298807f0896 0x168a026c0050023 0x145418a865f0242 0x102c36885ab0512)) (q (w 0x2c405b867f0846 0x1d543618005023a 0x2c002807f009a 0x2e000804f0026) (w 0x15cc2aa81e30299 0x182437e81c508d2 0x1e356815d000e 0xd640c3810d0701))) (q (q (w 0x293c53381f10052 0x17c37589b680af 0x3bc2e985af0512 0x14402b815d000e) (w 0x14c408e811b00e2 0x1c2c37e86ad0b26 0x1c0c12e870108f6 0x13c005852300fe)) (q (w 0x600080050026 0x684109801b0edd 0x1e002800104b2 0x1c12005c02b0ba9) (w 0x4e35686fd084a 0x1da003c005000e 0x109200dc0ed0b12 0xae5b48493025e)))) (q (q (q (w 0x72401580730015 0xa3c21b803b09be 0x81457387af02d6 0xe43c1400b82b6) (w 0x164c00586cb0eba 0x9140ad801b00ee 0xbc2c487728017 0x2b9c3d7829305c2)) (q (w 0x2c361876f040a 0x400280070026 0x55a005c523000f 0x54c16540138172) (w 0x7c408e81a30352 0x48434e401b83de 0x2dc2a6867f01b2 0xae361811d0236))) (q (q (w 0xac0f480130a71 0x14544db89ad0cbe 0x91403f801a8027 0x1db400987550d86) (w 0x412286c30eaa 0x102009c0050016 0x4c00580070022 0x13401e4011800a)) (q (w 0x4c0ad80110b62 0x46002800b000e 0x6a40d1807108d1 0x4e0f781f1023a) (w 0x164c02b81ff08d1 0x1bf43568531048a 0x9ec54b804a8037 0x1c4028801b0e12))))))))) (q (q (q (q (q (q (w 0x1fc08e811b0026 0x1bf435682450e16 0x6e381825d0e02 0x1bf4122807f0025) (w 0x12a2009c7030e02 0x14407784690052 0xae08e811b00e2 0x7a40f380250951)) (q (w 0x4c0ff89b70056 0x974381801b0b62 0x4435686fd0e02 0x91400280070016) (w 0x60028b830002 0x26da003c07f0009 0x3bc10280330eba 0x2e40f981f10352))) (q (q (w 0x14225811d0176 0x14543d781628017 0x2c136826b04a6 0x2e002811d0896) (w 0x2c3bb87590709 0x2e29280050896 0x2a008c4dd03e1 0x2003c001000e)) (q (w 0x1ab41c2400b8a4a 0x2c38280050dfa 0x14a4002807f000e 0x3cc30140018002) (w 0x2804002400786fe 0x4e04c81f28017 0x148200dc06103ed 0x3cc003813f03ba)))) (q (q (q (w 0x91a003c1c301f6 0x2802012c2ab02da 0x814015c07f053a 0x91c26b8190805f) (w 0x1a2019c2ab122e 0x340bb8a7506c6 0x106c01983f500aa 0x12341a04033800a)) (q (w 0xe620d825b0de2 0x184409584250c75 0xfc00380390077 0xce002821b0066) (w 0xd341d48bd70f7d 0x116c23f84c307a2 0x2d0a00dc01b003e 0x1fc53f811b024a))) (q (q (w 0xcc002801b005e 0x1200dc5290002 0x1bc417e401f805e 0x35c425831f0676) (w 0x7c03f802d0236 0x4294801b000e 0x741b64007800a 0x26ac05889b707e6)) (q (w 0x1d3408e811b0ac2 0x1d7403f87830f02 0x6c0b58007005e 0x14000821b0066) (w 0xd414240078a52 0x7614d8b468037 0x29d200fc0030009 0xb602a82670b12))))) (q (q (q (q (w 0xa0c25780e10dc5 0x4945ae8289048e 0x1408e83cb0162 0x9401686cb0eba) (w 0xa2440b8188804b 0x18a2016c055041a 0x102c208841d00de 0x60c2e783c50f02)) (q (w 0x1e0c4d589ad0c0a 0x228c058808b005a 0x943c08561023a 0x1b2c3ae800504ca) (w 0xb60258552804b 0x7c03f80250729 0x1e00380050002 0x79402b401f8a4a))) (q (q (w 0x22c24180510086 0x145c2a440258896 0x135410884b1064a 0x7d407083630556) (w 0xac50081fd0162 0x402a800d000a 0x4a006c01f000e 0x8044d685ed02ca)) (q (w 0x106c2cb80368027 0x1450080b10186 0x36003801f001a 0x2b840f984e50aa9) (w 0x181401480270306 0x7ca009c9ad0026 0x112c00940278302 0x148c003401380fe)))) (q (q (q (w 0x24c04885ce8053 0x46408e807900d6 0x23404785568057 0x15840ff8024805f) (w 0x28043b2877b0ee6 0x9603f844b1146 0xa24130830b1285 0xfcc00d840b0de2)) (q (w 0x1a8c02280550676 0x35c50080b1044a 0x11a00dc0051146 0x10c0f28a4f0692) (w 0x120c0ff820100a2 0x1dd43b4877d0ac2 0x112c04580250036 0x99403f8a011146))) (q (q (w 0x401480050a62 0x6e006801f000e 0xcb41f3850d019d 0x18140c185cf079a) (w 0x8044db89ad0c3e 0x26ac225856103fe 0x11a42f88026804b 0x112c2b081ff135a)) (q (w 0x9c0748024804f 0xac01789ab0236 0x15540f18314804b 0x3bc2b982f70c16) (w 0x7fc02b815d08d2 0x1dcc13f856100a2 0x1fc22587650ef6 0x9e50088a30116)))))) (q (q (q (q (q (w 0x1d543b680130ac1 0x228c045807f0896 0x120c01640139402 0x962b5844b004a) (w 0x299c028815d04ad 0x124c248875904a6 0x15ac4d58013004a 0x228c225808b004e)) (q (w 0x6c291807f1402 0x994002800d003e 0x600385310002 0xae418a85a90cd1) (w 0x2cec02489fc800f 0x3642080e30632 0x46c05880d70319 0x1fc00080051402))) (q (q (w 0x8f41ce4013800a 0x8ec005401b8216 0x4c00080050036 0x402d81728017) (w 0x420d80aa8037 0x4b41058138803f 0x4005870707b2 0x9e28a8652804b)) (q (w 0x1400080030011 0x942948003803e 0x960008160803f 0xf640df820b0281) (w 0x2c0008763083a 0x1bf409380268053 0x9401440278d5a 0x87403b4025803e)))) (q (q (q (w 0x4002841d002e 0x7c01285290016 0x1964455864a803f 0x2c1ee807c804b) (w 0x49c00540298002 0x7e009801e8057 0xb600580010151 0x2c000842f0045)) (q (w 0xbe091800a8047 0x10741ec84c308fd 0xcca019c00b0002 0x8201ac00b0002) (w 0x1494006402181f6 0x2c093801f000a 0x116c01640238046 0x116c019402d806a))) (q (q (w 0x1ee4100824e8067 0x209400e80750172 0x193432d86610c96 0x199c32f8025055a) (w 0x2bb200ec0050002 0x7403682030022 0xcc0898011800a 0x7c0028023005a)) (q (w 0x76017800b024e 0x22011c0010349 0x1c0298289099a 0x2c2178001000a) (w 0x5c46983ad0246 0xac005801d0002 0x3ec09d40078046 0x5e43d980290036))))) (q (q (q (q (w 0x7c0058001083a 0xee2004c007003a 0x47400680b103ae 0x2400b801f000e) (w 0x14015807f0002 0x3f2003c00b083a 0x2c38381590042 0x7c00386470002)) (q (w 0x5e2001c0070006 0x7c323801d0002 0x42000c0070006 0x40058123024e) (w 0x9c0038003003e 0x600980050016 0x3c00040038652 0x1e1938000800b))) (q (q (w 0x2004c3230001 0x64000400b802a 0x2c002811f001b 0x34002803a801f) (w 0x4e5c580118016 0x1a543a1844d1791 0x1ccc06e838d0fa6 0x560038001171e)) (q (w 0x4002800d0195 0xc42da401784ca 0x13f411a814f04ea 0x120c3a184e700aa) (w 0x5c37c81b905da 0x1ccc00a872506ea 0x1cbc31d8011171e 0x3c00680010026)))) (q (w 0x1400580070006 0x1c125811c8003 0x2b4c00040038012 0x403f80028003) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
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
  intro h15 h31 h32 h39 h55 h59 h61 h64 h79 h80 h95 h96 h107 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have u103 := (R u39 Z1958 39)
  have u43 := (R u107 Z2170 107)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have u111 := (R u127 (R u112 (R u107 Z2414 107) 112) 127)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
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
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u173 := (R Z3735 u207 207)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2576540 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u32 Z1187 32),(R u98 Z2163 98),Z3546⟩,⟨Z329,(R (R Z1389 u95 95) u123 123),Z2488,Z3935⟩,⟨Z671,Z1532,Z2756,Z4044⟩,⟨(R u18 Z974 18),(R Z1900 u103 103),Z2995,Z4163⟩⟩,⟨⟨(R u1 Z99 1),Z1248,(R u107 Z2258 107),Z3706⟩,⟨(R u65 Z450 65),(R u32 Z1413 32),Z2594,Z3957⟩,⟨(R u80 Z814 80),(R u34 (R u1 Z1669 1) 34),Z2805,Z4064⟩,⟨Z1023,(R u98 Z1950 98),Z3111,Z1023⟩⟩,⟨⟨Z175,Z1285,Z2311,Z3849⟩,⟨Z546,Z1453,Z2656,Z4004⟩,⟨(R u82 Z903 82),(R u98 Z1742 98),(R (R (R Z2884 u55 55) u64 64) u184 184),Z4101⟩,⟨Z1074,(R u112 Z2057 112),Z3222,Z1074⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1332 82),Z2362,Z3913⟩,⟨Z628,Z1500,Z2700,Z4021⟩,⟨Z938,(R u98 Z1826 98),(R (R Z2959 u123 123) u125 125),Z4147⟩,⟨Z1126,Z2115,Z3424,Z1126⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u32 Z1199 32),(R (R u107 Z2218 107) u111 111),Z3559⟩,⟨(R u1 Z411 1),Z1394,Z2525,Z3939⟩,⟨(R u80 Z700 80),Z1536,Z2767,Z4048⟩,⟨(R u18 Z985 18),(R u34 Z1910 34),Z3004,Z4167⟩⟩,⟨⟨(R u1 Z103 1),Z1259,Z2265,Z3773⟩,⟨Z486,Z1424,(R (R (R Z2620 u55 55) u59 59) u179 179),Z3981⟩,⟨(R (R u80 (R Z824 u79 79) 80) u96 96),(R u98 (R u65 Z1695 65) 98),(R u127 (R u119 Z2843 119) 127),Z4089⟩,⟨Z1039,(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),(R (R Z3119 u123 123) u128 128),Z1039⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1293 18),(R Z2327 u125 125),Z3895⟩,⟨(R u107 Z558 107),(R (R (R Z1470 u31 31) u61 61) u157 157),Z2671,Z4008⟩,⟨(R u82 Z910 82),(R u39 Z1765 39),(R Z2911 u128 128),Z4127⟩,⟨(R u18 Z1081 18),Z2074,(R (R Z3227 u125 125) u128 128),(R u18 Z1081 18)⟩⟩,⟨⟨(R u15 Z305 15),Z1344,(R u112 Z2367 112),Z3917⟩,⟨(R u15 Z633 15),(R u32 Z1504 32),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4028⟩,⟨Z949,(R u98 Z1836 98),Z2965,Z4151⟩,⟨Z1135,(R u34 Z2125 34),Z3491,Z1135⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1224,Z2223,Z3613⟩,⟨(R u1 Z423 1),(R u32 Z1400 32),(R u34 (R u18 Z2551 18) 34),Z3945⟩,⟨(R u80 Z710 80),(R u32 Z1617 32),Z2779,Z4055⟩,⟨(R u82 Z1000 82),(R u34 Z1922 34),Z3017,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z125 65),Z1265,Z2276,Z3799⟩,⟨Z512,Z1440,(R u119 Z2632 119),Z3985⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1730 98),Z2859,Z4093⟩,⟨Z1051,(R u39 Z2017 39),Z3177,Z1051⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1305 18),Z2339,Z3900⟩,⟨(R (R Z590 u16 16) u140 140),Z1479,Z2682,Z4012⟩,⟨Z917,(R Z1795 u103 103),Z2922,Z4131⟩,⟨(R u18 Z1089 18),(R u107 Z2091 107),Z3319,(R u18 Z1089 18)⟩⟩,⟨⟨(R u39 Z310 39),(R (R (R Z1364 u31 31) u59 59) u155 155),(R u112 Z2371 112),Z3923⟩,⟨Z651,Z1509,(R u119 Z2730 119),Z4032⟩,⟨Z961,Z1852,Z2971,Z4155⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),(R u34 Z2137 34),Z3498,(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1239,(R u112 (R u107 Z2254 107) 112),Z3641⟩,⟨(R u65 Z443 65),(R u32 Z1406 32),(R u98 (R u82 Z2577 82) 98),Z3953⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),(R (R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64) u160 160),Z2794,Z4060⟩,⟨(R u82 Z1010 82),(R u98 Z1942 98),(R (R (R Z3092 u59 59) u64 64) u188 188),(R u82 Z1010 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1274,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3817⟩,⟨(R u15 Z524 15),(R Z1445 u96 96),Z2647,Z3992⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1736 98),Z2878,Z4097⟩,⟨Z1064,Z2053,(R (R (R Z3199 u61 61) u64 64) u190 190),Z1064⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1322 82),(R u112 Z2357 112),Z3908⟩,⟨(R u15 Z620 15),(R (R Z1496 u95 95) u125 125),Z2694,Z4016⟩,⟨Z934,(R u34 Z1802 34),(R (R (R Z2938 u59 59) u61 61) u185 185),Z4143⟩,⟨(R u82 Z1113 82),(R u107 Z2102 107),Z3325,(R u82 Z1113 82)⟩⟩,⟨⟨(R u15 Z317 15),Z1370,(R u112 Z2472 112),Z3930⟩,⟨Z663,(R u32 Z1514 32),(R u119 Z2739 119),Z4037⟩,⟨Z967,Z1877,Z2989,Z4159⟩,⟨(R u119 Z1171 119),(R u98 Z2152 98),Z3517,(R u119 Z1171 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u32 Z1190 32),Z2166,Z3550⟩,⟨Z332,(R (R Z1390 u95 95) u123 123),Z2499,Z3936⟩,⟨(R (R Z692 u16 16) u142 142),Z1533,Z2757,Z4045⟩,⟨(R u18 Z981 18),(R Z1901 u103 103),Z2997,Z4164⟩⟩,⟨⟨(R u1 Z100 1),Z1251,(R u107 Z2259 107),Z3749⟩,⟨(R u65 Z452 65),Z1414,(R (R (R Z2615 u55 55) u59 59) u179 179),Z3958⟩,⟨(R u112 (R u80 Z816 80) 112),(R u98 (R u65 Z1689 65) 98),(R u127 (R u119 Z2834 119) 127),Z4083⟩,⟨Z1027,(R u39 Z1962 39),Z3113,Z1027⟩⟩,⟨⟨(R Z190 u66 66),Z1286,(R (R Z2323 u111 111) u125 125),Z3854⟩,⟨(R u107 Z547 107),Z1455,Z2664,Z4005⟩,⟨(R u82 Z906 82),(R u98 (R Z1745 u66 66) 98),(R u119 Z2888 119),Z4102⟩,⟨Z1075,(R Z2060 u103 103),(R (R Z3224 u125 125) u128 128),Z1075⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1334 82),Z2363,Z3914⟩,⟨(R u15 Z630 15),(R u32 Z1501 32),Z2710,Z4024⟩,⟨Z940,(R u98 Z1827 98),(R (R Z2960 u123 123) u125 125),Z4148⟩,⟨Z1129,Z2117,Z3445,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u32 Z1200 32),(R (R (R u107 Z2219 107) u111 111) u123 123),Z3560⟩,⟨(R u1 Z417 1),(R u32 Z1395 32),Z2537,Z3941⟩,⟨(R u80 Z701 80),Z1546,Z2768,Z4049⟩,⟨(R u82 Z997 82),(R u34 Z1911 34),Z3013,(R u82 Z997 82)⟩⟩,⟨⟨(R u1 Z104 1),Z1260,(R u112 Z2266 112),Z3774⟩,⟨Z498,Z1429,Z2623,Z3982⟩,⟨Z830,(R u34 Z1719 34),(R u127 (R u119 Z2847 119) 127),Z4090⟩,⟨Z1044,(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),(R (R Z3120 u123 123) u128 128),Z1044⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1297 18),(R (R Z2328 u111 111) u125 125),Z3896⟩,⟨(R Z559 u79 79),(R (R (R Z1471 u31 31) u61 61) u157 157),Z2673,Z4009⟩,⟨(R u82 Z912 82),(R u107 Z1780 107),Z2912,Z4128⟩,⟨(R u18 Z1082 18),Z2083,(R Z3228 u125 125),(R u18 Z1082 18)⟩⟩,⟨⟨(R u39 Z307 39),Z1349,(R u112 Z2368 112),Z3918⟩,⟨(R u15 Z634 15),Z1506,(R (R (R Z2724 u55 55) u61 61) u181 181),Z4029⟩,⟨Z951,(R u98 Z1837 98),Z2966,Z4152⟩,⟨Z1141,(R u34 Z2131 34),Z3493,Z1141⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1227,Z2239,Z3632⟩,⟨(R u1 Z424 1),(R u32 Z1401 32),(R u34 (R u18 Z2557 18) 34),Z3947⟩,⟨(R u80 Z713 80),(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),Z2787,Z4057⟩,⟨(R u82 Z1007 82),(R u98 Z1932 98),Z3071,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1267,Z2281,Z3800⟩,⟨(R u15 Z513 15),(R Z1441 u96 96),(R u119 Z2633 119),Z3986⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1731 98),Z2871,Z4094⟩,⟨Z1057,(R u39 Z2021 39),Z3195,Z1057⟩⟩,⟨⟨(R u1 Z213 1),(R u18 Z1306 18),Z2349,Z3901⟩,⟨(R u80 Z597 80),Z1481,Z2690,Z4013⟩,⟨Z922,Z1799,(R (R (R Z2933 u59 59) u61 61) u185 185),Z4132⟩,⟨(R u18 Z1094 18),(R u107 Z2093 107),Z3321,(R u18 Z1094 18)⟩⟩,⟨⟨(R u15 Z314 15),(R (R (R Z1366 u31 31) u59 59) u155 155),Z2374,Z3924⟩,⟨Z652,Z1510,Z2732,Z4033⟩,⟨Z963,(R u39 Z1854 39),Z2972,Z4156⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),(R u98 Z2145 98),Z3500,(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1242,(R u112 (R u107 Z2255 107) 112),Z3668⟩,⟨(R u65 Z446 65),(R u32 Z1407 32),(R u98 (R u82 Z2583 82) 98),Z3954⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),(R u34 (R u1 Z1663 1) 34),Z2799,Z4061⟩,⟨(R u82 Z1011 82),(R u98 Z1943 98),(R (R (R Z3093 u59 59) u64 64) u188 188),(R u82 Z1011 82)⟩⟩,⟨⟨Z139,Z1277,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3823⟩,⟨(R u15 Z529 15),(R Z1446 u96 96),Z2652,Z3997⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1737 98),(R (R (R Z2880 u55 55) u64 64) u184 184),Z4098⟩,⟨Z1069,(R u112 Z2054 112),(R (R (R Z3200 u61 61) u64 64) u190 190),Z1069⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1323 82),(R u112 Z2358 112),Z3910⟩,⟨(R u15 Z621 15),(R (R Z1497 u95 95) u125 125),Z2696,Z4017⟩,⟨Z935,(R u34 Z1810 34),Z2946,Z4144⟩,⟨(R u82 Z1115 82),(R u107 Z2103 107),Z3327,(R u82 Z1115 82)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z1375,(R u112 (R u80 Z2474 80) 112),Z3932⟩,⟨Z664,(R u32 Z1515 32),(R Z2751 u125 125),Z4040⟩,⟨Z970,Z1886,Z2991,Z4160⟩,⟨(R Z1176 u95 95),(R u98 Z2154 98),Z3521,(R Z1176 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u32 Z1191 32),(R u107 Z2200 107),Z3553⟩,⟨Z402,(R (R Z1392 u95 95) u123 123),Z2511,Z3937⟩,⟨(R (R Z694 u16 16) u142 142),Z1534,Z2761,Z4046⟩,⟨(R u18 Z982 18),Z1905,Z2998,Z4165⟩⟩,⟨⟨(R u1 Z101 1),Z1254,(R u112 Z2261 112),Z3756⟩,⟨Z455,Z1418,(R (R (R Z2616 u55 55) u59 59) u179 179),Z3959⟩,⟨(R u112 (R u80 Z818 80) 112),(R u98 (R u65 Z1692 65) 98),(R u127 (R u119 Z2837 119) 127),Z4084⟩,⟨Z1032,(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),Z3117,Z1032⟩⟩,⟨⟨(R Z191 u66 66),Z1288,(R (R Z2325 u111 111) u125 125),Z3866⟩,⟨(R u107 Z548 107),Z1464,Z2665,Z4006⟩,⟨(R u82 Z907 82),Z1746,(R u119 Z2891 119),Z4125⟩,⟨Z1076,Z2064,(R (R Z3225 u125 125) u128 128),Z1076⟩⟩,⟨⟨Z300,Z1341,Z2364,Z3915⟩,⟨(R u15 Z631 15),(R u32 Z1502 32),Z2719,Z4026⟩,⟨Z941,(R u98 Z1828 98),(R (R Z2961 u123 123) u125 125),Z4149⟩,⟨Z1130,(R u34 Z2119 34),Z3488,Z1130⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u32 Z1202 32),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3582⟩,⟨(R u1 Z420 1),Z1398,Z2538,Z3943⟩,⟨Z707,(R Z1547 u96 96),Z2776,Z4051⟩,⟨(R u82 Z998 82),(R u34 Z1916 34),Z3015,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z117 65),Z1262,(R u112 Z2267 112),Z3793⟩,⟨(R Z509 u66 66),Z1430,(R u119 Z2626 119),Z3983⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1723 34),(R u127 (R u119 Z2850 119) 127),Z4091⟩,⟨Z1046,Z2011,(R Z3121 u123 123),Z1046⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1299 18),Z2329,Z3898⟩,⟨Z565,(R (R (R Z1473 u31 31) u61 61) u157 157),Z2678,Z4010⟩,⟨(R u82 Z914 82),(R u107 Z1781 107),Z2920,Z4129⟩,⟨(R u18 Z1083 18),(R Z2086 u43 43),Z3317,(R u18 Z1083 18)⟩⟩,⟨⟨(R u15 Z308 15),Z1355,(R u112 Z2369 112),Z3920⟩,⟨Z643,Z1507,(R (R (R Z2726 u55 55) u61 61) u181 181),Z4030⟩,⟨Z952,(R u98 Z1839 98),Z2968,Z4153⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),(R u34 Z2134 34),Z3495,(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1235,(R u112 (R u107 Z2250 107) 112),Z3635⟩,⟨(R u1 Z426 1),Z1403,(R u34 (R u18 Z2560 18) 34),Z3948⟩,⟨Z722,(R (R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64) u160 160),Z2788,Z4058⟩,⟨(R u82 Z1008 82),(R u98 Z1936 98),Z3086,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1268,(R (R (R Z2297 u47 47) u61 61) u173 173),Z3810⟩,⟨(R u15 Z517 15),(R Z1442 u96 96),Z2636,Z3989⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1732 98),Z2872,Z4095⟩,⟨Z1058,(R u112 Z2051 112),Z3197,Z1058⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1316 82),(R Z2351 u48 48),Z3902⟩,⟨Z615,Z1490,Z2691,Z4014⟩,⟨Z924,(R u34 Z1800 34),(R (R (R Z2934 u59 59) u61 61) u185 185),Z4141⟩,⟨(R u82 Z1107 82),(R u107 Z2094 107),Z3323,(R u82 Z1107 82)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R (R (R Z1367 u31 31) u59 59) u155 155),Z2375,Z3926⟩,⟨Z653,(R u32 Z1512 32),Z2733,Z4034⟩,⟨Z964,(R u39 Z1866 39),Z2977,Z4157⟩,⟨(R u119 Z1159 119),(R u98 Z2148 98),Z3505,(R u119 Z1159 119)⟩⟩⟩,⟨⟨⟨Z88,Z1245,(R u112 (R u107 Z2256 107) 112),Z3697⟩,⟨(R u65 Z447 65),(R u32 Z1411 32),(R u98 (R u82 Z2586 82) 98),Z3955⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),(R u34 (R u1 Z1666 1) 34),Z2800,Z4062⟩,⟨(R u82 Z1012 82),(R u98 Z1948 98),(R (R (R Z3094 u59 59) u64 64) u188 188),(R u82 Z1012 82)⟩⟩,⟨⟨Z173,Z1280,Z2307,Z3847⟩,⟨(R Z536 u43 43),Z1447,Z2653,Z3998⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1739 98),(R (R (R Z2881 u55 55) u64 64) u184 184),Z4099⟩,⟨Z1070,(R u112 Z2055 112),(R (R (R Z3201 u61 61) u64 64) u190 190),Z1070⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1325 82),(R u112 Z2359 112),Z3911⟩,⟨(R u15 Z622 15),(R Z1498 u125 125),Z2697,Z4018⟩,⟨Z936,(R u34 Z1811 34),Z2948,Z4145⟩,⟨(R u82 Z1120 82),(R u107 Z2106 107),Z3328,(R u82 Z1120 82)⟩⟩,⟨⟨(R u39 Z319 39),Z1381,(R u112 (R u80 Z2476 80) 112),Z3933⟩,⟨(R Z665 u79 79),(R u32 Z1516 32),Z2753,Z4042⟩,⟨(R u18 Z971 18),Z1887,Z2992,Z4161⟩,⟨Z1182,(R u98 Z2157 98),Z3524,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u32 Z1197 32),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3555⟩,⟨Z406,(R (R Z1393 u95 95) u123 123),Z2513,Z3938⟩,⟨(R (R Z695 u16 16) u142 142),Z1535,Z2762,Z4047⟩,⟨(R u18 Z983 18),(R u34 Z1906 34),Z3003,Z4166⟩⟩,⟨⟨(R u1 Z102 1),Z1256,(R u112 Z2262 112),Z3765⟩,⟨(R Z483 u2 2),Z1423,(R (R (R Z2619 u55 55) u59 59) u179 179),Z3960⟩,⟨(R u112 (R u80 Z821 80) 112),(R u98 (R u65 Z1694 65) 98),(R u127 (R u119 Z2841 119) 127),Z4087⟩,⟨Z1038,(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),(R (R Z3118 u123 123) u128 128),Z1038⟩⟩,⟨⟨Z194,(R u18 Z1290 18),(R (R Z2326 u111 111) u125 125),Z3868⟩,⟨(R u107 Z554 107),(R (R (R Z1469 u31 31) u61 61) u157 157),Z2670,Z4007⟩,⟨(R u82 Z909 82),(R u39 Z1752 39),Z2897,Z4126⟩,⟨(R u18 Z1077 18),Z2070,(R (R Z3226 u125 125) u128 128),(R u18 Z1077 18)⟩⟩,⟨⟨(R u15 Z302 15),Z1343,Z2365,Z3916⟩,⟨(R u15 Z632 15),(R u32 Z1503 32),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4027⟩,⟨Z948,(R u98 Z1829 98),(R (R Z2964 u123 123) u125 125),Z4150⟩,⟨Z1132,(R u34 Z2122 34),Z3489,Z1132⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1205,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3602⟩,⟨(R u1 Z421 1),(R u32 Z1399 32),Z2539,Z3944⟩,⟨(R u80 Z709 80),(R Z1552 u96 96),Z2778,Z4052⟩,⟨(R u82 Z999 82),(R u34 Z1917 34),Z3016,(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z118 65),Z1264,(R u112 Z2268 112),Z3795⟩,⟨(R Z510 u66 66),Z1436,(R u119 Z2627 119),Z3984⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R Z1729 u2 2) 34),(R u119 (R Z2855 u103 103) 119),Z4092⟩,⟨Z1048,(R u39 Z2014 39),(R (R Z3122 u123 123) u128 128),Z1048⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1303 18),Z2335,Z3899⟩,⟨(R (R Z588 u16 16) u140 140),Z1478,Z2681,Z4011⟩,⟨(R u82 (R Z916 u66 66) 82),(R u107 Z1792 107),Z2921,Z4130⟩,⟨(R u18 Z1087 18),(R Z2088 u43 43),Z3318,(R u18 Z1087 18)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R (R (R Z1363 u31 31) u59 59) u155 155),(R u112 Z2370 112),Z3922⟩,⟨Z650,Z1508,(R u119 Z2727 119),Z4031⟩,⟨Z960,(R u98 Z1841 98),Z2969,Z4154⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),(R u34 Z2135 34),Z3496,(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1236,(R u107 Z2253 107),Z3639⟩,⟨(R u65 Z440 65),Z1404,(R u34 (R u18 Z2561 18) 34),Z3951⟩,⟨(R u15 Z735 15),(R (R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64) u160 160),Z2793,Z4059⟩,⟨(R u82 Z1009 82),(R u98 Z1937 98),Z3091,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1273,(R (R (R Z2299 u47 47) u61 61) u173 173),Z3813⟩,⟨(R u15 Z518 15),(R Z1443 u96 96),(R Z2644 u123 123),Z3990⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1735 98),Z2875,Z4096⟩,⟨Z1063,(R u112 Z2052 112),(R (R (R Z3198 u61 61) u64 64) u190 190),Z1063⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1319 82),(R u112 Z2356 112),Z3905⟩,⟨Z618,(R (R Z1495 u95 95) u125 125),Z2693,Z4015⟩,⟨Z926,(R u34 Z1801 34),(R (R (R Z2935 u59 59) u61 61) u185 185),Z4142⟩,⟨(R u82 Z1109 82),Z2096,Z3324,(R u82 Z1109 82)⟩⟩,⟨⟨(R u39 Z316 39),Z1369,Z2380,Z3927⟩,⟨Z654,(R u32 Z1513 32),Z2736,Z4036⟩,⟨Z966,(R u39 Z1867 39),Z2978,Z4158⟩,⟨(R u119 Z1168 119),(R u98 Z2151 98),Z3506,(R u119 Z1168 119)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1247,(R u107 Z2257 107),Z3704⟩,⟨(R u65 Z449 65),(R u32 Z1412 32),(R u98 (R u82 Z2587 82) 98),Z3956⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R u34 (R u1 Z1668 1) 34),Z2802,Z4063⟩,⟨Z1021,(R u98 Z1949 98),(R (R (R Z3096 u59 59) u64 64) u188 188),Z1021⟩⟩,⟨⟨Z174,Z1282,Z2309,Z3848⟩,⟨(R u107 Z542 107),Z1452,Z2655,Z4003⟩,⟨(R u82 Z902 82),(R u98 Z1740 98),(R (R (R Z2883 u55 55) u64 64) u184 184),Z4100⟩,⟨Z1072,Z2056,Z3220,Z1072⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1329 82),Z2361,Z3912⟩,⟨Z625,(R (R Z1499 u95 95) u125 125),Z2699,Z4020⟩,⟨Z937,(R u34 Z1813 34),Z2958,Z4146⟩,⟨(R u82 Z1121 82),Z2109,Z3412,(R u82 Z1121 82)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R Z1388 u95 95),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3934⟩,⟨(R Z666 u79 79),Z1525,Z2755,Z4043⟩,⟨(R u18 Z972 18),Z1898,Z2994,Z4162⟩,⟨(R u32 Z1184 32),(R u98 Z2160 98),Z3545,(R u32 Z1184 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
