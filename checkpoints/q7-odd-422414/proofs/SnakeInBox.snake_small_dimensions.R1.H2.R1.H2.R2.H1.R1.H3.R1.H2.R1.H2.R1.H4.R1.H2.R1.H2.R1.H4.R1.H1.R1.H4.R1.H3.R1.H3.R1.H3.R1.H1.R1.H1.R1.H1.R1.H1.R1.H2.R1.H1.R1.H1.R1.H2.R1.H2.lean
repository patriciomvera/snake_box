import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2500260 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 136355548954736) (lf 90119) (lf 90119)) (lf 129204361715851) (lf 62128917192777) (lf 1056863)) (node (lf 9961593105863866925062) (lf 8855301943827497320616) (lf 16711950489) (lf 3522871)) (node (lf 118209782161559) (lf 1414163272303001642) (lf 66528037642343) (lf 3178861)) (node (lf 123708011454617) (lf 1035941177416278150) (lf 1135039063399170220) (lf 136351119769646))) (node (node (lf 13355786375) (lf 15906250925) (lf 15101206729) (lf 3195139)) (node (lf 936845490254889096) (lf 102266662445202) (lf 139103322218701) (lf 3178821)) (node (lf 1946378259) (lf 35738222026781) (lf 136905372803273) (lf 3252619)) (node (lf 56628540137479) (lf 58829174317131) (lf 1085497268139327664) (lf 123157785346106))) (node (node (lf 5033287691) (lf 96218744414351) (lf 14832804051) (lf 3244315)) (node (lf 14161207443) (lf 31339772796951) (lf 14967038159) (lf 3211601)) (node (lf 720662262378037388) (lf 11806492703664571351088) (lf 130307900137643) (lf 3408255)) (node (lf 3288670247) (lf 7315628109) (lf 139104933028021) (lf 1687630))) (node (node (lf 11610988683) (lf 106114751783085) (lf 14430036119) (lf 3309863)) (node (lf 1677910023) (lf 35737953558569) (lf 7181492323) (lf 3490145)) (node (lf 6509830173) (lf 56630687899719) (lf 13429734148749316948012) (lf 136349643374616)) (node (lf 58827026571307) (lf 114912858300559) (lf 16846250171) (lf 1917034)))) (node (node (node (lf 1204363) (lf 1053937981860438154) (lf 132505178595533) (lf 8658067577)) (node (lf 13892706439) (lf 3959857203) (lf 1117010369560772760) (lf 3391803)) (node (lf 963853893275631750) (lf 102816351084699) (lf 66527500754985) (lf 3375473)) (node (lf 160532187676712) (lf 7047028807) (lf 62129454063665) (lf 117659958689846))) (node (node (lf 11208417415) (lf 26941189349415) (lf 5839167571) (lf 3326211)) (node (lf 1812127763) (lf 4094074931) (lf 139103053652125) (lf 3342661)) (node (lf 3959644171) (lf 68723570860077) (lf 1117020816129196200) (lf 3449251)) (node (lf 100617059377319) (lf 129206509478091) (lf 203417436569682) (lf 136351925076026))) (node (node (lf 9597722763) (lf 96768768655502) (lf 16443482325) (lf 3440927)) (node (lf 7748434236364146507923) (lf 1396146674501828630) (lf 106390194929471084095471648) (lf 3277139)) (node (lf 990878240020267148) (lf 1581232) (lf 138004481532075) (lf 3539327)) (node (lf 3288670217) (lf 13758980237) (lf 136355885252788) (lf 131955220676686))) (node (node (lf 13758603405) (lf 11879702697) (lf 14430150809) (lf 3359023)) (node (lf 3691175955) (lf 66524279136281) (lf 1892455) (lf 3309923)) (node (lf 35736342732825) (lf 12027664488512367419398) (lf 132507057873101) (lf 105563585773596)) (node (lf 58827026554891) (lf 999913480378728646) (lf 14020102025498824900700) (lf 126458870415456)))) (node (node (node (lf 1543626759) (lf 4094009387) (lf 14027448521) (lf 8658034801)) (node (lf 927837190347636870) (lf 3691405331) (lf 53332555767837) (lf 3350935)) (node (lf 10330428900450345598984) (lf 102816283967642) (lf 13282196222757367775272) (lf 3359091)) (node (lf 12081004712) (lf 15638012103) (lf 13577380161131920359472) (lf 128655075131446))) (node (node (lf 10268778631) (lf 11142049619144025096206) (lf 118211795902611) (lf 3482023)) (node (lf 5570256915) (lf 4094074901) (lf 6510338135) (lf 3162443)) (node (lf 85772310036618) (lf 35738221912093) (lf 58830516477995) (lf 3219847)) (node (lf 100617059360903) (lf 128656552321162) (lf 2007157) (lf 1572928))) (node (node (lf 10403045515) (lf 62125695688749) (lf 47834326425623) (lf 3178789)) (node (lf 99516339626131) (lf 100617260679318) (lf 123710025212065) (lf 3424599)) (node (lf 1812127759) (lf 696397) (lf 1126029664986939562) (lf 105563317338136)) (node (lf 11342766217) (lf 15906480269) (lf 1693423836756607080) (lf 123159664394326))) (node (node (lf 1171471) (lf 16174686383) (lf 16711868617) (lf 3244337)) (node (lf 5838659591) (lf 66524816023593) (lf 1612345848116068390) (lf 3457383)) (node (lf 10805813401) (lf 127007486189767) (lf 139104396091597) (lf 123155772080156)) (node (lf 10994736881380184383498) (lf 999913480378695822) (lf 139105067245805) (lf 138553498501216)))) (node (node (node (lf 4764917767) (lf 11879686315) (lf 132506252353741) (lf 8657969217)) (node (lf 792721504878035080) (lf 100617462112403) (lf 68725718491165) (lf 3473729)) (node (lf 10805780629) (lf 1126002723126591642) (lf 132506789404841) (lf 3228021)) (node (lf 56628540153895) (lf 14027399305) (lf 132506990739664) (lf 105565599039546))) (node (node (lf 900812294652502150) (lf 1360112928808026126) (lf 6241820755) (lf 3244303)) (node (lf 12013707411) (lf 16443154581) (lf 778327) (lf 3342667)) (node (lf 1286173) (lf 1581121) (lf 1630361895557480490) (lf 3441021)) (node (lf 819750800968704134) (lf 6241755211) (lf 8389566517) (lf 131954281152576))) (node (node (lf 13624369291) (lf 62126769446957) (lf 12617996332616565440534) (lf 3309861)) (node (lf 954848893111279762) (lf 12282282134) (lf 15101305041) (lf 3293533)) (node (lf 1288081172219478030) (lf 1745101) (lf 62129722712141) (lf 123155503644696)) (node (lf 15637749897) (lf 12322848423588720623686) (lf 16712114409) (lf 136353804124246))) (node (node (lf 3154239495) (lf 12953460905) (lf 15101239449) (lf 3326259)) (node (lf 100615582834835) (lf 33539064487979) (lf 127558852821158) (lf 3342697)) (node (lf 15100813469) (lf 118211393151111) (lf 1135039063399416012) (lf 136349911810076)) (node (lf 102815948431499) (lf 62127843434573) (lf 139105000128748) (lf 138553901154406))))) (node (node (node (node (node (lf 141838208024582) (lf 138554572243056) (lf 141838208024582) (lf 141838208024582)) (lf 129205167022219) (lf 12396644407632502292552) (lf 25636634718)) (node (lf 11745222795) (lf 1466419) (lf 16711753881) (lf 3211577)) (node (lf 118209782145171) (lf 1414163272303001626) (lf 62129454243913) (lf 3244397)) (node (lf 15101075617) (lf 1035945575462789254) (lf 1974385) (lf 102266795671606))) (node (node (lf 10134610055) (lf 15906218125) (lf 16174948553) (lf 3227907)) (node (lf 936845490254872712) (lf 102266796662930) (lf 123709890863261) (lf 3195205)) (node (lf 1946378251) (lf 68723839311931) (lf 136905372803241) (lf 3375481)) (node (lf 10846928735012546469894) (lf 58829174300683) (lf 7852548147) (lf 126456320278586))) (node (node (lf 2885902347) (lf 792729753094504590) (lf 1810645) (lf 3293467)) (node (lf 12013756563) (lf 31339772698647) (lf 123160269340878) (lf 3260753)) (node (lf 8117288054694580748428) (lf 11806492703664571351072) (lf 138004481728715) (lf 3441023)) (node (lf 3825541159) (lf 14027432139) (lf 136905641074869) (lf 123159127523406))) (node (node (lf 13758472331) (lf 11879702701) (lf 999917328870719638) (lf 3162411)) (node (lf 3691192343) (lf 35737953558553) (lf 194620672491619) (lf 3514795)) (node (lf 4362346521) (lf 56630687948871) (lf 13429788191944845393964) (lf 138548666662936)) (node (lf 58827831877675) (lf 114912858267791) (lf 138555311341754) (lf 1966192)))) (node (node (node (lf 9799024774) (lf 1053944578930204810) (lf 14027448525) (lf 8658067569)) (node (lf 13892968591) (lf 3557187603) (lf 1117015867118911640) (lf 3506491)) (node (lf 963870385950048390) (lf 138001260109995) (lf 66528037642313) (lf 3441009)) (node (lf 1417385) (lf 7047094345) (lf 13577380161132188991568) (lf 1490998))) (node (node (lf 13355901063) (lf 26941189349391) (lf 5704933395) (lf 3350935)) (node (lf 3422740499) (lf 7852171315) (lf 1135030266232471756) (lf 3162439)) (node (lf 10404224881745549475850) (lf 68723570860061) (lf 1117024664621220008) (lf 3473785)) (node (lf 127005338443943) (lf 113813212455051) (lf 203417436569650) (lf 138550948364346))) (node (node (lf 10403029131) (lf 96218677297294) (lf 14832803989) (lf 3473695)) (node (lf 86321931657363) (lf 1396146674501730326) (lf 12987084341976450596896) (lf 3293523)) (node (lf 990879889489035404) (lf 1581216) (lf 1126029664987136202) (lf 85772107743256)) (node (lf 7046832169) (lf 14832771277) (lf 138554908508340) (lf 136353267253326))) (node (node (lf 13758734477) (lf 132503030849705) (lf 15101255881) (lf 3457327)) (node (lf 5838659603) (lf 35737953542169) (lf 57731273482279) (lf 3342691)) (node (lf 53328528777241) (lf 12027736546106405347334) (lf 132507057873069) (lf 113260167282716)) (node (lf 58827831861259) (lf 8191291231262545068174) (lf 14020102025498824900668) (lf 128657893703776)))) (node (node (node (lf 2617368583) (lf 4094042157) (lf 132506252353743) (lf 8658034785)) (node (lf 11879587983) (lf 3959840787) (lf 68725987057741) (lf 3375425)) (node (lf 10268893333) (lf 137451504287914) (lf 13282196226605859799080) (lf 3391859)) (node (lf 1368103) (lf 13490512009) (lf 132507057856689) (lf 131953610063926))) (node (node (lf 92919001325703) (lf 1360113478899417126) (lf 14363033811) (lf 3514795)) (node (lf 5570453523) (lf 7852236853) (lf 6510338127) (lf 3195211)) (node (lf 102265051635858) (lf 68723839311917) (lf 1630362445917470794) (lf 3375485)) (node (lf 127005875364007) (lf 128656686538890) (lf 8389599349) (lf 123158187999296))) (node (node (lf 11476787339) (lf 35737416622121) (lf 1540282755446358086) (lf 3195173)) (node (lf 99516339658901) (lf 12282380454) (lf 15101321425) (lf 3490135)) (node (lf 1288081172622163990) (lf 178126521466952) (lf 1126029114627145898) (lf 113259898847256)) (node (lf 15637749927) (lf 8707854109071898132620) (lf 13872528070710125199416) (lf 126458199326806))) (node (node (lf 3154239499) (lf 12953460909) (lf 14430052505) (lf 3162419)) (node (lf 5838921751) (lf 66524816023577) (lf 1612345298024710182) (lf 3178857)) (node (lf 106113677893785) (lf 113812943986823) (lf 139104396091565) (lf 126454307012636)) (node (lf 102816082665643) (lf 999912930287337614) (lf 139105067245789) (lf 128658296356966)))) (node (node (node (lf 4765048839) (lf 11611234445) (lf 15101206733) (lf 8657838145)) (node (lf 936836692953890952) (lf 102816485367955) (lf 12839492372788570325020) (lf 3506497)) (node (lf 10268876937) (lf 1126002723126591642) (lf 136904835915977) (lf 3277173)) (node (lf 30239724199943) (lf 1908937) (lf 132506990739632) (lf 113262180548666))) (node (node (lf 1138699) (lf 97318524510375) (lf 7852433491) (lf 3211543)) (node (lf 14161191059) (lf 134152566751380) (lf 778319) (lf 3359055)) (node (lf 51131384569883) (lf 35738222010417) (lf 130307900334251) (lf 3539325)) (node (lf 1035923583082487942) (lf 7315497035) (lf 68727597867093) (lf 136352327729216))) (node (node (lf 13624500363) (lf 62126769446953) (lf 14430134471) (lf 3326245)) (node (lf 954862087250813074) (lf 100617260679318) (lf 15101304993) (lf 3318163)) (node (lf 1318945) (lf 14228750536) (lf 62129722712109) (lf 126454038577176)) (node (lf 1044931881915957384) (lf 12322848423588720623630) (lf 16712106216) (lf 138552827412566))) (node (node (lf 5301723143) (lf 132504104607913) (lf 16711852185) (lf 3359031)) (node (lf 118207768879251) (lf 33539064487963) (lf 127558852591782) (lf 3359083)) (node (lf 123708011454621) (lf 127007486173319) (lf 1135039063399415980) (lf 138548935098396)) (node (lf 129205167038635) (lf 53331750412361) (lf 139105000128732) (lf 131957099724906))))) (node (node (node (node (node (lf 1138823) (lf 138555109113976) (lf 1138823) (lf 1138823)) (lf 837765199746654346) (lf 12396716465226540220488) (lf 2056415)) (node (lf 13892706443) (lf 32439284441139) (lf 1117015867253227720) (lf 3277113)) (node (lf 118209782145159) (lf 1414163272302936090) (lf 62129454243881) (lf 3342701)) (node (lf 1008911880453062808) (lf 1646665) (lf 62129722695729) (lf 105565330604086))) (node (node (lf 11208351879) (lf 1062946280693907596) (lf 16175079633) (lf 3260675)) (node (lf 1204243) (lf 1482805) (lf 139103322218653) (lf 3227973)) (node (lf 3959660571) (lf 33539064504349) (lf 136904835670185) (lf 3408249)) (node (lf 10847144907794660253702) (lf 1486230763086635018) (lf 7852417075) (lf 128655343566906))) (node (node (lf 5033385995) (lf 96768768688294) (lf 2007253) (lf 3359007)) (node (lf 14161240211) (lf 30239992635415) (lf 1843297) (lf 3342673)) (node (lf 990879889489084564) (lf 11806492703664571285536) (lf 138004481728683) (lf 3473791)) (node (lf 7046766631) (lf 14832738507) (lf 138555110105300) (lf 126457662455886))) (node (node (lf 112710479093899) (lf 132503030849709) (lf 15101255893) (lf 3244331)) (node (lf 5838675991) (lf 66524816023607) (lf 1884387) (lf 3539297)) (node (lf 6509830169) (lf 56630151012359) (lf 13429788193594314162220) (lf 100066027552796)) (node (lf 32438747488267) (lf 122609573945487) (lf 2072701) (lf 2031736)))) (node (node (node (lf 1105927) (lf 1417261) (lf 123709085573321) (lf 8658067553)) (node (lf 113811198697611) (lf 32439284424723) (lf 1810525) (lf 3522875)) (node (lf 1253401) (lf 138001260109979) (lf 66528037642281) (lf 3457393)) (node (lf 1482921) (lf 14027399367) (lf 13577380161132188991536) (lf 123157516910646))) (node (node (lf 13356032135) (lf 26941189316623) (lf 5839151123) (lf 3416479)) (node (lf 5570224147) (lf 4094107701) (lf 1008927826794610844) (lf 3211591)) (node (lf 102814874558611) (lf 35738221977629) (lf 1925227) (lf 3539321)) (node (lf 100616656707719) (lf 129206509461643) (lf 203417436438578) (lf 113262583201856))) (node (node (lf 11476770955) (lf 1450033) (lf 16443416725) (lf 3490079)) (node (lf 99516071190675) (lf 1396146124410372118) (lf 15101321437) (lf 3342675)) (node (lf 2214813719) (lf 12953452704) (lf 1126029664987136170) (lf 100065759117336)) (node (lf 7046897705) (lf 15906513101) (lf 2039929) (lf 138552290541646))) (node (node (lf 112711552966797) (lf 12953460911) (lf 16711950551) (lf 3522863)) (node (lf 47832446984211) (lf 66524816023605) (lf 1612345848116297798) (lf 3359079)) (node (lf 53330676293661) (lf 12027736550504451858438) (lf 139104127639757) (lf 117658213859356)) (node (lf 10994520702001000833034) (lf 936862535504150670) (lf 14020102025498824769596) (lf 131956428636256)))) (node (node (node (lf 4764852231) (lf 7315267629) (lf 15101206735) (lf 8658034753)) (node (lf 14027202701) (lf 11289668611578937106450) (lf 53332555702301) (lf 3408193)) (node (lf 10805780631) (lf 137451504287898) (lf 136905372803303) (lf 3424627)) (node (lf 30239724216359) (lf 1712329) (lf 132507057660081) (lf 136351656640566))) (node (node (lf 11342651529) (lf 1360113478899417102) (lf 117661972979858) (lf 3547567)) (node (lf 10134659219) (lf 12148170901) (lf 794719) (lf 3244363)) (node (lf 102265051635850) (lf 68723839311901) (lf 1630362445917470762) (lf 3391869)) (node (lf 127005338427527) (lf 1679437) (lf 8121131093) (lf 126456722931776))) (node (node (lf 13624270987) (lf 62125695688745) (lf 1540282755446358038) (lf 3227941)) (node (lf 117108525703317) (lf 12282380438) (lf 15101321377) (lf 3195229)) (node (lf 1288081172622163982) (lf 1679561) (lf 1941613) (lf 117657945423896)) (node (lf 11879653513) (lf 1695823) (lf 1693423836756607032) (lf 128657222615126))) (node (node (lf 5301723147) (lf 132504104607917) (lf 16711868569) (lf 3277107)) (node (lf 47832446984199) (lf 94300641405253634983526424) (lf 128108608413863) (lf 3211625)) (node (lf 123705863938201) (lf 127008023060679) (lf 132507057627309) (lf 128653330300956)) (node (lf 96218878664843) (lf 1712209) (lf 139105067180253) (lf 131956831289446)))) (node (node (node (lf 10134560903) (lf 15906218155) (lf 16174948557) (lf 3162371)) (node (lf 936845489046913160) (lf 102816619585683) (lf 139103322218709) (lf 3522881)) (node (lf 720660063086346376) (lf 35738222026805) (lf 136904835915945) (lf 3309941)) (node (lf 56628540203047) (lf 1646729) (lf 132506990543024) (lf 117660227125306))) (node (node (lf 1812062219) (lf 97318524510351) (lf 7852499029) (lf 3375385)) (node (lf 10403111059) (lf 1499191) (lf 15101321431) (lf 3457359)) (node (lf 121506840682651) (lf 35738222010401) (lf 138004616011979) (lf 3359103)) (node (lf 1035927981128999046) (lf 6241787981) (lf 13724936103172250435636) (lf 138551351017536))) (node (node (lf 7453250302387237781643) (lf 11216124826914795126824) (lf 14430134423) (lf 3162407)) (node (lf 1237015) (lf 35737953558581) (lf 1013431976714698912) (lf 3375457)) (node (lf 2214830105) (lf 1630279) (lf 68726792478797) (lf 128653061865496)) (node (lf 1400875) (lf 12322848423588720590862) (lf 16980599019) (lf 1835104))) (node (node (lf 43433863536647) (lf 16174686377) (lf 16711950537) (lf 3424567)) (node (lf 100615582834823) (lf 33539064422427) (lf 127008761233574) (lf 3391851)) (node (lf 12953329817) (lf 127008023044231) (lf 1080994218401956012) (lf 1425454)) (node (lf 102816082649227) (lf 62128917192783) (lf 139105000063196) (lf 136355146301546))))) (node (node (node (node (lf 1204359) (lf 1053944579064430763) (lf 123709085573325) (lf 2048222)) (node (lf 11745222791) (lf 3691421747) (lf 1008923978503880856) (lf 3359035)) (node (lf 819738705199775878) (lf 1414162721943142426) (lf 66527500755017) (lf 3285391)) (node (lf 368681) (lf 5436416071) (lf 62129722499121) (lf 113261912113206))) (node (node (lf 13355835527) (lf 1433647) (lf 1728595) (lf 3293443)) (node (lf 1812111379) (lf 3825639475) (lf 139103053717661) (lf 3293509)) (node (lf 3959644179) (lf 68723570860085) (lf 1080992019110232232) (lf 3424633)) (node (lf 10847144912192706764806) (lf 1486246156249423882) (lf 6644457523) (lf 131953878499386))) (node (node (lf 5033517067) (lf 96768768688270) (lf 1745045) (lf 3408159)) (node (lf 14161436819) (lf 1396146674501828646) (lf 12987084341976450695200) (lf 3162451)) (node (lf 990879889489084556) (lf 11806492703664302850080) (lf 129207851638955) (lf 3506559)) (node (lf 3825606697) (lf 15906480331) (lf 138555110105268) (lf 128656685744206))) (node (node (lf 11611119757) (lf 106114751783081) (lf 16711868629) (lf 3309867)) (node (lf 47832447000599) (lf 66524279136297) (lf 1917155) (lf 3162467)) (node (lf 6510092321) (lf 56630687883271) (lf 139104396091627) (lf 102265050841116)) (node (lf 58827831894059) (lf 122609439694991) (lf 68726792364093) (lf 2064508)))) (node (node (node (lf 1006706695) (lf 3288703019) (lf 132505178595529) (lf 8658067521)) (node (lf 113811198697607) (lf 3959873587) (lf 68725987057749) (lf 3277117)) (node (lf 10330428900450345598996) (lf 138001260044443) (lf 13282160193960348811304) (lf 3482023)) (node (lf 1482925) (lf 1646791) (lf 13577380161132188794928) (lf 126456051843126))) (node (node (lf 7305658333200028598407) (lf 25841409253391) (lf 1522263958689046546) (lf 3449251)) (node (lf 3422773267) (lf 7852204085) (lf 1826911) (lf 3342663)) (node (lf 102814874558603) (lf 68723839311925) (lf 59930565173291) (lf 3187075)) (node (lf 127005875314855) (lf 113263389532298) (lf 203416228479026) (lf 117660629778496))) (node (node (lf 13624254603) (lf 35737416622125) (lf 1761367) (lf 3522847)) (node (lf 117108257235091) (lf 100617327796375) (lf 123710025212113) (lf 3359063)) (node (lf 2214813711) (lf 12953452704) (lf 1062978719843958954) (lf 102264782405656)) (node (lf 11879653543) (lf 15906611405) (lf 66528306077753) (lf 1753174))) (node (node (lf 918828892453707914) (lf 132504104607919) (lf 15101255833) (lf 3211569)) (node (lf 3691175943) (lf 35737953443865) (lf 1612345848116297766) (lf 3424615)) (node (lf 53330676293657) (lf 118211393167559) (lf 139104127639725) (lf 1277980)) (node (lf 10994736874783114616842) (lf 999913480378728590) (lf 14020102025498287898684) (lf 136354475212896)))) (node (node (node (lf 2617434119) (lf 7315365933) (lf 16174948559) (lf 8657969249)) (node (lf 14027202721) (lf 102816619602099) (lf 68725987057693) (lf 3440961)) (node (lf 10268893321) (lf 137451504222362) (lf 132506789404873) (lf 3178869)) (node (lf 56628003282983) (lf 15638077641) (lf 132506789224625) (lf 138550679928886))) (node (node (lf 13490135177) (lf 1360113478899384334) (lf 14228807826) (lf 3383707)) (node (lf 10403094675) (lf 16443154611) (lf 6376054863) (lf 3293515)) (node (lf 102264984453258) (lf 95509714816837451367415836) (lf 1630362445917274154) (lf 3416479)) (node (lf 127005875298439) (lf 5436448843) (lf 8121131061) (lf 128655746220096))) (node (node (lf 11476885643) (lf 62126769446959) (lf 1540282755446259734) (lf 3260709)) (node (lf 117110136316053) (lf 100617260679318) (lf 123710025113761) (lf 3244381)) (node (lf 1288081172622131214) (lf 1745097) (lf 68727060930667) (lf 1245208)) (node (lf 15637815465) (lf 43435743043599) (lf 1693423836756508728) (lf 131955757547606))) (node (node (lf 43433863536651) (lf 16174686381) (lf 16711950549) (lf 3309875)) (node (lf 84023517546404981246148614) (lf 1531963) (lf 127558852821190) (lf 3309929)) (node (lf 12953329821) (lf 127008023109831) (lf 139104127393965) (lf 131951865233436)) (node (lf 129204361732267) (lf 53331750412365) (lf 1139548161054703836) (lf 136354877866086)))) (node (node (node (lf 11208302727) (lf 11879686285) (lf 132506252353737) (lf 3187075)) (node (lf 936845490254889100) (lf 100067639189650) (lf 123709890928797) (lf 3547567)) (node (lf 1269787) (lf 35738222026797) (lf 128108608430249) (lf 3342709)) (node (lf 56628003266567) (lf 1663051) (lf 132506722107568) (lf 1523770))) (node (node (lf 2885804043) (lf 97318524477583) (lf 1745107) (lf 3490073)) (node (lf 12013723795) (lf 31339772796967) (lf 15101321423) (lf 3490127)) (node (lf 86322065875085) (lf 35737953509409) (lf 138004616011947) (lf 3383707)) (node (lf 1384489) (lf 7315529805) (lf 139104933028053) (lf 117661569302606))) (node (node (lf 10537246859) (lf 11216124835161333661736) (lf 14967038103) (lf 3211559)) (node (lf 1677910035) (lf 66524279136309) (lf 1859683) (lf 3440993)) (node (lf 4362346525) (lf 47834058006599) (lf 68726792478765) (lf 131951596797976)) (node (lf 32438747504683) (lf 12322848423038629232654) (lf 16980598971) (lf 1884262))) (node (node (lf 5301985295) (lf 16174817457) (lf 15101141145) (lf 3506487)) (node (lf 118207768879239) (lf 32439015923739) (lf 1908841) (lf 3457387)) (node (lf 15100813465) (lf 963883583378350214) (lf 1135037413930401964) (lf 131953073193006)) (node (lf 129205167055019) (lf 62128917192781) (lf 139104597410012) (lf 138554169589866))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xfba403c39506b5 0x1bb2404c3f3071a 0x1cfc32246ed8e7e 0x1fba406c6931017) (w 0x1a4a407c7e90a02 0x102c1f748118e7e 0x18d434e48138116 0x205639487268d3b)) (q (w 0xe5424548178d2e 0x11ce239835a9033 0x1b7a40dc73f0cd1 0x132c36fc7270e52) (w 0x12d426547278baa 0x174240fc167103b 0x202c36e48218a02 0x180a412c1571047))) (q (q (w 0x1c8a413c6370e7a 0x1cfc39e48298e7e 0x20b630186dd1057 0x1bb4391482f8996) (w 0x20c6280882109da 0x1bc2343c73f0d0d 0x20ce27986f18c62 0x180c415c82b0e45)) (q (w 0x20a6414867a906b 0x201a41bc1d30a55 0x20ee1f888398786 0x20f639e873f0e11) (w 0xd6a41fc6030b22 0x193a420c40b0822 0x1c8438148438c6a 0x92a422c5630caa)))) (q (q (q (w 0x674119484783fe 0x47c0ee83169093 0x19a40aa82351097 0xb6231bc6370c8a) (w 0x19a607e86458362 0x180a426c257068d 0x18d43a4484f8e8e 0x1dda327c64f0c06)) (q (w 0xd741f848518642 0x2156190876e90a7 0x3e416a48578686 0x216e06e82d490b3) (w 0x1f7241dc83b07e5 0x79c11a485d896a 0x218636e84ca90bf 0x218e3e783770fbd))) (q (q (w 0x19ca432c41507e1 0xb9416346738e5e 0x21a61d583e890cf 0x1632435c3230681) (w 0xe212ac2550a1a 0x1814434486d803e 0x21be2b3859890d3 0x13e241cc43f1071)) (q (w 0x159c2a548718366 0xd14406815690e7 0x21de2ef831490eb 0x1a6c370c6e30dc1) (w 0x1af638786bc90f3 0x19f235fc6e30d7d 0x1cdc34a462f8c5e 0x1cdc344467d8e6a))))) (q (q (q (q (w 0x1fc243dc6470d2b 0x186c3d8487d8c1e 0x4bc005487f8fba 0x1e7c441c12d1103) (w 0xd4c31586a8910b 0xddc1f448878cb6 0x1d0e3a186029113 0xd6c250840709b9)) (q (w 0x222e25f847f08f2 0x2236250849d06b5 0x223e2fe82210699 0xd12239c46908e5) (w 0x222c3e0487990f2 0x224e318866a9123 0x4ce09a80090265 0x19ea09ac40706b5))) (q (q (w 0x205c2ea467b8e7e 0x225e33d8692912b 0x1b4244cc6330cfd 0x115c32486d18e52) (w 0x1b3e39f86ce9137 0xb3244ec62f0c91 0x227e147864d1132 0x1d12085c0bd0215)) (q (w 0x2286301866b0e1e 0x18d433648a3846e 0x229614782cc8cdb 0x1cd2453c6cf0db9) (w 0x18cc32648a98e6e 0x1ecc17287ee8c67 0x1cc4329464d8f1a 0x642341c1890d06)))) (q (q (q (w 0x1a841a948ab84c2 0x624315865a915b 0x18b438985ac8c57 0x22be028824a8cb7) (w 0x22aa458c5df0c0d 0x15c18948ab84ce 0x177c18b48b3862a 0x22de0fe800a916b)) (q (w 0x62245cc26f0691 0x12fc3034845908a 0x22f625884c89177 0x1aee36e873f0d75) (w 0x1fba45fc41f1119 0x1eea460c6110c2e 0x1fba461c7b30c26 0x230e461861b0c2a))) (q (q (w 0xd2a462c2750699 0x192c0ab48c78302 0xd6a335c66b0c62 0x101c26e83e9078a) (w 0x232e25c87ce9193 0x1dea466c1b30495 0x1cf2467c3230642 0x1cf630183451022)) (q (w 0xc843b94811866a 0xcd43ff48d18f46 0x140427848d38eea 0x1a0e34182f491ab) (w 0x18140fe88af062d 0x235e27087ea915f 0x23446cc1fd048d 0x19ae335823691b7)))))) (q (q (q (q (q (w 0x16742cd83970a51 0x237e15b82a091bb 0x1d1a470c1250ee5 0x193c0ab47478dc6) (w 0x1fb4309880091c7 0xa7416a48c19182 0xe6c2cf48e581f2 0x18c438648e7872a)) (q (w 0x1642a884e68c63 0x23a61e685808e1b 0x1c8c37dc73f0df5 0x23b61bd83f091d7) (w 0xec238ac7290e29 0x23be1f883f30786 0x15fa388c73f0e21 0x1cfe2cf859b079a))) (q (q (w 0xd0a478c5b30bd9 0x1f7a33ec5ed0cfa 0x23d63c588f3833a 0x187247bc7230bad) (w 0xc32888f98e5e 0x7840f488fb8312 0x23fe2da85d491fb 0x1c8a389c7370e25)) (q (w 0x79c11c49018e22 0x1ff417287b69207 0x187c30e8002920b 0x187e1c683828c3b) (w 0xfc2483c2190691 0x16cc2d649098056 0xfcc30f83ee9217 0x243627085388c3f)))) (q (q (q (w 0xb22487c2190415 0xb943b04911851e 0x9ec1a4491385c6 0x1ea40f38780922b) (w 0x245e207835a8f03 0x1a3248cc28f060d 0xba42ea46358c6a 0x246e0ce84f28d1b)) (q (w 0x247602b80590aa5 0x247e02980550aa5 0x175a490c2e5068d 0x159c2a649238a02) (w 0x249e22484ac924b 0x17ea344c6891231 0x159c2fb49198b62 0x24ae22285c89253))) (q (q (w 0x1bfa496c2b70bf5 0x73c12346ff8e1e 0x1bf639b86fc8e1f 0x15f2497c40f07e1) (w 0x15542fe45958b2a 0x24ce31a83009263 0x1a2249ac5170b31 0x11242fe462d8c5a)) (q (w 0x1b1e39786c68d13 0x1f32358c72f0d61 0x180449149378b66 0x24e62ab85ee9247) (w 0xd6a49dc2e90f75 0x24f6231836f08ca 0xe06231838f0701 0x11ac49e843f06b5))))) (q (q (q (q (w 0x24fe2ab858e927b 0xfca377c7290ddd 0xcac3b4472986ee 0xa401684629283) (w 0x2516221835a9287 0xfae012802d07d5 0x16642ce81d70a51 0x2526222835a928f)) (q (w 0x252e222839d06b5 0x2536232846b06b5 0xd6a4a7c37908c5 0x24042ea495188fa) (w 0x254e14182da9203 0x17524aac1e70f31 0x13843db49578b66 0x103409a49598f6a))) (q (q (w 0x256e4498234826b 0xd3a4aec5e10a95 0x23e4350495f849a 0x23ea350c3530006) (w 0xd6a47cc285051a 0x10fc21b4961883e 0x9c4b2c46312c7 0xd541ac848892cf)) (q (w 0x221e443818892d3 0x17da4b5c39509b9 0x186c3de496d888a 0xe3c1bf496f8c1a) (w 0x21e643c84c692e3 0x25ce25c80e502a5 0x17524bac29905a9 0x16cc415c6031056)))) (q (q (q (w 0x25e641684c692ef 0x55a4bdc87b0609 0xd0a4bec2c9113a 0xd0a4bfc60f066a) (w 0x15fa44ac615112a 0x16c42e84981879e 0x155c299498389fe 0x841c98038930b)) (q (w 0x261e28a859e8727 0x229e22b88a70995 0xd6a0b9c1730695 0x167a4c4c47f08f2) (w 0x2636126898b89fe 0x263e17983470bae 0x25824a8c47712a1 0x8844c049618832))) (q (q (w 0x6424c8c59f0b32 0x6d40d5800b03ea 0x166c2ba835a9327 0xadc189499591ce) (w 0x266641184ca932f 0x118a4cdc12502a5 0x92a4cec4c106ee 0x1441f7470f8e1e)) (q (w 0x15b42a5499f80b2 0x10042c549a18752 0x226436949a38a06 0x26664cc81529133) (w 0x3cc44dc89b02a5 0x6bc28c84f8934b 0x26a61fd84ca934f 0x115c30187470da5))))))) (q (q (q (q (q (q (w 0x26ae3a086028e8f 0xb624d6c49712f1 0x1cdc3a049af835a 0x17a439ac6030e6a) (w 0x1aa635483528e6f 0x222a3a0c7330bd5 0x5bc45349b18302 0x1b8c36949b381ce)) (q (w 0x1d1e07987468da7 0xc1c4dac6350e91 0x1a7c34043078c06 0x180c16487490d03) (w 0x26de0b789788d3f 0x26e61f7802707d1 0x26e24ddc02b07e5 0x1a0416649bd8826))) (q (q (w 0xfa44dc8382937f 0x13041c183ec9383 0x20d641a88209387 0xb4c16a80290375) (w 0x271e0798152938b 0x13b241ec83d0c05 0x30416a49c98a02 0x1a9635283529397)) (q (w 0x13dc27c802d06fd 0x273e1bd84fc939b 0x20de27b883709f9 0x27024e8c02507e1) (w 0xd6c09a89d38752 0x275e0e9852693ab 0x1742353c6a706a5 0x71428946df8dbe)))) (q (q (q (w 0xd2a4ecc4ed09e6 0x26d430149db89aa 0x277607982c8936b 0x15342a5805b075d) (w 0x26d64da830293bf 0x16624f0c44309b9 0xb8c1a349e38a2a 0xb5401482d293cb)) (q (w 0x21b60e8886c93cf 0x2082444c4c11111 0x186c40f48218c22 0x253e260894e903f) (w 0x26f2346c6130d19 0x3f44d749bd897e 0x9563088254935f 0x229a418c6111061))) (q (q (w 0x186c43c48a78962 0x266625a899890f3 0x2042464c3551191 0x185443048118c1e) (w 0x189e313800290c3 0xa314c6290005 0x188c00146218c42 0xe31280028c47)) (q (w 0x622312c6510311 0x19540c446518ca6 0x195632b81888ca7 0xd4a0c4c6590311) (w 0x1d2430143538d46 0x180e3a286028caf 0x1b9a31fc6e30c7d 0x1cbc35546598e5e))))) (q (q (q (q (w 0x1976397865c8d47 0x1b52331c72f0cc5 0x1cc435946ab8e62 0x188639886208d67) (w 0xd4a328c7310ca1 0x1c8438c43538e62 0x188e39086228dab 0x1a92329c7210ca5)) (q (w 0x1c1c36146a58e42 0xe38380028d87 0x190a32ac7070ca9 0x1b6c35b46438db6) (w 0x1b2e36d86ca8d6f 0x189a36cc6db0db1 0x1b6c35346278db6 0x19e634886788d4f))) (q (q (w 0x1652314c6910c51 0x183c4354595879a 0x1b6e25c89c68d23 0x1d1a371c0570e19) (w 0x12fc49e46e78972 0x62c294859e8e0f 0x251c386c57f0442 0x17ac19d85d28e33)) (q (w 0x18c445487230b1a 0x1c8630189ab104e 0xd0a397c01f0375 0xf3c2ce47318642) (w 0x141c28488868e8b 0x1d2602b82088e8f 0x163a435c8270d25 0x15c44a3483d907a)))) (q (q (q (w 0x271e02a83b0927b 0x15fa4f4c3f107d2 0x27ae2cc859f0442 0x55c07880eb0c51) (w 0x27be199862a93db 0xd1a4f8c6310b1d 0x30421a49f390d6 0x10d60bc84dc8183)) (q (w 0xd124fac4a30836 0x205c2eb49f78d26 0x155c41e49f9868e 0x40c082800a907b) (w 0x213c319815293f7 0x21ae435834293fb 0xfc24ffc5570e6d 0x280602a80050706))) (q (q (w 0x28164e08a038762 0x2a503c24d0691 0xa0c42d4a09804a 0x283631486f89417) (w 0x143a507c56713bd 0x2612508c6510dea 0x16cc270882111d6 0x115c038885291d7)) (q (w 0x284e14185aa90a7 0x17ea50ac11f0289 0x14544e64a178b7e 0x286e191873c9433) (w 0x118a4e5c0c71395 0xf142a54a1d886e 0x288631486ae943f 0x288e25384a906b5)))))) (q (q (q (q (q (w 0x18ac3824a258bfa 0x25b6221896c944f 0x17a20b7c16f0685 0x1c0c2b045e98aae) (w 0x28a62f086068ac3 0x13da515c27f0699 0xe342cc437586ea 0xe5c2cd4a2d8722)) (q (w 0xee41ec4a2f8b3a 0xb0414a43d9877a 0x1a9436b849a9463 0x28ce0bb8a2a8daf) (w 0x14ca51ac3c90135 0x1be251bc3c10772 0x16cc2f44a398c56 0x28f601a81da9477))) (q (q (w 0x28fe27e839109f1 0x29061ca839b10dd 0xc5a521c693068d 0x2a522c203025e) (w 0x137207dc0ff01f6 0x7ec18b40ff92c2 0x12f423280fe948f 0xd5428b89ea9493)) (q (w 0x246648c882a8a2f 0x7ba525c5b10bb5 0x1322526c6530cca 0xb40dc4a4f905a) (w 0xb62528c4f909ee 0x3ac22c4a53836e 0x15a42a54a55885a 0x2966290835a94af)))) (q (q (q (w 0x296e238846706b5 0x27321bac51b06e9 0xd6a52ec4f7071e 0x201a52fc48308f6) (w 0x1662403c4430796 0x15bc2fe4a618ad2 0x29962b6835a94c7 0xd12533c3230685)) (q (w 0x17042ed4a698646 0x29b6313866094d7 0xa7a537c5c10bf5 0x29c618983170186) (w 0x29ce312866303d9 0x29d63a187150b51 0x13c253bc29d05b5 0xa5c18a4a7989fe))) (q (q (w 0x298e2ee8a6294f7 0x64253ec5dd0c0d 0xfd42cf4a7f8b82 0x29864b08a609503) (w 0x17e2541c2770b41 0x15a41ad4a858ae6 0x2a261bb84f6950f 0x2a2e1f4838f1381)) (q (w 0x19ba546c3a906b5 0x6ea12ec25d0ca2 0x1672337c5230a2a 0x2a462b58a8f84ee) (w 0x23ea549ca1706b5 0x641b54a95807a 0x17f21b5c45508a6 0x2a5e2ee835b0ada))))) (q (q (q (q (w 0xfba494c5dd1251 0xea452b4a9980a6 0x33e06780c894af 0x18aa54dc3570959) (w 0x13ba54ec25904b6 0x174a54fc5090332 0x3cc0ab4aa1857e 0x2a961ae84ec9547)) (q (w 0x1632553c0250371 0x176c1a484ff049a 0x2aae0bb834a9553 0x1662556c3c51289) (w 0x14544448aaf878e 0xea41f44ab18812 0x245e20489169567 0xd6a4e9c35513a5))) (q (q (w 0x25b62b38a4112da 0xddc44489c707e1 0xd541ac8484938f 0x2ad61b789e8890b) (w 0x27aa386c3c70e19 0x1c344a34aaf955e 0x2ade1ae84568e1b 0x14e255cc6750529)) (q (w 0x6dc4e74abb83d6 0x6dc1bd84fa939f 0x2afe4b1899c957b 0x31606280bd1339) (w 0x2b0627b839b106d 0x17f236fc6df0995 0xfd44174ac38ae2 0x2b1e0e781b8958b)))) (q (q (q (w 0x15f2564c3cd06b5 0x16241a34acb86b2 0x205434984cb0bae 0x213c3a188270dc2) (w 0x26661fa8998959b 0x2252567c5010b21 0x223454b48958b66 0x2b461c789e8952f)) (q (w 0x27a2569c28305a5 0x2b561aa838f1482 0x2b5e14a86790d51 0x17da56cca6b0321) (w 0x11f444645f7900e 0x18d41824adb89ba 0x2b7e34082ca95bb 0x2b861ad83cf0b31))) (q (q (w 0x2542571c51509ed 0x189c38e4407880e 0x172e22285ca8e3b 0x198c0f84ae58bb6) (w 0x7f418b4ae78c4a 0xcd424b887895d3 0x2bb6179879495d7 0x922577c1ff0635)) (q (w 0x7741234af184da 0xde421f883a95e7 0x16cc3ca4af5929e 0x49c094862895ef) (w 0xbb4197834295f3 0x93c129862495f7 0x128c24f835a95fb 0xc74175834295ff)))))))) (q (q (q (q (q (q (q (w 0x93c12981889603 0x204e1d488129607 0x27de413832113ed 0x2b1a582c2f10c55) (w 0x91a563c025047e 0x7fc18b4b0784e2 0x1742585c5e11613 0x9941234b0d8b66)) (q (w 0x2c4604683f2961f 0x2c4e38781bd0495 0x175258ac02d0495 0x243c1254b1785e6) (w 0x177c2fe490f8492 0x11dc53089509633 0x2c6e138824894c3 0x181a58ec1ab09f1))) (q (q (w 0x30258fc59d0a7e 0xf1c1d740c1887e 0xf6a590c5530a9a 0x105426e46bb8d76) (w 0x2c964fa89889647 0x27e2593c61b109d 0x52a4fcc2570a02 0x6f205bc147016e)) (q (w 0x2140054b2983a6 0x912596c0891657 0x30c1894b2f8356 0x139c27e4b31862e) (w 0xde404483f09667 0x2cd6257860686f3 0x2cde3368193046d 0x237259cc2b7053d)))) (q (q (q (w 0x8d259dc18b04ca 0x2fc0054b3d8cda 0x20e641c83f0967f 0x23ea5a0c55f0bd5) (w 0x6cc16c4b438422 0x13f40e981b8968b 0x105c3f14b4789ee 0xa3c1634b4984ae)) (q (w 0x2d3621f894e9697 0x2d1a5a7c37709f9 0xa8416a4b5186ee 0xb640dd818d16a7) (w 0x67c0cb88fa96ab 0x2d5e2578a7c832f 0x16a25acc3cf0959 0x13942a74b5b89c2))) (q (q (w 0x2d7633186248a9f 0x27925afc66d0465 0x20e44ce49e584ae 0xd2241cc3770e52) (w 0x8a41804b6184ea 0x9c27e4b63858e 0xe5455a4027804a 0x64c5694ab586aa)) (q (w 0x19b431a82330602 0x2d960ce87e895a7 0xfc2497c373125d 0x27ae20789eb0722) (w 0x262a5b3c51509f1 0xc9c180498b87ea 0xb7447d4285850a 0x2da655684dc864f))))) (q (q (q (q (w 0x2cca5b5c5770bf9 0x239c5434b6d86f6 0x2dbe27087e0950f 0x6421c8c3910705) (w 0xe3c1c14b71844a 0x2dd627085aa96e7 0x154a5bbc5210b31 0xf725bcc54d078e)) (q (w 0x1fc4714b7b86c6 0x2d965b2878c96fb 0x185c1fe86bb0995 0x2dfe07984548d77) (w 0x1daa5c0c1650ead 0x15325c1c79b024a 0xff41ed4b858ad6 0x2e2612b87ac970f))) (q (q (w 0xc8c499c9330cad 0x2e3603f87ac9717 0x28225c7c6270ccd 0x2826123824500a2) (w 0x28225c8c29f0621 0x7cc5c9c3171662 0x17e422485c8972b 0xdec0174b978bfa)) (q (w 0x2e6e51f837e9733 0x17225cec35d09f9 0x7dc48746898d12 0x15cc59d4b9f8496) (w 0x2e8e2b7854c9743 0x171a5d2c5dd03ee 0x25842cf45c78d12 0x2e9e06382a08d13)))) (q (q (q (w 0xb6a5d4c4e709f1 0x17845904bab8362 0xd541ac848a975b 0x1dbc24b87e6975f) (w 0x2ece2f082089763 0x8225dac4e10f1d 0xc3c1254bb78ace 0xf3c2be4bb98c0e)) (q (w 0x64414d83109777 0x2ef611e826104ce 0x154a5d6c1ff1759 0x2ec43ee4bbf83fe) (w 0x2eee5dd85fa9783 0x6d41244bc38bf2 0x21c1214bc5804e 0x2ea62f08ba8978f))) (q (q (w 0x106e20d842106b5 0x108601180290491 0xb641698bc9967e 0xf2c44684ac9797) (w 0x2e125e6c4491446 0xe6c4eb4bcf83ee 0x2f462e589d78bb6 0x2f4e10e82210489)) (q (w 0x82a5eac3fd0991 0x16325ebc24900a6 0x2f6e12b8bd98a02 0x28c615380ab1461) (w 0x145e1ab89610a2d 0x17f25eec5670bf9 0x166a5e6c5f9179a 0x17042fc4bdf8a2a)))))) (q (q (q (q (q (w 0x186c4db4be18bbe 0xd6a4dbc4c510ba 0x79c29a4be38846 0x2f9e28e84f897cb) (w 0x4da5f4c48d0bf9 0x22c1f74beb80b2 0x1eca5f6c4bf082a 0x17fa43ec96f10fa)) (q (w 0x20cc301496f9446 0xadc5d3483389c2 0x149c2cb8246974f 0xadc1694397872e) (w 0x2fc6130834897df 0xa825f9c0530489 0x2fd616c82d3017e 0x12745fbc57d0bfd))) (q (q (w 0x2fcc124449d86b2 0x2fe61aa898897e7 0x1cfc2ed8445150d 0x75c0e98248950f) (w 0xe441cb83f097f7 0x27ae1aa89ea872f 0x2ff61aa83b11011 0x1f7a5ffc5230e7d)) (q (w 0x163a600c45706c6 0x9d40c849319262 0x13c0374c0384f6 0x9cc13c8190980b) (w 0x30262328134980f 0x1fc3c34c0b89ba 0x303e072874c981b 0x1652608c44f1195)))) (q (q (q (w 0x117406045958442 0x11762f08a468183 0x1ca2609c5df14dd 0x178452247298982) (w 0x29a63078a68948b 0xde249fc60b127d 0x103c5bb43798982 0x23c630488f0881f)) (q (w 0x2dfa49cc60b1271 0x17745ee4b778972 0x2eae0828baa96ff 0x2b5252ac4b914a9) (w 0x182457d4ad5872a 0x2a8e25c8aa295f7 0x2592593c4b5164d 0x185c5ea49658c0a))) (q (q (w 0x2f6e3088bda97ab 0x23220b7c61b02dd 0x12c44d948c986b2 0x26ce26089c68963) (w 0x2ad24b6c5dd12d9 0x130441c49c78982 0x2ad60b68aea9073 0x20d2575c18b17fd)) (q (w 0x18244bb48358c22 0x275625f89d492ef 0x1b7a33ec60f0cf9 0x12e44f646df8c26) (w 0x1c8630487208973 0x268a4c7c615131d 0x12cc5c349a38c2e 0x2e1e2598bd493db))))) (q (q (q (q (w 0x12c2464c4bf1191 0x184451d44b18c36 0x1aee25986ba9477 0x286a4f2c61913c9) (w 0x130457a4a1b8c1e 0x2e2e3078b8a95eb 0xe5a4fcc61913f1 0x8742be43978e1e)) (q (w 0x188c31c808097ab 0x18e65fd81908103 0x2ca25ffc4e109dd 0x82a60ac02d09ea) (w 0x150402d8c17843a 0x9145f98c169833 0x306e1aa857e982f 0x307603881930491))) (q (q (w 0x1cfa60fc3c3075d 0x1c0dd4c2189fe 0xd8c3fc4c238542 0x6a446e4c258f9a) (w 0x306c2944c278366 0xb640d989d69837 0x15162a284e69853 0x28fe27c8a3f0a55)) (q (w 0x30ae3fc85011009 0x812616c1af17e9 0x30be2a6854b00b6 0x1442618c65f0345) (w 0x178c3034c339472 0x30de59f82d2986b 0x30e62ed82b705a9 0x160261dc15b0695)))) (q (q (q (w 0x1ff25bcc54d16f2 0x13f261ec7f30a02 0xeb430f4b9b9736 0x16cc3ed4c3f800a) (w 0x1c9e2d887269883 0x4c2621c0070261 0xf440374c45817a 0x312627f8bfe988f)) (q (w 0x2f41888bb30629 0x40416a4bb38012 0x313625e8a289897 0x17f25cbc5df172d) (w 0x171c5424c4f8ae6 0x8741894c518ae6 0x31560c1834a98a7 0x200a62bc2970321))) (q (q (w 0x8445394c598b66 0x1a3e32a868e98b7 0xd2206cc0d90575 0x1640984c5d84ce) (w 0x272262fcb31062e 0x7fc5c94c6189c2 0x4843144c638bc2 0x3843144c658246)) (q (w 0x31a622285c498cf 0x92a635c2970621 0x9e462b4c6d810e 0xac16c4c6f84e6) (w 0x31ce62b82d498e3 0x1aa263ac029035a 0x177c2fc4c77953a 0x31ee2f0854c98f3))))))) (q (q (q (q (q (q (w 0x25122e3c5c718f1 0x31e24a2c463071e 0x17225ddc5df1776 0x2eec2ef85c71596) (w 0x9401182d89597 0x31f61b983ec9777 0x11b463fc4810211 0x320e0d8824a9903)) (q (w 0xb52635c12f18d5 0xa741888c85817a 0x2de4110854c990f 0x322e3288c309913) (w 0xb5260dcc1b0e7d 0x6cc1694c8d8206 0xb640d78c56991f 0x1cd44784c9185aa))) (q (q (w 0x6041a747358c12 0x324e0d482d891e3 0xb4a64ac4c10f81 0x4943b74c978532) (w 0xd2264dc1551933 0x3cc6074c9d84fe 0x24962ee8924981f 0x294264fc4e10fbd)) (q (w 0x38c1644ca18a2a 0x3cc07187549947 0x329e3098a4e994b 0x91a654c613105d) (w 0x32ae00280250416 0x1e72656c4bb07b9 0x1e22657c74f01ca 0x1e26652874d01ca)))) (q (q (q (w 0x21743ee8ca70fc9 0x2d7e5af8656994b 0x329e3ca819d0fed 0x167a658c0b10b5d) (w 0x1fc4124cb3882e 0x1fc1ef4cb5970e 0x3cc1654cb786c6 0x8cc01f8b429973)) (q (w 0x7ec5d14cbb846e 0x32f612b83449747 0x32fe17181630685 0xb32660cc7505b1) (w 0xf442c04cc3851a 0x70c15781888b03 0x331e03f87c2998b 0x5140a080690955))) (q (q (w 0x332e0b187589993 0x2dc2666c0730c4d 0xa02024c0530092 0x75604f809b03aa) (w 0x27ca5b8c1630eb5 0x9b41a649f385ca 0x33462228488999f 0x27a669c2730699)) (q (w 0x51a66ac2230442 0x123c3534cd7891a 0x5be179816e99b3 0x27ba66dc5b30bd5) (w 0xfc0f849ef865e 0x124c24786a899bb 0x8cc66e823699bf 0x33662498cd899bb))))) (q (q (q (q (w 0x6dc670c0fd05b1 0x8d400981a699c7 0x5c0d24ce58466 0xc7c18e8b0499cf) (w 0x2c1612b8345109a 0x2fee27c8bfb147d 0x3392674c1a90321 0x2082675c6250cba)) (q (w 0x19744bc8ce5087a 0x195c35486250cda 0xd140f38b05063e 0x339642682f105da) (w 0x91a676c08911d9 0x33c648f8cef8402 0x14d264bcc9717e9 0x2362679c2f90b0a))) (q (q (w 0x1bfc29a48d98106 0x33de0138b9a99eb 0x2a67ccc411069 0x6c41244cfb811a) (w 0x33fe0b880a099fb 0x176a680c1290c39 0x6ac5f34d038a2a 0x158632985608357)) (q (w 0x2f9e5ef821d0e7d 0x195a682c4250b39 0x9940c84add95ba 0x21aa684c26b1a0f) (w 0x2c92435c4b502ce 0x64c1664d0b897e 0x2bce0388af29a1b 0x90a687c0710491)))) (q (q (q (w 0x3bc30e4d118326 0x345637084c69a27 0x49424b83030d16 0x12d630684b50656) (w 0x15cc2fe8a2f1445 0x13242aa8be88d17 0x1a6c31886e10b1e 0xffc63b46998d32)) (q (w 0x2ca60128b2897d3 0x189263bc43b0b79 0x14843444d178cba 0x346623b80fe8d13) (w 0x106a68dc4470295 0x26d268ec4dd08f2 0x95c50d4d1f851e 0x13cc1c485129a43))) (q (q (w 0xf3c1ad4d2389de 0x32ca692c59d11ce 0x6541634d2784fe 0xa341834d2985ce) (w 0x544166428d824e 0x65447d4d2b8472 0x4a41948d2b0336 0xa1414683070602)) (q (w 0x195c31a86810cda 0x3a407788fa850b 0x34060938d00851b 0x3a46894d2d8c4a) (w 0x24ce0f389329a27 0x1374697c4a312a1 0x34ce2df89169a63 0x31de2d58c770b5d)))))) (q (q (q (q (q (w 0x18ac32c871f09c6 0x16dc2d546598c4a 0x1ba6374818909c6 0x8ca666c0791999) (w 0xe2c2884d3583be 0x84c10b858f0b1a 0x34de2b3859c8a23 0x2c8a21ac4250869)) (q (w 0x110c6924d398306 0x34ee209859e9a4b 0x154269ec61b10d5 0x296269fc2190442) (w 0x29662ce859f0aea 0x29645f1c41d17c5 0x350e0f383009a83 0x351613e82770321))) (q (q (w 0x2f226a3c067013d 0x6cc5a282d317e6 0x275c15b8bd09793 0x352e50583029a93) (w 0x2f2a562cac5131d 0x33a45fa4bcb97e6 0x16745178bcc99d3 0x353e24689789a9b)) (q (w 0x2f641ff82f11089 0x218418f831d068e 0x209c39e86930e12 0x12345274d518c36) (w 0x35561cd85269aa7 0x108c49a4d5794d6 0x289e5138564926b 0xd1c18f831d05e2)))) (q (q (q (w 0x356641386930e7a 0x21841ff840119c9 0x33961dd856490c3 0x21826adc2570e79) (w 0x186c41386930e46 0xe7c1f6486184ae 0xeec38285649abb 0x357e5f285390c56)) (q (w 0x289241fc501107d 0x1bf429c4935926a 0x34026b0c4e11356 0x8e40aa88e3002e) (w 0x224c427863300fe 0x6a45fa4d638c06 0x359e37c8d229acb 0x33345814d698c56))) (q (q (w 0x35b606e82d89ad7 0x52a68ec17f1a39 0x166a6b7c09b0236 0x16cc3bd4a87950e) (w 0x1d9617287649ae3 0x132a6b9c8670f15 0x64c1184825904a 0x37418b82d903ba)) (q (w 0x210c0aa8157023e 0x2f2a118c6050cda 0x86418b4d758362 0x35e630283149aef) (w 0x190631186410255 0x35ee26386e1164d 0xc5a6bec6271605 0x21f44bc4d7f843a))))) (q (q (q (q (w 0x56c0b8887d9782 0x20b45e084c69b03 0x36066c087dc9b07 0x1fbc32685b30cf9) (w 0x2c9a33ec7b3066a 0x9243be4d858c66 0x1c40c9822d1b0f 0x2adc1f64d89849a)) (q (w 0x21d434980710d9e 0x3cc47146cf868a 0x2cf659e8656956f 0x1e2a504ca090ef9) (w 0x1a3c19b4d8b81e6 0x1a3e16e8b02866f 0x2ce26c6c3350ed5 0xb743124b398186))) (q (q (w 0x1d403d86409b1f 0x31b60ff8c6c9b23 0xd7e1af83fb114d 0x2a8a453c0430471) (w 0x2e3447148239046 0x23c1254d938efa 0x317662e81909b2b 0x22ca6c0c17d1b01)) (q (w 0x362455148b38c0a 0x366617287e49b2f 0x121a6cdc60b0fd9 0x36762ed84430736) (w 0x105c291827d0b3d 0x368613182469b3f 0x2bb43a64da383e6 0x24ec3a8474d9226)))) (q (q (q (w 0x2c4320493b9226 0x369603f815695db 0x6a41244da781ca 0x356c3f14da984d2) (w 0x304c14f4dab8efa 0x1e2a6d6c12d027a 0x102c1f6835d134a 0x4c462f808514be)) (q (w 0x47c18480c31b5a 0x26966c0815b0c0a 0x181410e8d4f0bf9 0x131c66688229b5b) (w 0xcc4196848d0312 0xea42b686cf0bfa 0x29452f82090816 0x1f8c12b829f0012))) (q (q (w 0x18140c881bf1b3e 0xa7e3c580f30efa 0xa7c6098b5917c1 0x181418b8dad08f6) (w 0x36040ad81710ede 0xa7e3ee87b1134a 0x1e2a367ca8d12b9 0x1b9442188238db6)) (q (w 0x15b42fe848d098e 0x1f743028dad0412 0x22cc08f831314be 0x360414f8605062a) (w 0x22cc005429f82b6 0x2994367495d93ce 0x17f42bb835a934b 0x15de3028979091a))))))))) (q (q (q (q (q (q (q (q (w 0xcb4532c491110d 0x25e420083ff0662 0x367c3f18dab105e 0x1dbc2bb8c57037e) (w 0x1f743d8848308f6 0xa7c0b88d8102b6 0x21fc14f88e512ba 0x15de0ce88a2853f)) (q (w 0x1f3a451c1cf14a1 0x62214fc4c1053e 0xd1417882ed0662 0x10124aec257109a) (w 0x1a9c1a9895d0d82 0x17ec2d885d10716 0x20542468491092a 0x1d0c4bc882f0d3a))) (q (q (w 0xf541a9c6050cae 0x1dbc3be815b0fca 0x230c0b887b11b02 0x3624471429f853e) (w 0x365c1a346c193e6 0x1df24aec69d1086 0x1814629435386a6 0xa7e14f87dc951b)) (q (w 0x2d660ce83631065 0x181418988b30411 0x291e3028a4698a7 0x130a6c0c3fd105d) (w 0x18146bf4d97853e 0x36ae3028c4e9aff 0x192a2e3cd7f0b8d 0x1a6442649f193e2)))) (q (q (q (w 0x36b6302825707fa 0x33026d7cd8502a9 0x171c0c84cc181fa 0x36c60c585c78c0a) (w 0x181418b82031595 0x36d63028a709b67 0x130a6dbc2571719 0x36ee14f8db988ea)) (q (w 0x1c026dec84302a9 0x2f0433e4dbf8c3a 0x5c443e87f10ee2 0x1a4a33ec15b1b76) (w 0x19b465d46378c6e 0x1b9407480ef0586 0x21f61fe84c9196a 0x17f40aa855513e1))) (q (q (w 0xd1443e848d0276 0x36b434c82dd05c2 0x95c1fe807f0c0a 0x167420e84ac8d33) (w 0x15cc13b85bf095b 0x21f63028dab150a 0x18de3028637068d 0x1aa24f8cd150d35)) (q (w 0x1de2248c4950922 0x1e2c6d682e50d32 0x36ac22484ac892b 0x11263028a850ae6) (w 0x17f463c841d124d 0x12b630285671a6e 0x4c2224c2770891 0x181410483171662))))) (q (q (q (q (w 0x189419683428d33 0x1c9a493c61d13e2 0x123424885fb07f6 0xec30289270c52) (w 0x25f407480ef0d32 0x94c2568c530506 0xb9431b824d049e 0x1df403f876f0fca)) (q (w 0x12543f1878b0892 0x125646187b10efa 0x36e42618c950fba 0xa7c0ad867d02e2) (w 0x12b659b82d8853f 0x1fc11886e5098d 0x1b744d484908463 0x554178880b0c56))) (q (q (w 0xcb4198813b0c6e 0x18a4248467d80fe 0x26a40548123002e 0x206c3708155046e) (w 0x21d4349869b1016 0x19f603f867d068a 0x1a660ee81930471 0x1dc434dc3350e69)) (q (w 0x230c3f289790fe2 0x74c54047279782 0xb5462b82d9194a 0x93412b87e30892) (w 0x2b0c23942318462 0x1dbc33e82570fc6 0x404118848d0c0a 0x32543be87e50fba)))) (q (q (q (w 0x36ec461815b0e4e 0x1ec40b8829f1b2e 0xa7e09289fc8463 0x1e7c3c5876f01e6) (w 0x19f63e787dd0c36 0x1c9e5be8b8313f9 0x195c40dc0dd0959 0x8c43cf487591c6)) (q (w 0x1a1c6a5899a9187 0xc841a286931016 0xa0c4da4687824a 0x1f8c4c38d9f138a) (w 0x1df412682571692 0x1dbc19081250d0e 0x249e5d889788d0f 0x1dba4bec15b02e2))) (q (q (w 0x79c56e49f193ee 0x4942ce85670fc2 0x1dbc5a487e30642 0x27c4540c257049a) (w 0x56c461897d02e2 0x2bf2461c7dd0efa 0x230c261497d9a02 0x55417e8b3c9187)) (q (w 0x21fc4614a859b0a 0x286c3f348c38f62 0x2cf60c982d8966f 0x32525a4c2fd0469) (w 0x361464d4c5380fe 0x1df40ad879f18a6 0x1f740b888c30462 0x362c3e742318f62)))))) (q (q (q (q (q (w 0xb6434c83169187 0x2ada629c11f0d33 0x2d7a55bc1670c36 0x186c30289fd1096) (w 0x2bb45bb484b82ce 0x2bb63a189fd0da2 0x2bb2652c06914bd 0x59c30d807900e6)) (q (w 0x1df43c5813905ee 0x230c0b3861b11c6 0x32d613b8d4695db 0x32e2576caed0f9d) (w 0x1a04079884b0d1e 0x1892347c61b0cae 0x65439e82dd0662 0x18743478d8912ba))) (q (q (w 0x195c4fe8121199a 0x1cc03c81670c36 0x1e2c3be876f01e6 0x1f3c3c58aed156e) (w 0x195c3608ade8243 0x2212347c1670c36 0xb6414b8bd1036e 0x186c4fe80dd05aa)) (q (w 0x1b0608f82f702ce 0x1a143f383330ca9 0x7745af81c305ea 0x1a744268317055a) (w 0x186c30286570e7a 0x1f8c12b82bd02ce 0x37465a8c729097 0x1b044fe84171b3e)))) (q (q (q (w 0x1b060b3861b023e 0x367c65a8c570629 0x1814360884b082e 0x1b0603885cd021a) (w 0x19c52f840b0135 0x1df2425c0311982 0x22442546c18d82 0x59c08f8dae9097)) (q (w 0x19b406e869892bb 0x186c302865711c6 0x1df4360895d02ce 0x1b0647288808d33) (w 0x22060ea84111445 0x105c6cf8cb50321 0x2140fc81471102 0xc5c14b800b00be))) (q (q (w 0x1a6442586c1062a 0x25e234cc8e50c0a 0x2ec4360c1670c36 0x8c409086991097) (w 0xfd466a81d49103 0x209c36e85fd103e 0x12342c1861b0c0a 0x59c30d8979103f)) (q (w 0x2394098804b010a 0x2ade6cf819092bb 0x123460987e310fa 0x8c44bc895d10fb) (w 0x311a4aec1670c36 0x17f440f8d7f009a 0x181443a8071062e 0x1df412b81670c36))))) (q (q (q (q (w 0x1b0240fc6c1091a 0x2574118881f10fa 0x48411886991102 0x2240db8b988d33) (w 0x29ea360c03101fa 0xfd404d481f8c0a 0xc408e813f105e 0x3740aa8071110a)) (q (w 0x186c32b89fd1086 0x21f617b811f02ce 0x12ac440c067028d 0xb6424280d518ea) (w 0x257601880fd023a 0x181418b81f90015 0xfd466b88bc94f7 0x2c02f80850136))) (q (q (w 0x257453d8191006a 0x209c36e881f11ca 0x21f43e781670c36 0x36cc20b809a917b) (w 0xa74005805f010a 0x36c418a8035135e 0x21f440f88bd0b8e 0x1462145c78c0a)) (q (w 0x22f60fd854c90fb 0x48434c85c71095 0x315c43b484b8462 0x1dbc1a987e492bb) (w 0x212c2e381670c36 0x48609082310d32 0x181418b81f90321 0x4842614353903e)))) (q (q (q (w 0x171e4f78cde8243 0x48434cc3d50985 0x1400381368243 0x35bc2468d7a903f) (w 0x59c30d8a5f0816 0x123405b484b80ce 0x4dc40586dd098e 0x212c038808502aa)) (q (w 0x47c0b3861b00ce 0x102c04281d49097 0x32c09f8a5f026e 0x6446cf8035023a) (w 0xd640f810b1096 0x186c08f88c313f9 0x174005410b82ce 0x51c06a84ab078a))) (q (q (w 0x27c01882190282 0x4fe59680670136 0x19c09f80cb0281 0x12ae6a98142827f) (w 0x102c25580d506b5 0x186c09f83f50822 0x332209fc06702ce 0x2cb40ea441188f6)) (q (w 0x1042255cca503ab 0x367c255484b8196 0x64420880d51082 0x356118813f1096) (w 0x10460698ca50281 0xc9a06ac23101aa 0x94c03c8073024e 0x238c4fe886b049e))))))) (q (q (q (q (q (q (w 0x1f340798a1b0646 0x42c06a879b0f0e 0x1f3c0b3861b0efa 0x12a42fd40d58242) (w 0x42e30285c114be 0x12a452f4035806a 0x50a193c067028e 0x120c52f8a2300d2)) (q (w 0x297a255c4ab0196 0x2adc255484b8816 0xd4193810b1096 0x48411880d50986) (w 0x32c6528142806b 0xd634c803481ab 0x1e7a193c0c310b1 0x102c04f824d166e))) (q (q (w 0x12c028816714be 0x4841188327026e 0x32c66444ab806a 0x367c20881908d33) (w 0x102c034869903aa 0x12ac09f8a5f06b2 0x2daa09fc4c30462 0x297c0eac6050952)) (q (w 0x270c06e89988823 0x2fd415081af05aa 0x2fac40f811f0322 0x12ae193813700a2) (w 0x1940a1811316a5 0x12a40c889af0016 0xd5425484ab01aa 0x186c208810b14be)))) (q (q (q (w 0x8c409f84c302ce 0x19f201ac0350242 0x356090803502ce 0x59c30d86870f3d) (w 0x48401a80d50986 0x8ac47c8d2a806b 0x1a0403c8073045a 0x195c47189fd0cda)) (q (w 0x93c07981670c36 0xb9434740d584a6 0x1e0c3d480f30217 0x186c4f987e4827f) (w 0x4fc3c580d502ce 0x1f2a06ac7cf0efa 0x59c30d8b7d0216 0x4fe0b38b368217))) (q (q (w 0x209c27f87231619 0x186c3f387e31966 0x1f9409f824d04ae 0x1e043fe413f8f3e) (w 0x1abc21c836a8463 0x1a742008b050dae 0x20bc6a883bd0da6 0x186c4bc8b270cae)) (q (w 0xaf40b3886102ce 0xe9429b436b8bca 0x1f8403986b503ce 0xbc42b388750ca6) (w 0xc741a38d590bfa 0x1a7437f83bd063e 0x180c417873d091a 0x186c30289790cae))))) (q (q (q (q (w 0xdac3f185e502ce 0x186c1ea89f10272 0x126a1b5c1670efa 0xabc21e8b030db2) (w 0x1c8c1de85d10bae 0x13fc4bc8827105e 0x2a043f181391966 0x17941b5824d04ae)) (q (w 0x1f940b3877d0c36 0x1f3c3be813f0f3e 0xd6090803501aa 0x3560b3861b1509) (w 0xdb201ac0350985 0xf7c1ed819d070e 0x1abc0ee80450472 0xcd44f783170c82))) (q (q (w 0x47c17b844f0c0a 0x1f9423a80348243 0x18143458448827f 0x59c30d863686d7) (w 0x24d21b6c2e500fe 0x19043ef803b176e 0x125411c8139033a 0xc5c3f381dd06d6)) (q (w 0x19b40aa811f0242 0x3a407786330d7e 0x21ac0858b270cae 0x13040b3861b0c0a) (w 0x1e2c3be807f05ee 0x93412982570fc6 0x32543c582e506da 0xd409f85cd0efa)))) (q (q (q (w 0x3de31d80f68217 0x552090c8a10471 0x195c319866d18a6 0x59c30d8605164e) (w 0x42c3be810100fe 0x1f92085c035192a 0xbf46b1436b88ea 0x3543198afd02aa)) (q (w 0x1fc0b3861b164e 0xe9a06acc95063a 0x641ef83dd076e 0x358c680812903ce) (w 0x1afc57e81550d62 0x2c9c39e82ed0c66 0x59c30d886b16fa 0x1e7c64a80d500fe))) (q (q (w 0xd4085813f0efa 0x8640c840358fba 0x185412b89f281ab 0x4fe30c8d5a8217) (w 0x175a1b6c6051641 0x1f221eec61b05ca 0x1de2208c7c70aae 0xb943e544498eca)) (q (w 0x5b44fb44958f0e 0x744397416d8c36 0x12ae1478b6283a3 0x45c52f80630131) (w 0x18de28a8a5c822f 0x144a01ac0350f61 0x10a4350463b941a 0xe841fd819f0cfb)))))) (q (q (q (q (q (w 0x295441984530746 0x1af41b18cb716f6 0xe863a186d10c06 0x278a343c1610ed1) (w 0x5f41a5468b8ae2 0x2ffa01ac0350d1f 0x185c3f14699833a 0x1ad65ff87e08d63)) (q (w 0x1dbc03f81611935 0x210c36cc79f0f82 0x1d960c78bc28e5f 0x1e0630b860d1005) (w 0x21663d381e70ff5 0x28aa430c07f0469 0x1fc3cd486b82fa 0x228603f8b8290eb))) (q (q (w 0x266a327c64f1935 0x24c43f1493582c2 0x18c436e84c9091a 0x192e302864b1016) (w 0x1672498c1cf0691 0x75c57249998812 0x5943a849af831a 0xa7c3cf49c382ce)) (q (w 0x3943ab429f8ede 0xa7e3e7829f13e3 0xc544598c4505a9 0x22ce302834918de) (w 0x13041138035053e 0x1d2a14fc4c51556 0xa7c4fbc16502c2 0x131411380351556)))) (q (q (q (w 0x1314261429f8f62 0x1cbe39786e4941b 0x192c53dc3fd0fc5 0x22cc1268c950db2) (w 0x27dc5068c9d0692 0x2aac2628227006a 0x1f3214fc29f0f62 0x1dda325c76b092e)) (q (w 0x249a36cc803092e 0x22ce1a5815b1556 0x1f32493c2790691 0x22cc3d84a0d8822) (w 0x7040d3429f853e 0x51c22580da9167 0x5dc669444b8282 0x238c36888529503))) (q (q (w 0x214e41783f50e86 0x2df43e080e502ca 0xce414f816501ca 0x2ade0c78c50950b) (w 0x1f0256fc567185d 0x2c160b28aed96fa 0xe02586c91f187d 0x2c8616c8463005a)) (q (w 0x22860ab88a102a5 0x131a139c2730691 0x19aa397cbc10e5e 0x594393466b940e) (w 0x2ac452d4b279556 0xeb404287289563 0x1f3c6468b270016 0x2c9e11389c5150a))))) (q (q (q (q (w 0x178c19c829f0c0d 0xb4c0148b27165b 0x5dc3974b2781ba 0x2cde55587268e5f) (w 0x192c26583fd0db1 0x228440586dd098e 0xeb4005464b82ca 0x24c0bb864b07de)) (q (w 0x1f3c082827f012e 0x3745428339053e 0x2c9c05f834b0692 0x119c50e464b965a) (w 0xa6461c84f50f9e 0x1db236cc2d505b2 0x118c3ed879d096a 0xa8427a8a81018e))) (q (q (w 0x352436c8ae50322 0xb5414182d9193a 0x2d7a36cc339053e 0x1db63ce87d503ce) (w 0x1de2405c9631285 0x22863d48805096a 0xd2a50ec64b05b1 0x642397c4c50e5e)) (q (w 0x594397427384e6 0x150c40c88888e5f 0x26741bb8ac1087e 0x131430387cf0e5e) (w 0x192c36c8339053e 0x32740868165150a 0x1f5c67c87d28a87 0x25dc40147d38fb2)))) (q (q (q (w 0x1aee03f86ba9033 0x6ec003880b0fa5 0xa7c1138a1d0a86 0x2a1432586d90672) (w 0x2b022a1cc9d02ca 0x139c39787d386ee 0x1b6464e85430f9e 0x1cbe0b28a850c96)) (q (w 0x202e6b888210ee5 0x28763d581e70ffd 0x205442c880b092e 0x2284263874316be) (w 0xd240bb824d105a 0xb6414181930696 0x150c397816505aa 0x59432586d9193a))) (q (q (w 0x10c0aa4543950a 0x195c319866d0472 0x30b2325c073109e 0x249c2a146d9831a) (w 0x13145198d828a87 0xff4412472f82ca 0x202e3eb87bf00fe 0x1f02412cc6f0691)) (q (w 0x22860ab882d80fe 0x2f0426386e51086 0x28ce26280dd1556 0x296a540c82505a9) (w 0x55c03883f10816 0x2f0426386e51086 0x28cc3e783771556 0xa7c2628a8101ba)))))))) (q (q (q (q (q (q (q (w 0x5945194ac18672 0x1f3a519c5431502 0x28a42738a818fa6 0xce414f8ac11466) (w 0x1cbc2a18a8502ca 0x28ce41289c48e5f 0x2b0614b8d5515c9 0x150c39782271465)) (q (w 0x209c47b4543924e 0x8e445982348e5f 0x1b94313866d0cc2 0xff435d84cb0746) (w 0x37c07081e700fe 0x202c3ce87d50f7e 0x122a265c1650fae 0x1cba245c463071e))) (q (q (w 0x37459b46618a02 0x1b9606e8b048d77 0x19aa3cec3771075 0x64c233879d00e2) (w 0x139c06e87cf169e 0xce414f86070bba 0x181c2ee84e71502 0x5943728339053e)) (q (w 0x19ae64e8543150a 0x1b960638467086d 0x118c27a8a6b04e5 0xb6416a86d90dca) (w 0xaf453e84cb1017 0x150c5428339053e 0x22ce3358c9d09d2 0x1efe3eb8d810f7d)))) (q (q (q (w 0x63c2be84410bfd 0x2e9c1508baf086e 0x63c5fb48f7818e 0xd64222844304e6) (w 0x23dc36c8a7d0916 0x43426282d51166 0x150c53e84cb0cd6 0x32742748339053e)) (q (w 0x1f3a139c2bd150a 0x281c3b644cb9016 0xb640c984cb0fa6 0x19ac1398a7d09ce) (w 0xce414f8543150a 0x1b945904273993a 0xa7c59b80dd05aa 0x24b415044cb8672))) (q (q (w 0x2c844e58d4f0cd7 0xa7c2ee86bb05aa 0x23dc59046bb8672 0x1aec57680dd05aa) (w 0xce414f84c50996 0x2a140b2810d0f7e 0x132e1398c9d0a86 0x1c41f683ab14b5)) (q (w 0x20bc47183f50016 0x374082810308c2 0x38403c88e28d77 0x16b421c86a90c52) (w 0x192c38987e30802 0x2944d5882f12f2 0x16c42e083b50542 0xa0c0c989d714b6))))) (q (q (q (q (w 0x1f3c35d82d505b2 0x31943b345ad82ca 0x20d421e86a915f2 0x1f943f187df0802) (w 0x27f44718aab00f2 0x192e4178979077a 0x23dc4a789310375 0x192c06e82d505b2)) (q (w 0xa7c2628a7d0f9e 0x4342d682270672 0x2a1413984cb02ca 0x22c20b2cc9d0a86) (w 0x594139c339053e 0x146439f41658a86 0x9ee0c5827b0997 0x22242ce83c713d1))) (q (q (w 0x9440c4454386ee 0x16b62d885fe84a3 0x192e015846112e1 0x25d235dc1650ead) (w 0xb40dd46d981f2 0x12d450589348dcb 0x18cc55589f70e96 0x5943a78763109e)) (q (w 0x27146118bf4896b 0x12d634784b48edb 0x1efe3fd8c5916e9 0x1dba35dc1730d75) (w 0x79c3f0480b9336 0xb5414183071167 0x326c40580dd02a2 0x29f442786330d76)))) (q (q (q (w 0x1e7c19c829f096a 0x26b43a5429f9876 0x1a3c0b287631556 0x17c66b41659876) (w 0x6bc0eb84f8896b 0xa7c13981648d77 0x27c1cc803882cb 0x88c62342738132)) (q (w 0xe661118580853f 0x303a01ac4af0069 0x12dc5bd4581857a 0x24c625f8d3891ef) (w 0x32da05fc0bf1765 0x18644264935896e 0x12ce25989a8909b 0x2b7a4b8c61117b1))) (q (q (w 0x13043ce49a98bba 0x1a261ab86888f3b 0xc5a4fbc4b71b4d 0x61c2884a0b8bc2) (w 0x144625d8b7c830f 0x12ca25bc4b716b1 0x18544f944b38c26 0x20f6305883c93e7)) (q (w 0x45a519c2771a81 0x1efc3fa4115822a 0x31642ea41179002 0x25c43f147bf9002) (w 0x2a1610e81909503 0x1faa56fc2190411 0x5943ee4aed8aae 0x2c86514879e960b)))))) (q (q (q (q (q (w 0x1222582c1831609 0x25dc615448993c2 0x127c68d4b278e5e 0x2c16582834a893f) (w 0x3fa596c15d1335 0x2b442444b3788f2 0x99c3be496992d2 0x2d4e14e800a95a3)) (q (w 0xd2240ccb271031 0x2d663be8b2784da 0x6cc51f4b05960a 0x2ae60018ab896c7) (w 0x1df25bdc12512e5 0x2f243be4b7d96c6 0x2e6645c877c9707 0xd3a5d3cc1b11b9))) (q (q (w 0xfba5d7c77d04de 0x35925d9c54f047a 0x4941814bb7831a 0x1f92195c32b17b3) (w 0x17f2540c7df1502 0x2f5c1224beb911a 0x2886510836897af 0x2d8a5fbc5b70e8d)) (q (w 0xa746464c0f976e 0x308e0418cee9837 0x612616c2f313f1 0x310e050809d00be) (w 0x31161198db70471 0x33644f78b030e79 0x30fa623c97919be 0x7e44ae4c3f810a)))) (q (q (q (w 0x2d4c18a495d916a 0xe8603f83a098a3 0x1ec2629c2f30ead 0x5c408e4ca582ce) (w 0x85c4b840cb8196 0x1aa454e862b0e7a 0x20d417882ed087a 0x1f7c41387090cc2)) (q (w 0x32a44bc83ff0802 0x32de59e88d4996b 0x32d65828cb50f61 0xc6a660c1710281) (w 0x1a1a66ac1ff053a 0x59c3d6468782ce 0x33be0b387b499af 0x32d665a8b051949))) (q (q (w 0x26a67cc5df15d1 0x32d43f14d15806e 0x14143414cb58fca 0x178410183169a37) (w 0x18a41c284909a73 0x27a407880eb0706 0x1df41d087c110a6 0xfd42ef8cf91586)) (q (w 0x25e465487e7091a 0x34e43b787e1135a 0x1f3c3ef803b196a 0x10141c28a009a83) (w 0x1b140aa807107de 0x3c407586290c82 0x160c1d087c110a6 0x28dc42786330076))))) (q (q (q (q (w 0x1f843ef84e112f2 0x32a41fa89ab0dfa 0x2cc56b43858f9e 0x17442d585a90a0e) (w 0x1f9c57d848f0b66 0x28dc1c2877d19f2 0x1a4c39187150dfa 0x13843a189ab12f2)) (q (w 0xbdc15e87e1104e 0x350409c8a450fbe 0xe1665a8b050f62 0x1c321d0c05b1531) (w 0x28061f883ef06de 0xe0254cc083160d 0x144406e8d4192c6 0x22c45004d478f82))) (q (q (w 0x34e46a38085082e 0xe161c28009196a 0x1f9c3b78bc10d35 0x16ac14183108d37) (w 0x28062d987430e2a 0x28042708a290fc1 0x1df40fe8cf90fce 0x2a1c2c7df070a)) (q (w 0x1eda500c5e119aa 0x311a66ac7b51066 0x2bec2e882f10a0e 0x1d0c40a85b312ee) (w 0x1f9a623c8270d26 0x1df46238cf990ee 0xe1400587df053a 0x2b5a69ccb050f62)))) (q (q (q (w 0x123c2e885ab0a0e 0x28dc67c85b315f6 0x29417b82bd12f2 0x1c5440a84e1053a) (w 0x1bf441386930e86 0x28043f087df1356 0x1ec41c2800b1a72 0x24f41ad4385960a)) (q (w 0x24a44c1886e927b 0x32a440a848d07ea 0x26a2494c74312f2 0x251a4c1c5dd156e) (w 0x27a41f48355078e 0xd64204893c9403 0xa8415b85fe95af 0xfa41b187c099f3))) (q (q (w 0x166427f839109da 0x14d41cf85550fbe 0xfd40f384e11ac2 0x20bc3f086ef0dfa) (w 0x1f9c49487431356 0xe463cf87df188e 0x17442f582150e8d 0x16cc1918a1b15f6)) (q (w 0x1ccc3918693091e 0x20bc4bc83bd104e 0x14d40ee8a988e8f 0x26ac37e8cf90aaa) (w 0x214c3e04a9989c2 0x213c36980dd1802 0xd8c50087c090a7 0xb440c9883306ba))))))) (q (q (q (q (q (q (w 0x24a43f08a9910a6 0x12341fa87470fce 0x2c143d88979105e 0x1df4005879f0fbe) (w 0x2c143d887cf0722 0x6a41224853996a 0x25d40c84a9984d6 0x1d5c07c89759532)) (q (w 0x2e84494898f0416 0x1a4c39183f50fce 0x1ec4413882f0e8e 0x24582879f0fbe) (w 0x1f3c1c8877d10a6 0xe1458287b1196a 0x4044c787568723 0x1a4c41783f516aa))) (q (q (w 0x2c143d888270e46 0x2b544a34929996a 0xfd408189cb0702 0x15544948cb5105e) (w 0x1f840f384e10a6a 0x1bf462387e71306 0x1ec465a877d1356 0x13943cf87df160a)) (q (w 0x271c56b84728703 0x24a653e81011a82 0x1f9c4948ac50ead 0x209c34987230e8e) (w 0x1f7c58287b1196a 0x29f410589749253 0x1ec43a387e71742 0x243cf87df160a)))) (q (q (q (w 0xe441c089290206 0xe061c2879f196a 0x1a6a1c2cae918a1 0xbdc26287b1110a) (w 0x214a1c8c381160a 0x221234dc3910012 0xe4434d81331252 0x32121c8c3810012)) (q (w 0xe04005869b8186 0x214c1c8c8b10722 0xe44494879e8e8f 0xe061c0869b0e8e) (w 0xe4602c80510c3d 0xe021f0c3e1075d 0x19f21c0cb05194a 0xe043f2467d885a))) (q (q (w 0x12ee25d87c08d37 0x243a3a3c1b716d9 0x1d4a429c1b1011e 0x24dc5ba492982c6) (w 0x1c21b894e92eb 0x41425d89c7969a 0x1c4b349cb9196 0x118409a83e892cf)) (q (w 0x2b1642e84af08ca 0x180439c88150ba1 0x23ac3ef4b058a02 0x31c16a48eb8fc6) (w 0x16cc5828a3a818f 0x3040638436960b 0x2a060c85d08ca 0x21a423180c78206))))) (q (q (q (q (w 0x12ec46589cb095e 0xbcc49887b08207 0x272437687231246 0x253409a810306ba) (w 0x11bc3ab84650976 0x1f8427080c110ba 0x30646587df0bba 0x116c5ad8ab30fc1)) (q (w 0x12ec46584af084e 0xd742308cb690d3 0x1bb438888690206 0x1f9c2d985d10e46) (w 0x11944a681350182 0x12ec465885d0c02 0xb52060c7df0a02 0x3043f1410399f2))) (q (q (w 0x1bb465b40c1966a 0x2324562872306ba 0x136c4a68aad0ba2 0x16cc280885d0c02) (w 0x11ac060888d0fce 0x1f7c25d87e310ba 0x11b43f240c19196 0x30642e88cb0182)) (q (w 0x11b4232846b1279 0x30409ac85d0826 0xf3c38c44db9196 0xdbe500836f128e) (w 0xb542f1891518ad 0x15a42ba84db166a 0x11ac4a383c7158a 0x21744a6846d0826)))) (q (q (q (w 0x2dd2434c8cb0182 0x180414185b31202 0x1d5c3d882f30fce 0x1f84562886905aa) (w 0x1f944a38569078e 0x11b4237846b129a 0x232c060885d0826 0x30625d84db0fbe)) (q (w 0x20dc52480930a85 0x25345568ab309ce 0xddc1f8846d08d6 0x30442e84af1112) (w 0xbcc42640c19196 0x30606084ba89b7 0x217406084150975 0x21a60c087b08183))) (q (q (w 0x26cc1e38ac70b39 0x1e764448b4f0f3a 0x316a480c0c10f15 0x17ac2998047033a) (w 0x14d4147828709e6 0x2dd41ae8555153e 0x1f7c500894709c2 0x1bec38888a90f3a)) (q (w 0x175439187250dda 0x1194235875705d2 0x217430084af08de 0x240425d88cb0182) (w 0x139c3f087e50b66 0xe7c1ae83e8808f 0x12ec25788eb1062 0x1f7c27087e30b66)))))) (q (q (q (q (q (w 0x12ec46580470fa6 0x11e27387e10fca 0x20542778aa116e9 0x1c2438586ed0e22) (w 0x1f7c28084e10b16 0x104c3f187d30aae 0x1f84273804707ea 0x12ec465885d0c02)) (q (w 0x11e3f285b31202 0x2532385c3a91299 0x1c2c44489470ad2 0x1c2c444471188d6) (w 0x12bc409472590ba 0x253446a819d0efa 0xfa4391835d0dda 0x2174257870b1042))) (q (q (w 0x1f7c25d89011196 0x217438887e30e4a 0x1f942d984bb1196 0x1d5a023c7e7008e) (w 0x217417482e510d2 0x1054023470b9202 0x217423684bb10ba 0x1e743e940479196)) (q (w 0xa94328471189ce 0x98413386ad0322 0xd1c1c387b106d2 0x774122824d0b22) (w 0xe7c29985390ab6 0x6841ae877d07d2 0x272454f8193033a 0x1bb437d863109de)))) (q (q (q (w 0x1cb4391872b0d3a 0x4d43f189230a02 0x1c2c38887df09c2 0x12bc26e846502b6) (w 0x232c60880c10c02 0x11c48084bb07aa 0x11b43f287e110ba 0x232c60488cb10ba)) (q (w 0x11c5ab885d0976 0x22241e289b2808f 0x2174257841306de 0x30625d88cb008e) (w 0x1f8c3e98b050fbd 0x12343f084e70182 0x11ac44687e70fca 0x217402388cb0976))) (q (q (w 0xf3c44489468183 0x24445904135878a 0x4d44a642618d02 0x217402388cb0826) (w 0x1a0465141358976 0x20843ab872d05d2 0x2404465885d08de 0xf3c367879f051e)) (q (w 0x1f9c2d9890106b2 0x12ec42e8047111a 0x1cb2133c7e30fbe 0x278438585d304c2) (w 0x240442e8601095e 0xd6c220894501ba 0x1f7c272850104ce 0x1f9c2d984af0e4a))))) (q (q (q (q (w 0x1f8c3f28047111a 0x12ec23580c1026a 0x2442060c85d1196 0x136406041359052) (w 0x232c236804710ba 0x674433404790ba 0xec2060c7930fea 0x2a7c0c44261800a)) (q (w 0x28410f806e84cf 0x3043bf436f8136 0xf3e0e78aea8183 0xfa6650851509f2) (w 0x209a220c1fd1625 0x24ec3c244af808e 0x184430488028977 0x180660b859c8a67))) (q (q (w 0x1ab6304860b1001 0x1eda367ccd70f85 0x1eca376c7eb02ce 0x57c3b746fb9996) (w 0x1da40ae87508e17 0x1c960b1874a8e23 0x482395c04712f1 0x1f72090c047033a)) (q (w 0xf2c3a2477f994a 0x1d161e28d3f0797 0x1c923cec5331009 0x2bb43f6472582be) (w 0x209e53d87c09027 0x20c63f286150f61 0x1a1c3d9815f0ee1 0xc141268af28d0f)))) (q (q (q (w 0x21762b38a2e8ee3 0xd02434c3551535 0x18443f148cb84ae 0x5dc66748eb8fca) (w 0x11ae235888c9203 0xd1a428c8510f71 0xcd43bc49238e9a 0x1c4639287109277)) (q (w 0x1e72392cd8d0f99 0x5743a946ad8d5a 0x183c3d8479d8ed6 0x4843c2493d8fce) (w 0x132a4a2cb8d0f6a 0x6d427e44cb8316 0x204c3f8437d86fa 0x25e61268b929027))) (q (q (w 0x26ce3fa819d0f25 0x1e063c08d9b0fe1 0x1fba4bcc979068d 0x2f344a349cb82ce) (w 0x24dc3e54a7b8ace 0x9340388d109537 0x1a041a381570596 0x2a86023869d1086)) (q (w 0x31e16d8bab018d 0x55a0a9c04702a5 0x11c2294157808e 0x131e02384c688a7) (w 0x5620aac04702a9 0x11c2644159808e 0x115e02384568993 0x115222cc04708b1)))))))))) (q (q (q (q (q (q (w 0x11c1ed4455808e 0xf7e02383de87b7 0x2042471c04711c5 0x11c43c4811808e) (w 0x25de023897690f3 0x1a7a4cdc0471335 0x11c415469f808e 0x1c8602387209057)) (q (w 0x1d0a32bc0470cad 0x11c4d54743808e 0x213e023884e9357 0xc1a301c0470c05) (w 0x11c4fe4307808e 0xf6602383d893fb 0x20ba50dc0471435 0x11c5c5482f808e))) (q (q (w 0x2ad60238ab4958b 0x29d2419c0471065 0x11c36f4a75808e 0x293e0238a4e8dbf) (w 0x1cda41ac0471069 0x11c64d4737808e 0x1cd6023873495db 0x27ca4dac0471369)) (q (w 0x11c65449f3808e 0x24ce0238932960b 0x348241ec0471079 0x11c39e4b21808e) (w 0xa1602382848e7b 0x2d7a59ac0471ac1 0x11c2bb4b4d808e 0x2d560238d928aef)))) (q (q (q (w 0x5b256ec04715b9 0x11c6de416d808e 0x42e023810a96af 0x347a09fc047027d) (w 0x11c0b24b5b808e 0x2066023881882cb 0x27fa330c0470cc1 0x11c32749ff808e)) (q (w 0x2d7e0238c008c9f 0x2cb2405c0471015 0x11c3974b2d808e 0x1c9e02387268e5f) (w 0x26b2450c0471141 0x11c1c049ad808e 0x2db60238cd48703 0x36025c5c0471969))) (q (q (w 0x11c5664c01808e 0x20fe023883e959b 0x369244dc0471135 0x11c48c4c09808e) (w 0x11e023869a9233 0x2f7c68185730b95 0x1a6e6498c728b97 0x280a608c0231905)) (q (w 0x104c2ce89c1078e 0x311e123877c9407 0x31c2628c6d308ad 0x940de4c73805a) (w 0x1db615b876c9907 0x326e1fa807111ed 0x2ca61228b29048d 0x328e3ef88f70f9d))))) (q (q (q (q (w 0x259a654c1931a45 0x177c53849678046 0x17841e78ba8996b 0x106434543cf8a2a) (w 0x32f41268b828d17 0xa646464cb7868a 0x27403381848533 0x13241e0858e991b)) (q (w 0xffe1ff86dd0e12 0x552656c07f1959 0x2fbc6814ccb824a 0x14004810897df) (w 0x10e405886a099ab 0x335e0e182328d43 0x10c00b81c31685 0x55411b82350152))) (q (q (w 0xab4421866d02ae 0x323664680a09687 0x28f60d785191479 0x33e64f18221130d) (w 0x30ca688c56b17bd 0x335c6754c33839a 0xd1c5a1834499d7 0x29c0a94d1f8d3a)) (q (w 0xd02053c0df021e 0x189c0c482dd063a 0x6540cd81df03ca 0x1a743368237046a) (w 0x34e608f81589a43 0x5646a3c8430cad 0x353e45489aa9a97 0x28e0a1811b0145)))) (q (q (q (w 0x154208dc69d0cad 0xe7401c41438ada 0x35460f38306873b 0xf826a9c3351979) (w 0xea40a143e18786 0x365467d41438bba 0xa7405e831a99f7 0x2f6302829d05aa)) (q (w 0x2d4a6acc3810f75 0x356e16c82d50362 0x2bba6b0c5b30f79 0x315c18d4aef8bc2) (w 0x358e0d984fc8637 0x2fae2b3885d17d5 0x1f8a656c35d1959 0x1ff26b2c7b10c32))) (q (q (w 0x9ac3be4d6f89c2 0x298628a8a609ae3 0xeba6bdcdbf0ac9 0x13c14f4d81878a) (w 0x642027c3ef013a 0x278c4e94d838532 0x274e207891706b6 0x64c6c2c2450ef9)) (q (w 0x15c42908a049b1b 0x34dc2ce89870b3e 0x364e125877c940b 0x365e2cc85d90bfd) (w 0x9845454d9b8ae2 0x9864f48a5b16e6 0x20c24f4cc990f3d 0x21fc20c8a8b92a2)))))) (q (q (q (q (q (w 0x12ee3a684ba9b4b 0x366a545ca8b10fd 0x24f44188a8b0942 0x27da418cda510fe) (w 0x20c46b2487f82c6 0x25bc2df8a329063 0x12bc521493d8ae6 0x32644bd880a9487)) (q (w 0x2a2e08f89fc92f7 0x1e7a08dc11b0685 0x159c5e6480b9016 0x152c1e189de979b) (w 0x2e561328b9493bf 0x1d162b987450bf9 0x35962d587150e85 0x36962c884af0e11))) (q (q (w 0x13da5e5c1a91795 0x32e21c6c9cd071a 0xd842764da785ca 0x125624a87ac86c3) (w 0x36826d6c4bf0f81 0x58c4b94da183ee 0x116636984589b5f 0x1daa6d8c831109d)) (q (w 0x95c5214db382be 0x195c0af8b569b6f 0x1df441887b100fe 0x12940f9834b0ede) (w 0x2a342fe831309a2 0x18146bc811f0fce 0x34543ab4a8d9b5a 0x213c0af863312e6)))) (q (q (q (w 0x22341a588310f62 0x18142fe84cf09a2 0x347a267c4bd0f9e 0x1ec432b825702be) (w 0x1df403f83491062 0x133c1108b9309a3 0xc2409880510096 0xa746d68605023e)) (q (w 0x1342184c76f0fc6 0xc2418b81f30432 0x1f8c6d686050ede 0x36bc4c487568613) (w 0x20c43d8884f0c66 0xd32267c4bd0f9e 0x35fc08f84cf02f6 0x12940ea85fd0442))) (q (q (w 0x179454686050612 0x133e32d89aa8613 0x562268c17b0695 0x231c261465b80fe) (w 0x2d5e2728bac951b 0x167268ac6bd0c05 0xc40504d79882e 0xf444c44db9810e)) (q (w 0x2bfc59b4dbb813e 0x3f408e4b3797f2 0x347c32b40338066 0x2fe628c859e823b) (w 0x36f60c6818f0501 0x180a6dfc035090d 0x12bc3a04dc18dfe 0xd23a0c5570c16))))) (q (q (w 0x36241654dc38302 0x91c64182449b8b 0x347423f888c9907 0x36de30c8db69b8f) (w 0x2f0a6e4c3fd1039 0x92a5e1c18f0b82 0x72c5084cfb99f6 0x2cde0ba8b369423)) (w 0x15fc2bf1a45 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(19,127008760782983),(25,6752269527285920596103),(26,123160269013145),(35,74961887318280646809354337),(36,8707673947492133757067),(39,586850681679036738774913630344),(64,2877899250978160459782),(81,544756487922161857880839626892),(83,10552798648846000529427),(91,990879889489027212),(94,1004405533523132563),(95,842268799373861011),(96,6288141257870824840332470433357874),(98,1040449725315375251),(99,7932924208295196278922),(101,707149264204226696),(103,64383048328715367900954771),(106,98967926169768),(108,73752297231229032066121874),(123,118477903405421912725274630),(125,118207768879242),(127,8892344075504718610592),(129,76473265944722271093571730),(133,4464621008333423632416),(138,9187271266364548038795),(139,916151800548483178192161341490),(141,576496490458316832),(142,4722659243236857741326),(144,4722830383870988599310),(153,12483526811),(154,1697889498870243350),(159,508942496047685664),(161,1139539912234213546),(169,157232310468630),(170,157232310468622),(171,157232310435854),(172,157231907782670),(178,869295341987176495),(182,436884901942657053),(183,11806461196059701379097),(185,12953297049),(195,911232676960712175905661231149),(196,222104838832168),(203,31131758528153741401669642),(213,1121523315976298665),(232,126455515504777),(234,1139533315029967005),(280,9150639005139001606187),(296,14905478146905801613352),(298,13577348635934796931113),(302,4132304886632685076520),(304,75264266383187136241852620),(307,1000363755068018761908720402476),(313,53198934889711962890010758),(317,9298244509318174482601),(322,38690238179429178918953002),(326,2029376059480614297610),(332,118209782390931),(335,130302598029450),(351,59822521210098784730594229708680224808),(387,576493191252230170),(388,76473413541213200140656813),(397,75564763632451192010113178),(403,100615717068947),(405,1414199006430904349),(411,37478951172067865624117276),(425,8228090130621367795851),(431,38689205287875036433350678),(432,13208337187768711700553),(437,14429659256),(438,8670987650768647307402),(439,62871669612204502398615688),(442,1121523315976626377),(444,118211460325511),(446,1040455773166362759),(448,614087780911355058662230925409),(450,9224214310602153345158),(454,8560329705974331482318),(456,69521425946094034700296326),(457,109412682498185),(459,4726370957172189611122971573862534),(460,138554573168781),(462,92369178402950),(464,999913480378474635),(485,132505983885488),(487,76171588022775454071480489),(492,1504253408134668358),(493,1504246261309063182),(494,13872496536165609381943),(495,1504245711217672206),(496,114912589373578),(500,623997044324487282064853745838),(501,8191291231262544814215),(511,124524082295749764014538784),(515,136904298864847),(519,1121528814205788361),(520,8855491110951476633678),(525,15101231313),(528,96768768532615),(538,1085491220154384541),(544,69520134529876093897367686),(548,9150404801458388541468),(549,54407565547911714012545164),(553,188022327492678),(554,188022327492630),(555,188022327394326),(556,1932092074401251350),(558,129205167038618),(565,139103322218711),(569,14430077081),(578,136354475983053),(580,614086269754220192650973413528),(581,614085967522769794793001386134),(584,1837521980522823709),(586,9150512907648506642489),(590,76473561182725834091962540),(591,1013427024885424268),(597,777520038636113978410867761199),(598,15975704609030874193934),(599,3383424),(600,29319661219450040407744537),(601,12987052816778052313120),(602,720662262377963613),(603,38689574294818503111663663),(604,15090724729618744590346),(605,1116998272919207993),(611,1585337444088905760),(612,12987084341976316379168),(613,9298244509318174343337),(615,70376529477682),(616,15101075613),(621,96718530190178666863132697),(648,576504186167099414),(651,9298244509318174744777),(665,138554572284025),(673,596757829619396427690647609520),(674,16846184619),(679,1062978720112394410),(688,33853944816841031007174696),(699,4722830383871055749134),(704,83568722632727),(714,130307833077937),(726,139104060407925),(739,37782510950181813489213480),(741,9187564043223227039917),(756,114852675792886373922201692),(763,1139548161054703825),(768,72846414644858892733243558),(769,3473536),(782,213856219643910),(783,69521425946094037854437510),(784,216055242899462),(785,218254266155014),(786,213308745809960),(787,222652312666118),(788,224851335921670),(789,224853617901608),(790,1878033483897847834),(791,3449143),(792,3481969),(793,3514655),(794,3547451),(795,9187564043226314358990),(796,1049437680969285774),(797,297139463225581012236298698758),(799,3514649),(800,2139948428184489377798),(801,3318043),(802,100617059221639),(805,13826056343),(806,9150593972441799458873),(807,702631914573660174),(808,216057524879400),(809,218256548134952),(810,220455571390504),(811,3539072),(812,7504798598752546588746912274677800),(813,1288072927291588630),(814,3186983),(816,576527280341049400),(817,3186987),(820,100617059246215),(821,9335178522162638512274),(822,3547439),(823,9187564044322335940742),(825,3186995),(828,3350835),(829,3383607),(830,3210107309380807507974),(832,3547447),(833,36269877760486248263516184),(835,123158188490785),(836,1121528813467541680),(837,9335174030110903509197),(838,13872496542762679066649),(839,1581209),(840,11806479192865622130736),(842,3416379),(844,13208350699117684908079),(845,842273747377684630),(846,3547457),(847,576491542320398358),(848,28110587807869520008265734),(849,3187015),(850,218258695880776),(851,222656742391880),(852,224306009833544),(853,3219805),(854,138555110064257),(856,16107184225),(857,3219787),(858,1612417316439253030),(859,3318091),(861,1040455771018895529),(862,3481935),(863,3514703),(864,1040445325658235015),(865,3285329),(867,3187027),(869,3318099),(871,1008919579114192929),(872,3449175),(873,3514711),(874,3252597),(875,4575211411229903487004),(876,100617461899411),(877,1288077325875019802),(879,4464634540575601328160),(880,3514721),(881,1126029664449683595),(882,1035937327380496551),(883,70374583222327),(884,1000367381845491118793814278184),(886,1053965470992777249),(887,3449191),(888,3481959),(893,1008911879848591393),(894,3416427),(895,3481963),(899,1013428127551553686),(901,10469515297),(902,623996742093032377856596467912),(903,96218677321870),(904,105563586494497),(905,3416435),(906,3449203),(908,623996742093032377856596476104),(910,205060126621702),(912,37783396497502685851615297),(914,9298086840439994327101),(915,62266542601580736218923030),(916,1040449725315760270),(917,70375254491168),(919,70376865202232),(920,96718788228419618752167965),(922,68727597662268),(923,576529479565672540),(926,576496490458251296),(927,9298244509318241452204),(928,563013732679901244),(929,3440768),(930,9335178533710799151277),(931,1053969320290738311),(932,1053937981860438171),(934,1116992773347090489),(946,9335178535360402374837),(950,74055192791440091363262632),(952,94907133470422605081296911),(959,15033958433),(960,138554573062273),(964,117659959230487),(974,927827295346475041),(991,113648325319812949610463288),(1001,9150666051479267893455),(1027,1810641),(1028,999912930287362190),(1029,1288131758478589974),(1030,2629919),(1031,9150621011627119288416),(1032,562985690770702365),(1033,9298240005718076661856),(1034,3449209),(1035,3088705),(1036,76171477301772560941129784),(1037,15975704552955713871886),(1038,1585337444088807456),(1039,12483518599),(1040,1693419988130340967),(1041,1288129554824822810),(1042,106115422937267),(1043,131955220553809),(1044,3088695),(1045,70376865300536),(1046,13824811023),(1047,70375254392864),(1048,1572993),(1049,576519583088295974),(1050,66528239034471),(1051,9150666051479267770566),(1052,1040449725315334286),(1053,999915679401951374),(1054,563012083009585200),(1055,4722911480553876881456),(1056,14228791503),(1057,3547423),(1058,37480722275684918531293224),(1059,1058448728514674830),(1060,11142297321521979711530),(1061,136903225106585),(1062,11806425149669892284448),(1063,3506304),(1064,8855301932278463569979),(1065,70729798237272470224715911),(1066,85766269542459),(1067,96719821529817821747806240),(1068,8855491099955487432747),(1069,12282380311),(1070,1139543212648112304),(1071,11142315338119512449038),(1072,1360130521396797482),(1073,113812808974422),(1074,1013431975842201742),(1075,11437526296992653131814),(1076,123160135016604),(1077,16174817433),(1078,109962371203209),(1079,1139543212648366288),(1080,1044962122311065775),(1081,9335178533710799323338),(1082,927843781712404495),(1083,139100771729562),(1084,3579082717203525926944),(1085,2580767),(1086,10470252679),(1087,10551929466764516515865),(1088,990887036516016282),(1089,102814874558598),(1090,86322065752122),(1091,3099395317540793450536),(1092,1040449725382910154),(1093,1139534414675706009),(1094,139103322218696),(1095,9335178522163108225184),(1096,1139534411521531982),(1097,3481903),(1098,4612230989720454627360),(1099,2629943),(1100,2810167),(1101,391851652635901974),(1102,2547999),(1103,1292565532339650582),(1104,1288142746280001558),(1105,70126220951324129169359015),(1106,1396148323769171990),(1107,11142045110595588571147),(1108,3416445),(1109,106114953126063),(1110,213310893555784),(1111,1004405532986228875),(1112,16980361403),(1113,128646820257835),(1114,139100771664026),(1115,842269349062525062),(1116,16174817455),(1117,16779059407),(1118,9224435015574619644077),(1119,1139543211977187537),(1120,136355549806721),(1121,14362787863),(1122,132504104575136),(1123,15101075609),(1124,1013423729370775712),(1125,96718788444595699669467183),(1126,1040432130981970062),(1127,1134992872366907451),(1128,8486340029205837258813),(1129,9298212941231439749181),(1130,13208413754460270542886),(1131,1053965465020031072),(1132,102816149790859),(1133,932347939015483531),(1134,9150670557827942449320),(1135,134702658117778),(1136,1035913683047768091),(1137,70370891841550),(1138,102816619372691),(1139,16174882992),(1140,1135039063399211180),(1141,16644964481),(1142,8523395675534191083655),(1143,8634076139426088599690),(1144,123708011577497),(1145,126447528566823),(1146,126456051392551),(1147,12322888959833724805134),(1148,17833685210871661313736710),(1149,1918659564040838266886),(1150,32340684347767820887670790),(1151,1693423836756353080),(1152,12953444509),(1153,11142315338119445266446),(1154,9150639008432972570679),(1155,12953428139),(1156,8191291231259122057351),(1157,1666400589724663858),(1158,1630361895893024810),(1159,8633913992245169733770),(1160,1396148323836420118),(1161,1116976274834137143),(1162,16174817449),(1163,132505379938511),(1164,9335178522158745722936),(1165,13208332681418425950255),(1166,1126029114626760843),(1167,1126029114626662539),(1168,96718788480624496352821280),(1169,792356585258758943291015036960),(1170,1139543212648317098),(1171,1581225),(1172,927825091357057057),(1173,16645005492),(1174,1139548159443640499),(1175,8892330556458223648903),(1176,123709823770817),(1177,4722848401019082522671),(1178,12322888959833657655343),(1179,1135020363916157006),(1180,14020088508102268911676),(1181,9150287690829337731133),(1182,9335174030108822708381),(1183,13577366650333239574576),(1184,7084252354570109820987),(1185,999917328870465671),(1186,569514684835354529665783291946),(1187,9150670557827942711496),(1188,16443343048),(1189,16443342985),(1190,15101255884),(1191,968389382498336903),(1192,16711950540),(1193,100616455241779),(1194,7084387452663326171179),(1195,1693423837025083448),(1196,1053968769527603264),(1197,1914056233065988110),(1198,9334894775043940892811),(1199,12953321521),(1200,132506252378321),(1201,1728658),(1202,1130521717258764434),(1203,122060220260487),(1204,5030617005654268494683872586629272),(1205,1013431976714641568),(1206,139104396075212),(1207,1139544861982654621),(1208,13577348635934797389872),(1209,1288077324331466777),(1210,916151798998420677817390448690),(1211,8389599288),(1212,6490990099711916418892591993913376),(1213,5755654399413434187798),(1214,19647221518752543628550150),(1215,11806479192865420607517),(1216,1135037413930541228),(1217,76473708761182573218447534),(1218,13356005721448725102666),(1219,1121528813870252208),(1220,15101165721),(1221,132502963167313),(1222,132505110650929),(1223,931027632500442595833430671385),(1224,9298244509318241820880),(1225,8523206506205483950226),(1226,1085495067773632685),(1227,1126034609567867050),(1228,1085497266461581488),(1229,1288061931168702486),(1230,1040449725517127830),(1231,999913480378343563),(1232,9335178530411660304589),(1233,13577312604388663763017),(1234,76473229078270016700874939),(1235,1085494518957400233),(1236,76473450479738993033724076),(1237,3408000),(1238,576529478289981469),(1239,138555176657065),(1240,1139534414675976345),(1241,8855473083357954695207),(1242,576493741612089370),(1243,53332488495129),(1244,999913480378728583),(1245,8191286724910715617415),(1246,1085491219147604103),(1247,1950088878576943126),(1248,69521425946094587946287304),(1249,105563317608481),(1250,1035928531555958952),(1251,118211392749703),(1252,13208413754460270772294),(1253,1117015860943790113),(1254,8560329705974331457736),(1255,1040455772629557383),(1256,8191291231262276378759),(1257,616566986052672829071034056911),(1258,71032878418060948539039944),(1259,1121530463741853863),(1260,891425031574052344718489616454),(1261,15101321409),(1262,1396163716999209010),(1263,9224435015574619824334),(1264,1013431976244936864),(1265,1121528814205984976),(1266,96718234826095207838384153),(1267,12282380423),(1268,12483526683),(1269,76171219020329538498928782),(1270,12322934001327489499150),(1271,1842040971433844776),(1272,10201260055),(1273,544971292731113504),(1274,123709957972125),(1275,10551929466763308433433),(1276,36574175471409690399072288),(1277,118209782145162),(1278,70370891874326),(1279,4722929496602325114972),(1280,614091105900292574227858055366),(1281,4888640139939974792731066107494576),(1282,626472924403003990072066957488),(1283,1581105),(1284,792727003308638254),(1285,129205167014042),(1286,9298240005716868702286),(1287,76473782548158868056817868),(1288,33853797224871843798065196),(1289,203421664575586),(1290,990879889489035291),(1291,1139548161390117077),(1292,75264524642109967228846280),(1293,562985691509030944),(1294,9298212957725321977899),(1295,9224435015574619922637),(1296,25994783138088232987738118),(1297,139103053611165),(1298,1139548160517537949),(1299,37480832969660159670714408),(1300,15772401851),(1301,16174817440),(1302,132506990485703),(1303,132506990485680),(1304,1378133375638200343),(1305,136905372631213),(1306,7674768884197953224840),(1307,1630361895557636173),(1308,198465338834984),(1309,14020088512500718198876),(1310,8892371075659052949657),(1311,9150666051479267508390),(1312,139104396075209),(1313,576496490189815840),(1314,129205166907531),(1315,1058468520529338522),(1316,1085491220020125856),(1317,16712007797),(1318,32038452888361113923944458),(1319,576514084792041504),(1320,8560329705972183711912),(1321,127005875159175),(1322,188022327394323),(1323,9224457533572756660429),(1324,9187564032779745624237),(1325,16711868620),(1326,1044962122311319758),(1327,16711778457),(1328,1121528814138876129),(1329,139103993299117),(1330,240188477950899200426019979293),(1331,96718788498638895130804256),(1332,11806479192865622065184),(1333,139104932921525),(1334,162179173138438),(1335,1139548161390117045),(1336,1126002723395109034),(1337,17531343052985563827470346),(1338,70376529608786),(1339,842273746773524627),(1340,1612416766616059942),(1341,76473782579687364587471048),(1342,16980467934),(1343,1139547611365474472),(1344,13577920662914649129008),(1345,1085497268139327661),(1346,130304208887976),(1347,9298280541963551113388),(1348,1044962122311327951),(1349,85220741349398),(1350,1004420378473799833),(1351,132506990543021),(1352,132506923434157),(1353,9335178538107839021256),(1354,15717659148627495421599750),(1355,1139539913442230472),(1356,1085468127255675049),(1357,1135043459364593742),(1358,1842034374364004401),(1359,13208413748962376736809),(1360,8782716688778993169534749866459158),(1361,1288077325875019790),(1362,1612398074985767010),(1363,819750800968704143),(1364,111230362982079011971014764),(1365,1581213),(1366,14832722120),(1367,9298244509318241714379),(1368,1121528813870309583),(1369,8670969628123868012742),(1370,563003284097728541),(1371,1139548161323180205),(1372,17531416866987303042629638),(1373,13355924648406880313355),(1374,1044962121035997319),(1375,1040449725315334290),(1376,623997044287575755326783643816),(1377,1139548160853246157),(1378,562985691509047338),(1379,100067437764751),(1380,130306356682952),(1381,76473708756678421217968300),(1382,38690090848694059871436832),(1383,111225898316026437949849648),(1384,106114751733806),(1385,130872971751863002314694698),(1386,1139543211775746249),(1387,76473708761179823164465352),(1388,1139547610493059240),(1389,9335174021314206367904),(1390,576493741612023834),(1391,1053939631262097546),(1392,8892375600151817486536),(1393,1121528813870399686),(1394,138555177107636),(1395,32038674276311596202786826),(1396,1126002722925133963),(1397,9298280541963685331113),(1398,1288115259294613518),(1399,1058448728716075162),(1400,106114617491598),(1401,96768767647759),(1402,968387729405624455),(1403,1116992771535577142),(1404,224854087524358),(1405,11806479223652350337056),(1406,1747432393037717551),(1407,123709890822301),(1408,96718788228419618550841369),(1409,1819489987075645487),(1410,66526963695648),(1411,132502896590990),(1412,1126029112009679002),(1413,129205167055002),(1414,619041052521112706395909251211),(1415,1085463729074946190),(1416,8191286724913870004363),(1417,8486322025257252274310),(1418,896312544523829383),(1419,13872528070710124879897),(1420,139104060407995),(1421,132502896558222),(1422,1044962122311000233),(1423,8892389111500186714283),(1424,4612194960923368480800),(1425,1013431976714690720),(1426,123709957578905),(1427,1581231),(1428,8597218666330316988586),(1429,113809252540550),(1430,1288061930967343126),(1431,1040428282691272873),(1432,137451504222355),(1433,128658364219558),(1434,576519583088328746),(1435,1085491220153868441),(1436,134702389682331),(1437,9150670557827942441133),(1438,12282150951),(1439,98416425255046),(1440,114852675792886373519163437),(1441,130868470732792170920804366),(1442,127005875363990),(1443,8523413684433464967302),(1444,91276150149420264703877134),(1445,1396148323836420134),(1446,576487143736950822),(1447,1040455773166624934),(1448,69823804979453883109982342),(1449,842273747645841542),(1450,62266764043574415167062038),(1451,8671005655820032925834),(1452,1581102),(1453,576493741612130330),(1454,164380478373928),(1455,1540357522237022230),(1456,16174817453),(1457,74962256293718160435437736),(1458,8486511180284925698087),(1459,1121528813870399654),(1460,8302034746649408503968),(1461,1139548159443837101),(1462,70730646814491215011512358),(1463,15704318051),(1464,1035911484024561697),(1465,126458200121478),(1466,1666395640982986802),(1467,188022327492663),(1468,76171551088751611135492266),(1469,10551929455767185498137),(1470,74962256293718160435380270),(1471,139104396075228),(1472,10201341985),(1473,127005875372078),(1474,9224457533572756381866),(1475,12987016787981905813536),(1476,7600923311624432263215),(1477,9150666050926625685601),(1478,927847080649941007),(1479,164378196393990),(1480,6899902037667010003090),(1481,1126002722992414890),(1482,1126032410544562349),(1483,1139547061005803700),(1484,16174817326),(1485,8523413693231168536710),(1486,127008760971335),(1487,6862977020473640075402),(1488,9335169526511208620205),(1489,9335178530411660140717),(1490,1139539913509036205),(1491,623996742093032377854448730280),(1492,1130531065322496166),(1493,968374537145409671),(1494,8670987641421523443850),(1495,132504104468526),(1496,138548934877277),(1497,4787230567801684267853193982386351),(1498,1035927977034801206),(1499,102266863739049),(1500,8191196638075767971982),(1501,12282093703),(1502,58337570675922776699854991),(1503,9224430507025579335855),(1504,138553498763357),(1505,9335178538109181444277),(1506,1040455770549117063),(1507,792729753094504583),(1508,127005875372207),(1509,100617126535337),(1510,9335178533710799184072),(1511,9224457533572756398253),(1512,9298280541413661114535),(1513,130303873360038),(1514,1080994218401956011),(1515,8633913992795529773222),(1516,1414163272303001629),(1517,111225640025577860217970735),(1518,1139548160853369052),(1519,1121528814205984944),(1520,1139547610761617589),(1521,16174973137),(1522,13355929156955920621615),(1523,623997044324487282614945054891),(1524,279803768429039432424491483185),(1525,9335178533710799315120),(1526,123708951314607),(1527,9187564043223428407462),(1528,12953444525),(1529,96768768655499),(1530,102266863780006),(1531,36574323054390371930439724),(1532,1085494517749383337),(1533,74962256293718159898493070),(1534,8634076139426289926282),(1535,1612347497450889254),(1536,576522881220599840),(1537,132504104632497),(1538,918845935957803149),(1539,12953485489),(1540,1288072927291637782),(1541,8302034753247283634336),(1542,927841582420713487),(1543,74962256293718160636829871),(1544,824254950485975175),(1545,1139547609687875765),(1546,128106460790951),(1547,8744810635517526139046),(1548,130305752514731),(1549,118210050842771),(1550,96768767614991),(1551,114912791191690),(1552,9298244509314483322985),(1553,129204428857483),(1554,9298194954321929101383),(1555,74962293209700666021634215),(1556,9187577558970112794774),(1557,9298276032309361516649),(1558,36574175471409689794969625),(1559,75566571647587284057178284),(1560,14462490573459618586630),(1561,36271648864101102483046444),(1562,138554170392762),(1563,824250001408475270),(1564,1121523862846480534),(1565,1581089),(1566,9150639029324163661929),(1567,8671005664617938149515),(1568,1135024761962668118),(1569,554660008826812765283191709832),(1570,91281500304216125042147366),(1571,96768432914478),(1572,1612416766884765734),(1573,118209782366361),(1574,129207717519547),(1575,1139548160853246125),(1576,235851083202582),(1577,83571004416057),(1578,1843393),(1579,842273747646120104),(1580,1135039055613829232),(1581,18438258805648117498970122),(1582,106114953109676),(1583,1126011519823593628),(1584,13208413754460539248710),(1585,129205167063215),(1586,224852074258438),(1587,1841985993033531402),(1588,16913465589),(1589,6899906541816393212043),(1590,1058448728514674823),(1591,869297544702091441),(1592,109413689245831),(1593,13356163207),(1594,842273747176317063),(1595,112443752373287389384572978),(1596,139104597409979),(1597,1062978719843836074),(1598,7674777890850203615367),(1599,9187491976281393873030),(1600,1121520012408012934),(1601,8486322025807343861928),(1602,100617260589203),(1603,102816619511955),(1604,76171551088751611135533226),(1605,16322417233370934451429382),(1606,554660008826812776828734914696),(1607,127005875388591),(1608,1040434330542112918),(1609,100617059377302),(1610,14967038030),(1611,102266863665299),(1612,10469466139),(1613,12323366372182095224911),(1614,1974465),(1615,15435915363),(1616,75264524642109965081100456),(1617,12323460986805389221902),(1618,12885696545),(1619,9150620988537844391975),(1620,891425033308082321392344514600),(1621,70729023428980979902242951),(1622,1504311682318065711),(1623,963872585039691799),(1624,1666385741552508947),(1625,132506722099376),(1626,1139513522277220522),(1627,792351447360810974627047637024),(1628,1396163716999208998),(1629,6125438744705404038538038238920710),(1630,96718788444595699669393440),(1631,11806492703664571342873),(1632,707149814161375372),(1633,11437247068317056942099),(1634,1819518574713471015),(1635,1008919572671488015),(1636,76170591731917752355733652),(1637,1288061931168702478),(1638,222654258888719),(1639,12953444512),(1640,1117027412125221016),(1641,12953428128),(1642,117657945956491),(1643,11142090152090762821673),(1644,1824026575072108616),(1645,14020102025499160444988),(1646,747805852612901954708832616486),(1647,1837537373954220104),(1648,100616455266439),(1649,127005875183751),(1650,13429788193594314154028),(1651,10847144907794660253719),(1652,837770148085883052),(1653,6125540257300004097690147737665578),(1654,1040453573673607303),(1655,1035933474257379361),(1656,9224430507023834407051),(1657,7342512083313423121744144143638577),(1658,1914089222441812010),(1659,8523413693231168536719),(1660,1121528813870252205),(1661,932341341542989970),(1662,824255500577259655),(1663,7674638254519522279560),(1664,213858971246598),(1665,136905574195431),(1666,132506990682288),(1667,1085466478122492072),(1668,132503232192687),(1669,123708950945945),(1670,1396207697397170198),(1671,96768768655375),(1672,9187564045425672847533),(1673,213858702778378),(1674,2744448),(1675,162181455118376),(1676,9187564039927511089312),(1677,2434168958625181997713866424156184),(1678,123709958095001),(1679,130870942632526845019684878),(1680,8782600290678451883182326737420302),(1681,891425031574052344718489354278),(1682,132505983910064),(1683,132506722099393),(1684,11437526291494759424041),(1685,767614100285683728870908674075),(1686,2176950012070290743302),(1687,136904298963101),(1688,9187491980683265704093),(1689,9335174032310597722319),(1690,11142099159290017587238),(1691,1139543212648169648),(1692,157240564826126),(1693,1085495068646301872),(1694,53330676514872),(1695,1126029113016328365),(1696,69521425950597084236365958),(1697,11585037196439035723823),(1698,16174710961),(1699,2351232),(1700,9298280541413661106343),(1701,70370489188366),(1702,1139548160853377200),(1703,3121280),(1704,4722848400468722704410),(1705,792320315381066004991593152541),(1706,131957033582760),(1707,9335174029561080225960),(1708,5030607101226152902634003258679360),(1709,842273747377504394),(1710,936862535235256395),(1711,492749472607348385689250130003689879191592),(1712,1135012667334762560),(1713,1040455772025577647),(1714,70376529608754),(1715,1010267275345448851108805279782),(1716,7261399777570449922909246547361830),(1717,2398310943704054120463),(1718,12282282007),(1719,1117021358502240355),(1720,132503030800430),(1721,11437801047356919398438),(1722,100617126535303),(1723,1126002723059507354),(1724,132506990534832),(1725,307042983687456023622700843014),(1726,19646963250823611354791942),(1727,1067475719784079514),(1728,121509860958346),(1729,968374536742699155),(1730,96768433111086),(1731,96768164479022),(1732,3288653839),(1733,12214525975),(1734,96768432128039),(1735,14314966166514163875880),(1736,2914846787819471519759),(1737,93469629595694),(1738,932341341542989959),(1739,9335174030111239012560),(1740,136343804387383),(1741,9335174030110165172429),(1742,9187577550176570228888),(1743,136905372590249),(1744,129204361732238),(1745,102816082665614),(1746,576522881690370096),(1747,11437526309087952166950),(1748,100617059377294),(1749,1139543211842961581),(1750,15101321294),(1751,1288077326546059289),(1752,3506368),(1753,927827290380312609),(1754,1004405533456105642),(1755,508942495779250208),(1756,7674638264415596781703),(1757,71637156783845438154547342),(1758,1080969475833340078),(1759,8265145765400755634350),(1760,2973824),(1761,1004408831453962393),(1762,11437233557518913028111),(1763,139103322226841),(1764,12987084350772744937504)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2500260,get4 s2500260 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2500260 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc4a6e5c2e91055 0x17ba3a4c3150e92 0x215c3d84d4f9a9e 0x78c47d48579062) (w 0x554182803f0022 0x1a54427863313fa 0x1c8c4c743059356 0x351c0aa498f8d26)) (q (w 0x183424b8a4e9b9b 0x3146628884e9b9f 0xac447d4dd186c6 0x43c0e4800f0426) (w 0x55c0888347014e 0x29e1918d4e801f 0x2ab2087c5b30e6d 0x4461f783f1071e))) (q (q (w 0x1dda0e4c15f0e61 0x93452142b182be 0x3e0078342871f 0x26aa39bc0830495) (w 0x57c40847779062 0x374e38587b09a9f 0x12fc20a808b0221 0x375625f841509ba)) (q (w 0x1eda6e0cdc10a71 0x115a6ebc77502be 0xb943cc4dd99186 0x11fc5b44ddb8f52) (w 0x215a5b4c415097e 0x25da42bc79f1ba6 0x1ef43dd87351686 0x374c4188657023a)))) (q (q (q (w 0x342c126888b091a 0x1c425f8d1d0902 0x12fc1f78dd50efa 0x4764638b69082a) (w 0x195a5a1c3c10ac1 0x3cc16649bf937e 0x3756132877c96d3 0x8ca183c28f060d)) (q (w 0x21ec1954ddd84ae 0x115c44c891090f7 0x225c533489981ce 0x15a44e948979222) (w 0xc7c696815493a7 0x210c07782dd05c2 0x195c4718a430e7a 0x18926efc3391062))) (q (q (w 0x5446898303063a 0x363e6808d8e9bc3 0x23e46f089fd0d3e 0xce441886570c6a) (w 0xeb4100855291f3 0x2d0e10a8b429bc3 0x378e03a807b11f1 0xd1c6ef831f05c2)) (q (w 0x20c42578693068a 0xf0c51a4de58672 0x379e0988316946b 0x37a6252817509b9) (w 0x7fc12381cf108d 0x17ec4cb8db49bd7 0x20c5978b56932f 0x37ac0ff82690116))))) (q (q (q (q (w 0xf8602a83e09b6b 0x34926f6c07f07bd 0x75c1a44def900e 0x1c406e88e29be3) (w 0x2a6468382449be7 0x13846b24d07852e 0x117c63f8dbe9acb 0x20f61fe883c98ff)) (q (w 0x37d6303830b0495 0x35d46088da901a9 0x30465a98bbb052e 0xc5a6bac6b10fb9) (w 0x2c642a08a8b9516 0x1f744e1872b091a 0x20c42618c7d0762 0x18145dd81db04f2))) (q (q (w 0x31f61cd839506aa 0x2c6404d813d0309 0x354110821f062e 0x64414b8825191a) (w 0x3741cd8ae518fa 0x740828bbb059e 0x2d4c07e83950c0a 0x56c28840d5852e)) (q (w 0xd544a880d4827b 0x6166d5830881ab 0x56c3888a1502b1 0x1df4319851100fe) (w 0xd6406d8831109e 0x22346d689db1526 0x3f406e8297053a 0x23a44ef43098c0a)))) (q (q (q (w 0x135405048e98c0a 0x147429184e511d2 0x2b9425f818b03ae 0x37409e48e9852e) (w 0x30443be8dad1062 0x307c1118550827b 0x7ec09e80a10132 0x2eec00e88e90322)) (q (w 0xa5c60880d50612 0x2665a98605097e 0xebc62f81791469 0x6440fd80991a7e) (w 0x181400e8bbb11d2 0x304406a8309097e 0x764ed829716a6 0x1f3a04cc8310a21))) (q (q (w 0x1d0c36887c116be 0x139c27e8c551062 0xb3c06e84bf003a 0x765a9802b020a) (w 0x1bea09ecc6f069d 0x56c09e83099386 0xec41ac8486827b 0x1f7441783f507da)) (q (w 0x4f406a802b1776 0x41400e84c301fa 0x235c3f446fb96a6 0x1bec412883091af) (w 0x190405884548df7 0x238c4fe80730da2 0x23a630689ad0e86 0x1f9c4d28443142d)))))) (q (q (q (q (q (w 0x1bec27280d50c0a 0x745a981050986 0x1f3c47487dc8df7 0x37417b86fb11d3) (w 0x3f400e813d001a 0x30443be8b53020a 0x291c51181308df7 0x23a43f349a594c6)) (q (w 0x41400680dd05ee 0x269407e877d027a 0x13ec28e84e70322 0x35400e86fb09fa) (w 0xb3c14b829d1822 0x24fa00ecb530056 0x23bc3e040d584ae 0x4f404cca290132))) (q (q (w 0x2eec015801d01fa 0x1df237dc0dd16a6 0x2eec16786fb1bea 0xd2237dc01d16a6) (w 0x1ac40b248ab9156 0x59664e877d0fba 0x1ac614b86fb1156 0x644560845d1665)) (q (w 0x5ec09888b1135e 0xa7464e83490696 0x2d4c01582cf052e 0x254222ec6b1003a) (w 0xf2460246fb93ea 0x27410d82088793 0x26437d87108437 0xb3c06e8df50efa)))) (q (q (q (w 0x7401580fd1776 0x765a9845d0d62 0x2daa04cc73d0f61 0x1f8a22ec4a10bbe) (w 0x10644a846b184ae 0x9dc11244199a62 0x15cc0fc895d0096 0x10742d041f98316)) (q (w 0x9f40ed894b0ae2 0x7e40c885230bb6 0x76e00e82cf052e 0x4220fcc5e11709) (w 0x181a112ca5b14be 0x2a2a455c35918fe 0x2dd43f048e99062 0x252e5ba8774927f))) (q (q (w 0x1c4c4aec93f0fbd 0x8941ac8a32934b 0x148c0c88005053a 0xa5c00e81db15ca) (w 0x26be6e887de83b7 0x1b4c4efcb5f0f81 0xb3c45788b0942b 0x2b02457c77d003a)) (q (w 0x20c466824303ae 0x76c167829715ca 0x22bc121c01d03fa 0x120438848af8efa) (w 0xc5c1e88bd4942f 0x12940978b19028e 0x742ef8a17148a 0xf460ad834b03b6))))) (q (q (q (q (w 0x4bc57f805f028d 0x56c2928a23942e 0x2b0428d8a228a4b 0xa5c1e88ae50a4a) (w 0x56c1a581db003a 0x17c089814087a3 0xf4409e8687025e 0x4f600e815b0696)) (q (w 0x1411283551155 0x7445782270bbe 0x1e0428843d1853a 0x149439587c28a4b) (w 0x22bc06e848d0a4b 0xf440ed8781027a 0x46422380da9157 0xa5c14e8149028e))) (q (q (w 0x74455812f00be 0x1e045e0852481b7 0x4f445780dd01b6 0x1ef206dc3d103b6) (w 0x1f22292c80304ae 0xa7464047819712 0x36e06d801d000a 0x422455cdc31161)) (q (w 0x37ca457c0350982 0x4f64128831027a 0x3204112840b1885 0x422205c101000a) (w 0x764002840b022a 0x7414e8ac103ae 0x36c412829715ca 0x42609e81db07a2)))) (q (q (q (w 0x18402e83ab0449 0x181c0c8830b061a 0xa7409e81090a3a 0x2b9406d801d000a) (w 0x22ba030c3d1052e 0xf4412180611b5a 0x7400280db07aa 0x3943ac401d853a)) (q (w 0x36e48e8a0a80c3 0x23f200ec01d05b1 0x7fc63d41098b6e 0x1eac665877a822b) (w 0x1d5c0728156827b 0x89626087cf03b7 0x26d20b2cb2702c9 0x90e06e82d50506))) (q (q (w 0x2821e8c38b1865 0x1054698440b82f2 0xf540bc8dad104b 0x288e0c18cce915f) (w 0x11144738961090d 0xe42222cd03130e 0x2f5a1c8c057119a 0xfc2243c1910352)) (q (w 0x266a1e1c3f30786 0x301c1a4487b90f6 0x6ec37289d0948b 0x137456a888c8dcb) (w 0x90c4fe488d8826 0x7600e82d28487 0x20c43db8d650f69 0x291e0c78cb493a3))))))) (q (q (q (q (q (q (w 0x15f2473c8e706b5 0x72545cbd5148e 0x95c42c4a93835a 0x1b960d686e490b3) (w 0x2efa560c5df0bf5 0x7ec0fc4aff8bc2 0x2c660ae8b7a83f3 0x32f2533c60f14cd)) (q (w 0x9f451e4b6b8c32 0x2dd62f08ba2947b 0x372245ec5e11179 0x184c1c04b7b8c2e) (w 0x2e1630c8d528703 0xffa4abc60912ad 0x177c1e743ff8c2e 0x4760bf811c879f))) (q (q (w 0x283a446c4bf1119 0x20c46ac4a0f8bba 0x226617488989713 0xe4244bc60f112d) (w 0x2a2c2bc405180a2 0x15e635687be8723 0x26b2305c60b13fd 0x184441f460d8c1a)) (q (w 0x186630c8cb68d5b 0x336a3dfc44f1bb1 0x186c566483f8c12 0x186e30d872a935b) (w 0x150a299c5331031 0x185448c45438982 0xce441883448c2b 0x14740d784f89033)))) (q (q (q (w 0x27fe0ff82469233 0x1d121c0c5cd0701 0x184433047458bba 0x19864188b6c8c23) (w 0x43a2e5c18f0b95 0x183c053410f8c12 0x1460028050814f 0x29ea304c6171801)) (q (w 0x17745e6460f8bba 0x29ee2ee8bea8c2f 0x2d524cbc5df132d 0x20c44a24a8b9062) (w 0x2b360b88dba928b 0x280a299c5cd0a65 0xdcc1ad4a03897e 0x2d561268d0e86e7))) (q (q (w 0x20264048ac907dd 0x97a194c3291681 0x55a12fc6530ce2 0x2c3c3be465381ba) (w 0x6a60d4877c8ce3 0x13f2564c9270321 0x7ec1b64b418a8a 0x59662a816483f7)) (q (w 0x16725b6c18d17a1 0x314c3f244d789ae 0x2efe48f8dea9747 0x2eb25e6c92d0321) (w 0x32241234bbf977e 0x1c425f5c91f17a3 0x1e2a600c15b028a 0x52a602c75701c6))))) (q (q (q (q (w 0x12e09b81330096 0x4ce3a782f30f51 0x4de0dc81cf0995 0x6e658e81d7165d) (w 0x1e7a265cda30ef9 0x2fac1b64aed95da 0x73c16c4beb8c0a 0xd40808c929823)) (q (w 0x51c3434c1f897a 0x376c3c14c3382b6 0x1ee417288009887 0xb945334c6f8f26) (w 0x31f603f87c898f7 0x233c3b383350f55 0x12e0258144919f 0x283263fc36308a5))) (q (q (w 0x32062c8858d07fa 0xe4a351c6a30de5 0xe4e04f809d02e2 0x2a649c4130741) (w 0x1e3a65ac6d90cd2 0x201c5704cb781e6 0x80439b4ae18886 0x20741fd8cde8e6f)) (q (w 0x83c5264cbd898e 0xc0c1808043149b 0x9ae1358bca99b7 0x93c0ef831f15a5) (w 0x343e2d987409797 0x2fb468e847f1559 0x25ac4a4447f897e 0x27d44a64bed894a)))) (q (q (q (w 0x16642fa89909a63 0x354e0ee85529a7f 0x1ec43e08de50f3d 0x24843fe4d598f16) (w 0x1eea490c7b70f22 0x20c43dc87b5159e 0x31861b18c60959f 0x1f3a6b2c15f068d)) (q (w 0x1dc41a24dbb93e2 0x1a740af83210c9e 0x1dbc3d886570c6a 0x374c57643459062) (w 0x27a41a2877d00fe 0x1e7c418884f0c66 0xd8c4e443459b5a 0x311a3b8c7df0fca))) (q (q (w 0x2b726e1c07100fe 0xd241a24dc983ce 0x32b665684fa9bb3 0x9e61a282791bb1) (w 0x226a6ecc8c70689 0xd8c3b7875702ba 0x5943c487cf13d2 0x37646d684bd068a)) (q (w 0x56431686469137 0x243c3be807f03ce 0x1f7c67b8b9b000a 0x1e244f484bf1136) (w 0x36b425e834502ca 0x1e2c3f084e71bb2 0x1df2316c34502ca 0x564038807f15e2)))))) (q (q (q (q (q (w 0x15bc53f464793d2 0xba42fe85fb0fca 0x18b43c587571222 0x18bc13c84cd0c0a) (w 0x1e246d686470c92 0xd146ec84bd02ca 0x227c59642798f3e 0x37643c4876f0eae)) (q (w 0x64c25e834502ca 0x5943c5879f04f2 0x5946d84279868a 0x5121a2c6330f16) (w 0x22040c885fb0572 0x1df403881791b52 0x1ec40b1887f02ae 0x47c3e0878b02ca))) (q (q (w 0x1f3c26684bf0c0a 0x1e122b7c279097a 0xd2c0258145190a 0x2f340c885fb0572) (w 0x191e44787b08c5b 0x1e145c68da90ef9 0x301c1a6488180e2 0x191c316818d1102)) (q (w 0x36bc0a9815902b6 0x12fc30283450ade 0x9e425e87cf099a 0x12f43e789f10eae) (w 0x20c4147869e82b3 0x1d5c17187b0868b 0x1f3c2c08345069b 0x9e42688159097a)))) (q (q (q (w 0x1a44c441598f3e 0x5d4266814b068b 0x328a0bac27902b2 0x24ac2fd456f9a2a) (w 0x5d22c0c605099a 0x5d613c815901a6 0x5640ba84810b01 0x1f3c3c489ae82b3)) (q (w 0x5d628e81d3003a 0x12046dd89af0f9d 0x9e625e89db1062 0x27344a8856d09cd) (w 0x5d423e84bf04f2 0x5644ed88310902 0x181426685fd097a 0x133460981911b5a))) (q (q (w 0x3354648417582b2 0x1544272856d1312 0x2eec0488055123e 0x12fc0ac8db50c0a) (w 0x11e466a4055897a 0x56428f8c91152e 0x17242fd4091897a 0x12fc302837f06ae)) (q (w 0x2a13cc4bd099a 0x6bc27d8091017a 0x36c1b6409182b2 0x181413c809109ca) (w 0x5640c88175097e 0x162c27f8cac8123 0x5e403740bd9062 0x3044037c09d0142))))) (q (q (q (q (w 0xfd400280210056 0x75c0ec806e81b7 0x2f41fa80db09f6 0x18141d785510aaa) (w 0x6b46d886bf1b5a 0x12fc002836d09ca 0xd541ac8a9680df 0x1df402a809100de)) (q (w 0x1c240ac81911b6a 0x13344cb8831095e 0x265a02ac7e302b2 0x564266805502ca) (w 0x1be12b886080ab 0x1bc3d84091928a 0x195c3be866d0fc6 0x36b40c88db51062))) (q (q (w 0x315402a81dd02b2 0x28fc169809080ab 0x1d7a037cc450326 0x1f5c3dc887f1312) (w 0x1df4319866d00de 0x3154418884f0cae 0xc4c0ee81ff0a76 0x6342fe892d0ada)) (q (w 0x181426684bf00aa 0x36b425e817502b2 0x1dc464f87e080ab 0x2463f1806f8f9e) (w 0x6341aa852b139a 0x18142fe8acb0afa 0x20c43a186ef09ce 0x36b425e8159097e)))) (q (q (q (w 0x2f6266817500aa 0x47c0ad88eb13f9 0x231c43b87890696 0x2f40b28acb125a) (w 0x56430284cd00aa 0x2f3202ac4bd02ea 0x2f630284cd122a 0x56405e88b90e91)) (q (w 0x262205ec60500aa 0x15430284cd1586 0x1f9458b875681b7 0x36c0d7c8310f62) (w 0x2f441884af0e46 0x133430285fb0b62 0x133402a8bdd02ea 0x230c60440558c0a))) (q (q (w 0x5640c28054817b 0x11741c840db899a 0x13342fe8a631b56 0x36c0ac80550c0a) (w 0x36e12b858e80ab 0x26a0acc0551161 0x24a43d64175843e 0x2bf469a8624830b)) (q (w 0x330a0ecc2dd05c2 0x70c277427981da 0xf344c3436d839a 0xd644e9437f97be) (w 0x1e9427087a28723 0x11765da8790875f 0xf7a23cc1e71091 0x199c0f8451f8d7e)))))))) (q (q (q (q (q (q (q (w 0x159c50f8a0e8a57 0x73c650453b8bba 0x1a622a8cb6717be 0x185c437457d8a02) (w 0x162e61382488b03 0x19aa2e4c1650f61 0x18b600e82d31b3a 0x2782323c1650611)) (q (w 0x2a92333c41502f2 0x2c143f6466b89fe 0x2b7c10d47719002 0xfae1f582d88437) (w 0xcd63fc83350ee5 0x1f5e1f6802b07d5 0x21864a38d45009d 0x26e42ce85750761))) (q (q (w 0x26944d54881800a 0x1f5c01183ea911f 0x1f5e41787dc87d7 0x1fb244dc81d0fd1) (w 0x1d6244fc7ef13f2 0x1dc43f487ef185a 0x105c20a8647105e 0x17240b2883107ea)) (q (w 0xbcc44f48eb8efa 0x2fda3acc7ef0eb2 0x290c2ea8213087a 0x1a7417985d702de) (w 0xef425787230cae 0x17243f2882f0e56 0x1d643ab81651062 0x26b20b7c6470b92)))) (q (q (q (w 0x1fd43f4875b05e6 0x1724323816f0fee 0x1fd426d875a82df 0x5642bc44db8fee) (w 0x12bc39182f3185a 0x195c34e84db02de 0x1d5c2e481651062 0x58c3b0416f8fca)) (q (w 0x15e60b1875689b7 0x5be3be85c902de 0x20c432384af131d 0x1d662e4875702ca) (w 0x7e42a0827d0635 0xec443e804f0bc2 0x122401083c702f2 0x26f449783f1128e))) (q (q (w 0x860448005097e 0x5bc01087590fc9 0x33fa010c4e511d6 0xb4414b88611a8a) (w 0xb4497803101fa 0xd4044841707e2 0x28d41b7404f8042 0x12fc0bf89bd166e)) (q (w 0x2240028417009e 0x282027c0210062 0x5be20a817f023a 0xbc242844706e5) (w 0x5d414081cf0066 0xc40b780fd0142 0xa02019c1650112 0x59402780fd1822))))) (q (q (q (q (w 0x31cc1e141758042 0x1411088bd0762 0xd427283eb02ea 0x84044803102de) (w 0xd41e483ea82eb 0x73e044803102de 0x1ac45e83b11371 0x5d404e829f039e)) (q (w 0x1394002803302e2 0xc4027816f006a 0x346a019c0210112 0x21343568da5055a) (w 0x226c3b88257027e 0x1a746d886e1057a 0x5d60b288310cae 0x36943568cef101d))) (q (q (w 0x73e4e5883104ae 0x73e0e781670fd9 0x5d409f821701b5 0xcc1fa81cf0ee2) (w 0x13c257870902de 0x20c4010810d0062 0x1df404485c902ca 0x105432387d68043)) (q (w 0x1b040b2883107ea 0x315c16940338042 0x151c32388e8809f 0xfb430284bf0e8e) (w 0xb6406e803311da 0x6dc1bd86c1139e 0x8604481650042 0x6c46d48da3009d)))) (q (q (q (w 0x20ea010c0890042 0x1204241847b1b7e 0x3f40028d5b0112 0x317a019c02118e6) (w 0x2dd410d83b103aa 0xfb41f88d490c0a 0x22400288411466 0x275a027c01f09ca)) (q (w 0x323206dcd490b7e 0x7e46a28881097e 0x22402780db082e 0x31d414b801f09ca) (w 0x59400e89c518e6 0x7e01980211526 0x8400f81b70039 0x7c0d8801c803f))) (q (q (w 0x2e7c0c8401f8042 0x23c0d88005003e 0x233c43c87dc8043 0x2edc01040339782) (w 0xadc2ed4021803e 0x13e0d8802105a6 0x25604b80950281 0xfb42a389cf1aa9)) (q (w 0x23c1248d95012a 0xb4c15a8c73031a 0x243c40f8b1b0362 0x14010808f0362) (w 0x17240278033003e 0x7c3238249049a 0x18b2019c08f0362 0xb4c15b80330bba)))))) (q (q (q (q (q (w 0x23c48780070042 0x338400281b1003e 0x286c3f340218362 0xd41e18a5e8067) (w 0x338401680250042 0x2bf46808dae809f 0x7c3cf40959602 0x5b60b686d681b7)) (q (w 0x115421c82571642 0xffc417872b0802 0x275a0b7c257095e 0x37416c81ad0eda) (w 0x279c41886d302de 0x1f3c0b28db10fc6 0x7c2e487dd0efa 0x1d7a0b7c0db0042))) (q (q (w 0x1a7409f873d012a 0x145455e40958cae 0x6b6369845482eb 0x73e00289fb138d) (w 0x7563f182571b49 0xfd420a80210efa 0x2af427f81651062 0x8860ba81cf0b92)) (q (w 0x54c63b80dd12a5 0x177451242818b9a 0x1b541408c990fce 0x15541df85630e06) (w 0x36c534858d063e 0x18cc34e87090e26 0x12bc4d58a43055a 0x95c09f8db10cae)))) (q (q (q (w 0x139c29684df0a36 0x843be81d5139e 0x17240db804f0612 0x5d455e84ff039e) (w 0x5d43f181651062 0x36c25f8cec81b7 0x1bec4f440db8442 0x26ea0bac83113fa)) (q (w 0x22ec322890f0a92 0x1404781b11b2a 0x3740ba41d5897e 0x2752110c4bf02ca) (w 0x9343448a0308ee 0x341918a69012a 0x195c34e8db10c66 0xf1c08140959062))) (q (q (w 0x1c23e8951155a 0x2543f384071372 0x1f3c06d84bf02ca 0x7543be84810b92) (w 0x32bc0ba40958442 0x120425f8165012a 0x56c4128710812b 0x120425f8165012a)) (q (w 0x256236801f08da 0xb62081c0231211 0x8406d81030dca 0x8ac1124103812a) (w 0xcc4278ac50c66 0x3674496879f0fce 0x59441888df0542 0x1df400f80070b92))))) (q (q (q (q (w 0x25402786470042 0x40c4f382830c0a 0x4144b1894e8043 0x8620b80070042) (w 0x8404a81cf02dd 0x11d4027402181b6 0x8604a80210c8e 0x1102019c00510a5)) (q (w 0x912027c005011a 0x2560d881f304ca 0x17206dc1651ba5 0x267c1d580630742) (w 0x1546e34063810a 0x293c2c380a6810b 0x6d45fd40a79436 0x16ec4154103804e))) (q (q (w 0x1a4c1a089ef0d52 0x1c242c6850b095e 0xa457a416f895e 0x5d65a78b51154e) (w 0x7561bb83c306b5 0x15145a08c711735 0x9bc2728bd08443 0xa060ff85e113fe)) (q (w 0xa7e2c285870dbd 0x2fb424f80670939 0x15426e89f50836 0x2c0469642a1894a) (w 0x7fc6448c6285a3 0xbbc521431b8bc2 0x349426e434184a6 0x347408e8dee86df)))) (q (q (q (w 0x5c40514373897e 0xdee1df88448147 0x38c4fe82fb0591 0x1cfa1dfc6570d02) (w 0x8c42343c98476 0xff46e743eb8052 0x106e25f8110880f 0x2f5a220c85d0c2d)) (q (w 0x1caa223c18b03a6 0x18145374477891a 0x91c1f3855288fb 0x16c47742478c0a) (w 0xabc08d448987e6 0x127654e89ef0e82 0xe0224fc51517cd 0xfc2285c1b10366))) (q (q (w 0x34da28dc249182a 0x146c2cf44418882 0x14541f184f68a37 0x6d463643e3930e) (w 0x46c17d869e8a83 0x151619c883113fa 0x16ba2a3c5931651 0x1874352828b0856)) (q (w 0x159451387010e06 0x5410a81cb0b0a 0x8e45a683890082 0x1bc432b866d17fe) (w 0xeec4d587130c06 0xa12145c4e11b82 0x10ae147828583ce 0x15960b28907148d))))))) (q (q (q (q (q (q (w 0x36722c3c5c11592 0x161e2c3834b0306 0x15942c38c131591 0x16ee0b2878a8b0f) (w 0x2f32309c6131039 0x47c3ee887708ee 0x161c46085df13fa 0x56c3c489270aca)) (q (w 0xd2c64e818302ca 0x2c9c455834a88ef 0x11ac524447788ee 0xa4414388fc88d7) (w 0x161e07187568acb 0x20c230bc27f1061 0x185e30b8d7518aa 0x185e30b83491061))) (q (q (w 0x1d22316c41307dd 0x228c27c46478bbe 0xc9414483028d13 0x1a960388154864b) (w 0x351a360cc5d0ef9 0x343c3dc46d58c2e 0xaea36fc7bd0f6e 0x36cc3d646e598d2)) (q (w 0x185c03f8dcc8e07 0x1d1e0fb8bea8e83 0x14423acc6171195 0x185c42745118c2e) (w 0x1dc630b88e28edb 0x1fea412c2150ac1 0xb7466d482b987a 0x26fa418c1c7051e)))) (q (q (q (w 0x185c183828f045e 0x11dc2b68a5a908b 0x15b62ef8bc317c2 0x38c30687cd0e4e) (w 0x331c03f876b0ea6 0x56c0bb818302fa 0x59413f8c0d0696 0x185c1a3427f8c2e)) (q (w 0x1c9e30b881c868f 0x1752263c617098d 0x185c2eb45d58c2e 0x174630b85d08baf) (w 0x163a2e9c6170ba5 0x185c2f7458f8c2e 0x163630b858c8bdf 0x13222f5c6170bd5))) (q (q (w 0x185c2f644c98c2e 0xd0e30b83428bdb 0x23fa2c8c6170b21 0x185c395481d8c2e) (w 0x1a7e30b869e8e57 0x12ba373c6170dcd 0x185c32b44af8c2e 0x1d0e30b87428caf)) (q (w 0x180a427c6171355 0x185c4fe46038c2e 0x20be30b882e90a7 0x29d2419c6171065) (w 0x185c527485d8c2e 0x21e630b89b490c3 0x24ca43ec617197d 0x185c39e48818c2e))))) (q (q (q (q (w 0x61e30b81868e7b 0x2d3244dc6171669 0x185c2bb489f8c2e 0x228e30b8adc8aef) (w 0x12da1afc61706bd 0x185c5ad44b78c2e 0x193e30b864e9157 0x2e2a397c6170e5d)) (q (w 0x185c02348bd8c2e 0x48630b8120808f 0x25e2460c6171245 0x185c55048cb8c2e) (w 0x238e30b8d1e91bf 0x3482474c6171485 0x185c0e448eb8c2e 0xc1e30b83068393))) (q (q (w 0x1cc2182c6170609 0x185c00747318c2e 0x23b630b8dd0801f 0x2aa247fc6171b81) (w 0x185c6a549078c2e 0x245630b8c509213 0x133a121c6170485 0x185c19444cf8c2e)) (q (w 0x15be30b856e8653 0x46a48fc6171ac9 0x185c6a8411b8c2e 0x17a630b85e89247) (w 0x262493c6171b95 0x185c65e40998c2e 0x24ce30b8c809253 0xe3a490c6171241)))) (q (q (q (w 0x185c1a0438f8c2e 0x251e30b8dc88683 0x223a053c617014d 0x185c0b7488f8c2e) (w 0xb4630b82d082df 0xefa3ebc6170fad 0x185c24e43bf8c2e 0xa2e30b828a893b)) (q (w 0x10aa142c6170509 0x21443d3442b8c2e 0x1f840f38ddc8c2f 0x174a428c79f0fc6) (w 0x16cc2e9494f9842 0x25e61fa84c892a7 0x8823a6c74d11d1 0x138467a42218366))) (q (q (w 0x327c29a49978c06 0x15544d2c6030dfe 0x26be3f089ab83ba 0x118416c49b58a7e) (w 0x81c27381b31ac6 0x195a4dcc53f043a 0x31c11049bb8cda 0x8ec24f40c78366)) (q (w 0xf2427c422196ce 0x127e29f85e28793 0x14fc10e88b9040d 0x164c27c48b98f62) (w 0xb945a549bd982e 0x195c3f2878b0d02 0x64c45c879f137f 0x81c27389bd0366)))))) (q (q (q (q (q (w 0x22e64da853f043a 0x14544c38a5b0719 0x15c44de823b1172 0x87410389b509ce) (w 0x176a45cc49f0a7e 0x41a4e3c49f0be2 0x271c60a846308ea 0xd6421b80050c0a)) (q (w 0x6cc00488b917aa 0x14fc10e8207136a 0x272e1478b68938f 0x1e7c32b86810f16) (w 0x64c0d989c70f9e 0x14fc10e8207136a 0x8745938206938f 0x30cc6ac49d38a7e))) (q (q (w 0x9344dc846d13a6 0x139c4e38c171736 0x13402b8005136a 0x14fc2fa821d040e) (w 0x26fc3d8449f893e 0x6cc11d879f0692 0x22e424f8bfb0326 0x81c02989b509ce)) (q (w 0x1caa24fc53f043a 0x24ec2f745f59866 0x30cc3f38a8b021e 0x22e65e084af0e66) (w 0x17d43ee493b81ba 0x11bc06c45f59782 0x177c1c985c50bea 0x14642c98a850692)))) (q (q (q (w 0x4dc5a384f91736 0x144da84e707d2 0x14c02680570012 0xd644c081fd0616) (w 0x177c2bd857f079a 0x36610e853f093e 0x164c5d48193113d 0x7743be809d049a)) (q (w 0xe740fe8053009a 0x139c06c89a7079a 0x15fc002857b136a 0x14fc10e849f0bbe) (w 0x120408c86e4826f 0xc2c30280ff026e 0x2a142bf83591302 0x26d427380d9134e))) (q (q (w 0x14fc24f85df0af6 0x286445c40ff843a 0x15546488c4b01ba 0x7f4185804d00ae) (w 0x5942bf83551302 0x15ec4da84e701b2 0x87429f849f0bbe 0x164c04e411981fe)) (q (w 0x139c4d38039139a 0x4dc49d848a826f 0x5942ef85550c0a 0x2b8c3258c38826f) (w 0x46409b43938a2a 0x14c026805701fe 0xd6421b83cd1302 0x269c54283930012))))) (q (q (q (q (w 0x15ec2bf835501b2 0x127c0fe821d0bbe 0x14fc27389b5000a 0x227c126809c81ff) (w 0xe4169877d0326 0x2a1407f814901a6 0xd541e680d9134e 0x7f44c0857f0af6)) (q (w 0x14c24f85df0616 0x7740028057009a 0x26d429f84e7043a 0x12ec2eb87e48073) (w 0x13406686e4809b 0x31c1108743102a 0x2f1400584ff0616 0xf2428c8a850b26))) (q (q (w 0x15ec4da84e70412 0x14fc01c820b0bbe 0xf242c98349043a 0x15ec4da84e70412) (w 0x14fc01c820b0bbe 0x22c1044039843a 0x10241e383a107de 0x87429f86050afe)) (q (w 0x35c15d404d8072 0x1ec43c584b10eae 0x264c3e782a30fba 0x242f887290366) (w 0xd741fa88091926 0x327460c805307e6 0x18141d0859517e6 0x177c103820b0072)))) (q (q (q (w 0x15e29f821d009a 0x31e3d288330f45 0x113c3f0883310c5 0x2fcc0c980570c3e) (w 0xe841f9859506ba 0x81c60c800500a6 0x181402685df0416 0x13601c821d0a7e)) (q (w 0xf342ef83a10415 0xe40268bd50af6 0xe6302853f043a 0x333a026c1810b0d) (w 0x177c5eb405382fa 0x37c427c40578bba 0x177427388f5147e 0x14c3be40d78326))) (q (q (w 0x1d5c3d880d700a7 0x1a7c16682e905ca 0x195c340878b051e 0x3662ef879f0fca) (w 0x16d444382f10bad 0xb4c1528283127e 0x5943d885df17ea 0x16441c381930bba)) (q (w 0x156c2ac89c917fe 0x1f7c54084e10a02 0x139c1268bb716c6 0x1bc431887e30fc2) (w 0x205442787130c06 0x17742ef87e50e86 0x64c5f98c3681ff 0x2f243ef850117fe))))))))) (q (q (q (q (q (q (q (q (w 0x1f8c3f080ff0842 0x17743f286030de2 0x65a07fc0dd01b2 0x1f7c01e84e11962) (w 0x6341418a3f1246 0x2b4c5fa82d3063a 0x213c38984e71796 0x95c11a88510326)) (q (w 0x37406c81650f62 0x3fc3be81e70fc6 0x1e7c32b866d0fc2 0x2ffa07fc5dd0bbe) (w 0x21443be41198a02 0x64c0b281b30f62 0x79c6958922826f 0x1ec43ab8053040f))) (q (q (w 0xa3c5a5886705d2 0x4643ef81370f16 0x19b43f187e10326 0x180c37886570d02) (w 0x177c3cf85dd0fca 0x81c02b877c8413 0x28fc27c818b03ae 0x1f8427381190fbe)) (q (w 0x195c340866d0fc6 0x17743f286030de2 0x82416c878b051e 0x15e2ef879f01fe) (w 0xc7c12b8a9511d5 0x248c6a187b10152 0x174c3be85b701ae 0x6fc27f81d7088e)))) (q (q (q (w 0x18443ef8a3f09f2 0xa3c02b80170586 0x82416c878b01b2 0x1d0c31a881501fe) (w 0x1f8427387e50cae 0x177c3cf85dd0fc6 0x21340a7823480af 0x35e336869d04ae)) (q (w 0x1ec40a88a0710bd 0x19b40f3892301ae 0x4a431040d78cae 0x77432f80a5060e) (w 0x9145e281a50016 0x139c12681c117e6 0x1df40c984e90bba 0x1f7206cc5df0f3e))) (q (q (w 0x30146f48863104e 0x54464c814d1546 0x195c42182bd0c0a 0x180c318859107ea) (w 0x3fe3f185df0f3e 0xacc056871d0b79 0x7ac2d585af0876 0x3fc18388ab0a5e)) (q (w 0x13fc06b80d90b1a 0x64c00b84f909fa 0x139c2f28b4b0592 0x15c2e687e30fc2) (w 0x18c432b8681051e 0x177442787130c06 0x35e27485df0f3e 0x16bc63b80ad0e39))))) (q (q (q (q (w 0x163c1e8858c81b3 0x3d4363842e81ff 0x10ec056814d8e2e 0x16ac2d78c7701b2) (w 0x78c15680ff0a5e 0xa3c18388ab03d6 0x213c38986030c62 0x36421d814c840f)) (q (w 0x14bc2d585af18ee 0x2fc43d840d981fe 0x53615282dd0322 0xa3c0f581e301b1) (w 0x213c38986030c62 0x377a06cc2070152 0xc0459387b1067a 0x1794103815101b2))) (q (q (w 0x18d414785cd0fc2 0x13a42ef879f0cae 0x177427381ab029a 0xc040f58d1281b3) (w 0x1ec412c833b0c4a 0x36412681c70692 0x1f8427381ab029a 0x195c31a828f0bba)) (q (w 0x248a06cc5df0f3e 0x3643be890302a2 0xa3c2ee87e10586 0x177c3cf86570cda) (w 0x16342ad8d2c81b3 0x81e30186311b12 0x93412b83490f61 0x350c156820710be)))) (q (q (q (w 0x18d4336819b1246 0x195c34082cd0386 0x77419d8300840f 0x9341a482450f62) (w 0x377a104c5df0f3e 0x2c9c3d8833d0026 0x69463b852f0602 0x1894315865d0e3e)) (q (w 0x534104858d0ab6 0x13fc28e82070efa 0xb340c981c309f2 0x179427480d701b2) (w 0x17343f187e109ce 0x18d4340828f00ae 0x1c4c30186310cae 0x177c3cf85dd109e))) (q (q (w 0x1df40eb844681af 0x13fc1cd86990a4e 0x1bc402b87e10bb6 0x1f7c49f85b10c06) (w 0x213c389828f01ae 0x35e2ef879f0bba 0x5a43ee86fb0edd 0x292c49f40d99386)) (q (w 0x3643d8414d8bba 0x33cc08d40d98eae 0x5a630186ff068e 0x44c34385f30095) (w 0xb5424085db01f2 0x177c302815b01b2 0x10a435340d982ca 0x254423683b50f9e)))))) (q (q (q (q (q (w 0x10e424886d68227 0x1f744db882f077a 0x18ac34282f50226 0x64410686550312) (w 0x2174428877d176e 0x176c5fa85b10326 0xa0c14480d902d2 0x14142818a6b029a)) (q (w 0x17343f185e509fe 0x1e2c0b287b100ae 0x1a4c3f084e101ae 0x1c4c32b866d095e) (w 0x177c3cf85dd109e 0x44e0c68d5681b3 0x3645ff819317ea 0x1f8427486030de2))) (q (q (w 0x1e2c02b85df0bba 0x26ec09b40d981ae 0x35c3c585df0bba 0x1f3a09bc0d90fbe) (w 0xd7406e8461122a 0x1f7c09b84fd05b2 0x139c06b878b01b2 0x1a643c140d78bba)) (q (w 0x2fa206cc7a50f46 0x1a643c241378802 0x5a638d8c76829b 0x5363da814d0f6d) (w 0x12120ebc28f1245 0x5ac30642078942 0x826601834e82d7 0x3342105c4bd1a61)))) (q (q (q (w 0x5ec605424592d6 0xa8c251894c8547 0xbd62118a828547 0x2a3a1a7c5df189d) (w 0xd562b9835b083a 0xe5455b8d3f0bfd 0x24ac2b9896f0736 0x34fc55b4393831e)) (q (w 0x110c103835b0736 0x63c49585ff100e 0x63c5cb42078ae6 0x81e53e82068737) (w 0x81e1038605156d 0x81e103815b08d5 0x1a1c03380b70095 0x2de0ad85ff089a))) (q (q (w 0xd5405b84a70d0d 0x15cc13b839b145e 0x2de0ad8207118a 0x2b6a103c2e50f61) (w 0x9de0ad8d19117e 0xbd21aacc9d0d0d 0xd542b9893d0a42 0x15413b42f5816e)) (q (w 0x365a05bc0b705ea 0x12942ff85bf12c2 0xa3c3cf42778ae6 0x99465042f5911e) (w 0xbd41aac18b17be 0x17fc53185b109ce 0xbd62b982bd069e 0x12341a7c72b0fb9))))) (q (q (q (q (w 0x2dc13b82f50737 0x2adc2ee839284ef 0x215408d427784ee 0xe4e2ef879e85eb) (w 0x2dc3d88d9905e9 0xbd61c98b6104ee 0x1f821c9c3211155 0x21543d8439d8bba)) (q (w 0xa3c32b86350602 0x9dc0c58c8303ba 0x139c17a835516c2 0xed62b982bd0bba) (w 0x1d0c47086ef0d31 0x13fc1da877d03ae 0xbd41aa82770b36 0xaf42b985dd09ce))) (q (q (w 0x67444f43b5873a 0x75c0f388e1078f 0xed412682650efa 0x139c17a835504ee) (w 0xe7415e85730bba 0x1be415f8c7685eb 0xb8432a862b0e36 0xbd43cf42bf85ba)) (q (w 0x94c6b442f58bbe 0x320a1dac19d073b 0x1df21e4c18b03e6 0x23a41c783c9076a) (w 0x1bbc10682bd0b06 0x16ac14382bf0e86 0x160c3cf8c790b62 0x2dc2b9820d0bca)))) (q (q (q (w 0xed63a187150dde 0xed21e6c74512d9 0x1ec41e685cd16de 0xbd455b87df16c2) (w 0x1dcc1c987b4876b 0x2dbc15f439391c2 0xc0417281dd124a 0x17942c183210e62)) (q (w 0xa3c27280b7041a 0x1bbc32b86350d3a 0xed41c987430e2a 0x2d843d8827716c2) (w 0x16c41e6894a816f 0xe4c05b85730bf2 0xed414787430e2a 0x2de17a8b6104ee))) (q (q (w 0x16042fe841f10d1 0xd5428a89e309ce 0x205c1a143558ae6 0xd5455b43938ba6) (w 0xbd413b82bd016e 0x9de1728392816f 0xbd61648ce7058d 0x24221aac5711331)) (q (w 0x5743ab4393908a 0x138c66285aa82bb 0xf361fa882e876b 0xf46214843d10b9) (w 0x139a1b0c38b06c1 0x17c00544239566 0x10de1388db9013e 0x1f9c3f282e912ed))))))) (q (q (q (q (q (q (w 0x2e6c10084e6887b 0x150400544438016 0x11361728342888f 0x1eea22cc4590ed9) (w 0x25043de446b8dbe 0x155c4cb4485919e 0x12460c98cb88917 0x191224fc2e51359)) (q (w 0x37469c44a1820a 0x36dc3cc44a380e2 0x233c3cc44a78f4e 0x27a44294485890a) (w 0x14660f381208963 0x130423084691075 0x147625e803488d3 0x15d446e8569174d))) (q (q (w 0x16c4483452191ba 0x724406899a8a4f 0x7229fc15f01e6 0xb0c474454198ea) (w 0x299c4188a688ab7 0x934220457b8646 0x180a2bfc2e5068e 0x84457345818de2)) (q (w 0x164e1908bd88b1f 0x55a2cac8071111 0x1a74421834716aa 0x16f612b84ac8b37) (w 0x12fc1bb84651075 0x17c606f8c6688cb 0x139a2f9c605062d 0x15e43d845f58bc2)))) (q (q (q (w 0x18c61318bc68bf3 0x175c2ea85b71421 0xc2469887108d0b 0x33e21880ce8dbf) (w 0x46a218c6a108a9 0x12bc3498b6b18de 0x1f2424a8db68dcb 0x195c03f88e28e3b)) (q (w 0x1c74398c2570e53 0x1dc30e47458672 0x10c689407780fa 0x2bf403b82390e82) (w 0xb1c4f980ab0552 0x26cc4008c6f0596 0x18bc38e87450f26 0x1b9430188930e86))) (q (q (w 0x10c0aa40778672 0x2c0c6898ccd0472 0xb2c05582a915fa 0x18bc44986330182) (w 0x180c3b686e513e6 0x1e4c11389b30e86 0x1f619c8c6f1002 0x10fc23988410845)) (q (w 0x1f4c3af851d06ee 0x37407187cf133a 0x18cc3c987711546 0xaa431240c18eda) (w 0x1cc16582c71a26 0x93c12980c1045a 0x1d0c37289f30c5e 0x31bc4008793044e))))) (q (q (q (q (w 0x20e2060c07d0672 0x1742211c7cf01ba 0x14ec5bf443f8a0e 0x141e2c084ee88e7) (w 0x18145d6891d15d1 0x14ee6d481908a3b 0x1d1636d811f1611 0x201e164889d02a5)) (q (w 0x332a404c4750fa5 0x1a4660480d8456 0x33140d086269077 0x68607989dd059a) (w 0x224c4818d6b113d 0x13843fd48458c06 0x4741a2809e90a3 0x12fc591411d882a))) (q (q (w 0x1d162f0874490ab 0x27a242fc35d1191 0x12fc64941398272 0x199e25f866690d3) (w 0xa8a439c5dd10e5 0x32ac5eb42a3897a 0x22765a488189113 0x18cc34e866d02aa)) (q (w 0x30e245ccdb10cae 0x494451446188c2 0x1a1c23f87109147 0x7d410f805c88ff) (w 0x1e9463d87fc80bb 0x7d63ff87910f6e 0xb3245fc0f30ee1 0xc143ff48c58522)))) (q (q (q (w 0x2d1407c84429193 0x37946c488a4919f 0x23760d98bee914b 0x6b22c0c58117fd) (w 0x249c34f876d0b4a 0xb220d6c2e901ce 0xb2617285d50b4a 0x18022d2c1931065)) (q (w 0x33f22eac1b304e2 0x36dc474877d049a 0x18060b287e30bf2 0x8dc126817f0141) (w 0xb640c981d100fe 0x134c33480fd0efa 0x2e8c30046699b5a 0x180c4498bbb0cd2))) (q (q (w 0x17e2300c1650f62 0x12bc349861919c6 0x1f9c3cf87e30646 0x1724300805502ca) (w 0x21fc67187568c03 0x12f43e78db10c66 0x5943d884bf0f82 0x19a458d877c8cd3)) (q (w 0x23863008bbb036e 0x13c2475c1b11635 0xb640c98237131a 0x1fc43f875701fa) (w 0x224c37888eb0efa 0xd8c3b686030c66 0x5943d887c10fbe 0x1f3c25f84d309e3)))))) (q (q (q (q (q (w 0x23843008bbb097a 0xccc17886248c03 0x1a4c57d873d11d2 0x120430048e1895e) (w 0x2c8427887e28c03 0x21fc3a744f18fce 0x1c4427848eb8f36 0x18cc4758bbb09a6)) (q (w 0x180402a81651b62 0x241e25f84bd0f9e 0x23ac3ab816309e1 0x5943be8db10c66) (w 0x1f3c02a84bf09a6 0x294c3008bbb097a 0x19a43be44f18c8a 0x1e7c242897a91d7))) (q (q (w 0x133415a804b1802 0x18e40ee89e709aa 0x13ec475824b173e 0x154003800502ca) (w 0x3743008bbb103e 0xae27880290056 0x12c60084850131 0x13544f384cd056a)) (q (w 0x207c02a800702ca 0x10841268ce90c02 0xa45dd8005173e 0x133415a81448133) (w 0x2fd440f84d513ce 0xac04c877d120e 0x5943d884f10052 0x1d8c36a887e8057)))) (q (q (q (w 0xfac59940998f9a 0x1df40db8b4518e6 0x22820a2c02b0cd2 0x59432b88430bf2) (w 0xb6425f80dd01fa 0x92e0158c75036f 0xc5c09881790135 0x1c0028adf043e)) (q (w 0x89c01584d30c0a 0x87e2058de68137 0x1c002823303ba 0x19b401584d30c0a) (w 0x88c26b43eb8cae 0x2e3404e80a10d62 0x87a04ec4bf09a6 0x134c3028007000a))) (q (q (w 0x27411c81dd0056 0x744012809b07d6 0x89c0b281b70326 0x92c0a286570cda) (w 0x12fc002824b03f6 0x960a284e50056 0x1df40d881f30c61 0x36b204dc02b004a)) (q (w 0x12f430186f10122 0xac04d8541028a 0x21e0438b1a8137 0x943be809b0362) (w 0x514012877d16ae 0x9600284bf0056 0xb42011c0230c89 0xc7c3b1815305de))))) (q (q (q (q (w 0x29546c8402b9436 0xac3cf409b86c6 0x210c2e4873d11d2 0x3425786570d26) (w 0x3f406e8249049a 0x6c401188470c8a 0x8c2bc85c88047 0x181a011c64501fa)) (q (w 0x8e01185dd004a 0x2aea015c10515e9 0x10c181409d8746 0x2c943af40a18602) (w 0xac40b381630fda 0xb0442941058f72 0x25543db414590f2 0x6de0b3879882a7))) (q (q (w 0x18d4488833d0601 0xa3c3a186570c5e 0x7ee145899683a3 0x1db210fc555132d) (w 0x296a111c3630a3e 0x296a125c47d0952 0x172c54342b186fe 0x181467842c18a2a)) (q (w 0xc0e071880685a3 0xc0a1bfc6051aed 0x1d1a181c28f05d2 0x123430a43a3974a) (w 0x14445ac834c87d7 0x102e0868c050f16 0x9242cd826d0f61 0xb2c3be80710326)))) (q (q (q (w 0x30143c585110ee2 0x195c340810d0816 0x59400787b0821b 0x92c49487e68493) (w 0x18a436e876f0497 0x102e64a807b00ea 0x102c09c81fd0be5 0x8340c882990016)) (q (w 0x36a408f86270312 0x1f9417782eb00e2 0x1d403d824905e6 0x1db431988530ee2) (w 0x1ec425786930c7a 0x14443be81b102ca 0x1e7a124cc95021a 0x294093800b06a6))) (q (q (w 0x214c08f81b10492 0x1df43b880711b52 0x92664a810d0a22 0x434124845f05b1) (w 0xfdc36b4249992a 0x2c142598977103a 0x1b743f282f30e56 0x2be412584af0e46)) (q (w 0xa5c3cf89e90272 0x1ec425786dd05aa 0x37464a810d02ca 0x218209cc24901c2) (w 0x1afc1fb83db0772 0x2be4494424b8eda 0x15cc6bf87e70f3e 0x16742cf85230322)))))))) (q (q (q (q (q (q (q (w 0xfd44c78d450fca 0x4e45bd87270fc6 0x1ec425786dd023e 0x38464a810d02ca) (w 0x26943f041398492 0x26ba1a9c55505df 0x2c1c2ce8d370366 0xfd43f38b1b04e2)) (q (w 0x2dec39389290fc6 0x1c403a877d0be2 0x92409c81550e82 0x1db431984af0dba) (w 0x2fe2086cc95021a 0xaa41a1413984fa 0x1d5a124c29505d6 0xee6086827d88ea))) (q (q (w 0x36e404183270015 0x19c131809f0146 0x18142fd8bc102e2 0x24ac0c8848d006a) (w 0x2f040b8804a80cf 0xb5414b82b5125a 0xfd424680670db2 0x40460f882f0e56)) (q (w 0x1d5c1dc84bd0c0a 0x13fc397404b821a 0xb944f9824d0b3e 0x1a04452406787ea) (w 0x188407b409f8cae 0x3de025878a8147 0x5c40058083086d 0x14740ee82ee8107)))) (q (q (q (w 0x5c62aa84e50a8e 0x1f94033886b0f61 0x5c41fa8271130e 0xfd4138859d0b3e) (w 0x7746e14067904e 0x1db43198155060e 0xc7c0e0825c82e3 0x11344f98867063a)) (q (w 0x5cc3d8836b04c7 0x1e7c14781711932 0x1a04413827100ce 0x3dc25786570d26) (w 0xd4113882f07fa 0x1304086804b0eae 0x12f43ee8c95097a 0x19e47186568097))) (q (q (w 0x144207bc4bd0fb9 0x56c667410d81c6 0x3294177c03502e3 0xc9e02584bd01ee) (w 0xc9c07b8b810095 0x23ea07bc9670097 0x18420f2c1df03ca 0x33340c4432785d2)) (q (w 0xee6234883886d7 0x51a1edc5b30ba1 0x33bc3f4414780d2 0x6de0db87a087fb) (w 0x1d9a205cc991155 0x30ec3bf442182be 0x117e0258462886f 0x1df2231cc3b0f61))))) (q (q (q (q (w 0x136c3dd44698116 0x12a6138877c88fb 0x1b7a25ec0d30281 0x10dc61d804b08de) (w 0x6346de8272886f 0x130612b806684e7 0x15da266c01f0065 0xe1c39344d592be)) (q (w 0x2be226bccdf08ae 0x262c39744db80f6 0x5441944f1905e 0x11447f44fb8026) (w 0x2ad43ee451d8086 0x147e3b787b10fce 0x1df2291c1c719ad 0x12c3e741f383e6))) (q (q (w 0x25604a877c8af3 0x1672261c04b0985 0xef436b437f86fe 0xe1c4db85b31632) (w 0x6bc3f2879f0852 0x115c3d887d70fba 0x1db4369863308aa 0x12c3e784af0e46)) (q (w 0x12c3e7816501ca 0x1f940d6878a8b37 0x12c3e7859b035b 0xc240b281ac8b37) (w 0x166e02587cf0b36 0x1f5c1c385890d09 0x1c8c3b686d308ae 0x84c072872f095e)))) (q (q (q (w 0x1f9417983470686 0x12bc34984e90b92 0xf400745898af2 0x8941798973001f) (w 0x1ec45af87c10fca 0x5942bc858901ca 0x1db436986330c7e 0x1f3a112c4af0d26)) (q (w 0x8960258225035a 0x59423b843d0f15 0x12c2cd82250612 0xfae1f5872a844b) (w 0x1df221ec31f19d5 0x232c3be41038206 0x166e585877c8b13 0x1f9c39185b3035d))) (q (q (w 0x6b60d684af02ca 0x172e39689570fcd 0x15e43f280550359 0xb2422a41ad844a) (w 0x89640a862f0da2 0x6b43ab42c98c92 0xf41de8430835b 0x1cac3698387002a)) (q (w 0x1db448a88530ee2 0x325a218c7d70fba 0x23340d98443003a 0x1f0443f8b5f0efa) (w 0x9431986d300e2 0x10c43b68771097e 0x3940d6804b0f62 0x1a4c00741ad8af2)))))) (q (q (q (q (q (w 0x1dc41a6863f0c66 0x1e2c3b684af10a6 0x3940d6800f8f62 0x18a426b41ad8af2) (w 0x1b841a787e70fba 0x214c22a80b1007a 0x1db43698457002a 0x37ac0c840158ee2)) (q (w 0x22b21f3caff07ce 0x17e40d644438d8e 0x115621887ce835b 0x59402585f18f12) (w 0x288c3be45f9835a 0x1f043c5810d0c03 0x6b40b285f9097e 0x56c1a581ac8bf3))) (q (q (w 0x88a0d6c7570bf2 0x19f403a8155008a 0x1af41ec83fb18fe 0x20bc07888430da2) (w 0x195c3a186030e56 0x233a111c36311da 0x55c03888cd19c6 0xf660d981ad0096)) (q (w 0xd21fdc0dd1689 0x3746c581ad168a 0x1d122fcc5790862 0x29b40d242c98592) (w 0x18c646184308c2b 0xcec41846398f9e 0x242231fc9110c7b 0x197c31080750252)))) (q (q (q (w 0x244416682e7034a 0x69632b8681051e 0xb222fcc77f0bf1 0x1f92164c7b101e6) (w 0x19163d88225844a 0x1a5c63d857f0fcd 0x3cc32287e50f62 0x3224123457f8f9e)) (q (w 0x20a45a54247974a 0x642324c4ff0bae 0x9ae0d68cb504d6 0x3792334ca5f0359) (w 0x33a233ec0f30c7e 0x1af60d68697996a 0x2f3c2618de104d5 0x6b401a85f909ca))) (q (q (w 0x15fc3c5426b8c0a 0x19a4135804b0f3e 0x17e427284c314ae 0xb243c546698c0a) (w 0x9ac3348a5f0fca 0xd42618a570af2 0x17e42728605035a 0x18140fb824684d7)) (q (w 0x32d41f38ce883ef 0x91e3028de1035a 0x18c2164c49f0f15 0x91c1f3c5790096) (w 0x1394261826b03ee 0x7de0d680350bf2 0x2ffc12685cf11d1 0x1f943d887e1111e))))) (q (q (q (q (w 0x2f341418193174e 0x1bbc30282d505b2 0x1f3c21880dd0e86 0x2edc3ef872b091a) (w 0x12c2fc81ad006a 0x13fc35a424783ee 0x37416c8c390326 0x1bbc0c882470862)) (q (w 0x1f7c02587cf0e86 0x7dc0d68035176e 0x17e43ef42478bf2 0x13fc2c087e084d7) (w 0x64c58783e50b3e 0x99459d8bd3043a 0x7dc2fc81ad006a 0x13fc23d8994843b))) (q (q (w 0x2fd40c987e117fe 0x7dc3a186ef043a 0x130c1238265031e 0x1f7413581ad006a) (w 0x1a6c06e8430843b 0x6b401a8579048f 0x6b401a8605172a 0x1dc210ec3e7043a)) (q (w 0x64c58d409f813e 0x9941e4426b9066 0x1f9408c87e084cb 0xadc0c987e31852) (w 0x10c406e82d505b2 0x2edc3a186ef0322 0x1f3c3ef81ad006a 0x17e402581f7043a)))) (q (q (q (w 0x20d466281188793 0xd8435387e30c22 0x1bbc3f084e107a2 0x1cac41783bd0e86) (w 0x16c4141888e86c3 0xd843f28c2905aa 0x83421880dd06c3 0xd43e787df0792)) (q (w 0x17e40fb821d035a 0x91c01a43c98096 0xd843ef4247835a 0x91c106843101ba) (w 0x6b401a83c90af2 0x1f740fb85f9043a 0x7de200882e806b 0x1dfc02580350c71))) (q (q (w 0x2c6c64d859e806b 0x18cc1ec421d84e2 0x12fc5a280dd0eda 0x15ac1bf4247806a) (w 0x302408f80dd1922 0xd1466043618e82 0xd8408f89e901a6 0x2a440c8877d0e82)) (q (w 0x1f040d68a3d09a6 0x1db43198247097e 0x16f43d84345806a 0x302403f80dd0fc6) (w 0x195c123877d06c3 0x91e6d6876d0c66 0xb421a2c035068a 0x1e7c0058a1b049a))))))) (q (q (q (w 0x2edc0c886d90fce 0x2f3c0128055035a 0x2474577437f8c0a 0x18145d68bbf18ae) (w 0xdfc3d843c9897e 0x13943028bcf0792 0xe9a1bfc035068a 0x11431483b70d72)) (q (w 0x24d407888f7076f 0x302403f80a90af2 0x18cc29687df0e82 0x1df41a2876d0d7e) (w 0xd425f87c106fe 0xe8c100869686ff 0x1540d68beb0636 0xd8432b43a3897e))) (q (q (w 0xe8c3be876d0c66 0xd14272837f1b5a 0x35fc6484345806a 0x3c457d8d7c86c3) (w 0x1f3c11887e70f62 0x934021859d06c2 0x2a411b823901ba 0x1d0403f8c09023e)) (q (w 0x12bc349877d0096 0x195c336876d0c66 0x18dc0c981b31b5a 0x154269804b1736) (w 0x139c01a8025097e 0x361868a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,220453289410566),(7,7084369463001680650262),(10,1135030257238409238),(14,136901748514982),(15,963884132261617799),(16,136903090692231),(17,1058469619772547207),(18,123710024900743),(19,127008760782983),(21,968387731620216967),(25,8634008573885799587975),(26,15034212544),(28,16846266539),(35,9150621010532305518689),(36,8707673947492133757067),(37,1827031),(38,1013416029835419671),(39,8486434621845811880075),(40,67103279127421206809239691),(41,12953264174),(42,16980386015),(43,139105067270384),(46,61057284826165919385501835),(48,1008889885857865751),(49,999913480378753163),(51,292760367212527630),(55,108208011494538642077917263),(59,614090803521155609590000640032),(62,614090803521047484716036775968),(64,2877899250978160459782),(65,72845455265532327670988934),(66,16980385945),(67,132502896558215),(72,108208011521562439939965007),(74,8892172917275247042606),(76,76169927378895325261996079),(77,846782119921144469815990378511),(78,13355924648407215857675),(79,2914878330061172506646),(80,1414163272303001611),(81,25993897478173524536410118),(83,37783101264017565820608544),(91,139104395567159),(94,10552501480542980923424),(95,842268799373861011),(96,614090802672497257325397401632),(98,1040449725315375251),(99,8634112156669644849190),(101,707149264204226696),(103,64987621918987124745617555),(106,111225787599529898595065903),(107,16980599024),(108,886435798775119776134115835951),(109,12282200097),(123,14429577351),(125,118207768879242),(127,7464223873909382567510261274902572),(129,9150666051479267237934),(130,1080985969245421601),(132,299616854535100679027463176198),(133,4464621008333423632416),(134,355814610286411801),(135,68727597793372),(136,999920627271458958),(137,1139547611030405301),(138,1062978719843836079),(139,916151800548483178192161341490),(140,13208413754460539248678),(141,35738154893344),(142,8301967166263631487118),(144,463901001343385614),(153,9150422813657874776121),(154,1697889498870243350),(155,34155733450810477121011761),(156,132506654998697),(158,86447494099214436525146126),(159,508942496047685664),(161,1139539912234213546),(162,2213875032562933694490),(163,990904628702060698),(166,886435798775146797731880108079),(169,8633941019883402027051),(170,157232310468622),(171,157232310435854),(172,16980385979),(174,10200817693),(178,1581239),(180,120906233110589793607516210),(181,68725986533401),(182,2515258979331053197700459567472688),(183,2535600816102105108162437013962792),(184,12953444385),(185,12953297049),(186,69823804979453883109982376),(194,927847086555775009),(195,111234457600773039487164461),(196,222104838832168),(203,31131758528153741401669642),(208,6287836686234260446678971253407754),(210,2454424125688328239786590503845894),(212,100616656707630),(213,1121523315976298665),(214,1826968),(215,1693489812219297908),(219,1008911882129981473),(220,1040455770481967273),(228,1441187618846343197),(231,118211393020039),(232,2398342472199645175830),(234,69823657405504043890573454),(235,481917599413035034),(236,960732746783178471124440047654),(237,1288113062150406158),(242,17833574512392270791196678),(249,102815948431406),(250,6490995069910369124448569723273248),(251,62128917127200),(252,1085496717980688557),(253,37480648475195075696345126),(259,105561236906039),(260,132504104632480),(261,15101255837),(269,70729835076710822831014024),(270,827016792583343276442790846543),(271,130299309383722),(272,623997044324487282064853688491),(273,463924093772226592),(274,15533275450604148678678),(280,9150639005139001606187),(289,824191721117319194),(290,614092314494034765634132508824),(291,72544072586072328886476832),(292,6491128712119761822664052644716562),(293,436892599731879950),(296,14905478146905801613352),(298,13577348635934796931113),(302,4132304886632685076520),(303,4132358931477682290728),(304,75264266383187136241852620),(305,53175407677989108762337414401774436384),(306,8892366574258851537069),(307,1000363755068018761908720402476),(309,8892118851535300780102),(313,4868253728561800012932035445358726),(315,36574286156377732552253472),(316,11437373171306787553299),(317,9298244509318174482601),(318,16711868440),(319,75263233198863280224198671),(320,76170997641370311213834382),(322,4612167936026800963631),(325,307042076919425948391274004518),(326,2029376059480614297610),(332,118209782390931),(335,36574286196934320937377824),(336,9335133493865563291805),(337,1013428127551463581),(344,1121528813870309552),(351,503677388511116231227065908077701942927404),(352,1135044011470151856),(356,6715159840514105679904),(360,8670987650766634082443),(375,1008928925030752289),(378,767611684168065468537604784168),(385,4464377808454443810841),(386,264937304471315608136763785234),(387,32439284351002),(388,123158188458017),(397,9298240006267967332527),(402,1414162722144362522),(403,544997684231462937),(404,14020088509751536082989),(405,1414199006430904349),(410,9298194926832661831741),(411,37478951172067865624117276),(416,292759817054060569),(417,1441187618913452064),(418,1058468520864964640),(419,1441187618644951072),(422,105563317280823),(423,15033139232),(425,130307833249834),(426,1139543210769096880),(431,3579060206902842753046),(432,8892371097650359361568),(437,1918673077040220094479),(438,1612345298024603689),(439,8892344075503913009312),(441,132506252337305),(442,1121523315976626377),(444,118211460325511),(445,37480722275687667310362664),(446,1040455773166362759),(448,8486502173637977514081),(450,9224214310602153345158),(454,8560329705974331482318),(455,97311141593120),(456,75264524660122166715080909),(457,265742617738952726),(459,4726370957172189611122971573862534),(460,138554573168781),(461,15034196000),(462,487304290122605574295806762269036482232358),(464,999913480378474635),(465,72544220164529619782262959),(471,1053968769124950074),(474,8195009662498192237714924686901287),(475,3911074576429740081158),(476,1040449725315358862),(479,2250768520160596983833),(481,999912930488664206),(483,463901001410535466),(484,581900131074976194453780684972),(485,132505983885488),(486,14026547232),(487,9261387053816064991401),(493,206716575621224),(494,13872496536165609381943),(495,1504245711217672206),(496,14027415695),(497,75264524642109966758838415),(500,623997044324487282064853745838),(501,76473782007651035664285728),(509,127005875363863),(510,1035951072483262497),(511,15200626076826045120544),(515,4612194978516896579613),(517,85765933981751),(519,1121528814205788361),(520,8855491110951476633678),(524,9187564039927510597789),(525,1013431426153570446),(528,837755296960430113),(529,1040445322906222615),(533,563008781253271599),(536,123151141044246),(538,1085491220154384541),(539,1761313),(542,411078048215947592297046454630857218318378),(543,1693419988130259017),(544,139104396075184),(545,186372858675272),(546,9187564043225508741272),(547,8671010148973494288522),(548,9150404801458388541468),(549,54407565547911714012545164),(550,11806461178467179749408),(553,188022327492678),(554,123159663869974),(555,188022327394326),(556,47834259308566),(558,1053968768856514614),(559,118211594469526),(560,9187523502031762809013),(561,524321),(562,1040455223410811022),(564,13892706350),(565,76171477301774764258885692),(569,1139543212648317134),(571,139102583791803),(572,91277847448039477437923375),(574,1116998270905679905),(575,932350687727288353),(578,1135012671697158205),(579,70729023460508926341406892),(580,8634076139426088837262),(581,563012083009773610),(584,1396207699544703031),(586,9150512907648506642489),(590,1012672735236750103585097056288),(591,4464621025926280831008),(592,118209782341767),(593,157240565883023),(595,72542633564303475236790304),(596,16174686254),(597,777520038636113978410867761199),(598,15975704609030874193934),(599,413),(600,102265050628118),(601,12987052816778052313120),(602,720662262377963613),(603,3948067150369521066031),(604,15090724729618744590346),(605,1116998272919207993),(606,6678442016945235763340),(608,508942495175147534),(611,193520556802080),(612,1585320401323032608),(613,102815948193838),(614,8634040110628063273095),(615,7785300018),(616,15101075613),(618,7121163845020806406158),(619,8276094731445308140653526317793302),(621,1842015682263474191),(632,8892123343589384585248),(637,58830784421895),(643,57181517660198),(645,8191178623677325320289),(648,43433863675926),(651,9298244509318174744777),(652,3948067134974747598862),(653,596754201993319784273983955086),(654,58830448975883),(655,1135030264285855792),(656,76171477306276165736333480),(657,1360118426701742121),(658,9298239982621621100591),(659,13577925140668169986156),(661,14905446625006609326090),(665,1135039062928728120),(669,824257699600760974),(671,3210026235240592629789),(672,1121499123834781831),(673,72846414748457629229113520),(674,2398342472750273396758),(675,72846525437937515333279914),(679,1062978720112394410),(680,75264524664630714949877934),(685,2398324453952643661847),(688,33853944816841031007174696),(690,32340795046248860879224838),(694,9335174029558597247157),(695,1035945567408742414),(699,463901001410535438),(700,1826902),(701,6491148537296048619942960259514400),(702,108203325476540737525309487),(703,614091105937113988278564347936),(704,58830852251686),(707,10200997911),(708,792357189906217221500770304032),(709,74962293209700666021634190),(710,1657386792527921200),(711,32038784983802034270830602),(712,1657386792259289136),(713,1414166021082071069),(714,1040453024387555530),(717,129205166882862),(722,91816402411590),(726,139104060407925),(733,1581110),(739,37782510950181813489213480),(740,1499200),(741,237511424024632),(744,206716307144808),(745,1693419988130267192),(746,72846414748453779461824687),(747,206716307046456),(756,14020088509751939129436),(757,1711436585663037500),(758,1711436585662906428),(759,1711436585126035516),(760,1008923976490221600),(761,122608097247386),(762,16846184635),(763,1139548161054703825),(768,15101075502),(769,424),(772,62128917176352),(773,563013732679901276),(774,68725986557981),(775,9335169526511544615112),(777,1585333595798110240),(778,30829305680793252013359110),(779,8855301948774091194429),(780,96722588789153246367678496),(781,53332488495136),(782,213856219643910),(783,69521425946094037854437510),(784,216055242899462),(785,218254266155014),(786,213308745809960),(787,222652312666118),(788,224851335921670),(789,224853617901608),(790,8892344075503846113422),(791,3449143),(793,3514655),(794,3547451),(795,9187564043226314358990),(796,123159665098784),(797,297139463225581012236298698758),(798,777458383603781073609809076270),(799,6369444170409914011149747605585942),(800,2139948428184489377798),(801,3318043),(802,15533275508329985531926),(803,9335106446426121814188),(804,8596727706342914449446),(805,13826056343),(806,9150593972441799458873),(807,85765866651662),(808,216057524879400),(809,157240296472590),(810,220455571390504),(811,432),(812,7504798598752546588746912274677800),(813,1288072927291588630),(814,3186983),(816,8634112159968179781670),(817,3186987),(819,123709354008733),(821,1612416773058781282),(822,3547439),(823,9187564044322335940742),(824,1085462629361762350),(825,3186995),(828,3350835),(829,3383607),(830,52178486644004665409261417288239005728),(832,3547447),(833,36269877760486248263516184),(834,930967483681179388515784728620),(835,123158188490785),(836,8560329705972183736494),(837,9335174030110903509197),(838,13872496542762679066649),(839,1581209),(840,11806479192865622130736),(842,3416379),(844,13208350699117684908079),(846,3547457),(847,30790016974870),(848,28110587807869520008265734),(849,2957639),(850,157239759601690),(851,222656742391880),(852,224306009833544),(853,3219805),(854,544997684231667760),(856,131945757810735),(857,3219787),(859,3318091),(861,1040455771018895529),(862,8228085627022210334858),(863,3514703),(864,106114953084974),(865,3285329),(869,3318099),(871,1008919579114192929),(873,3514711),(874,287),(875,4575211411229903487004),(876,100617461899411),(877,1288077325875019802),(880,3514721),(881,1126029664449683595),(882,614090802119094909275252056096),(883,5839044663),(884,1000367381845491118793814278184),(886,1053965470992777249),(887,3449191),(888,3481959),(893,136904298971293),(894,3416427),(895,3481963),(897,927847086824210465),(899,1013428127551553686),(901,10469515297),(902,623996742093032377856596467912),(903,96218677321870),(904,105563586494497),(905,3416435),(906,3449203),(908,623996742093032377856596476104),(910,5030631855191235327246594361122848),(912,37783396497502685851615297),(914,9298086840439994327101),(915,193520556703776),(916,355820107911782432),(917,6510313504),(919,8121024568),(920,508950192964624416),(922,68727597662268),(923,129204361674891),(926,35738154827808),(927,9298244509318241452204),(928,43433863675930),(929,420),(930,86446866914429972905386016),(932,9224425981983864504492),(934,9150404799259365212192),(940,11806425149670160793647),(946,9335178535360402374837),(950,428),(952,2147663886),(955,3408064),(959,15033958433),(960,8855365002462174257199),(964,117659959230487),(974,927827295346475041),(991,188028702875718),(1001,9150666051479267893455),(1028,8855477611153751400601),(1029,1288131758478589974),(1030,86440373038948906868932637),(1031,9150621011627119288416),(1032,562985690770702365),(1033,9298240005718076661856),(1034,3449209),(1035,3088705),(1036,1441187618913386528),(1037,15975704552955713871886),(1040,1693419988130340967),(1041,1288129554824822810),(1042,33853944816841031007215656),(1043,131955220553809),(1045,9150666053128802877545),(1046,13824811023),(1047,6510215200),(1049,58830784872486),(1050,66528239034471),(1051,9150666051479267770566),(1052,1040449725315334286),(1053,923324245609750676),(1054,4612194984015663063088),(1055,1711436585998581820),(1056,14228791503),(1057,3547423),(1058,264938815628590130272194052114),(1060,11142297321521979711530),(1061,136903225106585),(1062,11806425149669892284448),(1063,416),(1064,1080992560946405475),(1065,2147696662),(1066,123709823770784),(1067,1441257446358351928),(1068,72544183090809514660061227),(1069,12282380311),(1070,7785431122),(1071,1013423729370464327),(1072,53332488618016),(1073,113812808974422),(1074,1013431975842201742),(1075,11437526296992653131814),(1076,1085491219147350155),(1078,109962371203209),(1079,1139543212648366288),(1080,1044962122311065775),(1081,1139543212648317130),(1082,927843781712404495),(1083,139100771729562),(1085,4611951758295341178902),(1086,1441187618913443865),(1088,481918149437308975),(1089,102814874558598),(1090,86322065752122),(1091,3099395317540793450536),(1092,8633913992795529773191),(1093,1139534414675706009),(1094,1139543211977072800),(1096,1139534411521531982),(1097,3481903),(1098,4612230989720454627360),(1099,37781330205429911982964758),(1100,4464503917492159569945),(1101,58830784905258),(1102,6491118808599484406086204083363854),(1103,26391433527334),(1104,1288142746280001558),(1105,32989308600349),(1107,11142045110595588571147),(1108,3416445),(1109,32989308706842),(1110,213310893555784),(1111,136904298848413),(1112,16980361403),(1113,128646820257835),(1114,139100771664026),(1115,842269349062525062),(1116,58030837683970552075911182),(1117,16779059407),(1118,1117024664419754081),(1119,47832447057934),(1120,96723215973969593341706272),(1121,14362787863),(1122,1396146123604934675),(1123,15101075609),(1124,41875428258099370294367663538965790738),(1126,1040432130981970062),(1128,8486340029205837258813),(1129,9298212941231439749181),(1130,13208413754460270542886),(1131,1053968771675086944),(1132,102816149790859),(1133,932347939015483531),(1134,9187564043223428407471),(1135,1072108970797933207916078432278),(1136,14315236417676849315872),(1137,15975173128199684227086),(1138,102816619372691),(1139,132505379897520),(1140,35737886392352),(1142,56630687948822),(1143,8634076139426088599690),(1144,123708011577497),(1145,126447528566823),(1146,126456051392551),(1147,12322888959833724805134),(1148,1318502717786347765770225310580742),(1149,1918659564040838266886),(1150,32340684347767820887670790),(1151,58830449360938),(1152,12953444509),(1153,11142315338119445266446),(1154,9150639008432972570679),(1156,1745010702),(1157,1666400589724663858),(1158,1630361895893024810),(1159,8633913992245169733770),(1160,1396148323836420118),(1161,1116976274834137143),(1162,5839044630),(1163,132505379938511),(1164,1121523315976364201),(1165,13208332681418425950255),(1166,1126029114626760843),(1167,1441187618644951069),(1168,792356587177400500631468638240),(1169,481917599077490714),(1170,1139543212648317098),(1172,15054128499941815476256),(1175,8892330556458223648903),(1176,123709823770817),(1177,7464550728467797728579036809797680),(1178,12322888959833657655343),(1179,1135020363916157006),(1180,14020088508102268911676),(1183,1666460512773005362),(1185,999917328870465671),(1186,69520835551190734189486122),(1187,481918149437284378),(1188,16443343048),(1191,7626810005599242411798720026673208),(1192,16711950540),(1193,1693422187489067064),(1196,1053968769527603264),(1197,1914056233065988110),(1198,1666460520423522354),(1199,12953321521),(1200,132506252378321),(1201,1728658),(1202,1130521717258764434),(1204,5030617005654268494683872586629272),(1206,139104396075212),(1208,13577348635934797389872),(1210,916151798998420677817390448690),(1211,8389599288),(1212,1585381974309830688),(1214,19647221518752543628550150),(1215,11806479192865420607517),(1217,76473708761182573218447534),(1218,13356005721448725102666),(1219,1121528813870252208),(1220,15101165721),(1222,132505110650929),(1223,124528251687765580307496985),(1224,9298244509318241820880),(1227,59380809392170),(1229,1288061931168702486),(1230,1040449725517127830),(1231,999913480378343563),(1232,9335178530411660304589),(1233,13577312604388663763017),(1235,1085494518957400233),(1236,76473450479738993033724076),(1237,130307564331115),(1238,4464621025926280839200),(1240,1139534414675976345),(1241,8855473083357954695207),(1246,596758736424482141547269578918),(1248,69521425946094587946287304),(1250,1035928531555958952),(1252,13208413754460270772294),(1253,1396163717200535590),(1254,8560329705974331457736),(1255,1040455772629557383),(1256,8634112159971266789426),(1260,891425031574052344718489616454),(1262,1396163716999209010),(1263,1540357530223042582),(1265,1121528814205984976),(1266,96718234826095207838384153),(1268,12483526683),(1269,76171219020329538498928782),(1270,12322934001327489499150),(1271,1842040971433844776),(1273,544971292731113504),(1274,123709957972125),(1275,10551929466763308433433),(1280,614091105900292574227858055366),(1282,626472924403003990072066957488),(1283,1581105),(1284,792727003308638254),(1285,129205167014042),(1286,9298240005716868702286),(1289,203421664575586),(1290,1932170697804275734),(1291,1121520015159558177),(1292,75264524642109967228846280),(1293,562985691509030944),(1294,9298212957725321977899),(1296,25994783138088232987738118),(1297,15101075631),(1299,37480832969660159670714408),(1300,15772401851),(1301,16174817440),(1302,132506990485703),(1304,1378133375638200343),(1307,1630361895557636173),(1308,198465338834984),(1309,14020088512500718198876),(1310,1085494516071604377),(1311,9150666051479267508390),(1312,139104396075209),(1314,1581236),(1315,1139513522277163178),(1318,32038452901873012317683722),(1320,8560329705972183711912),(1322,188022327394323),(1324,9187564032779745624237),(1325,16711868620),(1326,1044962122311319758),(1327,16711778457),(1328,1121528814138876129),(1330,240188477950899200426019979293),(1331,11806479192865622130720),(1332,11806479192865622065184),(1333,139104932921525),(1336,1126002723395109034),(1337,17531343052985563827470346),(1339,842273746773524627),(1340,1612416766616059942),(1341,1139543212648308912),(1342,16980467934),(1348,1044962122311327951),(1350,1004420378473799833),(1352,132506923434157),(1356,1085468127255675049),(1357,1135043459364593742),(1359,13208413748962376736809),(1361,1288077325875019790),(1365,1581213),(1366,14832722120),(1367,9298244509318241714379),(1368,1121528813870309583),(1369,8670969628123868012742),(1371,1139548161323180205),(1372,17531416866987303042629638),(1375,1040449725315334290),(1376,139104597278907),(1378,562985691509047338),(1379,100067437764751),(1381,76473708756678421217968300),(1382,71637156783845437953220750),(1383,911198831170329078187952701488),(1384,106114751733806),(1386,1139543211775746249),(1387,76473708761179823164465352),(1388,1139547610493059240),(1392,132506722214088),(1393,1121528813870399686),(1394,138555177107636),(1396,1126002722925133963),(1397,9298280541963685331113),(1398,1288131758478589966),(1399,1058448728716075162),(1401,96768767647759),(1403,1116992771535577142),(1404,224854087524358),(1405,11806479223652350337056),(1406,1747432393037717551),(1409,1819489987075645487),(1410,66526963695648),(1414,619041052521112706395909251211),(1416,8191286724913870004363),(1417,8486322025257252274310),(1418,896312544523829383),(1422,1044962122311000233),(1423,8892389111500186714283),(1424,4612194960923368480800),(1426,123709957578905),(1428,8597218666330316988586),(1429,113809252540550),(1431,1040428282691272873),(1432,137451504222355),(1435,1085491220153868441),(1436,134702389682331),(1437,9150670557827942441133),(1438,12282150951),(1439,98416425255046),(1441,33853944816850376856051752),(1442,127005875363990),(1444,91276150149420264703877134),(1445,1396148323836420134),(1447,1040455773166624934),(1448,69823804979453883109982342),(1449,842273747645841542),(1452,1581102),(1454,164380478373928),(1458,8486511180284925698087),(1459,1121528813870399654),(1460,1396163716932059174),(1461,11806425149670160719904),(1462,9298280541413661024423),(1464,1035911484024561697),(1465,126458200121478),(1467,188022327492663),(1468,76171551088751611135492266),(1469,1585329197751590944),(1470,74962256293718160435380270),(1473,127005875372078),(1474,96718677764131256539545629),(1475,12987016787981905813536),(1476,614087780911395617997314596928),(1478,927847080649941007),(1479,164378196393990),(1480,6899902037667010003090),(1481,1126002722992414890),(1483,1139547061005803700),(1484,16174817326),(1485,8523413693231168536710),(1486,127008760971335),(1488,9335169526511208620205),(1491,623996742093032377854448730280),(1492,1130531065322496166),(1493,968374537145409671),(1494,8670987641421523443850),(1495,132504104468526),(1496,138548934877277),(1497,4787230567801684267853193982386351),(1499,102266863739049),(1500,8191196638075767971982),(1502,58337570675922776699854991),(1504,138553498763357),(1505,9335178538109181444277),(1506,1040455770549117063),(1508,127005875372207),(1515,8633913992795529773222),(1517,111225640025577860217970735),(1518,1139548160853369052),(1521,16174973137),(1522,13355929156955920621615),(1530,102266863780006),(1533,74962256293718159898493070),(1534,8634076139426289926282),(1535,1612347497450889254),(1538,12215058455),(1540,1288072927291637782),(1542,927841582420713487),(1543,74962256293718160636829871),(1545,1139547609687875765),(1549,118210050842771),(1550,96768767614991),(1553,129204428857483),(1554,9298194954321929101383),(1555,74962293209700666021634215),(1557,9298276032309361516649),(1559,75566571647587284057178284),(1560,14462490573459618586630),(1562,138554170392762),(1565,1581089),(1567,8671005664617938149515),(1568,1135024761962668118),(1569,9150449853955188408377),(1571,96768432914478),(1572,1612416766884765734),(1574,129207717519547),(1577,83571004416057),(1579,842273747646120104),(1580,1135039055613829232),(1581,18438258805648117498970122),(1584,108203325476540737525571663),(1586,224852074258438),(1589,6899906541816393212043),(1591,9150666030035837517881),(1594,842273747176317063),(1595,112443752373287389384572978),(1597,96718677800160054364004384),(1598,1080977167783157775),(1601,8486322025807343861928),(1603,102816619511955),(1605,16322417233370934451429382),(1607,127005875388591),(1611,102266863665299),(1612,10469466139),(1614,1974465),(1619,9150620988537844391975),(1620,891425033308082321392344514600),(1625,132506722099376),(1627,1035927976699158551),(1628,1396163716999208998),(1629,6125438744705404038538038238920710),(1636,76170591731917752355733652),(1637,1288061931168702478),(1638,222654258888719),(1639,12953444512),(1641,12953428128),(1642,117657945956491),(1644,1824026575072108616),(1646,747805852612901954708832616486),(1647,1837537373954220104),(1649,127005875183751),(1650,13429788193594314154028),(1653,6125540257300004097690147737665578),(1655,1035933474257379361),(1660,1121528813870252205),(1661,932341341542989970),(1664,213858971246598),(1665,136905574195431),(1666,132506990682288),(1667,72844680538322124993282214),(1668,132503232192687),(1669,123708950945945),(1670,1396207697397170198),(1671,563016481458970684),(1672,9187564045425672847533),(1673,213858702778378),(1675,162181455118376),(1676,9187564039927511089312),(1681,891425031574052344718489354278),(1683,132506722099393),(1684,11437526291494759424041),(1685,767614100285683728870908674075),(1686,2176950012070290743302),(1687,136904298963101),(1689,9335174032310597722319),(1693,1085495068646301872),(1694,53330676514872),(1696,69521425950597084236365958),(1697,11585037196439035723823),(1698,16174710961),(1700,9298280541413661106343),(1702,1139548160853377200),(1703,68723839205405),(1705,1126029114627145771),(1710,936862535235256395),(1711,492749472607348385689250130003689879191592),(1712,1135012667334762560),(1713,1040455772025577647),(1715,1010267275345448851108805279782),(1716,7261399777570449922909246547361830),(1718,12282282007),(1719,1117021358502240355),(1720,132503030800430),(1721,11437801047356919398438),(1724,132506990534832),(1725,307042983687456023622700843014),(1726,19646963250823611354791942),(1728,121509860958346),(1729,968374536742699155),(1730,96768433111086),(1731,96768164479022),(1732,3288653839),(1733,12214525975),(1734,96768432128039),(1735,160950038866115298091547713542),(1737,93469629595694),(1738,932341341542989959),(1741,9335174030110165172429),(1743,136905372590249),(1744,129204361732238),(1747,11437526309087952166950),(1750,15101321294),(1752,3506368),(1755,508942495779250208),(1762,11437233557518913028111),(1769,12886179873),(1770,132503030833198),(1771,1053947876390813729),(1774,11142342363015744405542),(1777,195614173428622344027323498511),(1778,2914878330061172637728),(1782,1504245711217672239),(1783,16175046832)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2500260 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dc43f0807104d5 0x2cf4419426b86c6 0xd143ef83630fc2 0x15e413580dd06ff) (w 0xd161b083450fbe 0x302406e837f0af1 0x18cc6d683450efa 0xd1601a83610eda)) (q (w 0x1fc11b86b10f61 0x6cc3be86570cda 0x91a1b0cb9b0326 0x23b2123c035068a) (w 0x1f7c3e7837f01ba 0xd46d6804b048e 0x9c45668d04848f 0x6b43b8880b00e2))) (q (q (w 0xd43b6863309a6 0x12c12387cf1b16 0xd143a2878a868b 0x91c3e7876d0c66) (w 0x2f43be43458096 0x91c3b68633068a 0x1a4c2bd437f8096 0xf464278695095e)) (q (w 0x2a8c4f982e51b89 0x1f3c3cb87bd01e6 0x1a043b686330096 0x81c3c543d98cae) (w 0x1c8c1ec85b30ba6 0x15412387e5095e 0x18dc4e684ff006a 0x1541bf84e70a2e)))) (q (q (q (w 0x1f0401a804b097e 0x2f2103c035097e 0x362c13540bd8096 0x2f43be83450fbe) (w 0x91c3e7876d0c66 0x12fc3e082070096 0xf443cf4207806a 0x1f9c3c587450f62)) (q (w 0x2f43be80550a5a 0x1f3c3b686331b5a 0x2f601a82470096 0x3cc3d8809f0f3d) (w 0x1f3c01a8dad0f16 0x1efa04fc04b048e 0x17cc0ee853707ae 0x47c04f87e10aae))) (q (q (w 0x1b4c3c58aa30db6 0x1db4319884f0dfa 0xd46d680bd0fc6 0x12c12387cf040e) (w 0x27e01a80550fce 0x262205ecb2107a1 0x123461786e3028e 0xc8c2f587350aaa)) (q (w 0x16cc0d686050f3e 0x51c1018c6a828f 0x1b643f2800b0106 0x2a4451e81910902) (w 0x1ccc0ad87b11ba6 0x27c3f38025095e 0x6b401a84d300aa 0x9c416886bc8107))))) (q (q (q (q (w 0x81e2698a910792 0xe7c2a585691311 0x1f7c103877d126a 0x1afc302808309ca) (w 0xd402587cf0eda 0xd425f87c1035a 0x323c39b8b3e8107 0xd401281b3168a)) (q (w 0x51c24087e4840f 0xb645fa8b3f031e 0x51e01281ad05a6 0x7740a38883062d) (w 0x95c11b82350326 0x1f8c103877d00fe 0x56c30287b11ba6 0x195c33684af0e66))) (q (q (w 0x15404f87e7004a 0x27e01a80831b5a 0x95c1cf8d530469 0x1ec43ef87e3126a) (w 0x13941d1877d00fe 0x18140418dad013e 0x195c336876d0d7e 0x20e01a804b0f9e)) (q (w 0x27343f284ff07b5 0x15402585170c6e 0x23f204fc4e7097e 0x1fc0cf8235054a) (w 0x167c3be824d1a8a 0x64c27f81c5043a 0x138452a883309da 0x134c04f87df06c6)))) (q (q (q (w 0x1b4c35f84af0e46 0x1bbc32b866d0eda 0x12fc3e087e10e86 0x139c0128360813f) (w 0x12fc3f3809f0f82 0x12c3e7808300aa 0x12040374025806a 0x1f0404f87e3004a)) (q (w 0x1540d680830fce 0x1f3c3a186ef097e 0x1912012c0350096 0x3cc3a181ad0902) (w 0x12c3e780250f16 0x230c4294025806a 0x12c0128165006b 0x6b4012817313d2))) (q (q (w 0x1be17781ac80ab 0x2f02041c025069e 0x12c23b808302e6 0x6b4012806f00aa) (w 0x6b425f8a8c80ab 0x96025802500aa 0x1dbc3f282e50a7d 0x345c17a404b8f16)) (q (w 0x8e442c823680ab 0x20e21587e080df 0x175204fc3fb10a5 0x2c140128a7d07ea) (w 0x286c1268bc8828f 0x1e7c3f281470fce 0x98a0a3c5c90fba 0x1ec43f2878b051e)))))) (q (q (q (q (q (w 0x1a742c181470f3e 0x1dfc11386570d02 0xc7413b81a6828f 0x2bf432f850f0b6a) (w 0x187431086f90d52 0x6b612980170c52 0x189c1d380191bd9 0x8e417f86e90d6e)) (q (w 0x94c12781ad1206 0x228444e8129024e 0x1f94259824b0e82 0x1f743bf879f0f62) (w 0x19b40a3877d00fe 0x18cc35f86e10d3a 0x1ddc3b686570e26 0x51e1ea858309d2))) (q (q (w 0x13fc17985ad0ba5 0x129443889bd0eae 0x29f44f484e7166e 0x12bc391809f0366) (w 0x2cdc60241ad804a 0xa3c172869f10ae 0x1a743d8879f0f16 0x299a0e2c0250cae)) (q (w 0x27a43f38b3718a6 0x1a743cf809f035a 0xdba0d6c0250cae 0x81e126842502f2) (w 0x1df403f88e30c9e 0x9432b879f035a 0x58c59b8756835b 0x87601287b11ba6)))) (q (q (q (w 0x8743d881ad0389 0x1dfa0a3c1470fca 0x9453e41ad843a 0x29045568594838b) (w 0x1eaa123c5dd17ba 0x9ae3d48c4312ee 0x162c48785970741 0x9de01281b3119a)) (q (w 0x8cc20b824d0a85 0x1df432b81e70cda 0x1f845a78d630326 0x8ce1bb824709ce) (w 0x234168cc970015 0x139c43889bd04ee 0x8cc0d98a7d099a 0x240a13bc0250f3e))) (q (q (w 0x13f41f8819300e2 0x164c24d42ef804a 0xb5c32f82830d56 0xbc44228193034e) (w 0xb5e0f382bd05da 0x10a416b838f09e1 0x3c4177835d08a6 0x10c41de80dd01d6)) (q (w 0xdcc3ee872b105e 0x1b4c20b898f0eae 0x195c6d8866d0c6a 0x71427387e1095e) (w 0x8cc3e782770efa 0x1f943d8879f09d2 0x8ce2f281470f82 0x13fc53488170ba1))))) (q (q (q (q (w 0x16cc2ce8599049a 0x29a44c685d084ef 0x1cec39c869d102a 0xc8c13b85550bd6) (w 0x105c3cf87e50b66 0x51c3e082330fce 0x91c2bf42338f62 0x1e2c3cf81470f82)) (q (w 0x64c32442478466 0x1a1213bcb4f1512 0x1f741ee86130716 0x1d5a16bc7e505ca) (w 0xb5c2098b37131e 0x1c8c2268347063e 0x19fc33d86e10d26 0x9dc3e7804b13ba))) (q (q (w 0x160c274824709ce 0x1f9417281470f82 0x8cc3c5828f0f62 0x22520a3c0250f3e) (w 0x1e7c0a387e70646 0x1f94119878b05ca 0x2cdc38141478f62 0x61601281850d9e)) (q (w 0x1df20a3c1ad028d 0x1f7204fc741013e 0x8ce3e087e30c12 0x82c1224247828e) (w 0x15c2fd8179010a 0xc8c4f487e7094a 0x1f8c3cf8619013e 0x27e01286570d3a)))) (q (q (q (w 0x24443f380851809 0x27c3c582e518f6 0x1f9432b869d0d02 0x51c12387c10f3e) (w 0x9160128606813f 0x186419187e700ae 0x1f8c3cf86570d3a 0x5e442a4057828e)) (q (w 0xb243ee4247894a 0x51c13bc7e50fc6 0x22443ab42c980ae 0x225c44c81790fce) (w 0x1f3c461835d0096 0x1df4045846510ca 0x1f8c3c582e50216 0x15c164879f0fca))) (q (q (w 0x940a3809f07aa 0x1d5a02bc77f0097 0x12c0b18dd3164a 0x12e3d8802500ae) (w 0x132202bc1e719d5 0x24a204fc3f70926 0x7ba0a3c2eb0c56 0x303c3be41ef971e)) (q (w 0xb5e0d388a68593 0x1dc412c825b1bc5 0x78c18042ef9bca 0xd74214845285eb) (w 0xfd420083f10dae 0x1b7441784c707fe 0x943b686d3095e 0xd160d982d085ff))))))) (q (q (q (q (q (q (w 0x49419081450391 0x55a0a2c4af0d26 0x136c42941c981de 0x3a431443618ee2) (w 0x22721b0c36101de 0x5ba1bfc15512fa 0xc121c5c3f904aa 0x164c4cd82a70156)) (q (w 0x1cf422481c7024a 0x1db431984850236 0x2152182c6570c6a 0x12841c0438f82b6) (w 0x22843f287dd0efa 0x9402343a3804a 0x258c4a182d8808f 0x1f740128047000e))) (q (q (w 0x1db431983a301ba 0x1f7c11187c0808f 0x1f7402583a38f9e 0x11e3c5804b008e) (w 0x11ca1d3c3211145 0x1f921e4c04b09ca 0x18bc257869304c6 0x1462131c28f0e86)) (q (w 0x98c3ef87e100fe 0xf24025879f0f82 0xfba023c583008e 0x24bc56b83b1079a) (w 0xe040448025000a 0x714023804b0fca 0x163ee878b004a 0xb944f9824d09e1)))) (q (q (q (w 0x163ee80050fca 0x5b2023c827105d 0x100417685b5026e 0x1f8c3ef89ad1042) (w 0x1b7441784c7077a 0x12c3f284af0e46 0x1e7c00285e50fba 0x5b62ee89a0800b)) (q (w 0x1df202bc0570fe5 0x20942f54263921e 0x17ac1788b428763 0x299c50d8afb0bda) (w 0x1fbc3f885b30646 0x124c41243c98f42 0x2bec30d85eb05e2 0x16cc1918a1b14ce))) (q (q (w 0x12bc39986930fce 0xf2429687e50f3e 0x1425786930e66 0x20d21e4c5830a5a) (w 0x1eac3d183d98b66 0x22f21eec7a90f4e 0x2f43c543e58096 0xf743f383e50fc6)) (q (w 0x1429683c90096 0x1fb41ec87f087cb 0xf241f287ef0fd2 0x10121e4c0050096) (w 0x24a408788610aba 0x19dc33c86c319b2 0xaf413543e58cea 0x16ac05983e5052a))))) (q (q (q (q (w 0x1c8c38a8afb087e 0x1d0c2c1869d0dc2 0x16cc3b6885d095e 0x1e8c1d783dd0cae) (w 0x9ae3d487a50f56 0x14d21eec0050fcd 0x135a1f2c1e30abe 0xf9e31587cf01ca)) (q (w 0x49c14481971089 0x8c44a388810252 0xec2118c7fd0efa 0x1ccc24982ed05e2) (w 0x12bc50d861b0236 0x2cec5eb43b18646 0x251a1fbc0250a16 0xec41fb877d1a5a))) (q (q (w 0xbc42f58555042a 0x46c399824d05da 0xe0400684af1436 0xfde01283230b06) (w 0x1e3c1fcc43f110d 0xb9417682f10652 0x1c8c3998493091e 0x12bc30d811b0762)) (q (w 0x16cc1fb85b30646 0x9ac2c183dd0fca 0xec602580050792 0x22401880fd005d) (w 0x182417987cd0ec6 0x30ac40283810bae 0x127c3cb402f804a 0x27240c9835d005e)))) (q (q (q (w 0x1ffc40184e10232 0x12bc39187f9100a 0x337a017c7430dde 0x24e424e85571346) (w 0x1c243fb87fd1002 0x1fea018c4af0e66 0xfe43fa4089853e 0x123c10a80891a1e)) (q (w 0x2bec30d85eb0926 0x299c0e380310b66 0x1ccc01783231436 0xec425786930e46) (w 0xf24002804b04d6 0xc621c8886805f 0x10fc19481c7146e 0x1bf408d873515f6))) (q (q (w 0x217434987230e66 0x12bc3bb83231436 0x1fbc3f487f10b66 0xbc46b87eb0f42) (w 0x1602580050792 0xbe429a8ce511fd 0x18ac382871f18ee 0x1d0c38a831d063e)) (q (w 0x78c10a8534805f 0x72c0e085808113 0x138408d88e9005e 0x44020862684d7) (w 0xbe4429815511fe 0x1c7c63b829305f6 0xc7418f862b0312 0x1d0c38a876d0c66)))))) (q (q (q (q (q (w 0x1dcc59b875a853f 0xfc46c042fb804a 0x17f411e841f145a 0x17742b38a7b0c1e) (w 0x249443980250402 0x1402584e51306 0xbcc10388e88653 0x942428b370ec6)) (q (w 0x8ac01f8a4c840f 0x2cdc3bd813d074e 0xbb417982f10ec6 0x18cc103811b0e7a) (w 0x4f601287ab0eda 0x4f21d8c5871221 0x143f2852d0652 0x16041148996827b))) (q (q (w 0x34ec6bc84ff0aaa 0x2cdc3b74329849a 0xbcc01287570793 0x167a1eec321000a) (w 0x239c1ab8529084a 0x2f5c6138571031a 0x18bc1d8878b090e 0x2e84474824d0e86)) (q (w 0x357a0c6c0250792 0x1dd43b984e103ce 0xfde01284348793 0x94c1e483f9894a) (w 0xf74474818d0efa 0x14190831d063e 0x1bf409e85830fca 0x6363cf804b0eee)))) (q (q (q (w 0x1dbc1d38af31995 0xf76126876d0c66 0x93c1e4880d074d 0x18cc2c183dd0efa) (w 0xbc4176873d0eda 0x1e7c0c683f90236 0x1402587770dfa 0x23220c6c13d0fca)) (q (w 0x1dec09285930526 0xbcc1788763166e 0x18d4103811b05da 0x4f40c687ab0cae) (w 0x4f601287e5000a 0x25c42c8821706f5 0x140417682f10676 0x4414981ee831b))) (q (q (w 0x164c115820f007e 0x18cc1d3899b1996 0x81e32b86350eda 0xdee17980850ead) (w 0x13b41d3c01b1861 0x96c08c84e10ca2 0x23443ba8501109a 0x5e415043c98c2e)) (q (w 0x12bc34983b10792 0xc843a186ef0c5e 0xdec474831f063a 0xe9c4e442a1810a) (w 0x46404482570ca2 0x1d743af875b09c2 0xbb417982f1010a 0xa8408d873d089a))))) (q (q (q (q (w 0x1f94002879f038a 0x1bbc2578693027a 0x12c3bb86fd0e86 0x1c240c685328543) (w 0x14b440187f9095e 0x1d8c592876e831b 0x46c39e82f3040e 0x1f94002852d031a)) (q (w 0x4f415087ab0096 0x1d04201418d804a 0x34042ac83870346 0x25c42c886c50cbe) (w 0xcec31586510c4a 0x12bc38482e505e2 0xc7400d87ff1006 0x46429987ab063e))) (q (q (w 0x1fe43ff84e11392 0x68e40187430dde 0xbb417882591915 0x46c39e844d027e) (w 0x4644e4801b0346 0x30ac0c687ff09c2 0x1bbc15087f91006 0x12c25787430d26)) (q (w 0x4f43f28005098a 0x6c09989768037 0xbc424c8824827b 0x46c39e87350bd6) (w 0x4f459b84850ece 0x16cc39985830bca 0x1429687e515f6 0x9400d84af0d26)))) (q (q (q (w 0x17ac0e38b42827b 0xc8c50d8a670e6a 0x1f942d98afb027a 0x6c25786930e66) (w 0x97209ec52d0b06 0x1a0a0c6c1c705d6 0x1de415e8125064a 0x6343b08b37060a)) (q (w 0x1bf40448231044e 0x1ddc08d81c70c6a 0xc8c50d84e10cae 0x12c3fb87a90ffa) (w 0x160c00d85e5000a 0x1952092c025027a 0x121433a85eb0abe 0xb941788b37052a))) (q (q (w 0x25dc01285e50266 0x1c5457d85ab0166 0x1d0c42e86930e66 0x16cc3d283af095e) (w 0x168427f85d08267 0x9342f58555084a 0x12bc50d87230e66 0x49409983230b66)) (q (w 0x6c0258005027a 0x1e8c41a87a6800b 0x16142e841258b66 0x20842b041338fea) (w 0xbb40e387230266 0x85439a83c10236 0xc8c25787330bd6 0x4ce50d87e50b66)))))))) (q (q (q (q (q (q (q (w 0x138442e843f0061 0x85409985570fea 0x71c17685eb0782 0x46c39a87230e66) (w 0xc8c2d984af1436 0x12c00287e5024a 0xfc2002c7b10036 0x1fa200dc025122e)) (q (w 0x2143ad403185f6 0xcc3be41258fd2 0x94386862c8067 0x4ce012841313d6) (w 0x333430e8b0311c1 0x12bc3498afb00e6 0x23dc1db83de827b 0x35e2103c0f10347))) (q (q (w 0x1dfc002423184e2 0x1dcc5928b7084bb 0x12c002825d02be 0xf643f342a1804a) (w 0x8743ab87e3010a 0x9743f281630542 0x940824005800a 0x1d3c04287aa820b)) (q (w 0x1600287b0843b 0x21bc2fb85bf17c5 0x296a12ec5670bba 0x1d3a150c9e30ad2) (w 0x1f9c0728a5f1436 0x15a43e7877d1142 0x278c150824d04e2 0x18cc28a825d130e)))) (q (q (q (w 0x119c5f142718eda 0x20bc03042a1800a 0xa843e78a5f002a 0x97413883f5083a) (w 0x2b6200ac0050a2a 0x18628a8cf90272 0x1845f184670719 0x542738c350a2a)) (q (w 0x181a00ac025000a 0x54030c02501ae 0x4e612d834681af 0x1f8c30c83230f3d) (w 0x97625786930fce 0x96c12c80ef1b1d 0x22ac6f282ef0236 0x1e7c3f383230f16))) (q (q (w 0x35c12e87e30f82 0xb8409c4015802a 0x1ee03d81c881af 0x160c113818d04f9) (w 0xa241258a268273 0x18d403f8d4317ca 0x88c3e7418d8cae 0x6343be81390393)) (q (w 0xdb4017873d0112 0x11cc3f084e104d6 0x1e7c2c185cd0fce 0x1d0c37784e50f82) (w 0x360c005418d8fbe 0x4e42508c23041a 0x9f209cc24d176e 0x4e43be824f028e))))) (q (q (q (q (w 0x286c0e386dd0f82 0x12bc349879f14ce 0x30d43e087df0392 0x1ddc37e818d0bca) (w 0x4e60128015000a 0x11a0c6c6bf0345 0x368429d41398272 0x4e609c87dc8347)) (q (w 0x299c03f82dd06fd 0x1e2c3f383d100f6 0x18cc25786930f82 0x1e7c32b866d0eda) (w 0x11c272852d08e6 0x1d5a0e4c139002a 0x10bc23a80e9001e 0x682007c78b089e))) (q (q (w 0x1b3400787cf085a 0x24fc2d783610876 0xa3c270809d0112 0x1f043c587e11bca) (w 0x1c54317879f0fbe 0x143bb86fd0e86 0x1f740e48139002a 0x22612682c0801f)) (q (w 0x864220409d94d2 0xb6209cc9251352 0x12e406e86f91952 0x1bbc3b686330ee2) (w 0xf443ff41c98e86 0x96656287f88433 0x4a403c831f11f1 0x35c0eb84c1027e)))) (q (q (q (w 0x185212dc4af0d26 0x240440541c38386 0x18cc450877d04bb 0x11d460242718eda) (w 0x1f3c144c16504fb 0x692138c27101e6 0x1f943e081270026 0x1dc442988a1059a)) (q (w 0x1d0c317876d0c66 0x1a3c60241a5851e 0x9c42748165034a 0xb320d2c5bb0f3e) (w 0xa3c48881270386 0x5940b98c048387 0x1c43b6863315da 0x3cc3e780dd1072))) (q (q (w 0xf343ee4271834a 0x941bb846507e2 0x115c1ae88648543 0x1c415087cf08aa) (w 0x6943b687710da6 0x1bea0d2c02504e2 0x119c0ea4271804a 0x6942dd41d5804a)) (q (w 0xba409a868c834b 0x1f943ab87e70b66 0x1a042e54135980a 0x2c943ab82e91222) (w 0xa3c3f3887b0ede 0x27a2150c02501e6 0x26c43ab830309a2 0xb063f287dd0542)))))) (q (q (q (q (q (w 0x161a150c88d0541 0x30ec0d242e988de 0xbae13889e8834b 0x77c31386eb0769) (w 0x284180812715f2 0x1c5414788ab1a86 0x66c32b86350e86 0xe4c0a78b488337)) (q (w 0x19b40ad895f0336 0xa3c079869f0cae 0x1f3c3a1862f1396 0x53e0b2878b086e) (w 0x1e72041c0830fcd 0x272a0cdc9e90cb6 0x1e2c0a782ed833a 0x53e0b284370f9e))) (q (q (w 0xa3c0eb88f51a55 0x195c317866d0b76 0x79c0d281650e86 0x2c4a0ebc77d0fc2) (w 0xc0e01283f3162a 0x16bc2d5843b085d 0x10bc2498442860b 0xbf421d81a11272)) (q (w 0x122c49f85af07ca 0x18bc399828f09c2 0x213c37e87430e2a 0x155c4d181270252) (w 0x1f920d0c4af0e12 0xacc312827d153e 0x8440f585ab1a26 0x22ac147830709c2)))) (q (q (q (w 0x214c3a187150dde 0xace48089e884fb 0x7ac00186c90609 0x1c54147830709c2) (w 0x1db431986db0e86 0x1f7c42980ef01d2 0x1f840d285bb0566 0x5c40eb41eb83ae)) (q (w 0xa2412e41d783d6 0x4d20f5c76d0c66 0x27a40b281eb02e6 0x5943c581650c72) (w 0x1f7401281d714fa 0xfc10881ee826b 0x44455830701d2 0x1e2a0f7c15503d7))) (q (q (w 0x214c319815503d6 0x75c29681650eda 0x135209ac135044e 0xb340a88c0502fa) (w 0x1df40b287df11ea 0xa3c0d287430c5e 0x1f9469481e483af 0x8bc5a582ad0512)) (q (w 0xc1c07480ef0f9e 0x214c0aa86db1156 0x18cc3be828f03ae 0x4d43a1862f0eda) (w 0x333c3be41358b76 0x1d0c317815b029e 0x22c28d4135826a 0xb32045c025082e))))) (q (q (q (q (w 0x1d0c3178771183a 0x10bc21c872a829f 0x71c0c482af099e 0x4842bb8b4b03be) (w 0x1b3418284e3033a 0x54457c86270dd6 0x49c094828f01de 0x7963a187150c5e)) (q (w 0x7ae3be88f50599 0x18bc0f580f303c9 0xa3c3be852d0e86 0x4d609a879e83cb) (w 0x3cc07780e91441 0x97624581fa83d7 0x1dc416680790ac9 0x23f2144c7430c5e))) (q (q (w 0xa44143825d06ce 0x36416680c70a0a 0x1e943c187a3033a 0x9763a186ef0c5e) (w 0x10c10786270a55 0x3bc0a881210aee 0x1144f642b381d2 0x1f3a022c07502aa)) (q (w 0x3cc03ac58708de 0x1e0c183c13505fb 0xc9c3a7432582ca 0x202c1388b250f52) (w 0x1e0c3d18135064a 0x6940b2876d0c66 0x1e2a1b0c7a7004a 0x27a2183c165060e)))) (q (q (q (w 0x214c151c1350546 0x1314160437b860e 0xbac42942c1826a 0x4d41bd87cf0582) (w 0x5943c5830706c2 0x1f9419387568583 0x53a193c7e30fbe 0x75a0a7c28f04da)) (q (w 0x594429878b1446 0x75e1b08307026a 0x9bc69d8b1f1651 0xc1e012841302ca) (w 0x27a4038841b07ed 0x104c19288530ee2 0x3012192c1d7026a 0xd8609a898902ca))) (q (q (w 0x1f940bd82a10f9d 0x27a43c582eb0546 0x214a150c13502ca 0x75c19282a106c2) (w 0x9d443482048543 0xea4183859d0a9e 0x104c0d282a10ad2 0x12c2102c1d7026a)) (q (w 0x9d609a82e90416 0x53c3b8882d0ef9 0x81413a87cf01e6 0x30ec0b2878b0f3e) (w 0x9c45928326829f 0x69409a81650f16 0x26240ae41a5804a 0xd741f683c50ede))))))) (q (q (q (q (q (q (w 0x1c420a89310dce 0x1e2c07989e91212 0x4d40b284370f9e 0x214a0aec1a50582) (w 0x1363c58135009a 0x288c3be808310e9 0x27a43e780f31212 0x4d40b2878b086e)) (q (w 0x66c3004083829e 0x18cc0ae8083010a 0x6943e780f30eda 0x5940eb878b086e) (w 0x5ec5154083826a 0x20a09ac083026a 0x56c02640839456 0x59409a89e90106))) (q (q (w 0x20e145891a809b 0x4d63e289750f95 0x752041c08317c9 0x941f8414f88e2) (w 0x5ee01284dc82bb 0xfba0cdc02507e5 0x944a141a5804a 0x816012899e83af)) (q (w 0x27d213ac0251381 0x94458428b804a 0xa8e0128ad48543 0x28a2160c0251565) (w 0x945dc42eb804a 0xc9601289ea860f 0xe5a193c02517f9 0x9430f4361804a)))) (q (q (q (w 0xdfe0128b2486f7 0x25a21c3c0251619 0x945d9438d804a 0xe0601283808727) (w 0x2c421cbc0251401 0x946a043a7804a 0xe8601283a08763 0x28121dac025187d)) (q (w 0x945c443b7804a 0x9860128260878b 0x4421e4c02511dd 0x940284111804a) (w 0xf0e01283c280a3 0x18a1c8c0250721 0x9468c4063804a 0xf660128488879b))) (q (q (w 0x18b21b7c02506dd 0x9420c43dd804a 0x96012850a87bf 0x2542136c26d0ef9) (w 0x8043be43ef8722 0x7fe0ff877c8403 0x1df20d8c1b10ef9 0x6d43be408f811e)) (q (w 0x9be137877c836b 0x1df20fec1fd0ef9 0x9043be41b38366 0x8fe11f877c8483) (w 0x1df2046c08d0ef9 0x9a43be423d847a 0x8ee11d877c84d3 0x6ea1f8c8db0ef9))))) (q (q (q (q (w 0x1c3c3be41bb844e 0xfde1138a5087e7 0x1df21fdcb130ef9 0x89c5a8440395d2) (w 0x1066597877c880b 0x1df220fcb930ef9 0x2eb43be4307860e 0x10ae5d5877c8853)) (q (w 0x19ba218cbbd0ef9 0x89c05f4435844e 0x10ee466877c817f 0x1df21b0c3610ef9) (w 0x89c4e244419112 0x11266ca877c8887 0x1df21c9c3930ef9 0x2a643be43a7874e))) (q (q (w 0xe161c2877c889f 0xfa209cc2270271 0x237c3be43e9844e 0x6ae0d5877c88a7) (w 0x1df21bec37d0ef9 0x2bbc3be44659652 0x11c6113874888df 0x1df208ac1150ef9)) (q (w 0x2c743be44879906 0x146028877c8913 0x1df2249cc8f0ef9 0x23643be44999a0e) (w 0x127667d877c8937 0x1df224fcd090ef9 0x89c2a841b98372 0x5d611381748943)))) (q (q (q (w 0x1df2258cbc50ef9 0x89c10d404f809e 0xc6e18d877c8437 0x1df2140c2810ef9) (w 0x89c34444b98a8e 0x130e1138646897f 0x1df2012c0250ef9 0x2fec3be44c5916e)) (q (w 0x996132877c8993 0x1df2223c4470ef9 0x2f5c3be42218442 0x11fe23f877c899b) (w 0x1df2268c8dd0ef9 0x21c3be405d80ba 0x8e011877c810f 0x792139c22704e5))) (q (q (w 0x22c3be41e5844e 0x89e5a2877c8117 0x1df20d1c1a30ef9 0xd143be44d3976e) (w 0xc0e181877c868b 0x1df20b8c1710ef9 0x10dc3e742318462 0x135e2f1824489ab)) (q (w 0x5ea26dc04d0009 0x106e20a817b8836 0x20226ec04d0f61 0x272c01e81270026) (w 0x1f3c1ea86db1546 0x138e026800e8103 0xb3413c80f51975 0x13c617c84ed833a)))))) (q (q (q (q (q (w 0x15dc424803f0b1d 0x13b432c450b8f46 0xab4285828f063e 0x95c09f80d71b6e) (w 0x1a0433684af0d26 0x13b63a187150cae 0x143e13c80f50c39 0x8440f880ab171d)) (q (w 0xb1c165803f0022 0x6742bb88491696 0xc740ca86588a2f 0x1e8c147831f1696) (w 0x146612b87590a2e 0x145e12b85170eb1 0x272c36d80131a59 0xa2c388451b9546))) (q (q (w 0x142a145c48112a2 0x95c09f80d705ba 0x1343cc87a7094e 0x195c33684af0d26) (w 0xb34008861c8a17 0x18940ce857704f2 0x28418081df0cb2 0x146419e82e105ba)) (q (w 0x77e14784d504ae 0x3bc3128d0103dd 0x23a42a28213063a 0x7be32b88431a7a) (w 0xb8c3b184750101 0x200c00780d703de 0x1a0426e83d10fe2 0x12bc32b86931086)))) (q (q (q (w 0x71426d852d009a 0x2c843f340818f3e 0x71426e85198fc6 0x1d02285c52d0a16) (w 0xaf402687ad03ca 0x206285808083cb 0x1d8c294c4750f9d 0x173459089e509da)) (q (w 0x1dfa295c4af0d26 0x2060408533809a 0x14b429ac3d10fcd 0x1e7c26e81c50a6f) (w 0x108613884208a77 0x102a29fcd2f071d 0x150e3f3832304e2 0x136c04081c50842))) (q (q (w 0x142c29d808189ba 0x3d4050861c8a17 0x14ee0ec82cd04f2 0x108602684210f31) (w 0x142a176c2ed0f69 0x5b44b640818102 0x20427285370a17 0x28414682cc8a6f)) (q (w 0x674127825305ba 0x1f7c50d8a670646 0x1e7c14785370fce 0x18d434084af0d26) (w 0x139428584dd0cae 0xb8427845378102 0x1cf44748849055a 0x13c632b86810cda))))) (q (q (q (q (w 0x10241d483930b39 0x297c3ab43938ad2 0x22e254808a8a8b 0xfba2a3c5330a6d) (w 0x2042a38537086e 0x3c3cc453789b6 0x1b9c26a4547809a 0x151c29a84dc8a97)) (q (w 0x20427284730a5a 0x14d6026877f0a6e 0x153e3e683d10f59 0x39e17180e7112d) (w 0x1d8c17183bf10f9 0x1eca1dfc4af0d26 0x151c29a804d03ca 0x143c16641e58a6e))) (q (q (w 0x3c0f2450f83b2 0x7962998537009a 0x19f21dfc475077d 0x1f3c32b86350d02) (w 0x11cc1e8854f077e 0x136c296804d0f3e 0x137404084e50a6e 0x11b417687ce877f)) (q (w 0x195c34081e5009a 0x8a428742ed89b6 0x286c5628a670142 0x11b43e787e70646) (w 0x18d43cf828f05da 0x195c349866d0d02 0x13941df8139095e 0x4e60f2808109b6)))) (q (q (q (w 0x4e40f2842109b5 0xbb4242840a85db 0x20429b84e508e6 0x4e40ad83df009a) (w 0x20604084db03ca 0x12a09cc04d0096 0x70402a404b809a 0x23a45a5831f063a)) (q (w 0xa3c32b86810236 0x18d4255869080ab 0x706191869d0d02 0x1f9a0f2c2570b19) (w 0x1e7c3d887e3017a 0x2f60e2852d009a 0x39c3ab42ed8a66 0x1f3c52f87e70f62))) (q (q (w 0x13455883910f3e 0x20409c82ed038a 0x13400a87bc81cf 0x5607381c50102) (w 0x27625786930139 0x13400a87b10f3e 0xbb40e281390102 0x1340db40158a66)) (q (w 0xbb629f847e81cf 0x2f409c8a610101 0x150c26e4081802a 0x20409c80150842) (w 0x78c4864015838a 0xdec47c81c3073e 0x272c03881290026 0x210c0798aa30db6))))))))) (q (q (q (q (q (q (q (q (w 0x213c37e86570d02 0xf9463b40818f9e 0xb7438b88f909c2 0x277468081290386) (w 0x210c0798aa30db6 0x213c37e86570d02 0x2f63a18715051e 0x864257869301ae)) (q (w 0xefe23a834c8273 0x1734270829f0236 0x12bc34980d70bca 0x543f0804d0fbe) (w 0x1f821e8c4dd0fc6 0x2a8c4e58013017a 0x1f8c06b83d10f9e 0x210c257869309ba))) (q (q (w 0x173400a86570d02 0x1f9a05ec79f09b6 0x5415e827d0342 0x3409c41a18fbe) (w 0x1f740d087cf0102 0x137410c87e301ae 0x173400a84af0d26 0x3605e879f09b6)) (q (w 0x134006800f09b9 0x1fd2006c04d0efe 0x146c3e7400f90a2 0x514457876e8103) (w 0x13400687b109b6 0x3cc17740bd8f3e 0x136a09cc7cf0f82 0x3409c814588da)))) (q (q (q (w 0x1e7c02680bd0f62 0xa2c00240bd8fc6 0x2f40068139809a 0x2f61388dd6801b) (w 0x23f432a829102d1 0x1bc6ee821109f6 0x14042828b6b05ba 0x1e643d384a7033a)) (q (w 0x1e8c1d780d90f4a 0x12bc34982bd009a 0x1c5437786570cda 0x5a600680150e86) (w 0x53423c858517c9 0x1ed43dc87b712b2 0x13b429441a1857a 0x5a40d087fb0eba))) (q (q (w 0x1bbc42786fd001a 0x5432b866d0e86 0x27943fe85cd009a 0x12bc34987fb0216) (w 0x1bf400681690342 0x19b43a186ef109e 0x86602680150cae 0x67423c833b1695)) (q (w 0x377213ec28f1102 0x9f43fa82ef91ea 0x5a40d0821903ce 0x1a0433682bd009a) (w 0x1bf43a186ef0cae 0x17940068015109e 0x1340d0879882d3 0x1d0c37786570cda))))) (q (q (q (q (w 0x3400a884f0dfa 0x16bc155885c8343 0x3b46ee845111fa 0x67448d850501ea) (w 0x3643d287a704ba 0x19b415e87a3075e 0x1d0c38a86ef0cae 0x3660d0800d002a)) (q (w 0x1fcc0ef82e50a2d 0x19b425786930ff6 0x1c5432b86350d02 0x68400680150e86) (w 0x5a426a80d90bca 0x9f465b81d081db 0x135406c80ed03ce 0x1a0433682bd02d2))) (q (q (w 0x3660d0800d0cae 0xfd403883ed0f35 0x1bc1ae839f07ae 0x67448d898501aa) (w 0xebc3d287a70f56 0x19b425787090f46 0x1bf43a186ef0cae 0x6840068015109e)) (q (w 0x14ac0fa406f81b2 0x1a4c15e804d0ff6 0x6840068015095e 0x962076c06f01b2) (w 0x5a614781e704fa 0xc8c0ce853b09a9 0x1ffc3f980ed0382 0x364037828f02d2)))) (q (q (q (w 0x1a0431a800d0342 0x3600a86570cda 0x70a037c46903a9 0x2a8c36d81290026) (w 0x1f3c009c9cb01e6 0x3b61ba806e81b3 0x1ecc0378b7b0f59 0x82c3dc84af0dba)) (q (w 0x4c3b487cf06ea 0x1343de80050656 0x18400684e909ce 0x195c31a86811086) (w 0x1be00a879f051e 0x139c27180ed01b1 0x5432b86811086 0x1e7c037804b09d2))) (q (q (w 0x12043ab40d9801a 0x12c06c805505c6 0x34274879f00de 0x39c21080048097) (w 0x2e742a54005809a 0x135427389cb0326 0x3400a86570d02 0x360258005800a)) (q (w 0x12e590825b0ffd 0x12c40182850ff5 0x34030879f051e 0x3fa006c4dd002a) (w 0x2482025c5570666 0x32037c7fb04ae 0x1c2407f4005800a 0x4fc25782dd0666)))))) (q (q (q (q (q (w 0x3608582571b6e 0x133206cc37106b5 0xcda076c193049a 0xb1c0df8129850e) (w 0x13342208193037a 0x46c474824d0426 0x2dc2f28015057a 0x1a04002804d0f32)) (q (w 0x28e428941698cae 0x31c5ff81bf0712 0x13342208193037a 0x23a4198832d049a) (w 0x173405b85830236 0x1e8c02687990f4a 0x136c00a87430dde 0x4a2063c2bd000a))) (q (q (w 0x23a4163821304a6 0x4a632b86810236 0x6860f0824f1091 0x23a4094832d0739) (w 0x160c1d782bf0236 0x6742e685e5000a 0x6843a187150dde 0x1e8c26d86570cda)) (q (w 0x543d2804d0f32 0x297c52d84448253 0x145425084bf0ae2 0x1faa0e1c4e70383) (w 0x1540cc826b03de 0x1bf432b86811696 0x11d40404055909e 0x18f43ae873d063e)))) (q (q (q (w 0x195c31a86811086 0x15417082e305ba 0x179426d85cd0f3e 0x20600a80050b06) (w 0xa7c0ccc2f5057d 0x1bbc32b863509c2 0xb843a18715051e 0x1d6c009852883a3)) (q (w 0xb8c32b86811086 0x136c2e6879f00aa 0x5400285830bca 0x15404081d109ba) (w 0x17342f28583002a 0x13743cf84db000a 0x2d2c07688e880ab 0x195c34080b7002a))) (q (q (w 0xbc0cc4081800a 0x1bbc32b863509c2 0x1c54147884f0dfa 0x340a017c2e10e86) (w 0x6ac076c1910b82 0x5402a80b709ce 0x20a02ac4db000a 0x1ed44ac81e7033a)) (q (w 0x213c37e86ef0f6e 0x23cc5a540838e86 0x1e7c02a86570d02 0x187419d80a08333) (w 0x1f3c07a827909e2 0xb343ae81d908ea 0x1a04336819d04fa 0xb8c14786570c6a))))) (q (q (q (q (w 0x20c0cc87df0143 0x1e7c2f28015009a 0x1540e1805509b6 0x136c0028015057a) (w 0x70424480ec80ab 0x2dc00a82bd09ce 0x3b600284db0a2a 0x31e09480c702d1)) (q (w 0x1e6406382e30439 0x31e02a85e5009a 0x206063808109b9 0x67408d83f911a1) (w 0x1345a580810106 0x1542f28005002a 0x20606386570d02 0x78c4cb82170601))) (q (q (w 0x31dc1b6871b0caa 0x27443da8959055e 0x1bbc32b86350f6e 0x1cf2041c7430e2a) (w 0x146c017831f0c7e 0x1a0442180f30026 0xb8416e86570c6a 0x142c1846d0f9e)) (q (w 0xa3c040808300aa 0x179426d85cd018e 0x2202009c04d002a 0x2843f982fb0642) (w 0x20404182e30026 0x5402680c7051e 0x136c2e685e5000a 0x1a2c4a8401380aa)))) (q (q (q (w 0x136c00280550026 0x277202ac0e70027 0x4c26a86570d02 0xff2040c055051e) (w 0xa3c0408083005e 0x142c1804d00aa 0x1f8426d85cd0bca 0x4c09c8013002a)) (q (w 0x35844e8400581da 0x25e42ce40138f76 0x7744cb85550bce 0x23a41268aeb090e) (w 0x12bc36e86930686 0x23a4197839c805f 0x1bbc25786930686 0xb846b440558e86))) (q (q (w 0x20e6ea8a588103 0x6941ae8a79155d 0xdba00dc9170036 0x135a050c4250952) (w 0x692002c015000a 0x14544c38aaf158e 0x139c2368636802b 0x39e002878a818f)) (q (w 0x123c15281370e4d 0x1f9c50d80a70346 0x13743cf84690fc6 0x39c0e284af0dba) (w 0x18426b40a78fba 0xd12053c0a700c3 0xd12076c43b0402 0x3b607680f5811a))))))) (q (q (q (q (q (q (w 0x98c1d0884b19a9 0x139c5a782270876 0x14cc05341298366 0xdec1d48950814f) (w 0x136c053802308da 0x186030846901ce 0x4de1e483270705 0x39c053802301d9)) (q (w 0x139c164402380c2 0x29e011806101ce 0x8c01980f50251 0x8e03080a701ce) (w 0xd8420789490bb5 0x296c1bd85490a7a 0x11a412283930042 0x186073802309b6))) (q (q (w 0x16c338836115b1 0x8c019837b026e 0xeac14c800a80b7 0x102404181a50322) (w 0x8c02d8a5b08ce 0x1b540ed405b8066 0x1c452d8a5f0f9e 0x18426d84d300b6)) (q (w 0x8fc168408381ce 0x16c046808306aa 0x39c26980610066 0x9142f184db0046) (w 0x3754688403380c2 0x134c5b3819109ce 0x6cc01184db09a2 0x5ea011c0e70066)))) (q (q (q (w 0xbb43bf40338826 0x8e01184db009a 0x10f202dc04d02a5 0x4fc6db866d063a) (w 0x1c42030c2570cae 0x20e0ad888b048e 0x29e41b840d02b9 0x1c04282856303c9)) (q (w 0x1e4039861d0c4a 0x2941ff831d063e 0x2c12b813f0982 0x12bc38487df0fc6) (w 0x5b452d83870fba 0x39c01085e50bba 0x8c272852d09b6 0x8a076c4dd0f3e))) (q (q (w 0x137407680f58a32 0xd043ab40ed8f3e 0xbe40a1865914be 0xc7c389806103ba) (w 0x13409f8777063a 0x13a429685cd000a 0x1f8c01184db0bca 0x3d407684dd0f3e)) (q (w 0x1212076c79f09ba 0x1e9c12b873d115e 0x146426d8023009a 0x3b401181c509ba) (w 0x2104160835a81db 0x32c23d803716e6 0x841da800b01f2 0xde1848687086e))))) (q (q (q (q (w 0x285a065c53301d9 0x3b406580f58a7e 0x227a065c4db009a 0x3b603981971166) (w 0x37c3e784750eb9 0x49c491885301d6 0x37e01184db0526 0xab418f80ed00ad)) (q (w 0x95c09f8db71172 0x19b40118005009a 0x32c06f87e30cae 0x12a02bc4dd0f3e) (w 0x22cc030404b855a 0x1f8c2748023000a 0x32c02b84dd0f3e 0x57403180d8800b))) (q (q (w 0x14cc00240579082 0x136c07380db0a7e 0x142c3f34005800a 0xf9a030c4e5000a) (w 0x17ac52d85450b72 0x35e42aa85690bde 0x1b84126824f04a6 0x286c3ee88a90da6)) (q (w 0x8c02687770eda 0x18e19184db000a 0x1863cf806109ba 0x12341fa8d9b04c1) (w 0x136c002872b105e 0x35e2065c0610fba 0x286c4cb824d0aaa 0x1f840f387e70fbe)))) (q (q (q (w 0x18426e80050f3e 0x25b2030c0cb0046 0x34cc2ff40cb8722 0x24640c8857319f2) (w 0xa8c57080cb09ce 0x32e558851514d6 0x9340d2807111c5 0x195c20b8cb3155e)) (q (w 0x366011804d0f32 0x37e44f824d1965 0x37a02dc02300b6 0x8c02d809d143a) (w 0x3642738b670326 0x1f9a02dc4db0a2a 0x32c3cf87b100c6 0x14030804d01ce))) (q (q (w 0x184065805b09b6 0x16e00280e709b6 0xf0a030caaf0349 0xedc4a88b730126) (w 0x18e209888d08da 0x1402d846d07dd 0x20443b3409d89b6 0x1e8c3d582710652)) (q (w 0x16c03187a50f32 0x136c0738021000a 0x366011809d009a 0x1f7c50d83290fc1) (w 0x16c03187e709ba 0x136c0738021000a 0x18e06c8023013a 0x26441ee80930799)))))) (q (q (q (q (q (w 0x29844c380cb155e 0x136c07380630a2a 0x16e002805b0826 0x15541cf840f04e9) (w 0x1bb40f389971136 0x105c21b83fd006e 0xae4034814a806f 0x340c5708a5f0322)) (q (w 0xdc28a8cf90906 0x1a1c0db84171b3e 0x8c073804d0612 0x16c0ad84db000a) (w 0x136c026805b01ea 0x8e1ae815c800b 0x1626e800509c5 0x2a6c3e684110e41))) (q (q (w 0x180c378850118c2 0x16e0a28004806f 0x121419080850e95 0x202c64c80e50486) (w 0x210c002804d04e2 0x1f3c07384dd0cae 0x163cf84db00b6 0x6c416c405b8a66)) (q (w 0xa2c02d406381fa 0x1600284db009a 0x502012c025010d 0xe02026c0c30172) (w 0x1a9c5814025804a 0x1a650a876c80b7 0x1f0c3b5860d0f99 0x1ffc6128832810f)))) (q (q (q (w 0xbdc002409d8ff2 0x1ee44b887ba8187 0x36615080048197 0x37e3fb848b1009) (w 0x1ffc415890512a5 0x12bc39187910ffa 0x37e06f880081cf 0x3b6002856d0d81)) (q (w 0x1207cc005148e 0xa6c00240fd852e 0x4a62f08004824f 0x1209cc2030009) (w 0xc34002414183fe 0x4be09780048287 0x120a2c30f0009 0xc4c002412d825a))) (q (q (w 0x54e18b80048297 0x120b4c3190009 0x177c002416d862a 0x68e18880048333) (w 0xa520dbc0c303e1 0x30c0f641c18186 0x4ae061812a8387 0x120e8c1f30009)) (q (w 0xc2c00241d583fa 0x76e14e800483b3 0x120efc0c31109 0xfc400241e391ca) (w 0x7b6609800483cf 0x120f7c2eb0009 0x282c00241f19662 0x7d6201800483e7))))) (q (q (q (q (w 0x120fec8b50009 0x107c00241ff90ee 0x80e18380048403 0x12109cb910009) (w 0x30c51842178852 0x87653b80048433 0x12113cba90009 0x315c002423f8862)) (q (w 0x91e62680048487 0x1212ccc750009 0x30c53940bf817e 0x9760618c5a84b7) (w 0x12130c0c319b9 0x2b2c0024263972e 0x9d6643800484d7 0x190213cc0c3066d))) (q (q (w 0x132c002427d8186 0xa3e60d8004850b 0x12149c3850009 0x29c400242958b12) (w 0xa6e2cd8004852f 0x1214ec46f0009 0x11c4002429f879e 0x45608a80048543)) (q (w 0x1200ec01d0009 0x7e400242a38932 0xaae24d800483f3 0x120acc1590009) (w 0x13c00242af9582 0xb060618ab8809f 0x12164c31b0009 0x7c00242818502)))) (q (q (q (w 0x25604a8004803f 0x12168c4770009 0x131400242eb8986 0x996132800485eb) (w 0x1217bc4470009 0x150400242f996a6 0x162fa800485f7 0x26a124c0c30491)) (q (w 0x30c159409b8186 0xace1f981908187 0x2ac056845d0b5d 0x23c015430181d2) (w 0x6a400e402b803e 0xc2e6a4801c860f 0x11743cb8af70b51 0xc3e6b787f6861b))) (q (q (w 0x75a188c02d0791 0x1c07b8d8712c6 0x464433878e83af 0x1e3c24587968627) (w 0x5160a28244862b 0xc5e094891d042d 0x85a048c0910f81 0xc0a0fac31703ea)) (q (w 0x26140ee839f08d2 0x1f843f384e10916 0x180c37f87e30fbe 0x276210bc4e50592) (w 0xc0e68981eb0de6 0x70a10bc0d9042d 0x268c10788ad0cc6 0x122c2ab883d091e)))))))) (q (q (q (q (q (q (w 0x1f8404f8b87008a 0x210c3e087e30fbe 0x12bc38486dd0cae 0xb243f3876d0d7e) (w 0x27e06c821709ca 0x27e04f81710efd 0x50407c84e50591 0x27e04f87dc81f3)) (q (w 0x9bc14083e10b3d 0x4a427281f48387 0x35344d5820083eb 0x87c6a642018fc2) (w 0x1a74126829503ba 0x1ec432b82e513e6 0x6643f287df0fc2 0x994232873e842f))) (q (q (w 0x996045809e843f 0x1e2a100c1990401 0x80404f4217842e 0x9bc10b420183de) (w 0x8060f7809f0402 0x13844948a9f13dd 0x1f7c3f087e7089a 0x1a743c587c10fca)) (q (w 0x1bc425786dd0cae 0x27c5cc87b10c06 0x1f740f782650402 0x276463286f88403) (w 0xd8c270835f0136 0x1f844618aa300f6 0x1b4c3c587c10fbe 0x1f3c41186030de2)))) (q (q (q (w 0x1ee3b686571086 0x1ec403d83bf005d 0x1e2c3ef87e10fce 0x3645cc85cd0b06) (w 0x99404f82010fba 0x2ebc3bf402f83de 0xbe04f802f02b6 0x90a03dc35d0b49)) (q (w 0x25421581d71ae2 0x22f401287e4812b 0x364a012c7dd005e 0xe7c0ee819b00f6) (w 0x13844c2848b08d2 0x1bfc3ef87e10fce 0x7bc3f180d90c06 0x26e234828480f7))) (q (q (w 0x11a41188039188d 0x90400e409f8952 0x184335815c8337 0x27c12241d789c2) (w 0xbd203dc07b013f 0x11a100c1d105f6 0xf2c1e9404780f6 0x64420e857500d6)) (q (w 0xecc005829914b6 0x25418384a90556 0x9402383a303de 0x1dfc3ee807b005e) (w 0x55a012c02f02ca 0xbe3b68633180a 0x1f9c023c48b0fc1 0x774035c7e30fbe))))) (q (q (q (q (w 0x85e14d80d900f7 0x2eba118c9f30f15 0x74c6c342658306 0x1712140c73f174e) (w 0x33409382bb019e 0x35c4460819101f6 0x1a4c0ea81d1049a 0x12ec39740cf895e)) (q (w 0x13fc3f280a102fe 0x99425480250e7e 0xa6c06c81d1042e 0x23c401740fb804a) (w 0xfec0388025042f 0x99411f800a84cb 0x112211fc04f07f6 0x8fc04782658622))) (q (q (w 0x6f46c9408f809e 0x1e220decc4715a2 0x9b410b423f918e 0x277a0dec1bd00e2) (w 0x231c4b287cf0f12 0x1c6c98029005a 0x3dc11f81568053 0x6f40a9802900e2)) (q (w 0x1b4c31980fb011e 0xa6012829b0eda 0x8c2016c0fb03f9 0xc4c0c98d85049a) (w 0x39c0d18283022e 0x1c54014802d0f62 0x180c3a186810de2 0x3ec3f2829b0cae)))) (q (q (q (w 0x7f4137821e8053 0x1e2c4f987b0805b 0xb406c821f049a 0xa6c07d87e50052) (w 0x23e46187708053 0x3de3c883150f25 0x13e027826507f5 0x214a07dc1590049)) (q (w 0x94411878b00ea 0x1db43198029023e 0x2ce425282ae8053 0x1d60f8814b0262) (w 0x20e21b82d10105 0x104c1b7823d0065 0x7bc041815b00f6 0x13a019c0250052))) (q (q (w 0xce0f7803308d2 0xe3c68584d90719 0x242027c43702b6 0xa421b815b175e) (w 0x7bc01986030de2 0x2860ad80a08263 0x4143d880370fbd 0x7bc06c84d501ce)) (q (w 0x4c405087e50066 0x70a014c0250052 0x154c08a81fd0972 0xa4094814101f2) (w 0x3274076403389ca 0x3b45cc806a81db 0x3b601481dd03a2 0x1c46c98d490345)))))) (q (q (q (q (w 0xd2c0c081fd005e 0xa401980ed005a 0x14c2c3402d804a 0xb408f878b10a6) (w 0xeb403a829a805b 0x5042a981f50592 0xce27280250252 0xb74170825d1031)) (q (w 0x7746238453049a 0x3cc01e807100d6 0x1a743c58035011e 0x11b43e787b10cae) (w 0xcc012802901f6 0x1a2016c08b005a 0x1f3c047803502a2 0xb4012802908da))) (q (q (w 0x1a442f8914805b 0xa424089510f12 0x10dc26a815b004a 0xd344bf4029805a) (w 0xa4a016c7e70ede 0xa3c17a40338332 0x87201ec0290056 0x1c4120815701ba)) (q (w 0x75417a803d026e 0xac0f7876d0c66 0x314c1a3403d8052 0xbe400981e7049a) (w 0xf43f281a30506 0x59401280331a16 0xa432b869d0056 0x22ec012403383de)))) (q (q (q (w 0x14e0f7807a807b 0x1c1a034c03d0332 0xb3c159805d0756 0xbe424e81e7011a) (w 0x940d180fd03b6 0x226a02ec0290056 0x234c19a82f104b6 0xd1c106839f055a)) (q (w 0x934159837b0e7a 0x4c01d81e7011a 0x68c14180fd05f2 0x66403487e500ba) (w 0x195c34e8033007a 0x7bc014802b02ca 0x66c23681368027 0xa4015802503aa))) (w 0x4c0f781a30067 0x76c6a4849c807b 0x4c06c8033007a 0x9c02903de))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,220453289410566),(2,2056419),(6,309519165960705304820040720416),(7,1080992568865325155),(9,8855473097104668606496),(10,5111783787106199814665387959042215),(13,7261726632733512506316498951528486),(14,16711606438),(15,117661637206151),(16,136903090692231),(17,114363101986887),(18,15436873774),(19,127008760782983),(20,15436529710),(21,113811735502894),(22,792357794553531466987029848096),(23,100065758937102),(24,8892366527523834789912),(26,117659958247450),(27,343045836792533026642072413210913033347137),(28,16846266539),(34,100955857984391787460165643),(35,1053911039865577514),(36,8707673947492133757067),(37,61147023404446352143336132103339712560),(38,806232304766836876),(39,9150639026581693243425),(40,7896138809286270738478),(41,138554573111467),(42,170161124152290926347941646155927305633824),(43,1040448076047827083),(45,25390246441301327309316143),(48,76171219020335036124225678),(49,100615582703662),(51,292760367212527630),(53,1135039063198056490),(55,53174150463260288632216846802960637984),(59,614090803521155609590000640032),(62,614090803521047484716036775968),(64,487304290122605574295806784790333489512486),(65,139103322103841),(66,16980385945),(67,9298167932726312288288),(68,1135044011470151729),(70,113809051181102),(71,117659958247438),(72,108208011521562439939965134),(74,1085485719978303534),(76,76169927378895325261996079),(77,13892952110),(78,76170960747889306391732262),(79,16174932014),(80,132506251018273),(81,25993897478173524536410118),(83,614090803558139193378997846158),(91,139104395567159),(94,9187532514728105295905),(95,94568134631471),(96,614090802672497257325397401632),(97,3911173644627768205335),(98,1040449725315375251),(99,9187564044875917435086),(101,911198831170157895224167759920),(103,2810231495170198628538307527209077987801940000),(106,111225787599529898595065903),(107,11806425149669825126432),(108,253),(109,12282200097),(111,76171477301772560404144170),(115,623996742056138889708103450730),(122,1121520016166486049),(123,76171182126845787447410730),(125,16980426798),(126,12282405043),(127,7464223873909382567510261274902572),(129,9150666051479267237934),(130,131954281152545),(132,299616854535100679027463176198),(133,4464621008333423632416),(134,355814610286411801),(135,68727597793372),(136,121509995208846),(137,1139547611030405301),(139,916151800548483178192161341490),(140,13208413754460539248678),(141,35738154893344),(142,8301967166263631487118),(144,463901001343385614),(146,1139537156407820312),(147,12148170899),(148,2056427),(149,1270030489893355530),(150,10537361555),(151,10537361547),(153,623996742093032377857737351310),(154,916151800548438126794470178866),(156,15771984011),(158,309521582225676827615438168070),(159,508942496047685664),(160,15771983918),(161,16845791387),(162,1400987),(163,58488567355921001171205125268318715929),(166,886435798775146797731880108079),(167,1121523315238363278),(169,16778608794),(170,157232310468622),(172,2072801),(174,114363102445710),(178,1581239),(180,137450900242586),(181,68725986533401),(182,16778674330),(183,2535600816102105108162437013962792),(184,12952387617),(185,12953297049),(186,69823804979453883109933103),(189,1013424279260496014),(194,1085480772779491361),(195,111234457600773039487164461),(196,222104838832168),(198,71282001464426045905797377294579384326),(203,31131758528153741401669642),(204,2072827),(208,91277847448042775972798509),(209,11946770586),(210,114363102478478),(212,100616656707630),(213,1121523315976249390),(214,16174809121),(215,1693489812219297908),(216,100616522227758),(217,127005875298350),(218,127004801294382),(219,1342130966025822218),(220,1040455770146414638),(221,1035920284480225327),(224,1378131176279400466),(226,2072811),(228,30408524570062091048859392059753218058),(231,118211393020039),(232,11611234350),(234,11476754478),(235,7261726632733512488302100442079335),(236,16845791403),(237,12282388627),(239,10537361542),(241,12282175635),(242,13577312604388730609711),(245,2878016373708214689802),(246,139104932823221),(247,235),(249,15771975834),(251,62128917127200),(252,132506923581613),(253,37480648475195075696345126),(254,16979935386),(255,16980000922),(256,1121496924006006830),(257,91269868142638),(258,114363102093451),(259,55497419014480169915064668454085869582),(260,132504104632480),(261,15101255837),(265,819754099637698706),(268,168229104672791),(269,70729835063184080761847855),(272,623997044324487282064853655598),(273,463924093772226592),(274,15533275450604148678678),(275,138004280434854),(281,131956429406240),(285,97318256042030),(286,97318255845422),(288,94019452526638),(289,100617327837352),(290,250),(291,15772426455),(292,792374110366163847069118439442),(293,436892599731879950),(296,14905478146905801613352),(298,13577348635934796931113),(300,100616858034311),(303,4132358931477682290728),(304,91284894117780385517895718),(305,139104865845428),(307,1000363755068018761908720402476),(308,11879653422),(309,9335169525961721282732),(310,12953460782),(312,16711950493),(313,4868253728561283468063676866543663),(314,12282314899),(315,9150666047628023177248),(316,4575067278447493840924),(317,9298244509318174482601),(318,126115634181390342),(319,75263233198863280224198671),(320,5111781311226121239383643998240814),(324,264935792871278699685022531606),(325,136904298725409),(326,2029376059480614297610),(327,14429905043),(331,137451168759978),(334,129204562903086),(335,1130540411842781353),(336,1126028561649860655),(337,8892154900677513232430),(344,1121528813870309552),(351,503677388511116231227065908077701942927404),(352,1992482575180009390086),(360,16980295873),(363,50184320121860138040179832348880232454),(372,123709486981143),(373,1139539360531972143),(374,9187491972435853819937),(375,91282385702895668034920490),(378,94018043166766),(379,1058472915824099374),(380,100617327558790),(382,15099944983),(383,4198810400407922634866310974275612),(384,13651644583313924087827),(385,59485386977857125768589656700469043210),(386,13652112885100960956434),(387,136901479964718),(388,123158188458017),(389,9298280541413661139123),(390,916151800548456154392152391734),(391,1117021365884354659),(402,9298244509316563935374),(410,9298194926832661831741),(423,15033139232),(425,130307833249834),(437,1918673077040220094479),(438,1612345298024603689),(439,1085491219214500000),(441,132506252337305),(444,118211460325511),(446,1040455773166034990),(447,15100780697),(448,1035928528602734689),(453,500916415749506926663318019319661408419887),(459,74962293200719307437891782),(460,138554573168781),(461,15034196000),(467,932356186828791854),(472,8486470661086043586694),(476,1040449725315358862),(482,74961887183172657987985472),(483,463901001410535466),(484,1053956125546889354),(492,1053956125547126926),(493,206716575621224),(497,75264524642109966758838415),(500,623997044324487282064853745711),(501,76473782007651035664285728),(507,8560329705972183662639),(510,1035951072483262497),(511,15200626076826045120544),(514,69823804979453883109654575),(515,4612194978516896579613),(524,1040428282355720238),(525,123708950970510),(529,1040445322906222615),(538,9187564044321865908271),(539,1761313),(543,1693419988130259017),(545,1035928531555909679),(549,54407565547911714012545164),(550,11806461178467179749408),(551,1085468126920122414),(554,123159663869974),(555,188022327394326),(556,47834259308566),(558,1053968768856514614),(559,118211594469526),(560,9187523502031762809013),(561,524321),(565,76171477301774764258885692),(569,1139543212648317134),(574,1116998270905679905),(575,932350686451318817),(581,563012083009773610),(584,1396207699544703031),(585,127005875388462),(586,9150512907648506642489),(590,932338592495321134),(591,132503232192558),(593,157240565883023),(596,16174686254),(598,15975704609030874193934),(599,413),(600,1040455770548789294),(601,12987052816778052313120),(602,720662262377963613),(603,3948067150369521066031),(605,1116998272919207993),(606,6678442016945235763340),(608,508942495175147534),(611,193520556802080),(612,74962256293718159294316590),(615,7785300018),(618,704545),(637,58830784421895),(643,57181517660198),(645,1139543212648317135),(648,43433863675926),(651,53175408126123706727931155498299482159),(654,58830448975883),(655,1135030264285855792),(656,76171477306276165736333480),(657,1360118426701742121),(658,9298239982621621100591),(659,13577925140668169986156),(660,16711360598),(685,2398324453952643661847),(688,33853944816841031007174696),(690,32340795046248860879224838),(695,1035945567408742414),(699,463901001410535438),(702,108203325476540737525309487),(704,58830852251686),(710,1657386792527921200),(739,37782510950181813489213480),(740,1499200),(744,206716307144808),(745,1693419988130267192),(756,14020088509751939129436),(757,1711436585663037500),(760,1008923976490221600),(768,15101075502),(769,424),(773,563013732679901276),(785,218254266155014),(786,213308745809960),(787,222652312666118),(788,224851335921670),(791,3449143),(793,3514655),(795,9187564043226314358990),(797,297139463225581012236298698758),(801,3318043),(805,13826056343),(806,9150593972441799458873),(808,216057524879400),(809,157240296472590),(811,432),(814,3186983),(816,8634112159968179781670),(817,3186987),(819,123709354008733),(822,3547439),(824,1085462629361762350),(825,3186995),(832,3547447),(835,123158188490785),(839,1581209),(844,13208350699117684908079),(846,3547457),(848,28110587807869520008265734),(849,2957639),(850,157239759601690),(854,544997684231667760),(857,3219787),(861,1040455771018895529),(863,3514703),(869,3318099),(873,3514711),(877,1288077325875019802),(880,3514721),(882,614090802119094909275252056096),(886,1053965470992777249),(887,3449191),(888,3481959),(895,3481963),(901,10469515297),(902,623996742093032377856596467912),(906,3449203),(908,623996742093032377856596476104),(910,5030631855191235327246594361122848),(914,9298086840439994327101),(916,355820107911782432),(917,6510313504),(919,8121024568),(920,508950192964624416),(922,68727597662268),(926,35738154827808),(927,9298244509318241452204),(928,43433863675930),(929,420),(934,9150404799259365212192),(946,9335178535360402374837),(950,428),(952,2147663886),(959,15033958433),(960,8855365002462174257199),(964,117659959230487),(991,188028702875718),(1001,9150666051479267893455),(1028,8855477611153751400601),(1031,9150621011627119288416),(1032,562985690770702365),(1033,9298240005718076661856),(1036,1441187618913386528),(1037,15975704552955713871886),(1040,1693419988130340967),(1041,1288129554824822810),(1043,131955220553809),(1046,13824811023),(1049,58830784872486),(1052,1040449725315334286),(1053,923324245609750676),(1055,1711436585998581820),(1057,3547423),(1060,11142297321521979711530),(1062,11806425149669892284448),(1065,2147696662),(1069,12282380311),(1070,7785431122),(1072,53332488618016),(1073,113812808974422),(1075,11437526296992653131814),(1078,109962371203209),(1097,3481903),(1103,26391433527334),(1118,1117024664419754081),(1119,47832447057934),(1122,1396146123604934675),(1123,15101075609),(1129,9298212941231439749181),(1130,13208413754460270542886),(1131,1053968771675086944),(1137,15975173128199684227086),(1139,132505379897520),(1140,35737886392352),(1149,1918659564040838266886),(1150,32340684347767820887670790),(1151,58830449360938),(1154,9150639008432972570679),(1157,1666400589724663858),(1161,1116976274834137143),(1165,13208332681418425950255),(1167,1441187618644951069),(1172,15054128499941815476256),(1177,7464550728467797728579036809797680),(1179,1135020363916157006),(1186,69520835551190734189486122),(1191,7626810005599242411798720026673208),(1192,16711950540),(1196,1053968769527603264),(1197,1914056233065988110),(1198,1666460520423522354),(1200,132506252378321),(1208,13577348635934797389872),(1211,8389599288),(1215,11806479192865420607517),(1223,124528251687765580307496985),(1227,59380809392170),(1230,1040449725517127830),(1235,1085494518957400233),(1241,8855473083357954695207),(1252,13208413754460270772294),(1255,1040455772629557383),(1256,8634112159971266789426),(1271,1842040971433844776),(1273,544971292731113504),(1275,10551929466763308433433),(1283,1581105),(1284,792727003308638254),(1286,9298240005716868702286),(1289,203421664575586),(1291,1121520015159558177),(1292,75264524642109967228846280),(1309,14020088512500718198876),(1311,9150666051479267508390),(1314,1581236),(1322,188022327394323),(1325,16711868620),(1326,1044962122311319758),(1327,16711778457),(1330,240188477950899200426019979293),(1348,1044962122311327951),(1357,1135043459364593742),(1359,13208413748962376736809),(1361,1288077325875019790),(1365,1581213),(1371,1139548161323180205),(1375,1040449725315334290),(1383,911198831170329078187952701488),(1393,1121528813870399686),(1394,138555177107636),(1397,9298280541963685331113),(1403,1116992771535577142),(1405,11806479223652350337056),(1406,1747432393037717551),(1409,1819489987075645487),(1429,113809252540550),(1447,1040455773166624934),(1452,1581102),(1454,164380478373928),(1458,8486511180284925698087),(1460,1396163716932059174),(1461,11806425149670160719904),(1462,9298280541413661024423),(1464,1035911484024561697),(1465,126458200121478),(1467,188022327492663),(1468,76171551088751611135492266),(1470,74962256293718160435380270),(1473,127005875372078),(1474,96718677764131256539545629),(1478,927847080649941007),(1479,164378196393990),(1484,16174817326),(1485,8523413693231168536710),(1491,623996742093032377854448730280),(1495,132504104468526),(1496,138548934877277),(1504,138553498763357),(1505,9335178538109181444277),(1517,111225640025577860217970735),(1535,1612347497450889254),(1542,927841582420713487),(1557,9298276032309361516649),(1565,1581089),(1568,1135024761962668118),(1571,96768432914478),(1572,1612416766884765734),(1580,1135039055613829232),(1591,9150666030035837517881),(1598,1080977167783157775),(1614,1974465),(1619,9150620988537844391975),(1620,891425033308082321392344514600),(1625,132506722099376),(1628,1396163716999208998),(1629,6125438744705404038538038238920710),(1636,76170591731917752355733652),(1638,222654258888719),(1641,12953428128),(1647,1837537373954220104),(1649,127005875183751),(1655,1035933474257379361),(1660,1121528813870252205),(1665,136905574195431),(1666,132506990682288),(1670,1396207697397170198),(1671,563016481458970684),(1673,213858702778378),(1681,891425031574052344718489354278),(1683,132506722099393),(1694,53330676514872),(1703,68723839205405),(1710,936862535235256395),(1715,1010267275345448851108805279782),(1718,12282282007),(1721,11437801047356919398438),(1725,307042983687456023622700843014),(1726,19646963250823611354791942),(1730,96768433111086),(1731,96768164479022),(1732,3288653839),(1734,96768432128039),(1737,93469629595694),(1743,136905372590249),(1747,11437526309087952166950),(1752,3506368),(1755,508942495779250208),(1769,12886179873),(1770,132503030833198),(1774,11142342363015744405542),(1782,1504245711217672239),(1783,16175046832)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2500260 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4c176804f01b5 0xa40f78165004a 0x3f41354013813e 0x7440f7802903fe) (w 0x6c4005403380a6 0x18c08083b0807b 0xec2027c2f30eae 0x9346c281b1059e)) (q (w 0x68c0ed804f11d2 0x5943d887e5086e 0xcc30186f10122 0xce01481ef0026) (w 0x7440c8811300d5 0xa418381ef03ba 0x56418581a2809f 0xa40128033009e))) (q (q (w 0x6a411d8ba68067 0xd4c2ce404f83a2 0x1c43e0856f07ea 0x127c17c8281012a) (w 0x36402782d301fa 0xcc0ee81d103aa 0x13e0f780130052 0xfd438c835711cd)) (q (w 0xec403887c10ade 0x6c41678521188e 0x3f40ed82a3093e 0x13c22781590346) (w 0x9401981ef0026 0x170c4b040138052 0x8ec05a859d0576 0xe40ec801d05aa)))) (q (q (q (w 0x940e882010322 0xe60148245060e 0x13e01980130346 0x2c024857512a1) (w 0x127c12181b1188e 0x13c07e81db0546 0xcc00983070072 0x214a009c029004a)) (q (w 0x1db431981550022 0xce0a280128023 0x1cf412686a5188d 0xe63b6863308d6) (w 0x12616d84a30405 0xd7456788d50669 0x4bc10283a707ea 0x2824126800b00b2))) (q (q (w 0xa401587e302ca 0x214a027c1930fca 0x4c029c11f10b6 0xf402440598052) (w 0x57c3b7812d025e 0x4c0b287b100b2 0xf6014876d0c66 0x13c02884370071)) (q (w 0x594015849d05f2 0x3ec0198013023e 0x180c37884af0e12 0xa401e81db03de) (w 0x6c46b688528057 0xe41d880908073 0x1bc408f885301ba 0xac00981db0c06))))) (q (q (q (q (w 0xe601481ef007a 0xac01c84370121 0xae0f786030de2 0x3f40ed849f1411) (w 0xa4019802b007a 0x564185402b8026 0xa40158025007a 0x9140a180528057)) (q (w 0x94009802b0142 0x8ec1a440138052 0x1efc3e740258992 0x13f2014c76d0da6) (w 0xa41ae83d90482 0x4c14e84e70fa6 0x4c08182f48057 0x131a019c29d09ce))) (q (q (w 0x1b843ee8aab1762 0x9201cc0d90eda 0x1e2c17e877100e2 0x4c14e84e70072) (w 0x9dc3d840259876 0x25fc3f34039804a 0x1ec4172820b0ede 0x2e6a01ec6570d3a)) (q (w 0xb9401e87cf0922 0x6643c587b10fca 0x139c009803902da 0xa7401586570d02) (w 0xe60128033000e 0x1ec43f281931b4d 0x10dc26a878b1736 0xcc00380250072)))) (q (q (q (w 0x4c27386570d02 0x1e0d1829d0056 0x9600381d90489 0x1a043d88d730fc9) (w 0x4c51f81930cae 0x1e2a015c28309ce 0xac003403396d2 0x1062003c1ef16b2)) (q (w 0x94009800704d2 0xf62012cb99000f 0x5041bb8b4f0482 0x33c391894e8057) (w 0xdf417a81d1095e 0x16cc0a084e70026 0x1ec417287e701b2 0x1f94012800701b2))) (q (q (w 0x362404740398f16 0x195c4f986811972 0x1f943d8878b05ca 0xe601280390f9e) (w 0xf60ad8baf0359 0x68c01cc0070072 0x9346c682c68093 0xb9432b89f30d02)) (q (w 0xa0c3d8878b0fca 0xf401c8049004a 0x960a28007800e 0x247c1728d4f1009) (w 0x77c3c5876f0f62 0xdf4623824d04da 0x208c0aa87cf00e2 0x94003811f0026)))))) (q (q (q (q (q (w 0x1a743b6863309ce 0xe606c81ef0cae 0x4c096812f05ed 0xe40038c3b1ba6) (w 0x4c08181de807b 0x58430087dc8093 0xe427380490ede 0x374a024c007007a)) (q (w 0x139c024810303be 0xe40038013007a 0x12a40968a08807b 0xf45d780a10d0e) (w 0x94003803902b6 0x2df435d8b82800f 0xe60028244804b 0x960098007004a))) (q (q (w 0x139c4d382430925 0x1c012814103a2 0xa8c249403d8026 0x1c01281b3007a) (w 0xd7401440078026 0xac0ea83c9004b 0xf60a084e70026 0xaec06485c30865)) (q (w 0x1e240668049824e 0xf4038877101ba 0x139c0d581910056 0x1c0e880130282) (w 0x176405d82ba8057 0xb201ec12708be 0x33432b878b0d3a 0xf402487b101a2)))) (q (q (q (w 0x64409381ff09ee 0x7440a084e70356 0x322016c013000e 0x176c15c8a5d08b6) (w 0x644093802d09ea 0x1c0a084e70356 0x13da016c1d10026 0x4c0a084e70bb2)) (q (w 0x2d415d864b000e 0x6441a48127005a 0x74400984e70356 0xb60a0802b000e) (w 0x2e6c0388475005d 0xbd4015802d1b0e 0x4c003814109ce 0x8ec01284fc8057))) (q (q (w 0x1c0a7814109ce 0x96009802b047a 0x1f7438489330fc5 0x11b40a0824d095e) (w 0x13e427f80251736 0x49c0ff802b0476 0x139c0d5819105ea 0x74400980070282)) (q (w 0x1f8c2ab858c804b 0x12bc38487e10fce 0x12c427c824d09fe 0x139c00980d9036a) (w 0x170c15d402b8282 0xbb434380d11992 0x56c093800701b2 0x59c14587dc805b))))) (q (q (q (q (w 0x56c1a5802f8f62 0x1c0158025007b 0x20240834025828a 0x25442f8402b957e) (w 0x23402b835914be 0x54c002802b0016 0x1260128013000e 0x139c0dc809b0321)) (q (w 0x94027c01303de 0x14e5e0834e80a3 0x12402881270345 0xe6c0a44049804a) (w 0x296c236806d00a3 0x1a040194059800e 0x1f3c5cd81930cae 0x68c14180b900b2))) (q (q (w 0x139c0dc82130322 0x124012801303e6 0x2f0426387dc80b3 0x1db4370805901b2) (w 0x68a02cc00708da 0xa0c019405d804a 0x2e6c0c9805d00c7 0x195c02c86810f9e)) (q (w 0x12400981ef09ce 0x11b4032805080b3 0x146003800b14b6 0x1f3c5cd81930065) (w 0xad432b868100a2 0x4c0d18283024e 0x9402c8153000a 0x1e2468640338092)))) (q (q (q (w 0x14c23684811736 0x195c34081a30506 0x54c00280d90f16 0x4c00380490066) (w 0x3140154005804a 0x4c0f784e7006a 0x2182015c005023e 0x11b45e087dd104e)) (q (w 0x1db431986db0f9e 0xac0ef811f0f16 0x1600380d9000a 0x6d46c98039004d) (w 0xce03181a28057 0x135432b86810326 0xe60b88686806b 0x1266e9815b19a5))) (q (q (w 0x139c02780351735 0xac002843703de 0x12201ac013004a 0x139c0dc819103be) (w 0xac002803503de 0x12f201ac013004a 0x11fc005830900be 0x56c1a5802d05da)) (q (w 0xcc26a402d800e 0x10dc0168b9b0326 0x195c340801309ce 0x940158005006a) (w 0xe2016c1ef0026 0xd2c01681df142e 0x94015800502b6 0x2862002c013000e))))))) (q (q (q (q (q (q (w 0x19c41ca83e30562 0xa7c0c88cf91baa 0x91406c84e70442 0x340a012c01303de) (w 0x104c28f402b856e 0x31c28f4015802a 0xac0d181df002a 0x63c39f8b99049a)) (q (w 0x89c11081b5004a 0x14540f7824509ce 0x4c00380d9000a 0x140d9801c800b) (w 0x106a002c013000e 0x30ac34c40078306 0x4e3cb87f90ffe 0x2f042ab85270bd1))) (q (q (w 0x1ee200ac8c70fc2 0x31bc65c402580fa 0xbbc3d8402b9366 0x2512016c6031126) (w 0x3043dc403380ee 0xe6019802d006b 0xb6015802d0009 0x18bc01c84d50f16)) (q (w 0x77452280050e86 0x42c24587b48093 0x3dc01980350026 0x180c37880e701be) (w 0x1dc406181548067 0x15342aa80ca806b 0x1ed43c280350456 0x1c246d886330a5a)))) (q (q (q (w 0x15f43db404f895e 0x1463da87bb0f0a 0x624029c1cd03c9 0x7f202cc20d0aaa) (w 0x168c410405d8092 0x67428082cd0a0e 0x1c8c3da87bb01e6 0x143a1862f095e)) (q (w 0x12ec042864c80c7 0x59c0b181250a2e 0x18bc031878b000a 0x180c3a186931126) (w 0x18e3c584d5095e 0x144094804f0071 0x1430186f109ca 0x153402c8b788073))) (q (q (w 0x14c47e404f8252 0x39c01980130aae 0x1e40528ccd009e 0x95c15688e30426) (w 0x1bc401c86e51b6e 0x12bc30186570e12 0x124522800509ca 0x14522802500ba)) (q (w 0xb341418168804b 0x144079819d0252 0xac30186f10f6a 0x5a201cc7430c5e) (w 0x15341cc8213009a 0x13940af876f0252 0x47423e404d82b6 0x142bb897100e2))))) (q (q (q (q (w 0x203c12b87df02b6 0x1c24002855703ca 0x1f2a027c167095e 0xe2a01bc4b7006e) (w 0xdc3fb87c505ca 0x4c2ab80d5009e 0x57c026876f01ce 0x1e2c015803904ae)) (q (w 0x1bc4317802509aa 0x12bc30187430e12 0x2914002804900ba 0xde52287b0804b) (w 0xe612b88490fbd 0x29465d4049800a 0x1240ee822f0426 0x36dc156869301ae))) (q (q (w 0x195c4718079027e 0x12bc12b86031126 0xde3c58005006e 0x1261088b5d04c1) (w 0xe201bc0370fc5 0x6da01cc6031126 0x1b34182404d8cc6 0x3cc47e8629050e)) (q (w 0x7a4144830101de 0x25640ce848b0a0a 0x1ed43de87b7029a 0x1fe2027c6030de2) (w 0xb1a029c7f30096 0x15202cc28705ba 0x3c3fd81a10102 0x148c666825080ab)))) (q (q (q (w 0x180c4498121113e 0x7740b4405d833a 0xa44143805d00cb 0x67465c82cd0506) (w 0x4a43a1862f0f6a 0x9c43b9405d81e6 0x1a6002819d16ca 0xb346ee828300c9)) (q (w 0x1740b3815f00d2 0x224c3c584d501e6 0x143a1862f0c06 0x159202ec1050252) (w 0x20cc28282cd06ce 0x1edc0a6819d0916 0x1bb2032c7b50f7a 0xa4403c88fd017a))) (q (q (w 0x3774166823705c2 0x57c0348cb900b2 0x3cc032825702ce 0x224c3c584d5000a) (w 0x1d0c31786030de2 0x2914017803680d3 0x16dc4e84025804a 0xc0407788fd050e)) (q (w 0x142441981fb0512 0x1e143db814d033a 0x180c37887b50f76 0x49201bc7430e2a) (w 0x8b43b880e307d6 0x329c0ce82e513e6 0x3332035c0050332 0x1ff458188670522)))))) (q (q (q (q (q (w 0x1d60fd883280db 0x224c090884900da 0x1d0c31780590c06 0x3bc12988fc80db) (w 0x1dc42bb80350602 0x16438a876d0c66 0xafa03dc7430c5e 0x1cf44f98211061e)) (q (w 0x1b403d822b11d2 0x1c5430186f10b06 0x333411c406d8e86 0xa4458180ef11fa) (w 0x219c4f981bf0596 0x1fdc3f9819105ca 0x2dc035805900da 0x18bc30188930bca))) (q (q (w 0x98a035c0050e86 0x238a03ec9970aaa 0x16aa040c22f0452 0x28c2db86750492) (w 0xd8c045c8fd0006 0x1dc43c383010032 0x1a4c126822b1966 0x7a43a18715095e)) (q (w 0x142427f84f30f22 0x117432b808109de 0x2363c786030de2 0x1c4047c41702b9) (w 0x23439488e30f0e 0x1f404084f306ba 0x1e3c22e87950f22 0x180c378865700d6)))) (q (q (q (w 0x17940e28037000a 0x1ae0028025193a 0x1bca046c50b08e5 0xa240f48d231a26) (w 0x246c0c881fb037e 0x1edc4ac819d016e 0x17942c187b50f0a 0x1f1a048c6030de2)) (q (w 0x1d404ac1911b3e 0x26e0ce812100fe 0x23a427081a1057d 0x1ec03f822b012a) (w 0x17342c1819d0136 0x1c5430186f11126 0x14a43ad40958e86 0x144408680f30137))) (q (q (w 0x2540c88d9f0f8a 0x35ea04ac5e5016e 0x265c47f819f0776 0x27e30188930472) (w 0x24404ac0950f15 0x327403585cd011a 0x1ae01284e5000a 0xd63b686330069)) (q (w 0x27cc57e8d130595 0x18bc5c6849500b2 0x236039807f0e86 0xb1a048c2e512ed) (w 0xa22050c28705be 0x7ec0f481e1051a 0x1ffc2708833153e 0x67405086030de2))))) (q (q (q (q (w 0x99a051c7430c5e 0x7a40f084e10c4e 0x48401a830101de 0x1c5430186f10ee2) (w 0x1d0c317819d0142 0x2d620b8718814b 0x1bc400d832506b2 0x8541b540b98c06)) (q (w 0x2a7c47e8997113e 0x1f1c09a84e10522 0x1c403c807f0172 0x180c37880a1014a) (w 0x6743a187150c5e 0x18a46b340b9800a 0xc0407781cb03d2 0x1c543b885770242))) (q (q (w 0x1bc40ce84ef0e86 0x349c3e540bb8c06 0x13bc27f80bb00fe 0x67405c830f0ffa) (w 0x1430186f10b06 0x2f616189768173 0x23f417381cb0ba5 0x2f405082370472)) (q (w 0x1dc418080ef0187 0x180c44984af0e46 0x1fcc3a187150c5e 0x1c340d240c58b66) (w 0x1fc3e28325082e 0x1fdc3fc80c500e2 0x7aa05cc0050172 0xc0409e8661087e)))) (q (q (q (w 0x1d0c38a84af0e46 0x1fc03c85b3033a 0x8a062c0a500e6 0xb9433080c7882e) (w 0x32406282ca8193 0x28c0528071011a 0x28e0ce87430c5e 0x1c403f808f0f95)) (q (w 0x1ff448d80bb06ba 0x1bc42c180a3061e 0x2443da408f8c06 0x2e404787f70ff2) (w 0x10447d408f800a 0x265c47f84fb0abe 0xf0435040418242 0xb0415487350bd6))) (q (q (w 0x6441940a38166 0x55428e80a3033e 0x1ccc3b686330ee2 0x10fc3a187150b56) (w 0x1cd2051c4af0e46 0x18a43c682a919be 0x1cc60681330582 0x2cc051807100f2)) (q (w 0x2bdc3c885ab087e 0xc343cb845d0f2a 0x1c8c38a808f0f1e 0x140f784af0e86) (w 0x1f3a059c06b004a 0x31607980b994b6 0x1d0c317819d059a 0x73465c40cb800a)))))))) (q (q (q (q (q (q (q (w 0x13bc691838906d2 0x2e2066c19d1236 0x138405d40cf88b2 0x31c0674035806a) (w 0x1bdc35780cd0b4e 0x32c1488ccd0c52 0x160c00d8359018a 0x18bc30186f10b9a)) (q (w 0x1e4038819d0e86 0x2ee002807300fe 0xdb4020c8fd0081 0xb2c16680af054e) (w 0x20cc1c4830310a6 0x1f1c3e684e10d32 0x1e403f80730176 0x17342c1819d006a))) (q (q (w 0x1d0c31786030de2 0x7bc3ef80c5800a 0x1ae01280b300d6 0x641c481cb0c75) (w 0x2ce4198581046e 0x3034065c41703ad 0x1ac3c540cf80e2 0x71c107825e80d7)) (q (w 0x3462bb8121067e 0x33bc0af81630061 0x160c06840318f6a 0x3241b68d2281a3) (w 0x160c482849509c2 0x367c05b81908193 0x8240c280c90176 0x1c403f8ccd0dee)))) (q (q (q (w 0xb34148828701a2 0x3cc0ad819d0596 0x180c37884d50f16 0x2de00287430c5e) (w 0x7bc05b82090061 0x96035815b004a 0x8d404b83791059 0xb441a4824d0696)) (q (w 0x281c424403183ba 0x1dca035c6031126 0x2de3ad87e902d6 0xd2c0be818302ee) (w 0x2c018806b0ff2 0x5b40ee8139024e 0x180c449802502a6 0x1ec2018c129000a))) (q (q (w 0x7cc0ee87e30072 0x1892018c031000a 0x1246ee4039809a 0x95c09f884d05c2) (w 0xc6018878a8093 0x66417582b70ec9 0x4643b0404d831e 0xb3407187e102fa)) (q (w 0x7740d182830696 0x180c3788013008e 0x67402687430c5e 0xa4403c80408027) (w 0x1fec08b80a5153e 0x4c4008803001e 0x1c5430186f1054a 0x4e3ef804d0e86))))) (q (q (q (q (w 0x15dc419802304fd 0x8e1a4824d033a 0x1f8401180b70ff1 0x25c0be818302ee) (w 0x4c1a583490126 0xe240f54013809a 0x1a6441981e90047 0x1bc6ee83d50512)) (q (w 0x1dc060884d05c2 0x17940cc8bc3006e 0x1bc444984af0d26 0xa22020c19d0c06) (w 0x13c282873103d6 0xe240f487430e2a 0x20cc30186f10d32 0x3040464047833a))) (q (q (w 0x11c40087b9014a 0xce0ce80e70066 0x84402380730071 0x21341708ddd00f6) (w 0x12bc349804f027e 0x1d0c38a86031126 0x1543dc4039833a 0xcc2e680391006)) (q (w 0x224c152819d0082 0x2f0a019c6030de2 0xb9402987f70332 0x1ed412b813f109a) (w 0x1a4c00980330fea 0x23fa009c4af0e12 0x8bc1ae83f51aba 0x1bc408c89c90d5a)))) (q (q (q (w 0x1e2a019c0710c06 0x9400280310026 0xc64ad86028027 0xe60218b8f036d) (w 0xa32020c0e91189 0x1dc40f081e9032a 0x180c4498031046e 0x20ec52a80b8808f)) (q (w 0x1d6c0c480d3199a 0xb8c17087730666 0x1ed447488110e7a 0x105c0ae835d193a) (w 0x11c038807f0f8a 0x1db436982a5000a 0x38c04d404f8ff2 0x1db431987711546))) (q (q (w 0x8b40208ccc80a7 0x1ed4581805300ab 0x23c027824d0692 0x18bc0098025054a) (w 0x7bc3f980050e86 0x1ae08881ec809f 0x1fdc4f98c9d0f69 0x1fc3e2841700d6)) (q (w 0x11e152804700e2 0x1fdc09182790899 0x1dc40aa80531a26 0x2bf4129824f00aa) (w 0x9341a487b51606 0x1fcc02785e5008e 0x18cc0098025054a 0x18bc25786930eda)))))) (q (q (q (q (q (w 0x11e00281ef0e86 0x327410888190f6d 0x1be406684e1036e 0x188c31486650d5e) (w 0x160c020807900fe 0x15dc01f85cd033a 0x1bc42578693078e 0x11c3a1862f0c06)) (q (w 0x4c0f7808f000a 0x2e3406587b6807f 0x1e40398d7d00e2 0x160c1528041006a) (w 0x1d0c31786030de2 0xfc1268349033a 0x4c012808f0b9a 0xd6002804703de))) (q (q (w 0x7f201bc06d006d 0x7b201fc3c703ba 0xd2401b824d1bde 0xd42f2803f049a) (w 0x4c0128047033a 0x65a01ac00503de 0x1dc40f481e10602 0x180c4498031046e)) (q (w 0x33a018c7430e2a 0xde3c886030de2 0x2cc3c2824f032d 0x160c15285cd0692) (w 0x2bdc051403f849a 0x147401f8795061a 0x1dc40aa80310602 0x18cc1528797006e)))) (q (q (q (w 0x1c5430188930eda 0x1e4422e878f0e86 0x14e40408832806f 0x6940ae839f06ba) (w 0x1c46068785082e 0x195c1528031193a 0x11743c786030dfe 0x6427940318f22)) (q (w 0xc0428e8627032e 0x1db4319877102aa 0x1d0c38a86030de2 0x8ac0fd84f2807f) (w 0x93c581803f045a 0xc412683490f0a 0x11743c880370bca 0x180c37880350f1e))) (q (q (w 0xa94002801303de 0xd2c0d64013804a 0xd6009815b0063 0x1d0c02e862f0059) (w 0x56c0f981dd0696 0xd4009878b09aa 0x2145b8402d800a 0x10dc16883fd0f6a)) (q (w 0x2dc41bf876e806f 0xd2c1fe87b502be 0x39a01fc01302b6 0x1a403282e111fa) (w 0x3cc65c804100f2 0x18bc30186f1054a 0x56c26a834b0e86 0x15dc1e3819d004a))))) (q (q (q (q (w 0xb4009878b007e 0xd2c0828005006a 0x11e009815b006a 0x32e419f80650f71) (w 0x1bc43c584d501e6 0x11c3a1862f0c06 0x56c1a5803f033a 0xd401680130f16)) (q (w 0x104313403f800a 0x7a4282818906ce 0x377434c81a11066 0x674015806300a2) (w 0x66416880371786 0x224c378862f007e 0xd401686030e86 0x4c21b84d50f16))) (q (q (w 0x4e0028025054a 0x35c16e82c31975 0x21345b58257004b 0x2d2015c7f50f6a) (w 0x6c1ac80c5064a 0x140ce86030de2 0x20cc28181ea8037 0x8c277402d8d32)) (q (w 0x180c378800f1236 0xb43f0400f833a 0x1bc400d800f033a 0x1c442987410c06) (w 0x1db4319815500e6 0x4c0f787df023e 0x8c419401b800a 0xd63e380238d32)))) (q (q (q (w 0x1bc43ef819d0036 0x1cc42987410c06 0x7bc3b6863302aa 0x6e0028013023e) (w 0xac20b886302b9 0x143e2875b0d1e 0x77403a875c8057 0x327402682970d1e)) (q (w 0x67407181990bca 0x1b40358094806f 0x6742f287b7082e 0x67430186f10046) (w 0xd60ce80348047 0x122016c19d0059 0x3c01687b700b2 0x67401b80350046))) (q (q (w 0x38c03880730056 0x1d0400881550602 0x1a4c08f86db10a6 0x1a04421866d095e) (w 0x1d0c38a86ef0cae 0x7bc009801b000a 0x9409f400f8f16 0x1eb43e48781109a)) (q (w 0x37407487cf1072 0x1e403888530db6 0x210c257869300fe 0x1f4a008c6570cda) (w 0x61c0c44013829e 0x1b6c211401b8dee 0x8e32b884310a6 0x1012012c22d0595))))))) (q (q (q (q (q (q (w 0x4e0028013004e 0x1f3a013c55b046d 0x10b45bb402b917e 0x1b4c384801b199a) (w 0x1db425782e105ba 0x6e0858db7027e 0x195c3a686810049 0x24440040259226)) (q (w 0x1c74394852504ae 0x83c01c402d8672 0x1d8a01ac2370472 0x11d43af403788ea) (w 0x9e071802704ae 0x1c243ab81730029 0x1ec43f184af0e66 0x2a8c3e78037004e))) (q (q (w 0x1dc4071876d0c66 0x3640f786570cda 0x60c0434015800a 0x345c6834b02ee) (w 0x1fc63e87cd141a 0x36400784e9002a 0x9f2006c1ef000a 0x1afc3198407008a)) (q (w 0xba43ee40158eda 0x1dc407780e9002a 0x563b6863302aa 0x1fec4008c590185) (w 0x1c8c34087e7002a 0x3a432b866d095e 0x2a8c3e7877101de 0x56002876d0c66)))) (q (q (q (w 0x17ac09d81730ed5 0x1f2c3d68753021e 0x543e68a0d1536 0x18cc3b8815501c6) (w 0xb425787330eda 0x364006882d000a 0x30a006c00503de 0x1a043dd87b70b66)) (q (w 0x195c33684af0e46 0x8e200ac0ef01d2 0x2443f2402791fa 0x28417388fc805b) (w 0x16cc05e85d30472 0xfdc27f87e10fca 0x1f9c016801504f6 0xfa425787230d02))) (q (q (w 0x3a432b866d000a 0x20b4273877101de 0x1406c800f001a 0xb1401a400d83de) (w 0x267426f84270b5e 0x3bc0aa87cf0026 0x1c5406e80e901e6 0x1d0c3b886330cda)) (q (w 0x14b4002876d0cae 0x139c009802a802b 0x943d84015802a 0x34002814f0772) (w 0x1ec2012c071001e 0x1f3c3f180050036 0x140088151004a 0x3c006801509d2))))) (q (q (q (q (w 0x54400384548023 0x139c00980710046 0x34008801503de 0x74c0ba4007801e) (w 0x31a008cb4f1512 0x3cc3b8802900e2 0x7bc27380110f9e 0x3c0068005000e)) (q (w 0x171c26340078f16 0x794200804b0a1a 0x95c06a884d027e 0x195c34e876d0dc2) (w 0x362ab84af0e12 0x1fc32b881b0a21 0x24a2008c257001f 0x4e0a38d3d13de))) (q (q (w 0x208200ac5c9000d 0x1ee43de87bb0b66 0x59425787230f6a 0x8e12c82d88037) (w 0x1ebc4fb84810ea1 0x5943b686330f5a 0xa600887c0804b 0xae42186530959)) (q (w 0x1c23680290049 0x12d2012c233000a 0x1c94005860b03be 0x5fc67189370f9a) (w 0xbcc3a9808503c6 0x1f2c3e38db7027e 0x1400380150022 0x46012823303de)))) (q (q (q (w 0x1d4a00dc0d90035 0x2f6c1798a0d010a 0x36dc39887c50f96 0x4425787090036) (w 0x7bc0028007004a 0x28c42e40118466 0x4600887e28037 0x2b8c31b846115c9)) (q (w 0x7bc27380d90a2a 0xc12012c011000e 0xc14186c90446 0x2cc0c9819f05b6) (w 0x1c5406e80a90a3a 0x1d0c28887410cda 0x1ecc3da89590cae 0x5943d68b8d0f6e))) (q (q (w 0x8a405940038b9a 0x2a4270851d013e 0x81a014c6570cda 0x1f543f9802d86c6) (w 0xd6054876d0d7e 0x147405981930039 0x1db43708012806f 0x4e3ff87eb0eba)) (q (w 0x4c01bc4e1006d 0x1d0428880a90b9a 0x19b40078253049e 0xd2009c07f0cae) (w 0x3f40c98ae51892 0x4c23a82d5003a 0x1d0437780dd0fbe 0x7bc2c187430a22)))))) (q (q (q (q (q (w 0x69c013401380fe 0x9e1298afd0cba 0x348c1c486a306d1 0x1e4116883317fe) (w 0x16e4509403589c2 0x2cc0c9819705b6 0x55406e80a90a3a 0x93c12980350ee2)) (q (w 0x19b43b6863309c2 0x1d0c38a86ef0cae 0x7437a8ca8806b 0xccc197836d0ca2) (w 0x1bbc2e6873d11d2 0x14740e440398e86 0x1db431985cd02aa 0xe9435986f4807f))) (q (q (w 0x265c47f8d230aba 0xfc039822b045a 0x1bbc01c8253006a 0x1f1c3e6874309c2) (w 0x160c00180130f8a 0x1f52001c1ef0b9a 0x2a43b686bf005a 0x1403f85110e82)) (q (w 0x2a43ef846d006e 0x195c28887410cda 0x160c0f7807f0b9a 0x36400187c1000a) (w 0x440038005004a 0x189c32e82d68007 0x4e1298b0315fa 0x16aa012c0d90fcd)))) (q (q (q (w 0x7046f682390a62 0x9c3398019002e 0x6dc11c403595fa 0x198c0008017006f) (w 0x93c0548afd0026 0xfe24b812a8073 0xd2020c0030fc9 0x1d0c38a876d0d7e)) (q (w 0xd603f86570cda 0x9457d85b30072 0x1a7433680a90082 0x195c2888741001e) (w 0x1403f84e9057a 0x242a007c015000e 0x1e409e80b1015e 0x1d0c38a88530ee2))) (q (q (w 0x8e4297810e804b 0x400b85ab007e 0x54405480270382 0x2c0c32187430e2a) (w 0x133a000cafd0ce6 0x55200bc0ab015a 0x5c5818001199a 0x1e409e4001804a)) (q (w 0x4020c067007f 0x210c57d8025002e 0x1f1c32b869d0cda 0x13a415e800503de) (w 0x1f2c49b81650f5a 0x36400787cd0006 0x1c9441f4045800e 0x34141b7855502f2))))) (q (q (q (q (w 0x102023c4250f9a 0x1ccc00b8047049a 0x1143e184af004a 0x1eb43e589370f9a) (w 0x59400280d9001e 0x3e0018011000e 0x16a020c1c51009 0x8a022c5b70b6a)) (q (w 0x7e41c0851101ba 0x1fc427280050082 0x632011c4e508e6 0x1d043b680f101d6) (w 0x91c3ed83630a22 0x1fc23987f90046 0x8e296800509ca 0x1c01184730f99))) (q (q (w 0x3c27280030022 0x238c12780288047 0x1d0428887fd0fee 0x2572014c65700fe) (w 0x7fc14188e3008a 0x1db4370824b0966 0x195c03f87430e2a 0xa43ee8741023e)) (q (w 0x106002858302b2 0x20cc04e83650115 0x94c28e809f0452 0x1ffc47184e1049e) (w 0x2a401480410ff2 0xaf403f85110e82 0x1c5432b869d0b06 0x16aa014c0050e86)))) (q (q (q (w 0x20cc14180190212 0x27c0ee822902d2 0x2a428e824f04a6 0x1dc40aa88e3023e) (w 0x1c543b686330cae 0x1d200cc4e10e86 0x2ffa020c22b045a 0x16ac03e85cf0102)) (q (w 0x2adc150828301fa 0x138400c804111d2 0x1f2c3e687c70332 0x1bbc38a80290f8a) (w 0x1c01186570e86 0x3c00280110b06 0xe200cc0150006 0x1a743fb88e315f6))) (q (q (w 0x2a401640238cda 0x10e42b0810e8053 0x704485842f06a2 0x2c0c57e86cb0ce6) (w 0x2bec471824f04a6 0x1afc15e80290d3a 0x1fc3a187150eda 0x14443a080a90cae)) (q (w 0x65c33180368053 0x19b4471824f15fa 0x8c01487e4805b 0xaf403f85110e82) (w 0x14b400286570b06 0x16ac27585d08047 0x10c33982390382 0x554471802d15fa))))))))) (q (q (q (q (q (q (w 0x1c8c336876d0c66 0x2bec3a18715095e 0x9400b86570d3a 0x9400b803f0053) (w 0x8c3e287cb1536 0x179400282bd0a5a 0x16ac10c811a8047 0x189c2dc832f0cee)) (q (w 0x93c059819f032e 0x1fdc18788e30a3a 0x1fc3a187150ffa 0x1d0405486570cda) (w 0xd4471402d8a22 0x2a432b807f0fe6 0x6a01ac5110e82 0x6e2d9802909c2))) (q (q (w 0xb42d98afb006a 0xa632b869d00fe 0x6c0128017007d 0xa43e287cb1536) (w 0x5400c85e50046 0xaf40028003001e 0xe0088583000e 0x204a007c4c10fc5)) (q (w 0x3fc13885e70e56 0xab4025833311a6 0x17346db813f04ae 0x1f8c00284af0e12) (w 0xaa008c4e90fce 0x105c03040198112 0x4428a801900e2 0xc32b81ef000a)))) (q (q (q (w 0x4600a80d9000e 0x1400e8b6d0375 0x6ec00e40198042 0x14015824d15d6) (w 0x10d400e40238cae 0x8c038841700c2 0x1406c80110032 0x7bc00380030042)) (q (w 0x131c1988a648023 0xbfc17881f707fe 0x1b8425787e50fba 0x1ec200cc2ad0eda) (w 0x3e0028165001e 0x310401280170279 0x7603c87d90fb6 0x1f843ee800d0031))) (q (q (w 0x1f8c12b813f1b6e 0x1ec406c801d00e2 0x1f4c0b284e9001e 0x86a006c00509ce) (w 0x78c13a82d310da 0x66002800b05f2 0x2e1422b80e50ec5 0x199c0bd876f02fe)) (q (w 0x1a7420a801900ae 0x34053835d06e2 0x743b686d300e2 0x273c00787b101b2) (w 0x139c3e981650cae 0x4f44014019800a 0xd7452a80191002 0x36400e800d014e))))) (q (q (q (q (w 0x3c03880790f62 0x139c3e9876d0da6 0xc0b2800503de 0x7a006c011000e) (w 0x95c019400f839e 0x1fac3f788d70982 0x1d6a00cc7e90fda 0xcd41798179023a)) (q (w 0x138401940218fee 0x2fa011c8050ffe 0x2c16a84430316 0x112a014c00505f2) (w 0x5e402f811d04e6 0xa40978009000a 0x840118b850ede 0x36dc09f825700e2))) (q (q (w 0x640ac869d0982 0x7bc32b8165117a 0x3400a87e3000a 0x3c00380030022) (w 0x19a004c0070006 0x3c409e81550026 0x1db4319802501d6 0x195c34e8afb0cda)) (q (w 0x1eec1ed87bc801b 0x1d8c0808abe801f 0x1cbc2d982f3051e 0x1f9425787230ba2) (w 0x59454484ff001e 0x1c8c0f784e701b2 0x4033400f895e 0x343ea87d1003a)))) (q (q (q (w 0x2bec336876d0c66 0x1f9c2d986570d3a 0x263c1b987628003 0x3843aa40138826) (w 0x5c0338373004e 0x3401287d5003a 0x40098afb0b66 0x19b400785c90fca)) (q (w 0x1432b84af0d3a 0x7bc06c84e9057a 0xc0048011000e 0x5941e287b28003) (w 0x5c16085aa801b 0x2bec2d9802500f2 0x235c3f487f10036 0xec00687e50702))) (q (q (w 0x195c34e82bd0016 0x2e14787430e2a 0x3640058b2b0265 0x24002828f039e) (w 0x1c00180110002 0xe043ee400b83de 0xe5a006c01f0fca 0x7c006841316e6)) (q (w 0x2400081ef0016 0x60088003000e 0xce4017400388c6 0x1d0c00182250002) (w 0x426a878b01e6 0x260b2877e800f 0x2005c03d0001 0xdfc0d7400d8e16)))))) (q (q (q (w 0xdfc04c400f8b66 0x12bc39187e5001e 0x2c00680d909aa 0x14001800902ca) (w 0x5ba001c001000e 0x1dfc0004007867a 0x2461d80008013 0xef412a80068013)) (q (w 0x3542ab8a3b1a1e 0x1f9c3f287e104ae 0x1ccc38487e30f62 0x20c00281ef095e) (w 0x4001800901ea 0x56c01880011876 0x2 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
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
  intro h15 h31 h45 h55 h57 h59 h61 h72 h79 h92 h94 h95 h97 h108 h109 h119 h123 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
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
  have good : Claims4 f s2500260 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4163,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1065,Z2028,(R u63 Z3235 63)⟩,⟨(R Z323 u8 8),Z1230,(R u108 Z2268 108),Z3579⟩,⟨Z548,(R (R Z1469 u31 31) u61 61),Z2652,Z3810⟩,⟨Z822,(R Z1795 u97 97),(R Z2805 u114 114),Z4032⟩⟩,⟨⟨(R u65 Z118 65),(R u82 Z1115 82),(R u72 Z2055 72),Z3319⟩,⟨(R u72 Z404 72),(R (R Z1286 u81 81) u121 121),Z2369,Z3632⟩,⟨(R u15 Z619 15),Z1503,Z2690,Z3854⟩,⟨Z937,Z1855,(R Z2911 u128 128),Z4056⟩⟩,⟨⟨(R u1 Z207 1),Z1167,(R u98 Z2148 98),Z3445⟩,⟨(R u65 Z447 65),Z1344,(R u127 Z2425 127),Z3690⟩,⟨(R Z718 u94 94),(R Z1628 u31 31),Z2736,Z3882⟩,⟨(R u18 Z971 18),(R u34 Z1922 34),Z3004,(R (R Z4104 u45 45) u109 109)⟩⟩,⟨⟨(R u72 Z276 72),Z1210,(R u108 Z2205 108),Z3505⟩,⟨(R u15 Z517 15),Z1399,(R u57 Z2499 57),Z3762⟩,⟨(R u15 Z781 15),Z1754,(R Z2776 u50 50),Z3938⟩,⟨Z1027,Z1988,(R u127 Z3165 127),(R (R Z4128 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1072 u81 81),Z2040,(R u63 Z3265 63)⟩,⟨(R u72 Z333 72),(R u57 Z1242 57),(R u108 Z2273 108),Z3591⟩,⟨(R Z560 u79 79),Z1490,Z2656,Z3826⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1802 34),Z2878,Z4039⟩⟩,⟨⟨(R u65 Z128 65),Z1130,(R u57 Z2067 57),Z3327⟩,⟨(R u1 Z417 1),(R u18 Z1293 18),Z2375,Z3641⟩,⟨(R u15 Z632 15),Z1509,(R Z2697 u114 114),Z3861⟩,⟨Z948,Z1881,(R (R (R u57 Z2933 57) u59 59) u61 61),Z4063⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1180 u95 95) u119 119),(R u98 Z2160 98),Z3463⟩,⟨Z455,(R (R Z1364 u31 31) u59 59),Z2459,Z3703⟩,⟨(R Z722 u94 94),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),Z2746,Z3886⟩,⟨(R u18 Z982 18),(R u98 Z1938 98),(R (R Z3015 u114 114) u121 121),Z4110⟩⟩,⟨⟨(R u72 Z288 72),(R u72 Z1214 72),(R u108 Z2253 108),Z3536⟩,⟨(R u15 Z524 15),Z1404,Z2594,Z3773⟩,⟨Z789,(R Z1768 u33 33),Z2782,Z3946⟩,⟨Z1039,(R Z2005 u119 119),(R Z3198 u61 61),Z4135⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1081 18),(R u72 Z2044 72),(R u63 Z3269 63)⟩,⟨(R Z352 u79 79),(R u57 Z1251 57),Z2342,Z3613⟩,⟨(R Z590 u44 44),(R (R Z1494 u94 94) u95 95),(R Z2671 u50 50),Z3833⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1828 98),(R Z2884 u55 55),Z4045⟩⟩,⟨⟨(R u72 Z172 72),(R Z1150 u31 31),Z2094,Z3335⟩,⟨(R u1 Z424 1),(R u18 Z1305 18),(R u63 Z2388 63),Z3661⟩,⟨(R (R Z666 u79 79) u109 109),Z1514,Z2719,Z3868⟩,⟨Z960,(R (R Z1903 u97 97) u109 109),Z2965,(R (R Z4069 u45 45) u109 109)⟩⟩,⟨⟨(R u65 Z231 65),Z1186,Z2185,Z3488⟩,⟨Z491,(R (R Z1388 u92 92) u95 95),Z2465,Z3719⟩,⟨(R u15 Z735 15),(R u34 Z1723 34),(R Z2750 u119 119),Z3925⟩,⟨(R u82 Z999 82),(R u98 Z1950 98),(R (R Z3092 u44 44) u59 59),Z4115⟩⟩,⟨⟨Z300,(R u72 Z1218 72),(R u108 Z2257 108),Z3547⟩,⟨(R u15 Z530 15),Z1412,(R (R Z2619 u55 55) u59 59),Z3789⟩,⟨(R u72 Z814 72),Z1778,Z2793,Z3952⟩,⟨(R Z1048 u17 17),(R Z2009 u119 119),Z3208,Z4140⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1103 82),Z2051,(R u63 Z3273 63)⟩,⟨(R u72 Z400 72),Z1264,Z2349,Z3617⟩,⟨(R u108 Z604 108),(R Z1498 u94 94),Z2680,Z3845⟩,⟨Z926,(R u98 Z1838 98),(R (R Z2906 u119 119) u128 128),Z4050⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1155 u31 31) u55 55),(R u34 Z2122 34),Z3385⟩,⟨(R u65 Z440 65),(R u82 Z1334 82),(R u63 (R u15 Z2401 15) 63),Z3670⟩,⟨Z671,Z1606,(R (R Z2726 u55 55) u61 61),Z3876⟩,⟨(R Z964 u81 81),(R u34 Z1910 34),(R u57 Z2972 57),Z4075⟩⟩,⟨⟨(R u65 Z238 65),Z1197,(R Z2196 u59 59),Z3495⟩,⟨(R Z507 u66 66),(R (R (R Z1392 u92 92) u95 95) u123 123),(R u108 Z2472 108),Z3747⟩,⟨(R (R u15 Z750 15) u31 31),(R u98 Z1739 98),Z2756,Z3931⟩,⟨(R u82 Z1012 82),(R Z1979 u55 55),(R u108 Z3111 108),Z4122⟩⟩,⟨⟨(R u15 Z317 15),(R u72 Z1225 72),(R u108 Z2262 108),Z3561⟩,⟨Z541,Z1452,(R (R Z2642 u119 119) u123 123),Z3800⟩,⟨(R u72 Z818 72),Z1790,(R Z2800 u114 114),Z3959⟩,⟨Z1057,Z2014,(R (R Z3225 u94 94) u128 128),Z4157⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4164,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1069,(R Z2033 u8 8),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨(R u72 Z329 72),Z1235,(R u108 Z2269 108),Z3582⟩,⟨Z554,(R (R Z1470 u31 31) u61 61),Z2653,Z3813⟩,⟨(R u72 Z823 72),(R Z1796 u97 97),Z2859,Z4034⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1121 82),(R u72 Z2056 72),Z3321⟩,⟨(R u72 Z405 72),(R (R Z1287 u81 81) u121 121),Z2370,Z3633⟩,⟨(R u15 Z620 15),Z1504,Z2691,Z3858⟩,⟨(R Z938 u17 17),Z1868,(R u57 Z2921 57),Z4059⟩⟩,⟨⟨(R u1 Z211 1),(R Z1176 u95 95),(R u108 (R u98 Z2154 98) 108),Z3447⟩,⟨(R u65 Z449 65),Z1349,(R (R Z2430 u79 79) u109 109),Z3692⟩,⟨Z719,(R Z1629 u31 31),Z2743,Z3883⟩,⟨(R u18 Z972 18),(R u98 Z1932 98),Z3007,Z4105⟩⟩,⟨⟨(R u72 Z277 72),(R u72 Z1211 72),(R Z2222 u123 123),Z3517⟩,⟨(R u15 Z518 15),Z1400,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3763⟩,⟨(R u15 Z783 15),Z1763,(R Z2778 u50 50),Z3939⟩,⟨Z1032,Z1991,(R (R Z3175 u109 109) u121 121),(R (R Z4129 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1074 u81 81),(R u72 Z2041 72),(R u63 Z3266 63)⟩,⟨(R u72 Z336 72),(R u57 Z1245 57),(R u108 Z2275 108),Z3595⟩,⟨(R Z564 u79 79),Z1491,Z2664,Z3828⟩,⟨(R u82 Z906 82),(R u34 Z1811 34),(R Z2880 u55 55),(R (R Z4040 u45 45) u109 109)⟩⟩,⟨⟨(R u65 Z129 65),Z1132,(R u57 Z2074 57),Z3328⟩,⟨(R u1 Z420 1),(R u18 Z1297 18),(R Z2376 u109 109),Z3642⟩,⟨(R Z643 u45 45),Z1510,(R Z2699 u114 114),Z3862⟩,⟨Z950,Z1882,(R (R (R u57 Z2934 57) u59 59) u61 61),Z4064⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1181 u95 95) u119 119),(R u98 Z2161 98),Z3464⟩,⟨Z486,(R (R Z1366 u31 31) u59 59),(R Z2460 u44 44),Z3704⟩,⟨(R Z723 u94 94),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R Z2747 u119 119),Z3918⟩,⟨(R u18 Z983 18),(R u98 Z1942 98),(R (R Z3016 u114 114) u121 121),Z4112⟩⟩,⟨⟨(R u72 Z289 72),Z1215,(R u108 Z2254 108),Z3540⟩,⟨(R u15 Z525 15),Z1406,Z2598,Z3774⟩,⟨Z790,(R Z1769 u33 33),Z2783,Z3949⟩,⟨Z1043,Z2006,(R Z3199 u61 61),Z4136⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1087 18),Z2045,(R u63 Z3270 63)⟩,⟨(R u72 Z387 72),(R u57 Z1254 57),Z2343,Z3614⟩,⟨(R u108 Z595 108),(R (R Z1495 u94 94) u95 95),(R Z2673 u50 50),Z3835⟩,⟨Z917,(R u98 Z1829 98),Z2898,Z4046⟩⟩,⟨⟨Z175,(R (R Z1151 u31 31) u55 55),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3337⟩,⟨(R u1 Z426 1),(R u18 Z1306 18),(R u63 Z2390 63),Z3663⟩,⟨(R (R Z667 u79 79) u109 109),Z1515,(R (R Z2721 u55 55) u61 61),Z3873⟩,⟨Z961,(R (R Z1904 u97 97) u109 109),(R u57 Z2966 57),Z4070⟩⟩,⟨⟨(R u65 Z232 65),Z1187,(R (R Z2191 u44 44) u59 59),Z3489⟩,⟨Z497,(R (R (R Z1389 u92 92) u95 95) u123 123),(R u108 Z2466 108),Z3722⟩,⟨(R (R u15 Z747 15) u31 31),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2752 u119 119),Z3928⟩,⟨(R u82 Z1000 82),Z1955,(R Z3093 u59 59),Z4118⟩⟩,⟨⟨(R u15 Z314 15),(R u72 Z1222 72),(R u108 Z2258 108),Z3553⟩,⟨(R u15 Z531 15),Z1413,(R (R Z2620 u55 55) u59 59),Z3793⟩,⟨Z815,Z1779,Z2794,Z3955⟩,⟨Z1051,(R Z2010 u119 119),Z3209,Z4153⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z1108 82),(R u72 Z2052 72),(R u63 Z3274 63)⟩,⟨(R u72 Z401 72),Z1267,(R Z2354 u45 45),Z3618⟩,⟨(R u108 Z606 108),(R Z1499 u95 95),Z2681,Z3847⟩,⟨Z934,(R u108 (R u98 Z1839 98) 108),(R (R Z2907 u119 119) u128 128),Z4053⟩⟩,⟨⟨Z194,Z1156,(R u34 Z2125 34),Z3424⟩,⟨(R u65 Z441 65),(R (R Z1337 u92 92) u94 94),(R u63 (R u15 Z2402 15) 63),Z3680⟩,⟨Z681,Z1617,Z2733,Z3879⟩,⟨(R Z966 u81 81),(R u34 Z1911 34),Z2977,Z4077⟩⟩,⟨⟨(R u65 Z239 65),Z1200,(R u108 Z2198 108),Z3496⟩,⟨(R Z509 u66 66),(R (R Z1393 u95 95) u123 123),(R u108 Z2474 108),Z3756⟩,⟨Z777,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2757,Z3934⟩,⟨(R Z1021 u92 92),(R Z1982 u55 55),(R (R (R Z3119 u92 92) u123 123) u128 128),Z4123⟩⟩,⟨⟨(R u15 Z318 15),Z1226,(R u108 Z2265 108),Z3572⟩,⟨Z542,Z1453,(R (R Z2645 u119 119) u123 123),Z3801⟩,⟨Z819,Z1791,(R Z2801 u114 114),Z3960⟩,⟨Z1058,Z2016,(R (R Z3226 u94 94) u128 128),Z4158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4167,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1070 u81 81),(R Z2034 u8 8),(R u127 Z3255 127)⟩,⟨(R u72 Z330 72),Z1236,(R u108 Z2270 108),Z3585⟩,⟨Z558,(R (R Z1471 u31 31) u61 61),Z2654,Z3817⟩,⟨(R Z826 u79 79),Z1799,Z2872,Z4035⟩⟩,⟨⟨(R u65 Z126 65),(R Z1126 u94 94),(R u72 Z2057 72),Z3323⟩,⟨Z406,Z1288,Z2371,Z3635⟩,⟨(R u15 Z621 15),Z1506,Z2693,Z3859⟩,⟨(R Z940 u17 17),(R (R Z1874 u33 33) u45 45),(R u57 Z2922 57),Z4060⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1177 u95 95) u119 119),(R u108 (R u98 Z2157 98) 108),Z3460⟩,⟨(R u65 Z450 65),Z1355,Z2435,Z3696⟩,⟨(R Z720 u94 94),(R Z1630 u31 31),Z2744,Z3884⟩,⟨(R u18 Z974 18),(R u98 Z1936 98),(R (R Z3012 u114 114) u121 121),Z4108⟩⟩,⟨⟨Z282,Z1212,(R u108 Z2250 108),Z3521⟩,⟨(R u15 Z519 15),Z1401,(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3764⟩,⟨(R u15 Z784 15),Z1765,(R Z2779 u50 50),Z3944⟩,⟨Z1037,Z1993,Z3177,(R (R Z4131 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨Z88,Z1076,Z2042,(R u63 Z3267 63)⟩,⟨Z342,Z1247,Z2329,Z3596⟩,⟨Z565,Z1492,Z2665,Z3829⟩,⟨(R u82 Z907 82),(R u98 Z1826 98),(R Z2881 u55 55),Z4041⟩⟩,⟨⟨(R u65 Z130 65),Z1135,(R u57 Z2080 57),Z3331⟩,⟨(R u1 Z421 1),(R u18 Z1299 18),(R Z2377 u109 109),Z3644⟩,⟨Z650,Z1512,Z2700,Z3864⟩,⟨Z951,Z1894,(R (R (R u57 Z2935 57) u59 59) u61 61),Z4067⟩⟩,⟨⟨(R u65 Z226 65),Z1182,(R u98 Z2163 98),Z3465⟩,⟨Z488,(R (R Z1367 u31 31) u59 59),(R u108 Z2462 108),Z3706⟩,⟨(R u15 Z725 15),(R (R (R Z1656 u94 94) u95 95) u128 128),(R Z2748 u119 119),Z3923⟩,⟨(R u18 Z985 18),(R u98 Z1943 98),Z3071,Z4113⟩⟩,⟨⟨Z293,(R u72 Z1216 72),(R u108 Z2255 108),Z3543⟩,⟨Z528,Z1407,(R (R Z2615 u55 55) u59 59),Z3784⟩,⟨Z793,(R Z1770 u33 33),Z2787,Z3950⟩,⟨(R Z1044 u17 17),(R Z2007 u119 119),(R Z3200 u61 61),Z4137⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1089 18),(R u72 Z2046 72),(R u63 Z3271 63)⟩,⟨(R u72 Z395 72),(R Z1256 u17 17),Z2344,Z3615⟩,⟨(R u108 Z598 108),(R (R Z1496 u94 94) u95 95),Z2678,Z3837⟩,⟨Z922,(R u108 (R u98 Z1836 98) 108),Z2901,Z4048⟩⟩,⟨⟨(R u72 Z184 72),(R (R Z1153 u31 31) u55 55),(R (R Z2112 u97 97) u109 109),Z3339⟩,⟨(R u65 Z434 65),(R u82 Z1322 82),(R u63 (R u15 Z2392 15) 63),Z3665⟩,⟨(R (R Z668 u79 79) u109 109),Z1516,(R (R Z2722 u55 55) u61 61),Z3874⟩,⟨Z962,Z1905,(R u57 Z2968 57),Z4073⟩⟩,⟨⟨(R u65 Z233 65),Z1189,(R (R Z2193 u44 44) u59 59),Z3491⟩,⟨Z498,(R (R (R Z1390 u92 92) u95 95) u123 123),(R u108 Z2468 108),Z3743⟩,⟨(R (R u15 Z748 15) u31 31),(R u98 Z1735 98),Z2753,Z3929⟩,⟨(R u82 Z1008 82),Z1958,(R (R Z3094 u44 44) u59 59),Z4119⟩⟩,⟨⟨(R u15 Z315 15),Z1223,(R u108 Z2259 108),Z3559⟩,⟨Z532,Z1418,Z2630,Z3794⟩,⟨Z816,Z1780,Z2795,Z3956⟩,⟨Z1052,Z2011,Z3211,Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1109 82),(R u72 Z2053 72),Z3317⟩,⟨(R u72 Z402 72),Z1273,Z2367,Z3619⟩,⟨(R Z612 u92 92),Z1501,Z2682,Z3848⟩,⟨Z935,(R u108 (R u98 Z1840 98) 108),(R (R Z2909 u119 119) u128 128),Z4054⟩⟩,⟨⟨(R u1 Z205 1),Z1158,(R u34 Z2134 34),Z3432⟩,⟨(R u65 Z443 65),Z1341,(R u127 Z2414 127),Z3684⟩,⟨Z701,Z1618,Z2734,Z3880⟩,⟨(R Z967 u81 81),(R u34 Z1916 34),(R Z2991 u50 50),Z4078⟩⟩,⟨⟨Z244,(R Z1205 u8 8),(R u108 Z2200 108),Z3498⟩,⟨Z512,Z1395,(R Z2485 u128 128),Z3758⟩,⟨(R u15 Z778 15),Z1746,Z2761,Z3935⟩,⟨Z1023,(R Z1983 u55 55),(R u127 Z3152 127),(R (R Z4124 u45 45) u109 109)⟩⟩,⟨⟨Z319,(R u72 Z1227 72),(R u108 Z2266 108),Z3575⟩,⟨Z546,Z1455,(R (R Z2646 u119 119) u123 123),Z3803⟩,⟨(R u72 Z820 72),Z1792,(R Z2802 u114 114),(R (R Z4024 u45 45) u109 109)⟩,⟨Z1063,Z2019,(R (R Z3227 u94 94) u128 128),Z4160⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1071 u81 81),Z2039,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128)⟩,⟨(R u72 Z332 72),(R u57 Z1239 57),(R u108 Z2271 108),Z3589⟩,⟨(R Z559 u79 79),(R (R Z1473 u31 31) u61 61),Z2655,Z3823⟩,⟨(R u18 Z890 18),(R u34 Z1800 34),Z2875,Z4038⟩⟩,⟨⟨(R u65 Z127 65),Z1129,Z2064,Z3325⟩,⟨(R u1 Z411 1),(R u18 Z1290 18),Z2374,Z3639⟩,⟨(R u15 Z630 15),Z1507,(R Z2696 u114 114),Z3860⟩,⟨(R Z941 u17 17),(R (R Z1877 u33 33) u45 45),(R u57 Z2932 57),Z4061⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1179 u95 95) u119 119),(R u108 (R u98 Z2158 98) 108),Z3462⟩,⟨(R u65 Z452 65),(R (R Z1363 u31 31) u59 59),(R Z2458 u44 44),Z3697⟩,⟨(R Z721 u94 94),(R Z1631 u31 31),Z2745,Z3885⟩,⟨(R u18 Z981 18),(R u98 Z1937 98),(R (R Z3013 u114 114) u121 121),Z4109⟩⟩,⟨⟨(R u72 Z287 72),Z1213,(R u108 Z2252 108),Z3524⟩,⟨Z522,Z1403,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z3765⟩,⟨(R u15 Z787 15),Z1766,Z2781,Z3945⟩,⟨Z1038,Z1999,Z3197,(R (R Z4132 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u18 Z1077 18),Z2043,(R u63 Z3268 63)⟩,⟨Z345,(R u57 Z1248 57),Z2341,Z3602⟩,⟨(R Z588 u44 44),Z1493,(R Z2670 u50 50),Z3830⟩,⟨(R u82 Z910 82),(R u108 (R u98 Z1827 98) 108),(R Z2883 u55 55),Z4044⟩⟩,⟨⟨Z139,Z1141,(R (R Z2086 u33 33) u45 45),Z3333⟩,⟨(R u1 Z423 1),(R u18 Z1303 18),Z2382,Z3651⟩,⟨Z652,Z1513,Z2707,Z3866⟩,⟨Z952,(R (R Z1900 u97 97) u109 109),(R (R (R u57 Z2938 57) u59 59) u61 61),Z4068⟩⟩,⟨⟨(R u65 Z227 65),Z1184,Z2170,Z3467⟩,⟨Z489,Z1381,Z2463,Z3716⟩,⟨(R u15 Z726 15),(R (R (R Z1657 u92 92) u95 95) u128 128),(R Z2749 u119 119),Z3924⟩,⟨(R u82 Z997 82),(R u98 Z1948 98),Z3086,(R (R Z4114 u45 45) u109 109)⟩⟩,⟨⟨(R Z298 u66 66),Z1217,(R u108 Z2256 108),Z3546⟩,⟨(R u15 Z529 15),Z1411,(R (R Z2616 u55 55) u59 59),Z3787⟩,⟨Z796,Z1777,Z2788,(R (R Z3951 u45 45) u109 109)⟩,⟨(R Z1046 u17 17),(R Z2008 u119 119),(R Z3201 u61 61),Z4139⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1094 18),(R u72 Z2047 72),(R u63 Z3272 63)⟩,⟨(R u72 Z399 72),Z1262,Z2345,Z3616⟩,⟨(R u108 Z600 108),(R (R Z1497 u94 94) u95 95),Z2679,Z3842⟩,⟨Z924,(R u98 Z1837 98),Z2904,Z4049⟩⟩,⟨⟨(R u72 Z185 72),(R (R Z1154 u31 31) u55 55),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3341⟩,⟨(R u65 Z437 65),(R u82 Z1323 82),(R u63 Z2399 63),Z3668⟩,⟨(R (R Z670 u79 79) u109 109),Z1525,(R (R Z2724 u55 55) u61 61),Z3875⟩,⟨Z963,(R u34 Z1906 34),(R u57 Z2969 57),Z4074⟩⟩,⟨⟨(R u65 Z237 65),Z1191,(R (R Z2195 u44 44) u59 59),Z3493⟩,⟨Z501,(R (R Z1391 u92 92) u123 123),Z2470,Z3745⟩,⟨(R (R u15 Z749 15) u31 31),(R u98 Z1736 98),Z2755,(R (R Z3930 u45 45) u109 109)⟩,⟨(R u82 Z1009 82),Z1971,(R (R Z3096 u44 44) u59 59),Z4120⟩⟩,⟨⟨Z316,(R u72 Z1224 72),(R u108 Z2261 108),Z3560⟩,⟨Z536,Z1447,(R (R Z2641 u119 119) u123 123),Z3799⟩,⟨(R u72 Z817 72),Z1789,Z2799,Z3957⟩,⟨Z1053,Z2013,(R Z3224 u128 128),Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1114 82),Z2054,Z3318⟩,⟨(R u72 Z403 72),(R (R Z1285 u81 81) u121 121),Z2368,Z3620⟩,⟨Z618,Z1502,Z2683,Z3849⟩,⟨Z936,Z1852,(R (R Z2910 u119 119) u128 128),(R (R Z4055 u45 45) u109 109)⟩⟩,⟨⟨(R u1 Z206 1),Z1161,(R u108 (R u98 Z2145 98) 108),Z3437⟩,⟨(R u65 Z446 65),Z1343,(R u127 Z2416 127),Z3686⟩,⟨Z702,Z1623,Z2735,Z3881⟩,⟨Z970,(R u34 Z1917 34),Z3003,Z4103⟩⟩,⟨⟨(R u72 Z275 72),(R Z1208 u8 8),(R u108 Z2203 108),Z3500⟩,⟨(R u15 Z513 15),Z1398,Z2488,Z3760⟩,⟨(R u15 Z780 15),Z1751,Z2762,Z3936⟩,⟨Z1025,(R Z1984 u55 55),(R u127 Z3154 127),(R (R Z4127 u45 45) u109 109)⟩⟩,⟨⟨(R u15 Z320 15),(R u72 Z1228 72),(R u108 Z2267 108),Z3578⟩,⟨Z547,Z1464,Z2647,Z3806⟩,⟨(R u72 Z821 72),(R Z1794 u97 97),(R Z2804 u114 114),Z4030⟩,⟨Z1064,Z2025,(R (R Z3229 u94 94) u128 128),Z4161⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
