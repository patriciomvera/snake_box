import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s2512262 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 1876035) (lf 548875) (lf 548875)) (lf 1360112928808026126) (lf 14295916693) (lf 3416479)) (node (lf 13892706439) (lf 100617327796375) (lf 139103053717661) (lf 3162443)) (node (lf 121508719730837) (lf 4094107681) (lf 1630362445917470794) (lf 3539321)) (node (lf 127005875298439) (lf 13893197963) (lf 8389566549) (lf 12215148598))) (node (node (node (lf 11208351879) (lf 14362124374) (lf 11208351879) (lf 11208351879)) (lf 91882494582086001678942224) (lf 119311441649815) (lf 3227941)) (node (lf 10134659219) (lf 3825541145) (lf 7181492323) (lf 3342685)) (node (lf 2214830097) (lf 1876169) (lf 110016382146554406048989228) (lf 95667175669776)) (node (lf 12416589993) (lf 8707854109071898132620) (lf 13872528070710125068344) (lf 15704342563))) (node (node (node (lf 5033385995) (lf 15704342629) (lf 5033385995) (lf 5033385995)) (lf 102816619602099) (lf 66526963769417) (lf 3309875)) (node (lf 10256777027746147745798) (lf 1414162721943142426) (lf 56631493189671) (lf 3342697)) (node (lf 811043) (lf 127008023060679) (lf 1925327) (lf 95667712540696)) (node (lf 90068884478223274941366282) (lf 53331750412361) (lf 14020102025498824900700) (lf 126455514972206))) (node (node (node (lf 1171471) (lf 138554572243056) (lf 1171471) (lf 1171471)) (lf 12685090997) (lf 14765670602) (lf 3408193)) (node (lf 118209782145159) (lf 68723570860061) (lf 108807456308923179341512744) (lf 3506545)) (node (lf 1368103) (lf 15638012103) (lf 16175177905) (lf 100066027552796)) (node (lf 11879686315) (lf 5704933395) (lf 8658067569) (lf 138550679928886)))) (node (node (node (node (lf 1335431) (lf 16643981379) (lf 1335431) (lf 1335431)) (lf 792729753094504590) (lf 14832803989) (lf 3383707)) (node (lf 82209907429036952849072140) (lf 101167352037526) (lf 6510338127) (lf 3457359)) (node (lf 990895282853224588) (lf 1441222253529727008) (lf 15906726059) (lf 3391869)) (node (lf 8486322024707295297670) (lf 5436448843) (lf 112434676557187076642734132) (lf 1335363))) (node (node (node (lf 13356032135) (lf 131955757547606) (lf 13356032135) (lf 13356032135)) (lf 797232803100295312) (lf 118761685926038) (lf 3162407)) (node (lf 14161207443) (lf 136901614297269) (lf 1876069) (lf 3490145)) (node (lf 53328528744465) (lf 125358554317000) (lf 132507057873101) (lf 113259361976336)) (node (lf 15637881001) (lf 12322848423588720623686) (lf 136905641107641) (lf 16643981347))) (node (node (node (lf 13624254603) (lf 16643981413) (lf 13624254603) (lf 13624254603)) (lf 837769598330101922) (lf 136903762043093) (lf 3473719)) (node (lf 10268893319) (lf 12617998514) (lf 1612345298024710182) (lf 3457387)) (node (lf 1859747) (lf 127008023044231) (lf 1695919) (lf 113259898847256)) (node (lf 129205167038635) (lf 62127843434513) (lf 139104664527069) (lf 138550143057966))) (node (node (lf 43433863536647) (lf 16443154581) (lf 1810525) (lf 3522881)) (node (lf 101715631349911) (lf 8389107741) (lf 136904835915977) (lf 3424627)) (node (lf 30239724199943) (lf 14564270217) (lf 1085497268139327664) (lf 117658213859356)) (node (lf 12685025453) (lf 14295916691) (lf 8658034785) (lf 12483035194)))) (node (node (node (node (lf 89070240874630) (lf 13825253454) (lf 89070240874630) (lf 89070240874630)) (lf 3288719377) (lf 48934106587159) (lf 3522833)) (node (lf 7674638247921714299016) (lf 3825655849) (lf 53332555735073) (lf 3277139)) (node (lf 10738647182) (lf 614467) (lf 1941613) (lf 3408255)) (node (lf 7046766631) (lf 7315529805) (lf 1135041811574325428) (lf 14362632278))) (node (node (node (lf 110512261243017) (lf 1876064) (lf 110512261243017) (lf 110512261243017)) (lf 3691421747) (lf 53332287348821) (lf 3309867)) (node (lf 99516339658901) (lf 136901614182553) (lf 958565) (lf 3309923)) (node (lf 10805813393) (lf 56630687899719) (lf 132507057627309) (lf 126453501706256)) (node (lf 32438747504683) (lf 114912858300559) (lf 136905573990584) (lf 100067235512366))) (node (node (node (lf 909820592747806859) (lf 128658296356966) (lf 909820592747806859) (lf 909820592747806859)) (lf 4094074931) (lf 136903762043033) (lf 3359035)) (node (lf 118207768879239) (lf 4094124085) (lf 1908841) (lf 3309933)) (node (lf 1482915) (lf 5436416071) (lf 62129722695729) (lf 15369175064)) (node (lf 8633859947400709554314) (lf 62128917192721) (lf 139104597409980) (lf 117659958689846))) (node (node (lf 113809185431691) (lf 30239992635415) (lf 53332555702301) (lf 3227973)) (node (lf 7969822186296669536392) (lf 103916399599773) (lf 136905372803241) (lf 3277173)) (node (lf 88858040197222780681601030) (lf 58829174317131) (lf 203417436569682) (lf 126454307012636)) (node (lf 8707709976289488486540) (lf 6241820755) (lf 1056865) (lf 128655343566906)))) (node (node (node (node (lf 2617434119) (lf 131955220676686) (lf 2617434119) (lf 2617434119)) (lf 7583703085) (lf 12617996333166656897046) (lf 3277083)) (node (lf 5570224147) (lf 66524279136297) (lf 106390194929471084095471648) (lf 3424599)) (node (lf 1228942) (lf 630857) (lf 68726792478765) (lf 3539327)) (node (lf 11879653543) (lf 15906480331) (lf 66528305946681) (lf 1335397))) (node (node (node (lf 1812062219) (lf 16643981408) (lf 1812062219) (lf 1812062219)) (lf 3959873587) (lf 66526426882121) (lf 3457327)) (node (lf 1237015) (lf 33539064487979) (lf 2007269) (lf 3424615)) (node (lf 1335331) (lf 56630687883271) (lf 1974503) (lf 138548129792016)) (node (lf 58827831894059) (lf 936862535504150670) (lf 2072701) (lf 117659421818926))) (node (node (node (lf 95118293049483) (lf 131957099724906) (lf 95118293049483) (lf 95118293049483)) (lf 12416622771) (lf 977398781112287384) (lf 3522875)) (node (lf 118209782145171) (lf 33539064504349) (lf 66527500755017) (lf 3408241)) (node (lf 1482925) (lf 7047094345) (lf 13577380161132188991536) (lf 136349643374616)) (node (lf 7315234859) (lf 132505178546321) (lf 1139544861982818492) (lf 126456051843126))) (node (node (lf 13892722831) (lf 1396146124410372118) (lf 14832803997) (lf 3162439)) (node (lf 1270030489893355530) (lf 139100905906333) (lf 1925227) (lf 3375481)) (node (lf 100616656707719) (lf 13893214411) (lf 2007157) (lf 138548935098396)) (node (lf 25841409253391) (lf 7852499029) (lf 3260675) (lf 13825065027))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15435874371) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 96218744414351) (lf 14832836821) (lf 3449251)) (node (lf 13892968591) (lf 828762948696850582) (lf 139103053652125) (lf 3244363)) (node (lf 846764701413179532) (lf 4094042145) (lf 1630362445917470762) (lf 3187075)) (node (lf 6715398561535624495238) (lf 15772246155) (lf 8389566517) (lf 12482723875))) (node (node (node (lf 13355835527) (lf 15369683030) (lf 13355835527) (lf 13355835527)) (lf 97318524493969) (lf 118211661586583) (lf 3260709)) (node (lf 12013707411) (lf 8120639529) (lf 106993846205060452603936802) (lf 3318163)) (node (lf 53328528777233) (lf 1745101) (lf 110016824868412175078228012) (lf 100065222246416)) (node (lf 11879653513) (lf 1695823) (lf 13872528070709319761976) (lf 15704809578))) (node (node (node (lf 5033517067) (lf 15705350250) (lf 5033517067) (lf 5033517067)) (lf 100617462112403) (lf 53332287234073) (lf 3359031)) (node (lf 10268893331) (lf 103916399648939) (lf 1612345848116297798) (lf 3359083)) (node (lf 1368227) (lf 118210990497927) (lf 1925295) (lf 100065759117336)) (node (lf 90068884532266470469812234) (lf 62127843434569) (lf 14020102025498824900668) (lf 128654538260526))) (node (node (node (lf 43431850270727) (lf 138555109113976) (lf 43431850270727) (lf 43431850270727)) (lf 16443187381) (lf 1802450) (lf 3440961)) (node (lf 7896026202252887867526) (lf 4094074909) (lf 108807751456828358694338600) (lf 3539313)) (node (lf 30239724216359) (lf 14564335817) (lf 16175145169) (lf 102265050841116)) (node (lf 12684992683) (lf 5839151123) (lf 8658067553) (lf 12482797626)))) (node (node (node (node (lf 1204363) (lf 16912449603) (lf 1204363) (lf 1204363)) (lf 1450033) (lf 16443416725) (lf 3211535)) (node (lf 82209907429036952849072136) (lf 100617260679318) (lf 6376054863) (lf 3490127)) (node (lf 990895282651824268) (lf 1441222253529661472) (lf 130307900137643) (lf 3416479)) (node (lf 1384489) (lf 6241755211) (lf 139104933028053) (lf 13825064995))) (node (node (node (lf 7305658333200028598407) (lf 136353804124246) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1080961229026328744) (lf 118761685827734) (lf 3162411)) (node (lf 14161436819) (lf 101717107875993) (lf 827491) (lf 3514795)) (node (lf 6509830169) (lf 1630279) (lf 139104127639757) (lf 117657408552976)) (node (lf 15637749897) (lf 12322848423588720623630) (lf 136904835801273) (lf 16644333688))) (node (node (node (lf 11476787339) (lf 16644874360) (lf 11476787339) (lf 11476787339)) (lf 819754100241744018) (lf 119311441764505) (lf 3522871)) (node (lf 12282175639) (lf 12617998506) (lf 15638257831) (lf 3539307)) (node (lf 10773348927599370633250) (lf 963883583378350214) (lf 1080992568866095278) (lf 117657945423896)) (node (lf 102816082649227) (lf 62128917192781) (lf 139104664395965) (lf 102266795671606))) (node (node (lf 9961593089371192508422) (lf 1499191) (lf 68725987057749) (lf 3547567)) (node (lf 119309428072601) (lf 95509714816837451367415836) (lf 136904835915945) (lf 3473779)) (node (lf 56628540203047) (lf 15638012041) (lf 7852548179) (lf 10469769244)) (node (lf 12684992653) (lf 14430134419) (lf 1056889) (lf 12483076154)))) (node (node (node (node (lf 1543626759) (lf 15369617486) (lf 1543626759) (lf 1543626759)) (lf 7583703087) (lf 48934106488855) (lf 3162391)) (node (lf 1204243) (lf 3825655833) (lf 53332287299617) (lf 3293523)) (node (lf 1310870) (lf 680003) (lf 68727060930667) (lf 3441023)) (node (lf 3825606697) (lf 7315628109) (lf 2039929) (lf 786467))) (node (node (node (lf 900812294115631238) (lf 15435874400) (lf 900812294115631238) (lf 900812294115631238)) (lf 3959857203) (lf 53332287348809) (lf 3359023)) (node (lf 954862087250813074) (lf 833265998702641304) (lf 1876195) (lf 3342691)) (node (lf 10805780625) (lf 56630687948871) (lf 8855504637150434525356) (lf 128652524994576)) (node (lf 58827026571307) (lf 13893198023) (lf 1121530463204868280) (lf 102266258800686))) (node (node (node (lf 1155085) (lf 131956831289446) (lf 1155085) (lf 1155085)) (lf 7852171315) (lf 136903762026649) (lf 3391803)) (node (lf 118209782161559) (lf 4094124077) (lf 66528037642343) (lf 3342701)) (node (lf 1417385) (lf 5973286983) (lf 62129722499121) (lf 126454038577176)) (node (lf 1417261) (lf 114912858316945) (lf 139104597278908) (lf 12214599734))) (node (node (lf 9731956871) (lf 1396146674501828646) (lf 68725987057693) (lf 3260741)) (node (lf 7969822190145161560200) (lf 139100906021037) (lf 136904835670185) (lf 3309941)) (node (lf 88859811084653856798556166) (lf 58829174300683) (lf 203417436569650) (lf 128653330300956)) (node (lf 1433647) (lf 7852433491) (lf 3162371) (lf 131953878499386)))) (node (node (node (node (lf 4764917767) (lf 136353267253326) (lf 4764917767) (lf 4764917767)) (lf 3288670225) (lf 12617996333166656798742) (lf 3293467)) (node (lf 3422773267) (lf 66524279136281) (lf 106390194929471083827036192) (lf 3490135)) (node (lf 1318945) (lf 11953940565911115726914) (lf 59930564993069) (lf 83572547584016)) (node (lf 12416524455) (lf 14832771277) (lf 66527500640313) (lf 1876131))) (node (node (node (lf 2885804043) (lf 16912449632) (lf 2885804043) (lf 2885804043)) (lf 3691405331) (lf 66526426882073) (lf 3506479)) (node (lf 47832447000599) (lf 1414163272303001642) (lf 1892455) (lf 3457383)) (node (lf 319523) (lf 98530627489893313900199942) (lf 1974479) (lf 85772107743256)) (node (lf 58827026554891) (lf 1712209) (lf 68727329366109) (lf 11677728814))) (node (node (node (lf 112710479126669) (lf 136355146301546) (lf 112710479126669) (lf 112710479126669)) (lf 12685058227) (lf 1117012018828214424) (lf 3277117)) (node (lf 12282159239) (lf 68723570860085) (lf 66527500754985) (lf 3441009)) (node (lf 1876141) (lf 7047159881) (lf 13577380161132188794928) (lf 138548666662936)) (node (lf 4094042157) (lf 941365585509941392) (lf 1056863) (lf 128655075131446))) (node (node (lf 11745222795) (lf 101717107957927) (lf 16980353229) (lf 3211591)) (node (lf 1286173) (lf 851282596235411612) (lf 59930565173291) (lf 3408249)) (node (lf 127005875314855) (lf 15772262603) (lf 8389599349) (lf 11677319203)) (node (lf 1360113478899417126) (lf 14564368595) (lf 3293443) (lf 14362001475))))) (node (node (node (node (node (lf 1138823) (lf 15704342595) (lf 1138823) (lf 1138823)) (lf 11745452175) (lf 16443449557) (lf 3482023)) (node (lf 7600842263877932630150) (lf 101167352135846) (lf 1135028616360984732) (lf 3342667)) (node (lf 990879889489035404) (lf 3825606689) (lf 1630362445917274154) (lf 3219847)) (node (lf 8486285992611741450374) (lf 1053955576194228362) (lf 68727597867093) (lf 12483584058))) (node (node (node (lf 11208417415) (lf 126458199326806) (lf 11208417415) (lf 11208417415)) (lf 132503030833297) (lf 118761685926086) (lf 3309861)) (node (lf 14161191059) (lf 8120639513) (lf 126459139874978) (lf 3375457)) (node (lf 6509830173) (lf 1876173) (lf 110016824881924623227781164) (lf 102264245534736)) (node (lf 15637815465) (lf 44535523139655) (lf 136905641238745) (lf 16107044899))) (node (node (node (lf 9597722763) (lf 16107044965) (lf 9597722763) (lf 9597722763)) (lf 102816485367955) (lf 66526963769369) (lf 3408183)) (node (lf 100615582834835) (lf 103366643826858) (lf 1612345848116297766) (lf 3391851)) (node (lf 1400995) (lf 127008023109831) (lf 1892559) (lf 102264782405656)) (node (lf 102816082665643) (lf 62128917192783) (lf 14020102025498824769596) (lf 131953073193006))) (node (node (lf 43433863553039) (lf 12685058197) (lf 1802442) (lf 3473729)) (node (lf 1253401) (lf 8389107765) (lf 108807751488355205353373736) (lf 3359091)) (node (lf 56628003282983) (lf 15638077641) (lf 16175145137) (lf 10469531676)) (node (lf 11611234445) (lf 12470386349580669698066) (lf 1056893) (lf 113262180548666)))) (node (node (node (node (lf 1335435) (lf 117661569302606) (lf 1335435) (lf 1335435)) (lf 3288719405) (lf 1761367) (lf 3293455)) (node (lf 88520417992841) (lf 1515577) (lf 53332555800657) (lf 3539279)) (node (lf 10805764239) (lf 1441222253261226016) (lf 15772246187) (lf 3359103)) (node (lf 3288670247) (lf 7315497035) (lf 139104933028021) (lf 13825761358))) (node (node (node (lf 1122313) (lf 138552827412566) (lf 1122313) (lf 1122313)) (lf 1466419) (lf 118211594469526) (lf 3195179)) (node (lf 945853788350218387) (lf 136901614297257) (lf 860261) (lf 3539297)) (node (lf 6509830161) (lf 47834058006599) (lf 139104396091597) (lf 9664462864)) (node (lf 8560118009301034123400) (lf 12322848423588720590862) (lf 136905574121688) (lf 16912449571))) (node (node (node (lf 13624270987) (lf 16912449637) (lf 13624270987) (lf 13624270987)) (lf 837768498751226002) (lf 136903762043081) (lf 3211577)) (node (lf 14429659287) (lf 12550815914) (lf 15503777959) (lf 3178861)) (node (lf 1384611) (lf 1035941177416278150) (lf 1974385) (lf 10201333784)) (node (lf 129205167055019) (lf 62128917192777) (lf 139104127525053) (lf 12214362166))) (node (node (lf 9731956875) (lf 31339772796967) (lf 53332555767837) (lf 3178821)) (node (lf 6789122479188201341064) (lf 103916399665309) (lf 128108608430249) (lf 3506547)) (node (lf 56628003266567) (lf 8560262142083443769480) (lf 7852548147) (lf 10469810204)) (node (lf 15906349229) (lf 117661972979858) (lf 8657969249) (lf 15369453626)))) (node (node (node (node (lf 2617368583) (lf 126457662455886) (lf 2617368583) (lf 2617368583)) (lf 62125695688721) (lf 47834326425623) (lf 3293463)) (node (lf 1812127763) (lf 8120639543) (lf 106390194929471084095537232) (lf 3342675)) (node (lf 1310862) (lf 811075) (lf 62129722712141) (lf 3473791)) (node (lf 7046832169) (lf 14027432139) (lf 66528306077785) (lf 1335392))) (node (node (node (lf 900812294652502150) (lf 15704342624) (lf 900812294652502150) (lf 900812294652502150)) (lf 3557187603) (lf 66526963769431) (lf 3408175)) (node (lf 954862087519248530) (lf 1116994424494424216) (lf 1908965) (lf 3359079)) (node (lf 88521223381137) (lf 47834057990151) (lf 9298226494919463764140) (lf 131951059927056)) (node (lf 58827831877675) (lf 113813078204559) (lf 136904768684216) (lf 11677491246))) (node (node (node (lf 86321394720907) (lf 136354877866086) (lf 86321394720907) (lf 86321394720907)) (lf 4094107701) (lf 136903761928345) (lf 3440955)) (node (lf 12282159251) (lf 4094124061) (lf 62129454243913) (lf 3285391)) (node (lf 1482921) (lf 7047028807) (lf 62129454063665) (lf 128653061865496)) (node (lf 3288703019) (lf 114912858284177) (lf 139104060407996) (lf 12214640694))) (node (node (lf 113809185431687) (lf 1396146674501828630) (lf 12839492372788570325020) (lf 3293509)) (node (lf 32437539397651) (lf 139100906021021) (lf 8855486620552901755048) (lf 3342709)) (node (lf 88859811120682653817520134) (lf 12175202411205714526218) (lf 203417436438578) (lf 131951865233436)) (node (lf 26941189349415) (lf 6241853525) (lf 3187075) (lf 136351925076026)))) (node (node (node (node (lf 4765048839) (lf 138552290541646) (lf 4765048839) (lf 4765048839)) (lf 7583703081) (lf 12617996332616565440534) (lf 3178789)) (node (lf 5570256915) (lf 3825639449) (lf 106390194929469984315408416) (lf 3211609)) (node (lf 2214830105) (lf 1679561) (lf 68727060930637) (lf 85771570872336)) (node (lf 11342766217) (lf 15906611405) (lf 13872528070710125199448) (lf 15435874339))) (node (node (node (lf 5033287691) (lf 15435874405) (lf 5033287691) (lf 5033287691)) (lf 3959840787) (lf 66526963769429) (lf 3522863)) (node (lf 47832446984211) (lf 1414163272303001626) (lf 57731273482311) (lf 3211625)) (node (lf 352291) (lf 98531217821732469624815622) (lf 1974447) (lf 10200834072)) (node (lf 58827831861259) (lf 53331750412365) (lf 68727329366077) (lf 11677769774))) (node (node (node (lf 918828891648401546) (lf 138554169589866) (lf 918828891648401546) (lf 918828891648401546)) (lf 12148170901) (lf 14832787659) (lf 3350935)) (node (lf 14429642887) (lf 33539064438813) (lf 66528037642313) (lf 3457393)) (node (lf 1876149) (lf 14027399367) (lf 13577380161131920359472) (lf 10940022812)) (node (lf 7315267629) (lf 1728595) (lf 25636634718) (lf 131953610063926))) (node (node (lf 13892706443) (lf 101717107957911) (lf 14832738461) (lf 3293511)) (node (lf 51131384569869) (lf 1135011022027194524) (lf 59930564976683) (lf 3424633)) (node (lf 100617059360903) (lf 13758980235) (lf 8121131093) (lf 11678277678)) (node (lf 1360113478899417102) (lf 14832804051) (lf 3326211) (lf 786499))))) (node (node (node (node (node (lf 1204359) (lf 16107044931) (lf 1204359) (lf 1204359)) (lf 11745419407) (lf 16443482325) (lf 3547567)) (node (lf 1187857) (lf 101167352135830) (lf 6510338135) (lf 3359055)) (node (lf 990895282853224596) (lf 1441222253529727024) (lf 1630361895557480490) (lf 3375485)) (node (lf 8486322021408760414342) (lf 1679437) (lf 68727597867061) (lf 548899))) (node (node (node (lf 13355901063) (lf 128657222615126) (lf 13355901063) (lf 13355901063)) (lf 132503030800529) (lf 972895731106496662) (lf 3326245)) (node (lf 12013723795) (lf 94300641405253634983526424) (lf 128658163130530) (lf 3440993)) (node (lf 2214797329) (lf 1876181) (lf 139104396091627) (lf 9664225296)) (node (lf 12416524425) (lf 43435743043599) (lf 136905641238713) (lf 16107462768))) (node (node (node (lf 11476770955) (lf 16108003440) (lf 11476770955) (lf 11476770955)) (lf 102816619585683) (lf 103972048106303450790821912) (lf 3424567)) (node (lf 118207768879251) (lf 103366643826858) (lf 1612345848116068390) (lf 3441003)) (node (lf 1466531) (lf 118211393151111) (lf 1892527) (lf 10201096216)) (node (lf 102815948431499) (lf 53331750412305) (lf 14020102025498287898684) (lf 136351119769646))) (node (node (lf 43433863536651) (lf 16443220149) (lf 1720522) (lf 3506497)) (node (lf 119307280507029) (lf 8389107757) (lf 136905372803303) (lf 3391859)) (node (lf 56628540153895) (lf 15638143177) (lf 132507057856721) (lf 113260167282716)) (node (lf 15906218155) (lf 14430150867) (lf 8658034801) (lf 117660227125306)))) (node (node (node (node (lf 1335443) (lf 13825212494) (lf 1335443) (lf 1335443)) (lf 3288719401) (lf 48934106587207) (lf 3490065)) (node (lf 97317584773263) (lf 3825655861) (lf 53332555800609) (lf 3162451)) (node (lf 10738647182) (lf 581699) (lf 1062978719843958954) (lf 3383707)) (node (lf 3825541159) (lf 6241787981) (lf 1117027413064843444) (lf 14362001443))) (node (node (node (lf 84122371432583) (lf 827488) (lf 84122371432583) (lf 84122371432583)) (lf 32439284441139) (lf 1777753) (lf 3244331)) (node (lf 86321931657363) (lf 136901614297241) (lf 893029) (lf 3162467)) (node (lf 10805813401) (lf 56630151028807) (lf 139104396091565) (lf 15369109520)) (node (lf 1400875) (lf 12322848423038629232654) (lf 136905574121656) (lf 16912769148))) (node (node (node (lf 13624500363) (lf 16913309820) (lf 13624500363) (lf 13624500363)) (lf 3825639475) (lf 119311441666201) (lf 3326265)) (node (lf 100615582834823) (lf 1548349) (lf 1044962122311188646) (lf 3244397)) (node (lf 1417379) (lf 1646665) (lf 62129722695761) (lf 10201374744)) (node (lf 129205167022219) (lf 53331750363153) (lf 139104597410012) (lf 113261912113206))) (node (node (lf 96216999387275) (lf 31339772796951) (lf 68725987057741) (lf 3195205)) (node (lf 7969822190145161576596) (lf 139100906021045) (lf 136905372803273) (lf 3539315)) (node (lf 56628540137479) (lf 1663051) (lf 7852417075) (lf 15369207836)) (node (lf 15906218125) (lf 1744981) (lf 1056881) (lf 126456320278586)))) (node (node (node (node (lf 4764852231) (lf 128656685744206) (lf 4764852231) (lf 4764852231)) (lf 3288702993) (lf 12617996333166656897094) (lf 3162395)) (node (lf 3422740499) (lf 31339772715033) (lf 106390194929471084095537184) (lf 3359063)) (node (lf 10738647182) (lf 696387) (lf 62129722712109) (lf 3506559)) (node (lf 7046897705) (lf 14832738507) (lf 66528306077753) (lf 1876003))) (node (node (node (lf 1138699) (lf 16107044960) (lf 1138699) (lf 1138699)) (lf 32439284424723) (lf 53332287348761) (lf 3440943)) (node (lf 954862087519273109) (lf 1531963) (lf 1941733) (lf 3408231)) (node (lf 88521156264080) (lf 56630151012359) (lf 1974507) (lf 136349106503696)) (node (lf 32438747488267) (lf 13893197967) (lf 1121530463204868280) (lf 113261375242286))) (node (node (node (lf 95117487743115) (lf 138553901154406) (lf 95117487743115) (lf 95117487743115)) (lf 7852204085) (lf 1117012018962530504) (lf 3473723)) (node (lf 14429642899) (lf 8389107771) (lf 62129454243881) (lf 3375473)) (node (lf 1876137) (lf 5973352521) (lf 13577380161132188991568) (lf 131951596797976)) (node (lf 4094009387) (lf 132505178579089) (lf 1139544861982818492) (lf 15369420854))) (node (node (lf 11745239183) (lf 1396146674501730326) (lf 16980353237) (lf 3342661)) (node (lf 32437539397643) (lf 139100905971869) (lf 9150666052578913616040) (lf 3252619)) (node (lf 100617059377319) (lf 12175328511995280900106) (lf 203416228479026) (lf 136349911810076)) (node (lf 26941189349391) (lf 7852466261) (lf 3195139) (lf 138550948364346)))) (node (node (node (node (lf 10134610055) (lf 14362083414) (lf 10134610055) (lf 10134610055)) (lf 7583703057) (lf 119311441748119) (lf 3195173)) (node (lf 5570453523) (lf 8120639541) (lf 1859683) (lf 3244381)) (node (lf 53328528777241) (lf 1745097) (lf 68727060930605) (lf 10939924496)) (node (lf 15637749927) (lf 14832738445) (lf 13872528070710125199416) (lf 15436374118))) (node (node (node (lf 2885902347) (lf 15436914790) (lf 2885902347) (lf 2885902347)) (lf 92484965266054652776169490) (lf 53332287332377) (lf 3211569)) (node (lf 47832446984199) (lf 1414163272302936090) (lf 57731273482279) (lf 3309929)) (node (lf 417827) (lf 118211393167559) (lf 1925351) (lf 10939990040)) (node (lf 90067113590792198824411146) (lf 62127843434573) (lf 68726792364093) (lf 15369355310))) (node (node (node (lf 918828892453732493) (lf 136355548954736) (lf 918828892453732493) (lf 918828892453732493)) (lf 16443154611) (lf 14765670602) (lf 3375425)) (node (lf 14429905047) (lf 68723570860077) (lf 66528037642281) (lf 3482023)) (node (lf 1026919682631073954) (lf 14564270279) (lf 16175177961) (lf 95667980976156)) (node (lf 7315365933) (lf 5839167571) (lf 8658067577) (lf 136351656640566))) (node (node (lf 11745222791) (lf 101717107859607) (lf 16980353181) (lf 3342663)) (node (lf 121508719763613) (lf 4094107697) (lf 58830516477995) (lf 3449251)) (node (lf 127005875364007) (lf 15772278987) (lf 8121131061) (lf 12214255651)) (node (lf 1360113478899384334) (lf 16443416787) (lf 3350935) (lf 827459))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x219639682150f75 0x1c82433c4af0a45 0xea2434c21f0426 0x130a435c3c50912) (w 0x1312436c30f062a 0xca2437c13b0282 0x1c3c35a487186c6 0x21d637f863690e7)) (q (w 0x21de41984d31071 0x134c43cc4450ea5 0x21f6387865e90f7 0x217c41b84450ead) (w 0x19a6303866890ff 0x21e642a88791065 0x198c440c6ff0df9 0x1bf437f86da9107))) (q (q (w 0x221610f830c8db7 0xca2443c36308b5 0x1c3c319444f889e 0x1bf437f86a69113) (w 0x222e269859c8dfb 0x2236304870d0bb9 0x1a92447c70f0df1 0x1c3c38648918e1e)) (q (w 0x22562ee86a51127 0x1c3c32848978936 0x214c1e887308ca3 0x226e37f86629133) (w 0x132444ec6050d75 0x224e44986f8913f 0x21f431948a18bba 0x223e44786428c67)))) (q (q (q (w 0x1c34451c70f0dad 0x229e2ee855d114b 0xf4e1e983d50651 0x1884454c6f70d9d) (w 0x22a433848ab8a46 0x183a291c31b0a46 0x5ac0fd460f8d56 0x22b6109830c9153)) (q (w 0x1c6238bc7170bb9 0x1dd2457c5dd0c0e 0x34421548b185aa 0x22d60dc81fc9167) (w 0x126c45bc59b0ab9 0x197c35286d7061a 0x22ee06f81189173 0xc1a45ec29504e5))) (q (q (w 0xd8c21548bf85ae 0x228c35a48c186ba 0x168c36d85588d6b 0x1b6e2ef851309a6) (w 0x230e0f181e70ba1 0x44a462c4510b69 0x23263dc88c7819a 0x44c06580cd0fa1)) (q (w 0x233604181149197 0x1ec467c7910021 0x1ec404187ce91a3 0x2356304870691a7) (w 0x199c46bc6ab0d51 0x1a2636f868891b3 0x18ec345c6ab0d15 0x2376301864691b7))))) (q (q (q (q (w 0x20ea46fc70b0ca5 0x1fa2470c7e905ea 0x179441d48e38be2 0x239e3d7801091cb) (w 0x423cac7950021 0x17fc33b47858f0a 0x1772474c6270636 0x22bc32547138e26)) (q (w 0x23ae1bc8464915f 0x112c22748ed88f6 0x113e30286388897 0x203a477c66503fe) (w 0x42478c79500fa 0x121c3c8880d00fa 0x122c40f48f391e2 0x23ce47988f58912))) (q (q (w 0x23de3dc84870f75 0x1e6e194879b0021 0x168247cc70f0c85 0x23e432f48fb9106) (w 0x173a47fc27711fb 0x1a62480c4b70972 0x1c3c34b46998dfe 0x157430386e28d2f)) (q (w 0x24163c080109207 0x18e4483c6df0e29 0x24260ff86398bba 0x20aa485c6070c79) (w 0x243e3e8890d852a 0xca2488c17f0515 0x10d43ef491388f6 0x1a9248ac7d30fa2)))) (q (q (q (w 0x1c2c38449178d2e 0x246e14a88389233 0x1c1430f491d8fa6 0x462326c14b0c9a) (w 0x1f408a491f8106 0x208c3c8815e9243 0x248e336831a8f23 0x249625b84b90ba1)) (q (w 0x1ebe42787af02bd 0x17fe0a585ff0c4d 0x189e30086e70ae9 0x44a493c07b0229) (w 0x236418549298186 0x1fa424387e69257 0x24be1f58428925b 0x24c60a181470515))) (q (q (w 0x52a499c07b0231 0x8e415e48ab9156 0x24de477830a926b 0x126249cc0d50225) (w 0x1c3c343493b890e 0x20e249fc6a5127b 0x20e24a0c5e70bda 0x191a4a1c5f10bd6)) (q (w 0xa342d8487590ea 0x102408080b4928b 0xb543bc494784ca 0x21f4386494985ae) (w 0xba443ec5dd0616 0x1fbc16a87709297 0x1d7c17487c8929b 0x254626984c6929f)))))) (q (q (q (q (q (w 0xa9a35ac6b50ab9 0x42326c8490c9a 0x24c400849538efa 0x1e363c680109263) (w 0x2d24aac4a11069 0x50c0c240b584ba 0x20dc2f4885e830b 0x12e42d7425d9282)) (q (w 0x91c1434941896a 0x181436e4957818a 0x1ee421a87c692b3 0x25762bd85a092b7) (w 0xc32361c70f0d85 0x23bc186495f8422 0x119a477c5db0422 0x1ba24b0c36f07ba))) (q (q (w 0x10bc21349638dfe 0x1c3e38786e492cb 0x3344b3c12f0225 0x119c1cb838492d3) (w 0x25b6041896b88c6 0x1bba4b7c57b0b89 0x68411449718c0e 0x25ce04080108453)) (q (w 0xca2477c16b11dd 0x1c2c322497587ce 0xe6c24249778dce 0x1b9646a86e492f3) (w 0x4246ac6f90b45 0x14d24bdc0dd01ae 0x984164497d896e 0x246437d497f84b2)))) (q (q (q (w 0x260608d81148df7 0x9ca4c1c0b90231 0x8e40dc820110ea 0xb340f181d0930b) (w 0x1c0c2f949878592 0x52c001861d1313 0x26360d981bb1317 0x23c24c7c57d0b41)) (q (w 0x1c2c37349918102 0x223e44782729327 0xc324cac70f0df1 0x6e410049978416) (w 0x266e32f895e9333 0x1ade373870b0d6d 0xc2a019c3690065 0x18cc18543698cbe))) (q (q (w 0x84416b899d83fa 0x17cc001499f8bb6 0x15ec2ba45f38bea 0x194c11c82ba8beb) (w 0x141a300c6350c02 0x1c2c31a49a18942 0x1212329c6531347 0xff424249a581fe)) (q (w 0x26a611c8274934f 0x26ae32f86090c86 0x1d624d6c2cf0611 0x1f1a4d7c293052a) (w 0x1f3a4d8c7f50372 0x206a4d9c7d30912 0x20ea4dac8390912 0x118a4dbc81d0912))))) (q (q (q (q (w 0x26ee1ee89b988d2 0x8024dec16b04ed 0x181c32c49bf82d6 0x1966149874a8c0f) (w 0x23ca4e0c2951035 0x5ac26449c38102 0x52425984a4938b 0x271e10881fe894b)) (q (w 0x1fa24e4c6050c91 0x272e1168239059a 0x273613989770ae9 0x273e40784871019) (w 0x168a4e8c2950619 0x157237ec49d0dfa 0x274e2ed83d1042a 0x1a1a4eac4d30b45))) (q (q (w 0x181433246879146 0x275e2bc85ce9147 0x174a36ec8a30db9 0x173a451c579059e) (w 0xa544da49d98a4e 0x277611c857693b7 0x244a4efc0cb0225 0x278e22f89e188ee)) (q (w 0x119a4e7c8f5139d 0x2a408949e587d6 0x23f413a49e788ce 0x11fc23149e98612) (w 0x26160b5898493d7 0x275a373c9a30dcd 0x275e2b889a38a22 0xcfe22f833f13c1)))) (q (q (q (w 0x173a364c6df0d91 0x163a36fc5d504ce 0x272435d49ed84be 0x1b1638586c49393) (w 0x12243c649ef8c8a 0x278423249f18f2a 0x27d61ff83ec93e7 0x1b1a4fbc5110ba9)) (q (w 0x1404374c6e90dfe 0x11fc09b49f98ae2 0x27f630382ba93f7 0x226e323889b0611) (w 0x1e044d9807d12e5 0x1f9424487e88f03 0x20cc244881492e7 0x1a3e381868e93ff))) (q (q (w 0x1bf61e884d30df9 0x1a02500c21103f9 0xdd433686818e06 0x15ec40e4a038636) (w 0x2040418952940b 0x28261bf8466940f 0x261e1668145130d 0x1cd2442c5db1109)) (q (w 0x84c505c7c50422 0x21a45054a0d83e6 0x27562ed89d49417 0x462507c5130b8d) (w 0xd32508c081004a 0x10b42148a1386be 0x285e289855a942b 0xca235cc6ff0d71))))))) (q (q (q (q (q (q (w 0x230421486ff8806 0x25c42bb4a198736 0x25c613c84a10c96 0x15621cbc39708c5) (w 0x13ee0fd84c509f6 0xa2a43ac87503f5 0x54c15a4a1b845a 0x16844ca8574943b)) (q (w 0x14fc25249958af6 0x98c2c84a1f8a1e 0x1402510c5ad0b6a 0x272413b49d793ae) (w 0x15e42d64a23898e 0x289e26885b4944b 0x1aec27d4a29851a 0x180c30286d70c6e))) (q (q (w 0x190c32386490c12 0x176c14d84d304ee 0x6a427a44fb82d6 0x18f2301c5ad0b62) (w 0x66c0c246059206 0x18f614582870c13 0x19b2323c73f0021 0x19b618d80031312)) (q (w 0x134c0b586b50989 0x53400846b58bb6 0x16b425c8a20829b 0x240e03681148e7f) (w 0x15a2474c8e90295 0x10142e749898416 0x28b61fd83ec9457 0x26ae2ed89ab0619)))) (q (q (q (w 0x14ec39482110f6d 0x21d413c4a2f9416 0x99c17e487582d6 0x122441a42fd8b96) (w 0x12243dd4a31902e 0x2a40714a338f6e 0xd2e1af834a946b 0x126a495c92b092d)) (q (w 0x1aac3704a3787a2 0x11ec1bd84648dc3 0x22ce22588b29473 0x28ee2d681a90b61) (w 0x23f613a88fd0619 0x16821cbc39708cd 0x15ec449c5dd1126 0x28fe44a8496947b))) (q (q (w 0xc22520c1ed0b9d 0xc22521c5e505d2 0x14d247dc5eb11f6 0x24fc24a4535873a) (w 0x1402522c3c50756 0x245c24d4a478a26 0xc042d049178836 0x99c1634a49892e)) (q (w 0x8c44744a4b84be 0x29242e24a4d87be 0x45a524c4350af6 0x1b843544a4f8266) (w 0x126418185c68d53 0x1b862c185c28607 0x294626a83cd0aad 0xea2529c06d149d))))) (q (q (q (q (w 0xb2a52ac49b127e 0xf142ab4a57859e 0x296e1e0849a94b3 0x28fa52ec7110bb9) (w 0x1c2c3884a5f88e6 0x1704384c5dd0e12 0x19de33b831a8e17 0x1aea388c7070b85)) (q (w 0x134c26185dd120e 0x224432146bb8f8a 0x241e08d81128c87 0x1252181c3030ab5) (w 0x1a6a386c70d1122 0x181c38c469b8d56 0xb062ee82c10d57 0x1c64325c66b0c95))) (q (q (w 0x10a2448c5dd04ea 0x28fa530c425004e 0xb1c3d94a638256 0x29841a6842494cb) (w 0x29a603c872094cf 0x222a535c3c50ab5 0x940c248a19142 0x1772536c285050e)) (q (w 0x134c26148a5914a 0x29c60d0828894df 0x1a9e35386990831 0x25ea338c6710635) (w 0x67c27a477d8efa 0x29ce2bc85c492f7 0x148a33ac6750635 0x644272452383ba)))) (q (q (q (w 0x29a20c8c4c30992 0x31c3a04a69825a 0x31e21784450852 0x2322386c70d0bb9) (w 0x177253ac40d0236 0x22843e246ab8d56 0x1aee35d87c094ef 0xaf253bca770f81)) (q (w 0x173c3e446ab8d56 0x29ee199886a94f3 0x23ea53ec3450849 0xcac1d64a7f854a) (w 0x2a0e149830c9503 0x93205ac0a30169 0x50c0c1424d828e 0x6260a181888307))) (q (q (w 0x16422c7c4b90b1d 0x52425345918972 0x92e0a3824a8293 0x61a0e8c14503a1) (w 0x51c12441878286 0x129e25b85328493 0x13da27ac4b509e9 0x1f450344f7896a)) (q (w 0x27b625c89ec8a67 0x222a0e0c13d0381 0x12b4270488b8bce 0xcf6187833c89c3) (w 0xdd21bbc31106ed 0x4f40e143758622 0x138e25684e28387 0x1622272c4ad09c9)))))) (q (q (q (q (q (w 0x4fc11f45898962 0x5c609d8170847f 0x1482292c4af0a49 0xc4c1f24521895e) (w 0x6fe09e81be87cb 0x5ca0bac13b02e9 0xc3c19d41738276 0x128e0a084a28677)) (q (w 0x1932503c5ed146d 0x17b4522464d8f52 0x263609e898c946f 0x24aa48bc487122d) (w 0x122452a492b8be2 0x252e2f2894a948b 0x293245cc5eb1171 0x17b437e4a4d8626))) (q (q (w 0x17ee2fd80028dfb 0xa2fec5fd0005 0x17e400145f78bee 0x17e630e814a8007) (w 0x52a30ec61f0295 0x188c0a5461f8c42 0x52e312814a8c43 0xc6a311c66f0635)) (q (w 0x1c642ee431b8ce6 0x177638a85dc8c4b 0x1aba308c66b0c21 0x1c0c33c466b8e06) (w 0x184e38186128cdf 0x18a230bc7030c2d 0x1c0c31546298e06 0x18b6382862c8c57)))) (q (q (q (w 0x18722fbc7050bed 0x1c14311461d8e0a 0x187e37b861e8c47 0xa338c6f70ce1) (w 0x1b5431040038daa 0xc6e36a831a8c43 0x1852306c6a30c19 0x1a8c30d46158d46)) (q (w 0x19ce351867c8c37 0x17ea33cc6a30d25 0x1a8c33a45fb8d46 0x193e32e864e8ceb) (w 0x422fec65d0bf9 0x54400841438286 0x4e609c801082a3 0x420a2c1450021))) (q (q (w 0x53c0084147828e 0x19763c48010829f 0x4233ec7990021 0x1e9c00846938f3e) (w 0x1abe3ae80108d47 0x4236ac7ab0021 0x1c7c00846f78f46 0x26004815e8023)) (q (w 0x57a006c00d02bd 0xc54251400f801e 0x12cc0a4415f8956 0x128e1ff89ec8293) (w 0x28da259c5e5117d 0x4fc52647038912 0x170c17f859e8e0b 0x256448c86f90ab2))))) (q (q (q (q (w 0x1c562ee8a5d111a 0x51a38cc0210515 0xc2238fc00d0012 0xd5c474475d85aa) (w 0x136426d88e88f13 0x1c054863c8f33 0x1e8e0f181d08f3f 0x197a3d3c00b130d)) (q (w 0xcac1dc47ab911a 0x27b6452855a917f 0x177251bc64b04e9 0x1f0c3e28a470d92) (w 0x174c0f684a6949b 0x2a1617385fe94ab 0x2a1e08a80450209 0x2ca544c7ab0619))) (q (q (w 0x41408480a104ca 0x12c0e841098226 0xc3444185a29517 0x2a362fe86949107) (w 0x34007800912a5 0x2a460da88e8951f 0xdd24f6c51313d9 0x6641424a938086)) (q (w 0x2a5e1ee8462952b 0x18e03183370759 0x15c254cc22d0ae9 0x19d435f4a9b8af2) (w 0x2a7e2fe86c0953b 0x2a8630e86bd09c1 0x118a551c073022d 0xdbc2324aa587f6)))) (q (q (q (w 0x2aa61f38462954f 0x23a2555c0db022d 0x44a556c51f0a3a 0x22942ab4aaf8172) (w 0x2ac62898556914b 0x162c52aca550b9d 0x2ad62c585ce9567 0xea41ee836f08bd)) (q (w 0x1c5c34c868b083a 0x15e42d84ab78e26 0xb5c43e4ab9851a 0xc3436e855c9577) (w 0x15e42bd8a78957b 0x2afe055879e94f3 0x173c2ea82670b1d 0x2a3e3df8a8e9583))) (q (q (w 0x21ac19ec0170679 0x1c32561c3c50756 0x65c270470d878a 0x2b16449859d09c3) (w 0xca2563c0cd0851 0x1262240c4810906 0x1b4a564c3c514ea 0x100c5154acb8bfe)) (q (w 0xea433d833c9457 0x110424686230756 0x2b3e0958308959b 0x137c2ae81930b3d) (w 0x2b4e28985c095a3 0x148253aca750e81 0x4ac53a45218d9e 0x2b56066842a94eb)))))))) (q (q (q (q (q (q (q (w 0xcf61d5833d0751 0xcd420d8013075d 0x2b5e069842a866b 0x2b661c7838b0751) (w 0xea401e80130bf9 0x2a5c20b4adb875a 0x1ee4199895b15bb 0x2b7e23487130d32)) (q (w 0x2b7c570c5390f81 0x106c1f18ada95bf 0x1a84338832d082e 0xe12350c4750d3e) (w 0x22045624ae38732 0x1840884ac58e26 0x2b9e05c811b15cb 0x118c2e783ff1581))) (q (q (w 0x188c35e8ac495d3 0x167427085a08d7b 0x2b16054895289c3 0x1194089804d00e6) (w 0x170a575c11508c6 0x52c28f855b03b6 0x1ac40af8573049e 0x2b442ce84dd0cea)) (q (w 0x22044b1857b147a 0x256452e89190e26 0x16ec2ce4ad18bba 0x13e45684aed8aae) (w 0x2bbe3bd87b50f7a 0x144c2ad83051479 0x256457787c315e3 0x2bb426987c50bba)))) (q (q (q (w 0x1c4c440846f08d6 0x235c24d85dd12b2 0x2bb63e283c50e2e 0xe4c577c3050ab5) (w 0x1ef409286a115e7 0x2bd61e2877b0f6a 0x1ed43de81250d41 0x15ac20c46a18ef6)) (q (w 0xe2c1d5850115ce 0x2bd444986a10726 0x297436287130d32 0x126c2ee89590d16) (w 0x1a861e2871711ae 0x11d6338869f08e9 0x1f0429f86a10f85 0x256c56f8aed0f8a))) (q (q (w 0x105a34fc7c70f72 0xccc44586bb0ad6 0x1ee43e3869f0976 0x1c4c440869912b6) (w 0x1ec22b5cadf0f8a 0x15d4116826f050e 0x1064449828d0172 0x258c2b583f107f2)) (q (w 0x1ee44ad87130d32 0x27c1f2426f8f8e 0x126a2b5c5730ae2 0x15ec35e83c114ea) (w 0x1c5c46b87b50f7a 0x9bc3e384bb0a9a 0xc2a34fc46b08de 0x52c17385c303ba))))) (q (q (q (q (w 0x1dec3de8491053e 0xea401e83768923 0x12f42508377875a 0x1a0c34784910ad6) (w 0x136433886751246 0x28f42bd859d09b6 0x189433487b50f7a 0x2464389888112c6)) (q (w 0x11bc38b868b14ba 0xf1435e849188d6 0x11bc3da87bd0782 0x1f0225ec57b08d6) (w 0x10343e3869f0922 0x2bc4568449184de 0x126c24887c51116 0x11bc235857b097a))) (q (q (w 0x1f1c3bd87b50f7a 0x1c4c440826f081a 0x17744ac871711ae 0x128455385008923) (w 0x149c3e185390f82 0x1b142348ae90a22 0x12f624887c914ba 0x13740928af308e9)) (q (w 0x1ed43de88930b3a 0x17744ac87131102 0x136e38b88d70936 0x52c26986730679) (w 0x49423a838b0432 0x155c2ad84df09ba 0x136c2bf8a790a22 0x11a43bd87b50f7a)))) (q (q (q (w 0x126c2ee89590d16 0x136e38b88d7078a 0x263c560851115dd 0xf1424d84db07de) (w 0x11a43e384bd0f8a 0x1c4c440826f081a 0x17744ac871711ae 0x22ca1f7c4910f92)) (q (w 0xe0c19489530682 0x2b32248c7bf06f6 0x10343da87bd154e 0x254a25ec469087a) (w 0x1efc23188b307d6 0xcac232838306f6 0x12f425087c306ee 0x1ef43388683091a))) (q (q (w 0x1d04220843d0f6a 0x15ac2378469088a 0x1c4c38b89630d16 0x11bc2bd89230d1e) (w 0x110420687b50f7a 0x124423244db887a 0x11143a0846307d6 0x124623487c11552)) (q (w 0x12f638b868b0979 0x18b40a58233037d 0x19cc01d81d50aea 0xf742ca84df0cf6) (w 0x156c1d5833d0a0a 0xe4c1c584630aae 0x1f1424887c3097a 0x1dec3de87c10a72)))))) (q (q (q (q (q (w 0x258c2468441081a 0x1a2c52e86c50e26 0xfbc2ee89590e2e 0xcf6234826f0f8e) (w 0x155c2ae83930a45 0xffc231449189a6 0x1f1429389d91582 0x1ed43de84f90922)) (q (w 0x12f63e484690f8e 0x174a291c32b0855 0x15ac2bc8599135a 0x1ed43de89230d1e) (w 0xe2c280462d8942 0x18b43e346738726 0x258c3128669081a 0x128433987c30e26))) (q (q (w 0x256419e84bd0f86 0x1f2452e85dd0d8a 0x1104137846909b6 0xfbc246848f087a) (w 0xccc570426f8f8e 0x1a6423183dd082e 0x1c343e287b90e26 0x4943af433d84de)) (q (w 0x29243e4847f07df 0x28fc440891911ae 0xcf43898a5d0e2e 0xcf613787b90f8e) (w 0x28fa25ec5ff0d81 0xcf413784db94ea 0x18b646c8496867b 0x27c546467b8612)))) (q (q (q (w 0x5bc2b885730ad6 0x130c26480370b2a 0x34c19589530f62 0x31c214842514c2) (w 0x10d4217877b0f6a 0x31e2228741087a 0x17e41b8851b0a01 0xdc2fe85f30cee)) (q (w 0x1ec44a9823b02ce 0xcdc21580d301a2 0x15fc26184c50656 0xfac2b885770b2a) (w 0x1ed43de80c707ba 0x10f4220842f0ef6 0x1f0425084450e82 0x1ae44b186c50a72))) (q (q (w 0x14dc3e1871314ba 0x3463e3833d12b6 0x11143a08ac912b5 0x1c5c46b87c7067a) (w 0x34606887c504de 0x1192137c57b15a5 0x2d407843378706 0xcf600f8952816b)) (q (w 0x146e030836f0755 0x1a0e16682f303a1 0x10aa34fc6a7092d 0x96c12546a18692) (w 0xb3435dc2cb0d4f 0x1c360e782ca8d7b 0xfb43d3c0ab0f4d 0x26b6199841a9167))))) (q (q (q (q (w 0x155a4ecc2190295 0x15d2524c3bf0a3a 0x29e62318a6187ba 0x1192546c22d14c1) (w 0xe142324aa98732 0x118c1f6800b1593 0x34606887ba959b 0xc224d6c0b91359)) (q (w 0x1bd2451c8931146 0x235c49d4ad18bfe 0x2e457283ac9277 0x177455b868915a7) (w 0x1a6456e4adf8666 0x138a56ec3330e26 0x16ec2ab855b032a 0x118c0af83dd0ae2))) (q (q (w 0x4bc33586bf15be 0x1d043af89230cea 0x10c4219847308de 0x235c24d8499086e) (w 0x177438b896312b2 0x14dc3e283c50e26 0x3442c987b50f7a 0x2b7e3e484f90f76)) (q (w 0x18408880c91589 0x11941b783830756 0x46c095874108c6 0xccc5698ab6958b) (w 0x1774344853f0f82 0x46c29b87c5078a 0xc2255bc7bb15be 0x24ec38b4ad3851a)))) (q (q (q (w 0x24ee29b87c5078a 0x11e623e84790651 0xeb456fc0610229 0x14fc3e08ae18666) (w 0x1f141e285dd0d12 0x11a449d811b0a6e 0x70249dc7bb156e 0x10aa0e0c61f0c5e)) (q (w 0x25d44a9834301ba 0xfac1bd862f8706 0x126c217846308ca 0x1f141e2871711ae) (w 0x1df24bac7bf0a6e 0x46c23281130706 0x225424c497592ea 0x1f1455bc3c5112b))) (q (q (w 0x1ee44ba84690a6e 0x1c824bac7bb1276 0x1df43a0806d0252 0x1ee408988c9022a) (w 0x24ec4ba8ae78236 0x1a04491493b8f76 0xccc1c5897586ee 0xfd41e28a7b0866)) (q (w 0xd0e1a1842a95d3 0x119451c83eb0c5d 0x2ba43dc87bf08c6 0xf1424c849b085e) (w 0x1a2446b85370f8a 0x14fc3e085dd0e2e 0x18be27c87b50f7a 0x14dc3e283c51589))))))) (q (q (q (q (q (q (w 0x18be31785dd0d12 0x2b161e285370f89 0x235c56281250931 0x11a423f875f0e2e) (w 0x18be3dd893b0c5e 0x11ac2378a9d09c5 0x126424d819506b6 0x256446b85570ab6)) (q (w 0x156a49dc5dd0e2e 0x18443483ab0d0e 0x44c08c836f0262 0x144c49d468788ca) (w 0x12ec29c87c5078a 0x3442c987b50f7a 0x140249dc7c90f86 0x15ac1b785bb8b76))) (q (q (w 0x248c56e868f08ca 0x1ed43de846b091a 0x1b1438989630942 0x2b161de83c114ba) (w 0x171256ec13115d5 0x1f244a78a431572 0x18943348a5d1232 0x10bc56e8ae98ebe)) (q (w 0xf1c3908ac5147e 0x15c2562c0d10f92 0x11941ee836f0b76 0x2b1424c4aeb88c6) (w 0x258c36288d715d6 0x12843898a5d0e2e 0x1f243e1893b0f82 0x254c06b87b89277)))) (q (q (q (w 0x64400f806d0666 0x4c435f8113022a 0x11cc235875f0cea 0xf141e087b50f7a) (w 0x2b161e38721077a 0x30c3dc84370e81 0x7c036895301ae 0x2ba2576c113022a)) (q (w 0x28fc2178aed0262 0x1f240688593158a 0xf1c39087130d72 0x11842008108958b) (w 0xdbc0228a871192 0xeb41d580850666 0x4545768061003e 0x1eea084c3a30226))) (q (q (w 0x1d7a464c62f1276 0xf1c390812515ba 0x2a4026833c9277 0x1a1c2318465022a) (w 0x1f14289811b07de 0x24ec3e485390f86 0x125408483ee867b 0x1b1434488d715d6)) (q (w 0x29742ee871712c6 0xcf43e084a10e26 0x46c3e487c31276 0x42631787bb1192) (w 0x275a19ec52d0b9d 0x118c23283dd06de 0x29744b186c50d0f 0x1f04464c4a10e26))))) (q (q (q (q (w 0xf143e285391277 0x14542ad49d78f86 0x3ec56e847510d2 0x16c256ec7b50f7a) (w 0x10dc4fa874101d2 0x248c3378ac3081a 0x2a456e875f08e2 0xd4c03081150232)) (q (w 0x11941b7886b0756 0x12ec3da87bd08c6 0x14e43e283f5085e 0xa2412c824c81d3) (w 0x36c0c0866f8516 0x1264074849a9587 0x1c5c344895911ae 0x24ec06885b90bba))) (q (q (w 0x452074c7c313ae 0x1f141e284650a36 0x46c2ee86890a72 0x1eec08480e91276) (w 0x1f12074c62f0f86 0xc0a084c3c50a72 0x235c29c87c50a26 0x177438b891912b2)) (q (w 0x11a408487c314ba 0x2b1424c41098f92 0x44a181c71711ae 0x46c2498ae7135a) (w 0x46c5708ae68a37 0x1a6434483030a36 0x1f0425087130bba 0x42623487c30212)))) (q (q (q (w 0xa34181c42f0b61 0x15a228dc309147e 0x16d42e4828d132e 0x10bc3e284ef0b5a) (w 0x126451f83bb078a 0x1c5c46b80d108d2 0x1d7c09286250cd2 0x3a408489e108fe)) (q (w 0x3463dd87bf0c5e 0x46421580611501 0x1134224832881d3 0x18be07086a08213) (w 0x24ee23584310929 0x265e22a84530651 0x21c6201839b10e1 0x26b618f84ef1441))) (q (q (w 0x118a4ebc2d70611 0xb5c1854a8187d6 0xe942dd856a958b 0x60a2ddc1910666) (w 0x133c012819b04fe 0xaa42d7427f8856 0xfc433b4add8b1a 0x9fe13f85b495c3)) (q (w 0xbbc2e94ae78682 0x155c3e24ae98b1a 0x2882575c4d109de 0x6fa576c31f06ca) (w 0x15c20dfc5f90c56 0x1284577c71312c6 0x2bce123828a95e3 0x99c2c84af581b2)))))) (q (q (q (q (q (w 0x2be615685b495ef 0x5542c84afb89d6 0xdbc2874afd89ea 0xbdc17c8a8e95ff) (w 0x14c41128568951f 0x2c0628885d08a63 0x117a1f7ca8f07dd 0x126a22fc39d0732)) (q (w 0xe6c1944a8f8256 0x1d0421b8a8e9607 0xf145584a8f855e 0x155c1f78b009563) (w 0x2c1635286d70932 0x1e4583c1310229 0x3442a087b69613 0x1c8403c81149617))) (q (q (w 0x280a586c11b0252 0x140c2c080438086 0xf2c5268b0f8b82 0x1f142508513079a) (w 0x12542a2853b0f82 0x297435287070d8a 0x1edc3da87bd111a 0x2c2c3e1842f01a2)) (q (w 0xca2588c7bb0f92 0x115422989e111d6 0x1edc5868a3e88a7 0x114c3a0842f01a2) (w 0x1eec06887b70f7e 0x187431f44539622 0x162c30142218442 0x1c44a94455863e)))) (q (q (q (w 0x94c2c4461d80ea 0x45231fc5710aee 0x1eda534c11b14d2 0xca2586c0d10a8a) (w 0x27842314ab39566 0xdc11d85fc9623 0x1df433f85770f62 0x10ac19d83dd01a6)) (q (w 0xcac1a9801d084a 0x1dec3da84c3098a 0x29d424c433b8f72 0x144c58745fd8f72) (w 0x3443da87bd149a 0x2974362888d0e0e 0x1df233fc7c50f86 0xfac30e83b90702))) (q (q (w 0x130c19584250856 0x1ae43dc80d10f6e 0xcfc212461d8e26 0x15e41b7857107ba) (w 0x13442a785ad0a02 0x1c8433f87c90c3a 0x1f141e583cd07a2 0x1b142fe83bb0a76)) (q (w 0x1c4c52e86a512c6 0x15043e184a1111a 0x3443db87bf0f72 0x278455a8328867f) (w 0xb3c1f7830a8bfb 0x197c58285d10aa6 0xe24575461d8a22 0x15e433f85ad0c06))))) (q (q (q (q (w 0x293428985c114a2 0x1c1c36b84a10f7e 0x1f143e187c1111a 0xf4409184988cff) (w 0x11fc3af80790e42 0x3443db84650772 0x1df6195888d0d4a 0x1c1230ec88d0c39)) (q (w 0x8b414287b102ce 0x15e42d385710ae6 0x145428b84f30c3a 0xdbc1bc85010652) (w 0x131419881610efa 0x1ef43df84d10986 0x1ae425080d10f6e 0x2974362871312c6))) (q (q (w 0x18762aa830c8b4f 0x2234352865f0932 0x130c3af8125051a 0x1ae4232877d08fe) (w 0xfbc532477d8e26 0x103c2f98a3f037a 0x6bc3bd87b50672 0x1c1454787b087df)) (q (w 0xfbc26184d70a9e 0x145c1a781a71246 0x141c194836d0a2a 0xdbc1bc83b30a02) (w 0xf7c1f1822d0efa 0x16d42bc85710ae6 0x1f2422a85a70b5a 0x1efc29d87c50cfe)))) (q (q (q (w 0x1a9425087b50f7a 0x1c4c4b186b9111a 0x15043e18a5d0d8a 0x3443db87c1067e) (w 0xeec5348498867f 0x2c3444686a5067e 0x114c3dd80d10f6e 0x15e414685b2867f)) (q (w 0x15c42ca833a87df 0x1114063874107ba 0x128406884db085e 0x1f0438989630d72) (w 0x140a063c40d0f8e 0x52c28b855903aa 0x168c2628675031e 0xf341e5857d0afe))) (q (q (w 0x1ef43e28a7709a6 0x1b5c250877b0f6a 0x1c4c35c888d0df2 0x14ec3e08a5d0d8a) (w 0x1edc063895b092a 0x1f1c44686a501a2 0x1eec5858b0d0f86 0x8742ff40c7867e)) (q (w 0x15bc13a433b8432 0x103e19584c2867f 0x114e18e832308ad 0x11562ab86a90935) (w 0x25642818a510085 0x29742ee8a4d0d8a 0x3443da87bd0942 0x10e3e187c50a26))))))))) (q (q (q (q (q (q (q (q (w 0x2c2c02185450f81 0x11bc23580d10f6e 0x10e3e487bb018e 0x141a1f4c3e908c5) (w 0x14ec0214457837a 0x29f2021c0d10f6e 0x3461a2842b0152 0xd16191852d1581)) (q (w 0xac627582b10b69 0x136e36289930d0d 0xc2a2b7c8c90f85 0x2c2c2b745a7859e) (w 0x1f0402180c708d2 0xa7c2ff4043961a 0x15be19184a6818f 0x197c24d861d0b45))) (q (q (w 0x1c4c44688d71102 0x1aa42ae461d8e2e 0x1aa61e88a070cff 0x21f2382c44b15a9) (w 0x16342d8477d859e 0x232630382be8f6f 0x10a4adcaa50651 0x28da021c7bb0be2)) (q (w 0x15c43d986ef0472 0x35c1ee824b0592 0xd7446084250172 0x10142c84a378f62) (w 0x32c08b4a4d8b5e 0x29a603c811694cb 0x50a53ac91d0b3d 0x10aa53bc0250152)))) (q (q (q (w 0x18ac0e14347868e 0x72c165462b8bf2 0x2a3e0d781fc94fb 0xfac21683b508cd) (w 0x2b5615287de956b 0x245422280cd0e85 0x1eac2594aeb8fbe 0x2c2e17085c6960b)) (q (w 0x285a586c1cf0599 0x15ec3ef46dd8dba 0x1114152867a961f 0xa7c17283088cf7) (w 0x83410785f89627 0x2c5e1c88524962b 0x2c66168829d0611 0x2c6e106820f0295))) (q (q (w 0x2c76165825b0599 0x2c7e44682d506d1 0x1f5c007800d1209 0x2c8e1e387229643) (w 0x2c82592c2a30bfd 0xbd41654b218012 0x2ca60618118964f 0xe12595c4031549)) (q (w 0xb341cb8467039a 0x2c863eb8b20965b 0x220e10984d31105 0x1ec446980771645) (w 0x41c0f5805c91a7 0xec41b641eb820a 0x11ec2338385076a 0x1d321b6c46313c2))))) (q (q (q (q (w 0xec6149891d08a2 0xed65108afd0c05 0x16ca35bc6b70ae1 0x97c1254a218af2) (w 0x15c44bb827695fb 0x16b42da8579051a 0x29c00f814692ef 0x2cbe20184629647)) (q (w 0x1322598c0a70852 0x242c0fe49c99392 0x176c30281fe9667 0x2cd64bb88388c0b) (w 0x20ea59bc29311dd 0xe541ed4b39948e 0xf6e5978328872b 0x26da59dc0d70231))) (q (q (w 0x11e44f0876b05c2 0xa4c4f44b3d9062 0x2cfe16a89e98bb6 0x23f25a0c2810599) (w 0x23fc18648fd8526 0x2d1605381469687 0x119c23283fd1605 0x2d1e15781369607)) (q (w 0xc225a4c5190b85 0x176c16a829311fe 0x2d2e06b811291ff 0x45403d807f13e2) (w 0xfac50a4b4d939e 0x1fc08689f1169f 0x2d344e7854700f6 0x21dc5114b518a92)))) (q (q (q (w 0x61c0cd85b51236 0x272c13a418782c2 0xc3432f88f91447 0x61c104820b0526) (w 0x10841b08467009e 0x176c195834d0846 0x14f441b854713fe 0x1d3405c8b4d0236)) (q (w 0x46406f89b3019a 0x273c5a88b3b13e2 0xa4c13a41878a92 0x10862bb89930c8a) (w 0x3343a680b91396 0x2d4408c80df1366 0x150c51884a1139e 0x2d4e2a4854713fe))) (q (q (w 0x72c3f482390841 0x10941ee84a116a6 0x150c518854713fe 0x26cc066874d0172) (w 0x2cec4f8811901be 0x61c2a489cf16a2 0x1c043258a22830f 0x4244da891b13aa)) (q (w 0x107c2338397009e 0x37c4d98187085e 0x20c44f881190172 0x14f441b854713fe) (w 0x15244e78b511676 0x1c060eb898a830f 0x61c48dc0dd0231 0x61e2a489cf16a2)))))) (q (q (q (q (q (w 0x203448dc07f1235 0x288e0c384870912 0x15e41cb81090b61 0x15cc14689db07ba) (w 0x23744b182750aee 0x11fc59f876696a7 0x118c1b78a47103a 0x14f440c811b08ce)) (q (w 0x2d4c36380cd0e92 0x12845a881190172 0x151c4ff85431462 0x204c243880d169a) (w 0x10825a6c1870912 0x3343a48b4d07ba 0x12845a881190172 0x151c4ff85431462))) (q (q (w 0x61c2448487101a 0x2d360e586bc8843 0x2d343f282390841 0x20345a88b3b0f1a) (w 0x9ac0c384870912 0x176c47e44219446 0xf6e1cb83da91fb 0x1b7610f86dd1589)) (q (w 0x176c4da89db12b9 0x288e4da844512bb 0x46c09888ff0ecd 0x1bf622286fc91ff) (w 0x26cc06f8b510231 0x121c244880d0842 0x2d0a0c3c549030e 0x272413c44218526)))) (q (q (q (w 0x8e413949c98942 0x2d4e0dc81fa96a3 0xc2a5aac1b91069 0x1f4a5abc2d50242) (w 0x264408a43b18762 0x2aaa4c8c3a31272 0x2d543f44aab8102 0x6bc23382cd06fe)) (q (w 0xc3432f888903fa 0x2a43a68293024e 0x176c08980c3014e 0x23c403089910fa6) (w 0x1cb410883a30102 0x4540c387bb00f2 0x8e414589b29323 0x272c47e4b55845a))) (q (q (w 0x12c3968211024e 0x26cc3a689f100da 0x37c06e80cd01ae 0x273c08a81130172) (w 0x26460c387bb1322 0x7f4329c6530575 0x191c59b87809397 0x4b408980cd01be)) (q (w 0x14cc00888f30d26 0x1e403e80611322 0x15141db89e70102 0x8e416687e493cf) (w 0x4ac51788fd045a 0x1e043a4806d0096 0x7c06f80cd0f1a 0x2d2c0c381130172))))) (q (q (q (q (w 0x121c24489e7101a 0x35c32347819322 0x11fc3b449918e96 0x267c4ce882d05aa) (w 0x118c1bf88270372 0x267e10885db08ce 0x4524f3c4f50b5d 0xf742bb47818f02)) (q (w 0x66c1268286966f 0x66e337818502aa 0x2d660c382130f75 0x262e0b681651315) (w 0x1c925adc4a10ae1 0x176c5a14b5d842a 0x5ac5ac87810236 0x61c3dd88bb0fa6))) (q (q (w 0x3343a682930172 0x2d0e08c88bb0fa6 0x1bf25afc9411095 0x3ec09b46fd8536) (w 0x52c28f855a96c3 0x59c33285fb12b2 0x2214118823b02de 0x87c47e82930842)) (q (w 0x1ed43bd8953006e 0x59e08d85db0f7a 0x59c0b582150841 0x46c0c385db07a2) (w 0x37406b80b90f02 0x5be109842082cf 0x46c2ed877b82d6 0xb340e787c28f7b)))) (q (q (q (w 0x19843d98919141e 0x27a4521822d0472 0x4c43af894f0526 0x59c3de872112a6) (w 0x1e0408d81870bb6 0x59e06e80d70172 0x6bc3aa85110a1d 0x24640fd8a0f0b8e)) (q (w 0xc2c32f86611112 0x8b443a475f8426 0x1d1416582c9035e 0x84c3af82cf05ae) (w 0xe04252816b0bb6 0x61c0b389910e82 0x12ec20687810236 0x59e06e80cd0172))) (q (q (w 0xe0432387bd12a5 0x61c0b3846908ca 0x35c05c8b430f02 0x59e08c80dd019a) (w 0x176c3e4877b0eb5 0x2e43c0811b030e 0x59e0b38119019a 0x1b6e22282a50db5)) (q (w 0xf9c1dc8aed0769 0x1f7c233841f0846 0x12ec2a682130db6 0x1f6c3f083810fae) (w 0x37448287430a82 0x1ec45a180d7019a 0x46445d8167030e 0x10fc501850682cf))))))) (q (q (q (q (q (q (w 0x156c24e81b90a2a 0x256436488d70f96 0x92c37586ed0592 0x15e42c685cb0ae2) (w 0x11a43ea87cd0b5a 0xed63eb89e1069e 0x2bac269867f0939 0x1c8c10a83b50fbe)) (q (w 0xee41dd836507aa 0xf7420f84230942 0x1194233846913c2 0x150401b83810fb6) (w 0x33406e89050e86 0x1f4c3d8811901ae 0x46c0c385db0fae 0x59c45d83a30f02))) (q (q (w 0xed62508976806f 0x1e0408d85db02dd 0x85435a467f82d6 0xf544bb871b0eb2) (w 0x1d544f084a106ca 0xeec0b5867f0ea2 0x172c1468a368cff 0x16b42da85790b1a)) (q (w 0xf5439086fd0f8e 0x1f0c4f084a106ca 0x61c33f87bf0e82 0x1e0406680b90236) (w 0xd9459a467f88d2 0x27840b584fb0942 0x1eec5ac874d106a 0xee42a0867f1062)))) (q (q (q (w 0x119c1ee841f0846 0x22ec0c3838108ca 0x33405c803702ce 0x13ee48581fa82cf) (w 0x59c4a9877b0c8d 0x2e406b80cd01ba 0x1e0408d81870bb6 0x20fa01bc119006e)) (q (w 0x16d442a41678a8a 0x26aa33fc28d0536 0x1ad63e082150236 0x3fc164822d11f9) (w 0x1fbc09b86db8236 0x1cc410a867f0d6a 0xee4581836507aa 0x1194233841f0846))) (q (q (w 0x1f643e087530702 0x33406e85450d26 0x61c08c8b3b0172 0xdc0b388bb0f02) (w 0x59e1098a82806f 0x9da1eac63303f5 0x21fc14d849d0c86 0x2c0c1b283b510be)) (q (w 0x107c21183b90776 0x1194233846907ba 0x1d5c42c816b0702 0x211c42987c50d46) (w 0x176c29d88370fba 0x3742a280cd0172 0xdc2a088bb01ae 0x4640c387810236))))) (q (q (q (q (w 0x204c2448830806f 0xd964608b028537 0xed61b383610855 0x152a319c06503fd) (w 0x223c4ea4643830e 0x1d3233fc9b513b6 0x1dd235ac7490912 0x141415d851305c2)) (q (w 0x192432286c911be 0x14e4203894504ea 0x2c441948479136e 0x28cc0dc80b90682) (w 0x37c4d98239030e 0xa6c08484250232 0x5ac4e44479806e 0x1094195847913fe))) (q (q (w 0xa6c0c38a330212 0x37c4d982390172 0x26da23cc0370232 0xa6c5888b3d1446) (w 0x15e42e889b68ddb 0x109421785a112ba 0xb3c4ff86ed0682 0x141c15d85110942)) (q (w 0x1b2446f86f90a0a 0x9d4324864511f2 0x8e423c89b513b6 0x61c51985db0372) (w 0x1ad406f89b30172 0xdbc1cb8463019a 0x27c423383831462 0xdc08c80d701ba)))) (q (q (q (w 0x11e435e897288f3 0x27c406f8467009e 0xdc08c80d701ba 0x19142bd862688f3) (w 0x276c2e88275136e 0x14e427484a7136a 0x37c4d980b9099e 0x52408c842307ba)) (q (w 0x11e41f3829b0652 0x5ac4b846ed806e 0xc742d884f68dfb 0x27fc26786ed0a72) (w 0x73c51881490dfa 0x96412f81830596 0x92c0aa815904b6 0x2e40c38a33045a))) (q (q (w 0x3744f880df1366 0x108c20f83dd01ae 0x60e01b84790232 0x1e0408d85db1135) (w 0x13b400646ed859e 0x167a276c9e105de 0x26dc2bd896f0df6 0x58426784d109da)) (q (w 0x26d44ed86ed04ee 0x11a4167829b0bb6 0x28ec13082b289db 0x172c57b46fb8b62) (w 0x1bb44de89fe8e43 0x61c51989db09da 0x52423287210df6 0xb240e7804f038e)))))) (q (q (q (q (q (w 0x33405c8183059a 0x3744f880df1366 0x464211841f01ae 0x60e01b847907ce) (w 0x26cc11c82cf13d1 0x13b63c086b50236 0x26da13fc4e904fd 0x15d428885bd1582)) (q (w 0x237c4c985050576 0x9d432486450d92 0x1bf44ff827f13b6 0xca451881490372) (w 0x11941b7837d0706 0x2e414d81871466 0xf7406b80dd13e2 0x8e41f38423083e))) (q (q (w 0x26cc23c818312e6 0x9fe01b811901be 0x7be0f381ef00a1 0x129c37e853913fd) (w 0x11ec0c38a331462 0x264c2ba857b136e 0x2e44ed82750c8a 0x60c4b9823907ba)) (q (w 0x7bc4da80df1366 0x27c423c827f08ba 0x46406b803701ba 0x122459f876a8ddb) (w 0x1440b5805f11fe 0x1bb429f850913fe 0x28cc08d85d103de 0x27c427686b5030e)))) (q (q (q (w 0x117406680d701ba 0x26dc23f847b0af2 0x19144c985750af6 0x2e43c089db04ea) (w 0x60c4b9823907ba 0x26d408c80df1366 0x17e13f803708f2 0x15d20f7c2d713d1)) (q (w 0x23744b182751572 0x46c0f789b689db 0x13a44ff41ef8f02 0x9e4146816b0b6a) (w 0x1bb60c38a3304ea 0x13bc59f81670ee9 0x264c2ba85790b5a 0x11fc4f086ed0c8a))) (q (q (w 0x17c276866303de 0x60c4b9823904fe 0x176c23c83dd083e 0xa6c0c38a330236) (w 0x37c4d987810172 0xdc08c80cd0d6a 0x20dc2448818806f 0x16ac50c856880bf)) (q (w 0x118402f8429136a 0x144c1ee857b0512 0x82c0b0836f0a22 0x141c28185770ae6) (w 0x1b244b181fd0402 0xaec32b8655089e 0x1e0401b810d00c2 0x61c51981b90536))))) (q (q (q (q (w 0x8431e418385ae 0x61c0c1822d16aa 0x12843c08037021a 0x18044df418393fe) (w 0x6e416b81831366 0x61c519803700c2 0x25842bb418393fe 0x18d436289930a0e)) (q (w 0x26920f7c4a1137e 0xfac2318b31072e 0xb34165825b0496 0x1844d981ef035e) (w 0x61c5198781006e 0x10a40118a1284ff 0x114409b4479885a 0xc744da834d0856))) (q (q (w 0x11a407f848512de 0x27c4036804d08ca 0x43423c83e70bb6 0xb3c4db80370f02) (w 0x845698288869b 0xb2c12382cf069a 0x9fc08d85db059a 0x19a44db818312e6)) (q (w 0x15dc38787070dde 0x1e04086847907ba 0xd364ff84a1006e 0x1e0408d85db0611) (w 0x16ac2b444ed851a 0x13b42de85a1136a 0x17c215828d085e 0x144c011828906ca)))) (q (q (q (w 0x79c0f0816106de 0x804283850313e2 0xd340d7804b03a2 0x19a448586c90df2) (w 0x15dc37786eb0e1e 0x28cc03085db04fe 0xfac1ee829b030e 0xdc3c0810d08f2)) (q (w 0x25cc4ff84a109f2 0x1e8a0f3c9b70306 0x8b416682c90096 0x61c0c1897303ce) (w 0x60e27c89b7006e 0x114402f81670d69 0x220432f895d0a6e 0x10bc4df86371112))) (q (q (w 0x8c145842b1366 0x6bc02589f10042 0x46c2ed822d059a 0x27fc0c38a3300c2) (w 0x60c51889b707d6 0xdc3c0810d08f2 0xd4424e880e83cf 0x2ab426a84c7065e)) (q (w 0x119414b84690b8e 0x11441bd805f0d6a 0x16042c181090a6e 0x9cc0a083150956) (w 0x235c2bb857512ba 0x246444088dd0d72 0x18d431b863b1326 0xb3c4d9816b137e)))))))) (q (q (q (q (q (q (q (w 0x46c2ed82c90516 0xa6c0c38a3300c2 0x28c44db83dd13fe 0x840d781e70306) (w 0x27c4011842b085e 0x43423c83eb0096 0x279a13fc781006e 0x22044ae844d0a6e)) (q (w 0x55412c825f0c6e 0x1844d9824b137e 0xfac4ff81871466 0x11e40c18a31136e) (w 0x10bc01b8781021a 0xab44ca89b4852f 0xa24120828d0012 0x10ac217827f052e))) (q (q (w 0x7244f880210046 0xa6c2ed81af0096 0x28c44db83eb07ba 0x1e0408684790306) (w 0x222a13fc1e7006e 0x8c02f842b085e 0x11a419b89f10a6e 0x1c3c37c870712de)) (q (w 0x27fc2ed857b0aea 0x79c4db83eb07ba 0x28c413f82cb059e 0xdc08684790306) (w 0xe7428741e78f02 0x1cfa14bc37b08ca 0xa5c1948109076a 0x9fc0f389b5052f)))) (q (q (q (w 0x28c425283e70536 0x1e0408684790306 0xa5c51841e7806e 0xf9c14d84a50306) (w 0x1e0401b810d08f2 0x8e44ed89cc8307 0x9fe0c38a3302d6 0xa5e0cd80210cdd)) (q (w 0x9fe4da857b04fd 0x60c0d786530401 0x26cc0b5823904fe 0x79c4b982d7052e) (w 0x61c5198061136e 0x11e41f583dd13fe 0x60e01b8781021a 0x19fc263842f0a45))) (q (q (w 0x227429b805f09a6 0x26141398a310c92 0x5ac03089b513b6 0x26cc11c8a3313fe) (w 0x11e40c383eb052e 0x25cc01b8781021a 0x15d41da8a2483cf 0x28e44c983290212)) (q (w 0x26141398a310c8a 0xf9c1ee829b00c2 0x8e451989ff02d6 0x61c1f582971366) (w 0xdc3c0810d08f2 0x9fe0c181e712e6 0xca408483b50b69 0x7be0dc81ee865f))))) (q (q (q (q (w 0xa341978a391462 0x26cc11c81e704fe 0x28cc0308973052e 0xf9c4ff829b030e) (w 0x1e04086847907d6 0x1cb20f3c183006e 0xc2c51782110912 0x198416789f100e6)) (q (w 0x119426d85d5009a 0x46c2ed847b0a5a 0x9fe3c081871466 0x12c23287210595) (w 0x16b401189f1009a 0xca408483b50856 0x11e41f583e70536 0x79c01b8781021a))) (q (q (w 0x152c250827e865f 0x61c1978a391462 0x43423c83eb13fe 0x9fe0c180370f02) (w 0x28e423d83450a95 0xcbe13f8183030e 0xe1438289fb08c9 0xdc00280730046)) (q (w 0xcbc0c1829b0f02 0x142425185d0869b 0x23a21b2c2cb0592 0x7641c8857d0afe) (w 0x15742ba8165095e 0x8b40ff886d0ab2 0x2224439870f12b2 0x6bc32f8665059a)))) (q (q (q (w 0x84c4ce830b027a 0x134c3218365059e 0x18408d85db00be 0xf744ff81871466) (w 0x9fc4da81e70306 0xa6c1978329069e 0xdc086847907ce 0x68c078427f8f02)) (q (w 0x15a4006844b0452 0x173412d82f3026e 0xb34165847f128e 0x1b4026804b08ca) (w 0xfac0c3834d13e2 0x230413f853703ce 0xa6c1978329076a 0xdc086847907ce))) (q (q (w 0x167a0c1c1830f02 0x14e40c141a38af6 0x1cb4244872883cf 0x9fe16589728453) (w 0x10b4214834107b5 0xf441e488f0865f 0xd043828136869b 0xa6c4f0847b08fe)) (q (w 0x1340c1846500da 0x9fa1a0c781006e 0x7f450781b9059e 0x1b8c36c890b1232) (w 0x28c41a089b7142e 0x176c23284690a7e 0x12c026818300c2 0xd340c38a33042a)))))) (q (q (q (q (q (w 0x14005806d0452 0x9fe01b81e700be 0x272c0dc853f1461 0x8403082d716aa) (w 0x27c40398229042a 0xa6c0c1832f07d6 0xdc13f8781021a 0x61c51981e700be)) (q (w 0x6bc2d382ca8683 0x1b8c334890b03fa 0x144c26784d10ab2 0x25cc29f8a310292) (w 0x46c2ed89b70682 0x854011802100c2 0xfac4f880730452 0x43414d8183065e))) (q (q (w 0x17c01b827f0f02 0x17e0c38a3303ce 0xe6456085a50b9d 0xed419489e108ca) (w 0x8c0108149099e 0x27c402f853f0d42 0x9fc19783e707d6 0xdc086829b0306)) (q (w 0x8e40f7405f8f02 0x60c16687848307 0x14cc48286f70d26 0x2ad44988147028a) (w 0x43403085410a8a 0x17c040807d0f02 0x8445624037806e 0xdc0c388f680bf)))) (q (q (q (w 0x79e2a08826821b 0x1e0408d85db0dba 0xf442438037139e 0x8a6054811883df) (w 0xffc05282690165 0x14c4cf85d70216 0x224097847f0a22 0x1b1430787690a0a)) (q (w 0x18d431d82cf05aa 0x209c0dc81fd133a 0x46c2ed836f06fe 0x9a623f846480a7) (w 0xb544ce81b903cd 0x14c134876903cf 0x176c49681ef105a 0xdc4e787810236))) (q (q (w 0xf440868215090e 0x8a423b83ec80a7 0x7be01b846708ca 0xa3432c8997144d) (w 0x5ac477890d0c0a 0xdc41187810236 0x233a13fc10d042a 0x209214dc0db01aa)) (q (w 0x1f4413f83418a8a 0x23b40f783810536 0x7be01b8119139e 0x7fc13fc16b0681) (w 0x285c371890b069b 0x25e21b2c37f104e 0x9c3a583b90db6 0x8a41fe88cf0192))))) (q (q (q (q (w 0x176c1b2846708ca 0x2e408689cf0f02 0xd9601b882d0232 0x26741ccc1af00a1) (w 0x1da424282e9073e 0x38c232812f07fa 0x14005838108ce 0x46c2ed87d106ca)) (q (w 0x46408689cf0f02 0xfb21b2c037105a 0x119c23283db87fa 0xa6c26dc3810947) (w 0xd94284c0d509db 0x273c029811903de 0x43410a8487006e 0x15143cf405387a2))) (q (q (w 0x7be1db84670156 0x12721b2c6830591 0x118c1b68469085e 0x134441683650156) (w 0x22c4e98a17005a 0x222430788d70dae 0x85441185db0c76 0xd34243882707a2)) (q (w 0x46c2a08215090e 0x23cc0f787d100fa 0x273c08680530102 0xdc24381870f02) (w 0xdc2a089ce869b 0x1f440c1834086db 0xedc2334183904e 0x24b41b68182893b)))) (q (q (q (w 0x20447981ef069a 0xdc4e7818700a6 0x79a029c487021a 0x273c3c0811b0bb6) (w 0x60e0868213006e 0x8b44448a8f0599 0x176c0b388fd0cbe 0x14243e841e78426)) (q (w 0x1f9c08c80b903ce 0x4c43a587690306 0x14c39580790266 0xdc4e787810236) (w 0x462029c487021a 0x9fc0fd41838a12 0xb3c185865f1112 0x8b443a834083cf))) (q (q (w 0x60c3e881e70592 0x46405c811b0bb6 0x79e27687d08307 0x7be002800b01c5) (w 0x4344e781830f01 0xdc0298061090e 0x176c47c83688307 0x9fe16582cf0236)) (q (w 0x29c13f827903cd 0x6bc0fc82cd045a 0x4344e787810306 0x18408c80b9090e) (w 0x20920c1c03700a6 0x127c25f84d1099e 0x7ec283855d02c2 0x199444486c312b2))))))) (q (q (q (q (w 0xa6c08c41e78cbe 0x3e40438b6083f3 0x32c305861900d6 0x1f44001c5f70006) (w 0x540b580390136 0x19440fd82bf0576 0x176c185865f1112 0x43447a87810236)) (q (w 0x21e01b87fb0f1e 0x7e40f381670fa1 0xdbc1c083b307a2 0x4c4134874b0e56) (w 0xb5c3b4882d025e 0x464412808705aa 0xdb441381b90a8a 0x1841098183125a))) (q (q (w 0x46c2ed848700a6 0x43401b89cf0f02 0x27d41db822880a7 0x273c029883b0ba6) (w 0x11fc1348463006e 0xb5416b876b1076 0x1192043c2cf00a6 0xdb441a418388d2)) (q (w 0x222408681fb0372 0x14c5ac830b0cbe 0x176c04387810236 0x7e62a2883283cf) (w 0xdc4e781e702d6 0x14c3e98053021a 0x26c001811883cf 0xafc0308039002a)))) (q (w 0x23d40fe82bb03f6 0x1e4c3fe810d006e 0x197c328888903ce 0x46c0298b590616) (w 0xe2ed80870f02 0xc0dc85411069 0x14c0868037139e 0x7))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,7584079931),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(25,977373487780929670),(27,1761375),(33,11677712430),(41,7584096351),(47,96718788498635595790417937),(49,100949106390483070995275783),(90,534854176828931903333271257224),(99,123617129618052972596756514),(104,1040450275608486035),(116,100953275899617768179892303),(132,1121521666105204940),(134,778286),(156,80273610948643),(161,91819019944070),(162,94018043199622),(163,98416089710726),(164,1917155),(165,14905419600110310195234),(166,92918531571846),(167,95117554827398),(168,99515601338502),(175,194620672491619),(179,96718788444590201238716441),(183,316946804240815001831766958102),(184,10846928735012546469894),(185,10847144907794660253702),(186,10847144912192706764806),(193,1654877),(194,1035923583082487942),(195,1433695),(196,1035927981531652230),(200,7302553858654636807934968194465862),(205,69520097640890996886749318),(209,13872528072909483999288),(223,2028384577127457100133599765872650),(224,2150183021712667094620374800023562),(225,10994736881380184383498),(232,1053937981860438154),(245,66498447071048940081250442),(247,963870386017198219),(252,13892370528),(272,2271877479334687806636249575604240),(276,14161174670),(287,11289668611578937106450),(292,102266796671155),(293,100067639189650),(294,102266662445202),(302,16644964481),(308,16980197533),(311,114852675792889122701271132),(331,69520097640890996886749327),(333,963870935705796694),(344,1121523315305160857),(352,4722789853673566847002),(382,1103503417425625244),(385,136905573728345),(397,14794739153262386675778),(407,1040456872678277270),(410,846851935645522180025751257095),(411,15772385419),(413,15089945614031377539106),(414,1139544862318362829),(415,11437508292489815449622),(417,972895730502123655),(418,1139547061341618381),(419,972895730904776839),(421,977398780709625990),(434,9335106446426121814154),(438,1925215),(442,1486230763086635018),(443,827043686533885356516693344326),(458,941365585442832528),(459,1720525),(460,909805199450791979),(472,977399328853983289),(474,128107534688406),(489,1026937277300465809),(490,1445681871819456550),(493,121510397894802),(498,1522263958689046546),(500,14765695123),(503,1121523865060548665),(519,1612398074985767010),(528,38687655585709916623675414),(549,1026940026482163865),(551,3481903),(553,136354006221005),(554,2596428236361126799470541478166560),(555,13355924648406880313355),(559,15906521293),(570,307039356319737415769300418588),(572,8486470663288824971407),(576,1139536064882999453),(584,33615965075103633936962293803352315611877976113218),(590,14094557327),(593,14362951826),(594,1884387),(595,1080994218401956012),(601,1441220604195176496),(606,13318999609771288756258),(621,117661636903051),(624,7627077366491404415415201427030088),(625,13282196222757367775272),(626,13282196226605859799080),(634,1080992019110232232),(635,1117024664621220008),(637,1950085030084952102),(653,6490987641057296454916116553629728),(656,14610325769466728251436),(658,13429788193594314162220),(664,8892375593004521857169),(665,113809252540462),(666,9298226494919463903404),(693,13652112894997371207764),(695,1080994218402029740),(708,13724936103172250435636),(711,136355885252788),(712,138554908508340),(733,152227352245898735853438927594419108287899711962807457989662466120),(750,28455207006),(761,14351864145614343323654),(762,1666400589724663858),(763,14499438098204019736582),(764,14315123789751604543522),(765,14942159955973048975366),(766,9335174027361922941128),(767,15089887040847405711394),(769,75264635363109006095352008),(771,3547451),(772,1035929630799093894),(774,3318031),(776,3547409),(777,3186967),(778,3318039),(779,3186971),(781,3318043),(782,316949224232501754411876810784),(783,14647165183078376472610),(784,14794739135668052885538),(785,14499591248083033849922),(786,28992077918),(787,229255959691314),(788,3186983),(789,2150183023526277184971203076702218),(790,97021019827457707991564320),(791,1040450275608289415),(793,11142189231282564939793),(796,20335034462),(798,8486326530506415587462),(799,112443752373287389384835154),(803,684627416971264024),(805,3547447),(806,614054529363309102598229131288),(807,3350841),(808,3383611),(814,80273610948675),(820,3547457),(821,3187043),(822,2028448957264014187361744988487686),(823,837770147146154130),(824,14647165200672710262850),(825,1630361895557636173),(826,14942313105852063088706),(827,15052993570294320398402),(828,3318099),(829,316949223642192432152898175001),(830,80273610948709),(832,3187019),(835,13652221056713162055778),(836,3481935),(837,3514703),(839,3187027),(841,1035908187906162790),(843,3383639),(844,3449175),(845,3514711),(847,2596388618048186536256528225402902),(849,1080944184179867760),(851,103916064104594),(852,2596428235151942711924780267995153),(853,4722789854223926706202),(855,702641815480746012),(859,197370122616914),(860,3449191),(861,842273197890289810),(862,102816552403090),(866,3416427),(868,3481963),(874,1116972981198831736),(879,139104060407989),(880,14020102025498287636533),(882,3121523),(883,3039535),(884,3039595),(891,1053922586415644778),(895,1026942225639637192),(896,16616688737389691836617105506075492358),(897,34155733486843123370377230),(898,1026938926232289433),(900,25569525854),(901,4722929496601989464156),(902,129205234262155),(903,3383667),(904,15200693646216236204092),(905,28186771550),(906,316950433453554853060027416670),(907,28723642462),(908,824256598411174023),(911,8412526043962317013138),(912,134705007198397),(927,1135044010866049236),(942,11806492700365767835677),(958,851250704625827872),(960,1310815),(962,837749804301860922),(964,16617155289764583561958767352223170594),(966,927821796849270862),(968,963869287847886934),(970,80273610948704),(972,20106703344301110340738612848971055138),(973,7822338331537795268742),(979,1053958323832209555),(981,21542994014),(983,1135006073687965820),(987,1139547609419415733),(1074,783705507583754289),(1075,13429788191944845393964),(1076,95667176218673),(1077,12322934001327489499206),(1078,196819561537603),(1079,196819561537571),(1080,125359158403281),(1082,31131869222131182101413910),(1083,1117019159009239136),(1084,1117019161626460249),(1085,69518842983037269615321177),(1086,576512433376854048),(1087,1117024659184681049),(1088,3449209),(1089,316949224232528772708958593056),(1091,1117012018828288152),(1092,3383599),(1093,13872496542763753201752),(1094,27717009502),(1096,4722789852024635015190),(1097,4722911482202540408888),(1098,4722803383716721328160),(1099,4722803383716452892704),(1100,8855473062466563088465),(1102,3481959),(1103,1914086473058533414),(1104,38690090862213657397018712),(1105,6490997537324055928356931486810144),(1106,4722875449008146071632),(1107,4722875446808451612720),(1108,11142297321521979711530),(1109,2515288693821595256373964144181282),(1110,11806492730052581908512),(1111,20871905374),(1112,1080949679992578107),(1113,8634040113378721489070),(1114,11142315338119512449038),(1115,911162559004888571988586995760),(1116,1020099166546597750554042433568),(1117,14429905038),(1118,1396182408629731366),(1119,936862535503691847),(1120,118211527385238),(1121,139104596893867),(1122,1121523864993988761),(1123,14429716633),(1124,1950091627960025114),(1125,87971198582838),(1126,13892968608),(1127,963850593868234838),(1128,7895994673756424421462),(1129,6715258910908740976686),(1130,15200693644016407478328),(1131,3514721),(1132,2892097),(1133,2744623),(1134,3449143),(1135,3416379),(1136,851266649558089786),(1137,12483305530),(1138,16912490592),(1139,1134987379708313724),(1140,2028448957264014187371642338213922),(1141,14765646029),(1142,16980238541),(1144,657604169670852686),(1146,14362075215),(1148,3383607),(1149,4464634531777025081376),(1152,16980418780),(1153,10738606219),(1154,819735405792378934),(1155,1228833),(1156,4722789847626051534862),(1157,3547439),(1159,1117010367546572857),(1160,1040432131183337622),(1161,1139536064883097800),(1162,1117010367546597430),(1163,316941969755201819257287737366),(1164,3416445),(1165,14429839495),(1166,136351656443961),(1167,13892968598),(1168,13892845707),(1169,14315123807345938333762),(1170,16980418748),(1171,11745362059),(1172,10738671763),(1173,29319919527920163138961440),(1174,117660227199034),(1175,118761685434515),(1176,824241204979908742),(1177,11745280139),(1178,1414163272303042586),(1179,38687840053155601924227086),(1180,12282232979),(1181,871548477895258300936702566480),(1182,3383631),(1183,2892111),(1184,16711983288),(1185,2031745),(1188,138548934582331),(1189,563001633689305117),(1190,1035930179346415677),(1192,13208413754460270542886),(1194,128649773473888),(1195,842274297670213779),(1196,3481969),(1197,1026941675883823304),(1199,11806492698715896414225),(1201,3449203),(1202,968389381894357081),(1203,10537345174),(1204,14429692057),(1205,128656954998922),(1206,1053957773270835338),(1207,14020102025499160313916),(1210,454634856505791655805331191643960242651202),(1213,8855486620552901755047),(1214,1135037413930401964),(1215,12550873269),(1216,1163297),(1217,1163287),(1219,1053945129088696458),(1220,1085497268139327537),(1221,17115838850114959986196219847254360074),(1222,2170465435547780508135207559380998),(1223,13872528070708245995576),(1224,5608490317826732245016),(1225,3416435),(1227,1121521666105114777),(1228,11142315338119445266446),(1229,15200693608278453911569),(1230,38687840053155602192662542),(1232,1630361895893024810),(1233,139102985822317),(1235,1135028616293875868),(1236,1396148323836420118),(1238,9298280541963283005641),(1239,136349642858551),(1240,9150422825756194070571),(1244,1720413),(1245,761939),(1246,11437445227251558113302),(1248,1117005962520502327),(1249,963884129509826655),(1250,13208332681418425950255),(1251,1360112928539418638),(1255,14362984543),(1256,11806492734450561318944),(1259,11806492736649853075488),(1260,122105677195626758332022818),(1262,1666385743700254775),(1263,12282232985),(1264,139103523545288),(1265,1139536064144818376),(1266,14430060691),(1269,16980263069),(1270,38690238422652149052342320),(1271,2974007),(1273,139103523389640),(1274,134704537428114),(1275,139102986403949),(1276,4280131072690821414986),(1278,1950091627960090666),(1280,1360112928807854094),(1282,1135020363916157006),(1283,106389641527148872540094481),(1284,15772303567),(1285,131953073455153),(1286,131951059410991),(1287,114852675792884724251983932),(1288,13892903047),(1290,8486470663288824971398),(1291,111225898334040836727767088),(1293,100616455241779),(1294,1116994424494465176),(1295,129758144315562),(1296,1121523865061097589),(1300,136903694032953),(1301,139104060383445),(1302,119311374639250),(1306,7896156823134823178374),(1308,16980467917),(1309,136905573990569),(1310,4722929499349828960312),(1311,4722803383716721393696),(1312,1139544860908822701),(1314,316941969755170293510409076768),(1315,13356005721448725102666),(1316,111225898334040836526432333),(1317,134702725243050),(1318,9298280537014742220980),(1319,84122707042446),(1320,111225898279994892151955529),(1321,84122707042443),(1322,9335151511563212128460),(1323,12550750269),(1324,111225898279994892219064399),(1325,871548476862227118711013711904),(1326,27918336094),(1327,38690238350587407785787421),(1328,203423812059186),(1329,4722803383716721393689),(1330,100616052613262),(1331,8486475169637500305608),(1332,113810192122001),(1333,111225898279994891749154864),(1334,8486331036855090659496),(1335,13208413754460270772294),(1336,824256049930616982),(1337,14020628948305098539068),(1338,931005869658613443843792371808),(1339,116009685147786),(1340,203424416038962),(1341,100949475365906288218857546),(1342,103366643802251),(1343,4464634531777024884761),(1344,14765711507),(1346,123617277192007761833295906),(1347,990879889489035403),(1348,576512433108418592),(1349,1053937981860438159),(1350,203423812575348),(1352,145657470096019569166547312004427082432546),(1353,1486230763086635051),(1354,828762948696940713),(1355,1802323),(1356,203421664575570),(1357,203426093613138),(1358,13318999627365622546498),(1359,13318846477486608433158),(1360,2271889873848535090615370251567138),(1361,87970997739655),(1362,14765727957),(1363,1802315),(1364,15906603213),(1365,113811735707783),(1366,20771479616325677961960456857401491490),(1367,1310743),(1368,911162559152462534475478999119),(1369,626472924366164552817562976456),(1371,38689795628729639025369120),(1373,4722929484504072847392),(1374,38689795660247137419395104),(1375,1035943925054292115),(1377,1040433780786086023),(1378,11806492736649853009952),(1379,118761685926041),(1380,1053963272909848714),(1381,13466573562360965169186),(1382,8634067136076064604364),(1383,11806492721256757395481),(1384,13761721467540317995042),(1385,1441253594174554144),(1386,1116992766971658265),(1387,972895730301067417),(1388,12322848430735546228806),(1389,67963555842068352477073370509482319890),(1390,1139547610493149365),(1391,1310735),(1392,123314123368387317909225538),(1393,1067481768373346442),(1394,10738647055),(1395,616564265785070719723181252782),(1396,1139547609687875765),(1397,9150404798711757217846),(1399,576524530555273298),(1400,4722888959257205260370),(1401,842273746773524627),(1402,968376736504135827),(1404,1121523865061089449),(1405,1121523315305275561),(1406,134702389682322),(1407,1062978719843696715),(1408,139104597016685),(1409,125358352974024),(1410,4722929484504072912944),(1411,10537279630),(1412,13892821137),(1413,114852675792881974466011165),(1414,129205167079563),(1415,1116992771535577142),(1416,139103523455176),(1417,11806492736654013800480),(1418,14315123789751940145186),(1419,13429788193594314203180),(1420,11806492700365566509081),(1421,14905419600110645796898),(1422,12550840490),(1423,4722789853673432547357),(1424,819754099772031030),(1425,98416425296010),(1426,123617129618052973133660194),(1427,139100771664029),(1428,10268860558),(1429,1777877),(1430,7748560355297534009482),(1431,14564368594),(1433,1950085030084952078),(1435,203423811911730),(1436,109417084343102678267330634),(1437,14429610126),(1440,842273747042099351),(1442,98416425255046),(1443,9187311815254539993232),(1444,114852675792886373519163437),(1445,14429716627),(1446,842273197621657739),(1447,8486470661086043594886),(1448,1396148323836420134),(1449,11142315338119512449062),(1451,11806492700365230940177),(1452,62128850198577),(1453,1666395640982986834),(1454,6862837375892594237487),(1455,15369437304)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2512262,get4 s2512262 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2512262 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa2414280db1689 0x1e540558286810f 0xe040438a1114ee 0x14c4e7846508c6) (w 0xa0408c41e7806e 0x7fc0d78061059a 0x119a13fc16103f6 0x21c06a838107b6)) (q (w 0x176c18543418512 0x222432f87810236 0x273c0f3834104fe 0x2d6401b8003125a) (w 0x46213fc10d00a6 0xb24123828111e2 0xd04508827f059e 0x14c4e788f503ce))) (q (q (w 0x79e01b8003125a 0x91c13e89c30231 0x136a13fc037139e 0xdb408c81d101aa) (w 0x6bc0f1899d00c2 0x9fc16482cd059e 0x46c0c385db03ce 0x2d6408689cf0f02)) (q (w 0xdc001892d00a6 0x9fe055849c83cf 0x23c4001892d0592 0xdc47a89cf0102) (w 0x9fc478434180a6 0xdc47a89cf0102 0x15040e8427f80a6 0xd0413f82cd03c6)))) (q (q (q (w 0x24b44e7818700fa 0x136a13fc0370006 0x78c0e883418016 0x29c353434d859a) (w 0x79c4e78187069a 0x24b413f811906da 0x7e20c3c0370006 0xb2c11681af10ea)) (q (w 0x46405c81870592 0x24b40f387d304fe 0x273c0298b590006 0x20da001c10d006e) (w 0xc01b8829090e 0x14e0b588328007 0xdc4e7853b0005 0xde0b081fa8007))) (q (q (w 0x43611782db0575 0x286a0c3c4a10a05 0x96c12641e782c2 0x96e250857283f3) (w 0x157213fc3330759 0xf1422a434d8792 0x14c3e943698bda 0x6860d085ae80a7)) (q (w 0x18921b6c5ed14b1 0xede16b83b393fa 0x1fb400680090f09 0x32403f811687b7) (w 0xf6e00783da88ab 0xb1224ec24b0591 0x72c0a2449f8496 0x1744203858e89db))))) (q (q (q (q (w 0x32408c45098baa 0x4cc551450f80fe 0x160617982ca8a47 0x7441ce853d094d) (w 0x169e46185d30ba2 0x5222dec07f0231 0x20622edc4cf0a7e 0x932300c3c707a2)) (q (w 0x5f433746058156 0x18662a38a148c1f 0x1fc03b807b0021 0x190e4b68b3a8c77) (w 0x72c48d814507d6 0x37c4984653839a 0x195e06f81128cab 0x37c03680731261))) (q (q (w 0x198604281188cb3 0x1ce233fc97f0939 0x12c16546838af6 0x92c16646a1822a) (w 0x45459182c88d4f 0x1b0e25087d88d6b 0x129a350c6a10d69 0x2a44b5439d873a)) (q (w 0x1ad60058113094f 0xe762e8839d0ba5 0x16bc2d8836712f5 0xc7c4bd85b48db3) (w 0x101636c8591080a 0x64c12a838f0f11 0x170c2e0855703b6 0x6422e0c5e10ab2)))) (q (q (q (w 0xf1424c46db8666 0x1b8e26985588dbb 0xbbc2e846ed8426 0x258c2bb46fb8b1a) (w 0x1d0600187aa8dfb 0xca22b3c5670b9d 0x1adc26143d987b2 0x178428988a48d6f)) (q (w 0x6a41b384f68ebf 0x6e428141a98b56 0x16ae46d81fe89ef 0x23923bdc4690ba9) (w 0xa4c54447818be2 0x17723c4c12b0be2 0x1d323cfc4a1113e 0x20e221dc4350876))) (q (q (w 0x1e8e21d8759086e 0x1ece40f84450e95 0x20aa302c25f0c09 0x20323ddc7a30f66) (w 0x170a3dec749086e 0xd8453346e58dca 0x29c12647bf884a 0x16d23e0c289050a)) (q (w 0xb32212c42506c2 0x35412381190406 0xb2c0e58b448f87 0x27dc2ad47c58592) (w 0x21ce36b87c988d2 0x21d63ee83c50f9d 0x2412058c0b101e5 0x1c82079c0c30192)))))) (q (q (q (q (q (w 0x12dc29a4721880e 0x221625a897a8a6b 0x1eca14dc0df0535 0x32c079443b8876) (w 0x1ece2f28ac481e7 0x285a298c3d70a61 0x3c38f488f8bc2 0x226e2ef896e8e3f)) (q (w 0x148a44fc5e1141d 0x121c49d45238192 0x230e19089ac914b 0xda246dc5df1625) (w 0x17b436e43698912 0x1bb62f386ec8dbb 0x1092472c5f1159d 0x1c5614425889a))) (q (q (w 0x23ce2f68ab091df 0x228236cc9410db1 0x177c51e48a18bce 0xcd6245833491eb) (w 0x19ea47bc4af1559 0x4ec4c5467b8bd2 0x1e66256879891fb 0x1c5247fc5f114c5)) (q (w 0x17b452847158bbe 0x22962f188a4921b 0x1862496c5e11491 0x122436e46198a92) (w 0x9be2f3826e8dbb 0x2d3202fc5e500bd 0x17bc0b3493b8016 0x19ee095867a82cf)))) (q (q (q (w 0xeda4a2c5e51575 0x17bc0b743b78bca 0x220e2f7888282df 0xeb2248c5e70921) (w 0x121c19983c700ca 0xf6e3f683da890f 0x260a4a3cb010ab5 0x77c474494f80c2)) (q (w 0x257626987dc92a7 0x5c24b0c4a10989 0xf1c39c401d803a 0xf1c3b34171903a) (w 0xf74230496d8e3a 0x25c619984c688c3 0x25ce12680070309 0x25de40e833310ad))) (q (q (w 0x7e24bcc17f0db1 0x7e61448285014e 0x25ee42b84d310c5 0x2d3a4bfc0d50231) (w 0x5ec3e0498581b2 0x12f625e84e29317 0x2656043817d0285 0xf2639683c9101d)) (q (w 0x24006800f0da9 0x15ec416499f9096 0x26ae23f85d2934b 0x174a01ac36b0069) (w 0x5dc14149ad93c2 0x26d606982869367 0x26de425857b109d 0x3c36a857b11cd))))) (q (q (q (q (w 0x26fe4db8009001a 0x16424e1c2410e3d 0x15ec43049c987fe 0x196e310865a9397) (w 0xb2a4e6c4d30b3d 0x273e16689c305e2 0x940bc89c3050d 0x274e19d8676804b)) (q (w 0x10a4216835f0dfd 0x1bfe16782c686bf 0xe74284856f0b1d 0x8400f82888a13) (w 0x15be12085908043 0x14222c7c0d9050d 0x1c2444d45098482 0x1b942b945918bbe))) (q (q (w 0x1b962f282d70472 0x2642384c2ef0591 0x191a4c8c40d01ba 0x174a4eac0d501b6) (w 0x240a249db9482 0x243c649e7801e 0x27a6409800f001a 0x27c640a816b0f9d)) (q (w 0x128427b86e90ae5 0x7ea4fdc2390dd3 0x9ca373c5730dce 0x12840b584f713de) (w 0xfcc54e49ef8472 0xd540ca84e5071a 0x132428385770ae6 0x6e44f781fb098a)))) (q (q (q (w 0x1b2444e844f0942 0x9cc32289930c92 0x1f6a322c16b0472 0x2252324c7cb0372) (w 0x243ca49ef8bd2 0x424fec00d001e 0x3c00486af0246 0x17a444b49ff801a)) (q (w 0x22be4578b509407 0x27f2507c00d0021 0x2434949fd9062 0x284641f800d001e) (w 0x1892509c16b16a1 0x17842ee44fb89f6 0x7ec01d8700942f 0x7c089470183fe))) (q (q (w 0x286e109830a9433 0x254511c23704f1 0x1e042c68942944b 0x265606a8994944f) (w 0x1da2517c239076d 0xc0a4d5c82d1356 0x12d42d643038af2 0x17945824a318972)) (q (w 0x28de14a8a889467 0x170a50ec1591439 0xc240a5859903ba 0x11bc247867511b6) (w 0x2974334891912de 0x25be220843d0c4a 0x239251ec46b0ce9 0x123c2e24a41854a))))))) (q (q (q (q (q (q (w 0xb945424a438af6 0x29462bd888a9493 0x44a52cc57b1141 0x110433a46a18d42) (w 0x7b41654a63887a 0x280c28a8a6283db 0x155e2ee89590aae 0x298e237846b0ced)) (q (w 0x28f252dc44114b5 0x33c1444a3d88de 0x540ba4a778302 0x5ca0bac1fb03fa) (w 0xb4459240198032 0x84c18588ad05a6 0x15642cb85c282e7 0x17e431481749507))) (q (q (w 0x5d41fc888a950b 0x242c21e8629147e 0xb4c31286770bf2 0xa7c18581b902e6) (w 0x23da0b9c8ad0546 0x1dc08a41758546 0x29bc00e84c49513 0x1b24281401d89a6)) (q (w 0x148630f8520951f 0x2a762898a8f142d 0x247a464c8c90c49 0x2ab647c89a90172) (w 0x1d2a1a6c21f0699 0x1cac46781271252 0x46c03b807f00f6 0x25ac2508b369563)))) (q (q (q (w 0xc4464ab5904e 0x2aee3a083089573 0x207a560c2d70bca 0x16bc21784d106d2) (w 0x128437285790b62 0x20a440688270a26 0x243c29e85490a86 0x1f9c3e88ac1051a)) (q (w 0x2ac408a4369904a 0x151c1b486e58236 0x135c51e814a86d3 0x2ac628988f3121a) (w 0x280a560c1610411 0x207c001882b0f76 0x1264288877a9587 0x199c4ac88d70ab6))) (q (q (w 0xf2c4e9477b8cca 0x16261f9858893a7 0x2092314c6290bf1 0x2982562c4a10a8e) (w 0x1344674a618af2 0x9a4494811508aa 0x30c4684acf825e 0x20b2468c113022a)) (q (w 0x18921b4c369159e 0xa4c55d4acf8006 0x2bb63e883690e96 0x2bb257bc5f1103d) (w 0x2342576caf70dca 0x2c1609788d188aa 0x224a3a0c7410619 0x20a2449c0030f76))))) (q (q (q (q (w 0x2c8e10f8b138a7a 0xc40f872b0f12 0x2abc4484b258262 0x2c9411c82930006) (w 0x44c05081069663 0x45403f807b119e 0x1f441b4874b164a 0x156a050caed059e)) (q (w 0x1284343436987a2 0x118c00f8a348d0f 0x21f251ac113022a 0x4cc001872b1646) (w 0x1f9c050876905aa 0x150c55a882495db 0x2e408c807b0a8e 0x1c3c11c8aad1352))) (q (q (w 0xa4c184865f11f2 0xb543e88aed0e96 0x2863f380a10ed2 0x1b9405088d11469) (w 0x8e435540a195ee 0x1c3e09981148dcb 0x4942a48ab71019 0x1d2a468c003103e)) (q (w 0x1f443f38b051662 0x11a44688b1291f3 0x2bdc47c87690142 0x23462e485ac8143) (w 0x20a216ec2dd0bf1 0x28d641288f98a72 0x1caa556c2131289 0x49409687691612)))) (q (q (q (w 0x1fec4b788f4956b 0x207c16b878f1042 0xc4168a330bca 0x209c0dc8a2e92df) (w 0x28cc107896e945f 0x20ac4878003105a 0x25be3f380a10f72 0x131c1d683c109c9)) (q (w 0x28940fb80c10036 0x8e449a83b704f2 0x2c542ff86130d82 0x83c106828f0526) (w 0x1e3c41089450612 0x1a2c0b5859305ae 0x181c32586690e2e 0x179438986b90c4a))) (q (q (w 0x5ac56f81fe83ef 0x184e2f286251216 0x46c30983051425 0x184e2f286250c96) (w 0x184c4a2821303ed 0x7de4128541101a 0x17cc034853b1019 0x8dc58a80391052)) (q (w 0x43415f82010426 0x209c0dc81fb076e 0x1e3c41087fb03ee 0x181c485816b05ae) (w 0x4362f288250c4a 0x7de31286690a35 0x1314264835509c9 0x8dc51286aa89cb)))))) (q (q (q (q (q (w 0x28d211bc6250c96 0x20b44a2851b8426 0x1a141aa83768c27 0x147c28e85ff097a) (w 0x23e41e2855d0ab6 0x20845198291051e 0x1a2c25d85930f1e 0x179444686d70e2e)) (q (w 0x2ad4406851b09f2 0x20b408684bb0c26 0x207c4b7882d145e 0x1ee43e887e70006) (w 0x58c139410d8142 0x6e41d942998532 0x18943258a1286ef 0x84c29b88288767))) (q (q (w 0x52c2fd801303fe 0x9e441381b70362 0xa3c11c83770576 0x242c3258a130522) (w 0x2974312823711be 0xc3c788210ff6 0x1f440b5881f0be2 0x8de05087b90fce)) (q (w 0xc3e888af0fcd 0xc1a28dc81f0be2 0x19a415d851f83ea 0x8e452e862511be) (w 0x1ee43e887e70a36 0x207c2f880030142 0x16242bb451b921e 0x1bd40af85898ae6)))) (q (q (q (w 0x184e2fc85ff0cd6 0x9ca355c291051e 0xaec0d886ab0a3e 0x237c4c986690c96) (w 0x8e41bb8a5d0c4a 0x1f443f3878f1042 0x4342dc80a10f72 0x164c40f85f10006)) (q (w 0xeca11bc2370a36 0x2641f243b38be2 0x264c2b985770afa 0x141228dc67914ba) (w 0x1045618167162e 0x3042fd80e50256 0x57c0dc82c1012a 0x185433586d30a36))) (q (q (w 0x5a40a585f90bfe 0x19a43258b510532 0x297431288910d8a 0x20843fd83b30472) (w 0x2843dc87d10f1e 0x17c4001810d0b72 0x8dc16882d3103e 0x306487882b0fce)) (q (w 0xa662ba85791355 0x6dc00985fb0132 0xbfc0a581fb03fe 0x8e45a882790522) (w 0x18944c9890b0c96 0x20843fd816b14ba 0x17c400185b90f1e 0xb4416982cf103e))))) (q (q (q (q (w 0x2d4c355409985aa 0x8e4169827305fe 0x146e23f89f68767 0xa6228fc0410a0a) (w 0xb0428f85fb013a 0x1bd42c4815f0372 0x52c2fc85ff0cd6 0x192c1d9816902c6)) (q (w 0x189436289931216 0x1fec04c823914ba 0xc2dc878f1042 0xb4c167881f0be2) (w 0x164c16a876905a2 0x1f443f382370182 0x26608680a10f72 0x232a050c1b103f5))) (q (q (w 0x2904184874b0236 0xc135888d0cbe 0x1f9c16b881f0be2 0x306415882d0132) (w 0x232a086ca3d1635 0x16442398769025e 0x20ac06082a50e96 0x207c001809904d6)) (q (w 0x3063f3882d05ae 0x8de311869d088d 0x1e4214cc3d707b1 0x7da1d9c227044a) (w 0x1afa0fbc5f114e6 0x13142728355147a 0x7da1ebc4a10f3e 0xb5c2f8888d0e0e)))) (q (q (q (w 0x8643708ab083ef 0x7dc4a286d70e0e 0x20344138513111a 0x15242a18829104a) (w 0x20843fd853d0a8e 0x207c2f880030f1e 0x10447e43d985ae 0x1ae415f850707ae)) (q (w 0x181c107820d0d8a 0x2974389823d0466 0x6e41bb8625128a 0x209441384a103ee) (w 0x1fec41485390a6e 0x207c2f880031042 0xf643dc859305ae 0x1f9c1ec87b9155a))) (q (q (w 0x306060882d0006 0x2640fbc26b1195 0x1b6412f840487af 0x4ac1eb874a87b3) (w 0x30640f80c10236 0x111e13182610ba1 0x28fa28fc4a10aed 0x223445c461588d2)) (q (w 0x189606288ce8c47 0x86416886290039 0xc3418484a1043a 0x2234389865f0d72) (w 0x9ac3c78821104a 0x1f9c41585f10132 0x13d41b385b0803b 0x2b8227acadd0b1a)))))))) (q (q (q (q (q (q (q (w 0x17fc44b8a3f0796 0x2bbc2da8233085e 0x135426b81d30ae6 0x13143c8857909a2) (w 0x1f040b081770db2 0x15343c788210ff6 0x1ae452e89930132 0x19ae3f388250e26)) (q (w 0x149233cc7ab1159 0xf340b9469d9596 0x14920b9c8b90796 0x84c43e46ab871a) (w 0x197c37c81728dc3 0x5ce10985f1111a 0x1a723d5c36f0771 0x141c0fd838d02ca))) (q (q (w 0x1774362844f09ee 0xb4c16884a114ba 0x16e43c7882110fa 0x22be3f381b90a9a) (w 0x23e61c686d30a49 0x1df24b7c5f110f9 0x1bd42c4477d8be2 0x23f42ff823d1357)) (q (w 0x22d40fd818f007a 0x264c227830d0a0e 0x29742ee865f0d8a 0x20843fd84a1111a) (w 0xb4c16881b90f1e 0x164c2dc882510fa 0x27de41388290426 0x229a509c5f10c71)))) (q (q (q (w 0x2b9445a48a789a6 0x1b142834a259216 0x1d2a517c4a114ba 0x28ce08d812b03ee) (w 0xb3c44688731129 0x203410983c512de 0x14dc2a087b91052 0x2762439c5f10a86)) (q (w 0x21f4151829f0aae 0x203400e83c509a6 0x151c2a48829104a 0x20843fd87b90a7a) (w 0x155e41585f10f1e 0x28bc2ff88f909ed 0x83436282330942 0xddc43e8a5d041e))) (q (q (w 0x20843fd882502e6 0x17c404c826b0f1e 0x23e63f381b91056 0x23e429c86e11051) (w 0x22e22abc5f10aae 0x741e2888d05fe 0x151c2a48829101a 0x20ac2f887b90a7a)) (q (w 0x4d40fb401d8aae 0xa94032874b0e56 0x2643f3830d116a 0xfe41c7879891f3) (w 0x224c51f8a030b46 0x1cac09881f70f76 0x203447c821105fe 0x197c37c844f0a76))))) (q (q (q (q (w 0x5cc44685dd1052 0x1e3c41087fb104a 0x17c4001809904d6 0xb44169882b103e) (w 0x5ce3f382d50ed2 0x22e43bd888911f1 0x20a44068213078a 0x740b985390a8a)) (q (w 0x155c16782d50ed2 0x16e42f887e71056 0xc40f8873104e 0x19ac2c68946803b) (w 0xa344468ac50dae 0x17c43be877b061a 0x5dc3e04173878a 0x2b142c6866a83ef))) (q (q (w 0xc2414685b10aaf 0x223444b865f085e 0xf142a388270be2 0x152440682cf1052) (w 0xc439801d0a7a 0x155a335c81f0182 0x11a418485d3051a 0x17c444688950cbe)) (q (w 0x144448686768aaf 0xb4433985d50676 0x1b5c362846907ea 0x297444a88970aae) (w 0x20843fd888d158a 0x20943f385f10f1e 0x20341e281730cd6 0x14f42a385491052)))) (q (q (q (w 0xc40f8873104e 0x13920b9c0c1003a 0x23f42abc5ff0d82 0xdcc11e82330d72) (w 0x128451783770e26 0x834414853b101a 0x209443e8213041e 0x17c43c788210ff6)) (q (w 0x1ee40dc801d0b26 0x21cc41387e702e6 0xb3c001881f0182 0x14541fa866c847b) (w 0x1b7424d809b06b6 0xaec15f855d0ab6 0x1a4328895911ae 0x197c332866700ce))) (q (q (w 0x84c1e2830b133a 0x14e42a28829101a 0x20843fd82cf047a 0x1ee40dc85f10f1e) (w 0x21cc41387e702e6 0x8f6001881f0182 0x2974362851b09ed 0x13da28ac7e70942)) (q (w 0xdc436282330d3a 0x12845178a5d06ee 0x83428a876905aa 0x14ec457880d041e) (w 0x208441289f70a9a 0x1f9c0dc85b90f1e 0xdc3e04515904e 0x174c2c68a130ca3)))))) (q (q (q (q (q (w 0x242c328466b8426 0x1b7427486ad15ba 0x1da433584690902 0xc2c45682d5051a) (w 0x203410983c50ef6 0x145429c85451052 0x5cc3dc81b9047a 0x208c4398827003a)) (q (w 0x17c400180990fce 0x207c51980c1103e 0xa543b0401d8132 0x5ce10889d08183) (w 0x10720f2c1e50215 0xc3211ec30f0626 0xbaa28ac2910436 0xba43b342eb8cb6))) (q (q (w 0x196e19989c48ca3 0xcb421983c1122d 0x1ca41e28734865b 0x82c43e46018c02) (w 0x101e203856e8cd7 0x11623bdc88d1335 0x16c42d7840306ce 0x26bc56a87428807)) (q (w 0x21ce00689e68efb 0x1204194852d0ba9 0x224e0b589088903 0x22be11282270e3d) (w 0x23a247cc3c5112d 0x2426219843108e2 0x251e027850b15c5 0xa124b7c21314d5)))) (q (q (q (w 0x564125499b8286 0x1dd41748860935f 0x1b7446c88ac93b3 0x11c4236867691b3) (w 0x27de17185fe93cf 0x16ae0b585ab04fd 0x284e25884ad0b39 0x31e4f380c70611)) (q (w 0xc340b0828d0511 0x22b44ec4a3383fe 0x270c38449d98612 0x29245314a35801a) (w 0x240078a0e94d7 0x266e0a3899a941f 0x8024d8c9b110b5 0x84c51b46398c72))) (q (q (w 0x95c2e14a738bd6 0x1b862f786e09563 0x252a55ac3c513d9 0x4b438e4ab7824a) (w 0x5ac4b84ac3824a 0xa5421a85a292e3 0xccc2644acb8be2 0x205c289881895ab)) (q (w 0x17c4096887c95c3 0x306060877695c7 0x267a4e0c9c10f9d 0x17fa572cb21052a) (w 0x294c3514aed851e 0xbdc1ed4b219416 0x49458f42f785f2 0x2400786a285f3))))) (q (q (q (q (w 0x17c417c400d801a 0x211440388e885f3 0xf7c3364b1f8f4a 0x2c8e0b589608cdb) (w 0x214442c89cd10b5 0x1fd40dc885a939b 0x1fcc0dc8858964b 0x34c05a89b49663)) (q (w 0x2cd65ae87f2816b 0x2cde2c684030ba5 0x3259ec12b0ead 0xccc429400d908e) (w 0x1d24222881a967f 0x2d3622287f49687 0x283a3dbc2a90f6d 0x1114431472f8e5e))) (q (q (w 0x2d343a24a0f8eb6 0x2d4e2398776969b 0x2d563b384731039 0x2d6643084730ee9) (w 0x2d763ad84371059 0x21fa5a9cb5310c5 0x125c24c8b43078a 0x2d8e21b875296c3)) (q (w 0x10b2570cae11039 0xc8c22d442d899a 0x2d9647a8860899b 0x2d9e3fb81b910b9) (w 0xf2c1e6843f0ced 0x19bc014819a96d3 0x2dae214842b157e 0x217a4c5c1551315)))) (q (q (q (w 0x1a0c4454b6d96ca 0x1a0e39b88990e6a 0x134c46ac88d11a9 0x250420287c096df) (w 0xa6014818496e3 0x25ce53689730f81 0x2dce42c89cb04b5 0x1aa25bac3d1111d)) (q (w 0x144c38546a9842a 0x11944d384668e17 0x1cdc1b4885e934f 0x5c4239896c86d3) (w 0x1d5c21b882882e3 0x266c0c0808692db 0x2dde06d8aa2810f 0x2de632c80df022d))) (q (q (w 0x2dee39b80651035 0xd25bec07d0231 0x3344c840358356 0x264606589d48357) (w 0x9fa17bc2f505ed 0x17bc1a6427f8916 0x122e0988902869b 0x22b24eac0a70591)) (q (w 0x122452d48ad8bde 0x1b8e2f386e28913 0x6fa25ec4ad0979 0x12bc29041bf827a) (w 0x1a76257869c8a43 0x101246cc5f111b1 0x25041ec44059282 0x12262f4848887b3))))))) (q (q (q (q (q (q (w 0x5ca4b7c5ef12dd 0x17ac51b41738bd6 0x27b62f089ec946f 0x128a52dc3c704fd) (w 0x3540a24b7f809a 0x28144454b8181b6 0x214a502c819102a 0x1a0a5b9c85f16e6)) (q (w 0xc8c564468387a2 0x2b264b583ed07fa 0xa0a5c1c57d11d1 0x121c40c4b8582c2) (w 0x144c41a4b8790a6 0x2e2e344827e9713 0x6e459882150e65 0x2e3e2458794971b))) (q (q (w 0x2e4646a88f512f5 0x51a11ec23d0ff5 0x2e445b24b93848e 0x1f9c21a87e89723) (w 0x20ec21a882c8fcf 0x2e5e03d88ba972b 0x2e663e0819912e5 0x29b20fbc15503ed)) (q (w 0x2c043714a95952a 0x267c21a89fc9603 0x10d441b499f8f22 0x1fd25cdc85f1052) (w 0x5844a847e78fce 0x79c2644b9d8656 0x10ac1ee832b0aee 0x91c2c741e78852)))) (q (q (q (w 0x216c2898368973f 0x225a1b4c85f10c6 0x1a0e38988810d06 0x1fba0f3c4a103cd) (w 0x2e863fb87f314b2 0x21fc37c84d30345 0x2e444468879141e 0x2e8e06c892e8347)) (q (w 0x220a5d2c3c504fd 0xb3c3704ba7854a 0x2eae10981fa9753 0x1d5c3ad8a590ea5) (w 0x22b25d6cb91054a 0x2ebe24d86ad0cd2 0xa0a5d6c7bb1759 0x1f0e12380d50f86))) (q (q (w 0x1d4a31dc12d0c75 0x1be43ab875b14a2 0x29460d1888d054a 0x152a5d8c12b0e89) (w 0x24e25d9c3830702 0xeec45f4bb58262 0x91c06c863c917f 0x1c5412a8174976f)) (q (w 0x1d1c2bd86e10346 0x283c43f887b0e7a 0x2944222843d0882 0x144c2e041758086) (w 0x21b4437874f0eaa 0x10f443c8a0f10fe 0x1ae42cd8599088a 0x68c52886d70e0e))))) (q (q (q (q (w 0x195a0d1c88d0e26 0x68c2a181750236 0x4c432b4175975a 0x1f0c49986a28347) (w 0x32c31d81168b83 0x1cf63e186578236 0x1d3e3498a5911cd 0x2bca341ca530d05)) (q (w 0x1a0a304c9570c12 0x32c304874f120e 0x202c474468382ea 0x182606286088e9f) (w 0x28fc2348bb308c9 0x1dd4245873490f7 0x1a8c43d8125025a 0x1a0e0ba86090d06))) (q (q (w 0x277a43dc1331251 0x2c6c43e48e98236 0x28fc5318a3d1492 0x167426c88e912af) (w 0x1be42a48a0494a3 0x2816341888d11f2 0x46c32bc9290cad 0x1a0c0ba8a0514b3)) (q (w 0x11a454b8aee940b 0x216451f8af38942 0xa3439e4bad90a6 0x272c2a18bad16ca) (w 0x1a0e0ba8683140a 0x34c2148a8d0c79 0x1e8440288f68e7b 0x1d3a502c70b0e1a)))) (q (q (q (w 0x12bc0ef8a050f5a 0x166c2cc82a30ab2 0xb3c12a848d0796 0x84c37088b9115a) (w 0x197c0218441087a 0x24c2246c88d0dae 0x1234467859b81a6 0x19da246c4350c12)) (q (w 0x16443ce88031492 0x134c4bd84df0a3a 0x84c2ae855b095a 0x10f4246848f0926) (w 0x223436b80430882 0x272c39e8b9a891b 0x5d452e8993091a 0x1c52246c683085e))) (q (q (w 0x209441384d30a26 0xcec531826e891f 0x26d4146830d139a 0x50418a84ab045a) (w 0x10a41ee85710aea 0x236c2bd848f01a6 0x197c2208435085e 0x264c44687070df2)) (q (w 0x34c0f3426f94ba 0x215c5ca885d03cf 0x264c217854304de 0x296438986b914ba) (w 0x21641ee8af0891f 0x2e6c2a180d30852 0x123424788531396 0x12360ba8683085e)))))) (q (q (q (q (q (w 0x52c450857d0ce9 0x215c1e583cd05a6 0x280c37087ad1016 0x2942247c8e9155a) (w 0x201c43088531396 0xa8c14f848f0f4a 0x5d45d08b911426 0x123444686f90086)) (q (w 0x740698b6a891f 0x5d4247842f086a 0x1dc527448f891a 0x15ec2a985c28a3b) (w 0x182642b82d7128a 0x52c19d82d310f9 0x22841fc86750cee 0x1824269886d10de))) (q (q (w 0xa7c1e583cd1426 0x1be438386b90546 0x1c4c5c88a03147e 0x123c5d08a59111a) (w 0x21f2304c175091a 0x170c3cc81dd11d2 0xa7c237846b0b3a 0x2e442c886f90e0e)) (q (w 0x214c40387a5111a 0x182443082d71396 0x18260ba848d1742 0x19ba137c54304dd) (w 0x290a341c28b0156 0x215c3f7826f05ae 0x1c4c38386b912a2 0x584215832b111a)))) (q (q (q (w 0x34c21784290d06 0x18240ba8435003a 0x2162137c48f091a 0x9bc429879f0a86) (w 0x10ac195868302c2 0x10d400e80d30852 0x5d42478609085e 0x122c3514175891a)) (q (w 0x123654b841884df 0x123e16582f31469 0x28d2304c06d0231 0x1c6a247c48f038e) (w 0x134c44186a9054a 0x22641528bae8d53 0x175a354c6a90ea6 0x11a416786ed0a22))) (q (q (w 0x28fc43e86d70af2 0x175e109888d1142 0x175c3a982a50cf1 0x1eea33cc1750086) (w 0x2c9c09b471581be 0x44c036804b0e7b 0x191c38a874f8232 0x19e422287bb176e)) (q (w 0xbd4350467982ea 0x494095873b0e2b 0x19e60ba86790236 0xb240e781c70a11) (w 0x2ea40ba85098596 0x268c37648e98086 0x91c0a249519116 0x20524d1c2cb0592))))) (q (q (q (q (w 0x1a4c1e287a706fe 0x118c23289510936 0x11a4440895911ae 0x24ac33186650cce) (w 0x23a44d182cf0616 0x198e021821302ea 0x278415580310169 0x34c3124031891e)) (q (w 0xa0c4448036816b 0x21cc18582ab0cbe 0x208c16782f3035e 0x2edc4d182cd0e12) (w 0x23a405a8931048e 0x19e4021821302ea 0x19e201bc663086a 0xde01b811b13be))) (q (q (w 0x2234167865f11c9 0x2c251804f0596 0x1d5c3a780df054a 0x2b8a312c03702ea) (w 0x2c8439a8509059e 0x5d401b800b14a6 0x173a284c6250196 0x11a42bc84650a16)) (q (w 0x142e152867b11f6 0x21ec0308a0d126d 0xf5418546258232 0xa0c0b0862487ab) (w 0x142c3ab82ab018a 0x2e6c16782f310e6 0x268c1b282cd0e12 0x14243518247176e)))) (q (q (q (w 0xdc42381750086 0x46c4ef8b3c8507 0x1b8201bc0370506 0x1aa424585d7129a) (w 0x10c0ba80df0f76 0x11a434f4283806e 0x1426233846507ba 0x2052285c4350bad)) (q (w 0x14241c0850b11f2 0xa0c069801d086a 0xdc02181750172 0x180443486228507) (w 0x142e08c806d00fa 0xa8c14f84af12a5 0x1bb41e5886d10de 0x1b5c45c86b9115a))) (q (q (w 0x223438986e10cbe 0x24aa2ebc4d30426 0x188e234847f129a 0x1c6a141c2830a15) (w 0x4b409589df1206 0x2282141c2830236 0xf342eb843d0afa 0x142e0218213114e)) (q (w 0x41c15281350ea5 0xb3c4a68899115a 0x22343708a030cbe 0x84c3118463014a) (w 0x74062892e8afb 0x316217843510f2 0x5d428586930afa 0x142e0218283006e))))))))) (q (q (q (q (q (q (q (q (w 0x24e42bec9df0c8d 0xa0c285811b0256 0x10d4214801c8507 0xbe43ba450b885e) (w 0x232c0658b21025e 0x175e135843510fe 0x2e4311c4190039 0x1341ee81191176)) (q (w 0x28fc234846508c6 0x1a6c00587f30bae 0x175e14180370e2e 0x1cd43ab82a512bd) (w 0x189649c8bb5025e 0x2834331c1330ead 0x1dd416a82f91482 0x223432f89390c4a))) (q (q (w 0x10c2eb86a30fe6 0x9ba01bc283006e 0x4b43ba87351272 0xa0c01b811b024a) (w 0xa043358208806f 0x72c3e282cd059e 0x1a6c234848c84df 0x9bc00e8717147e)) (q (w 0x22ec05c80cb0f76 0x9be01b807b0232 0x17fc43e81df0dc5 0xa7c1fc86770676) (w 0x21bc5b788a10546 0x1ae436b84d310da 0x223437c8a130e26 0x280c51f83cb079a)))) (q (q (q (w 0x3c14689b28507 0x1c2416782f30612 0x208c12389a3016a 0x266a007c8cf0e96) (w 0xb3c184828d173e 0x10d4222800f1346 0x3e446865f0506 0x197c10c83cd018d)) (q (w 0x223443e8a03147e 0x209415589b4816b 0x62c05a843510f2 0xbd417988730ee2) (w 0x268c1668709059e 0x20f441f8693048e 0x3e007879d1006 0x142c2158b9d0d05))) (q (q (w 0x166c32340b581b2 0x111400e80b5018f 0x1ae4141842f086a 0x152440a40b58e26) (w 0x2d434980c511f2 0x9bc01b8175001e 0x54407282b4801f 0x2d6063899b029a)) (q (w 0x15f2062c11b124d 0x46c06280c78256 0x3c08d80371272 0x3bc01980ec818b) (w 0xccc2a488188067 0x2e44148b9b0836 0x1c5c08c88bb0d36 0x2e6a076c85300f6))))) (q (q (q (q (w 0x280c345842f01d2 0x1dc40c86010e2e 0x1a8c06a8119123e 0x3b6062803701da) (w 0x2cf2077c2cf15a5 0x314076811b0cae 0xdbc1cc4037806e 0x206c523850300e2)) (q (w 0x1542898ab50942 0x1ddc386836910b6 0x2adc36b86c5059e 0x218c4468a5d0dc2) (w 0x15642f821310aa 0x140c2c4851715a1 0x6bc0e7885b0942 0xb241658255045a))) (q (q (w 0x1b144c982cf115a 0x223452e86e10cbe 0x123c0c588490f52 0x215442580550b72) (w 0x268a02ac85f0f8e 0x1f1c02a86e1059e 0x2ab4431405590be 0x141c26084fa818b)) (q (w 0x206c42d89b110d6 0x11941b783810706 0x1a2c362877708fe 0x84c38b8a5d05f2) (w 0x3143fa885f0f8e 0x1fd442f87c710aa 0x28ba062c03700aa 0x206c1bf885b1362)))) (q (q (q (w 0xdbc1f5882b14f6 0x218c23f846508c6 0xbe4556868b0eee 0x1fd43e382130e2e) (w 0x217c02a80c50daa 0x2d4a02ac03710aa 0x8240bb848f139e 0x1cdc40d806f0dba)) (q (w 0x1a94105821f0a92 0xb2c167888d10fa 0x72c01b885f1096 0xa343e1406f80aa) (w 0x197c4d182cf0612 0xdc03786d5111a 0x152402a406f80aa 0x29ec45d801c818b))) (q (q (w 0x11a4232836f009a 0x5d6558830881db 0x31440d80ed0db9 0x223438b86a50d16) (w 0xdc037885f10aa 0x3b606a891e80df 0x9fc3dd80611651 0x31440d83c511f2)) (q (w 0x215441587170d16 0xdc03786d510be 0x3642a48b4e818b 0x15403786d5018a) (w 0x122c36a4055806e 0x4b43bb87371272 0xdc02a811b024a 0x156205810a806f)))))) (q (q (q (q (q (w 0x2d2037c12f13bd 0x13644ab40c5976e 0x23d446d859d0546 0x197c38988810af6) (w 0x1104086426f911a 0x9bc4a288db0b22 0xa0e446865f05ae 0xaae446865f1145)) (q (w 0x13c1b4c00b0945 0x102e16589a30733 0x128a246ca7d1345 0x9bc41644c18706) (w 0x106411e88250f1e 0x1c4c4b185f4847b 0x20b44bb84168afb 0x13c166822d0afa))) (q (q (w 0x166e38b869b0702 0x4e432e826f11cd 0xf743d3859b0d26 0x1be423184651426) (w 0x10c51f888d08d2 0x166c29e80368b37 0x130600584c08b37 0x1a4c09c865d04dd)) (q (w 0x14dc2cd45d78cfa 0x147c42e459b806e 0xb34116857d10ae 0x118c23283dd009e) (w 0x28fc389846912c6 0xdc29e859b018a 0x21f228fc0370a6e 0x236c16785c5021a)))) (q (q (q (w 0x1e3c3fd8821134a 0x110421a8b950816 0x15f644687070cbe 0x166e165804b1175) (w 0xb32312c51f0afa 0x11941ee804f1532 0x1c1c2e2846908c6 0x195e446871312c6)) (q (w 0x215c42e81e7141d 0xb3c18485990cae 0x258c2be80c50c4a 0x2234389865f0d72) (w 0x79e28f842f0086 0x26944138af30b21 0x2d22becb95104a 0xb3c2be8ba3172e))) (q (q (w 0x10d421781e7091a 0x2d601b85370a3e 0x2e406584190e95 0x79e34d804d0232) (w 0x79a28fc14706c9 0xc545c141e787ba 0xd3c2bb85750282 0x8340f383e70652)) (q (w 0xb34167822d10fa 0xa9428f804f0596 0xf743d3829f0546 0xd1448082ab1426) (w 0x1be44b1846308ca 0x1c5c3898469071e 0x10c51f8897111a 0xdc29b8037016a))))) (q (q (q (q (w 0x128429b882683cf 0xa7c58a868f0ad6 0x197c4b183090b32 0xb3c43e888d0e26) (w 0x102c412878f1042 0x1d522bec43d086a 0x15d4250822d136a 0xc24146859915de)) (q (w 0x223432f859b059e 0x21e22bac71312c6 0x11fc2ba883f0062 0x119c23283dd07fa) (w 0xc629b8445085e 0x1efc2bac3bb0ad1 0x11a422e85cd112a 0xc24105859914f2))) (q (q (w 0xb34167822d10fa 0x258c018804f0596 0x14ec44687130cbe 0x10bc021857d018a) (w 0x14f401b80b503ce 0x2e40cd4031806e 0x284c38b869b047a 0xf74021888d0df2)) (q (w 0xc4005804d1176 0x17d409f826e816b 0x2d9c517885c818b 0x236c08641e7818a) (w 0x1e743f788570f66 0xc3c1a881e7021b 0x225c51f801d082e 0x258c38b869b0cbe)))) (q (q (q (w 0x223437c8a130e26 0x8f62eb88e683cf 0xdbc05a81e707d6 0x11a4231846507ba) (w 0x2d60188043147e 0xc3c1a880c50219 0xf741bf841712ee 0x11a4509846308ca)) (q (w 0x197c37c869b12c6 0x1c5c3898a3f112e 0x316021801d111a 0x11941f583830479) (w 0x2d4062861508c6 0x1fc205ac0310086 0x171416b87ef16b6 0x165420740c58af6))) (q (q (w 0x12840698aef0856 0x31442b885d0eb6 0x119c23283dd08d2 0x1ae44468707085e) (w 0x1fc20f3c71312c6 0xc5425584a10506 0x4fe2fa8571027e 0x4fc18a84ab0219)) (q (w 0x11042bd80c50ae2 0x258c44687070cbe 0x268442e40c58e26 0x2d32086c85716ce) (w 0x11a4069859105ae 0x3141ee84630a16 0x1b140f3836f021a 0x10d400e844514ba))))))) (q (q (q (q (q (q (w 0xc402180b50a6e 0x2d601b853d006e 0x3163a986870ea9 0x43605c80d30c45) (w 0x3140868abf0335 0x118c15583dd054a 0x1c5c34d8a3f08d2 0x2974362871312c6)) (q (w 0xc401b80b50a6e 0x2e8c06f819a816b 0x2d421a801d085e 0xc601b853d0062) (w 0x2d6096812b0e35 0x31c08d80cb1206 0xc408d89390226 0x3161468b848063))) (q (q (w 0x19b2063c59b0815 0x8cc47e410d87c6 0x79e0408118827f 0x119211ec1cb0599) (w 0x91c1b2426f86fa 0xfac02689308507 0x37c50a811908ca 0xa2c06582b486fb)) (q (w 0x5340a181471336 0xfec566440f82a2 0xba444f450b88c6 0x1656090871a8afb) (w 0x22f22cdc0dd1545 0x33428e45d78462 0x474093871c8beb 0x16562ca873a8c2b)))) (q (q (q (w 0x20b2311c1ef0231 0x1da441388290afa 0x29605280b28afb 0xb32059c0dd03cd) (w 0x18542ca46258156 0x179c2ef88608b2b 0x8c00f842a8c2b 0x177c2f0885e8047)) (q (w 0x195e09687328bbf 0x2d12332c12b0ea9 0x195c41a466b81ba 0x1d34093872c8caf) (w 0x5ac31c40b5816a 0x13c457c46398006 0x180e51886028cdb 0x20d233ccb89106d))) (q (q (w 0x3841a146658cca 0x19ee10983068687 0x2cf233ec77d0619 0x194440e4687878a) (w 0x1cc40b587228ca3 0x1aa624586468d3f 0x1d24095862d02cd 0xc40788190f9e)) (q (w 0x19e633c883a8c5b 0x1f72376c8d70db9 0x20da384c85302d6 0x18b2386c775024a) (w 0x105a316c80f0be2 0xc24d44178006 0x125e00184968937 0x125224cc0030931))))) (q (q (q (q (w 0xc20d44958006 0x1076001841c8837 0x22e220cc0030831 0xc1d5471d8006) (w 0xeb600183ac8757 0xeba1d4c0030751 0xc4a543af8006 0x1f0e0018a3e8e9f)) (q (w 0x281a3e2c0031255 0xc47a47c78006 0x21a60018890907f 0x2972389c0030e25) (w 0xc38b486b8006 0x177600185dc8e2f 0xb02436c00315b5 0xc03142c18006))) (q (q (w 0x21be0018ad880c7 0x25d2074c00301d1 0xc021487f8006 0x223600189448087) (w 0xeda448c003112d 0xc3af43b78006 0x1e7e001879e8ebf 0x23fa44bc00315dd)) (q (w 0xc3c448998006 0x225600188948f13 0x1642450c0031141 0xc51b45918006) (w 0x22e60018a029147 0x285a465c00313dd 0xc54e48e98006 0xdde001837691eb)))) (q (q (q (w 0x2ab247dc00313d9 0xc43e48ff8006 0x24ae0018a2e90fb 0x224a27dc00309f5) (w 0xc2d548938006 0x232600188c88b57 0xbe2497c00316c1 0xc53942f98006)) (q (w 0x1b8600186e0928b 0x2e42372c0030dc9 0xc5b7494b8006 0x254e0018b6c92a3) (w 0x2352385c0030e15 0xc52f48d58006 0xc6001803092af 0xda3bdc0030ef5))) (q (q (w 0xc00740378006 0x23e600188f8801f 0x229a30ec0030c39 0xc28448a78006) (w 0xe00182aa8a13 0x12f2155c69b0835 0x25d62ae855b03be 0x10fe21f84430ced)) (q (w 0xeb2131c2630565 0x151c02149a18656 0x2bec1a584ce9347 0xe4c2ad434b89d6) (w 0xf2c35286d70932 0xd1e0708346899f 0x26960e58b410411 0x7ea44fc469113d)))))) (q (q (q (q (q (w 0x29240ba49b1831e 0x12620baca630bfe 0x2afc50a493f927e 0x4c408949b3800e) (w 0x6e43d98866936b 0x27360cb84bc9397 0x28ca4d8c9b11509 0xa224f6c6691216)) (q (w 0x10ac2da8361110a 0xc1a1b0c451055e 0x17ec0a5828f05a2 0x58c0b481b1036e) (w 0x19a448581ff03fa 0x280e48c886a93df 0x286a160c1b90581 0x6345244a0585d2))) (q (q (w 0x18f2503c30d0612 0xb3c44f463d8e32 0x227e02683688e33 0xb341238b7f028d) (w 0x1e42509c40b03c6 0x27f250bc01d15d2 0x17bc41b49fd8be2 0x19143e94a2f8be2)) (q (w 0x20bc3fe8833106a 0x56c4fe46458be2 0x27f2519c15d02ae 0x1e0437d85d105e6) (w 0x28ec0f18872946b 0x28d251bc5b104c2 0x17c44194a3b89e2 0x290e2f88834947f)))) (q (q (q (w 0x290c0dc8187147d 0x17c43e9418791c6 0x294611c87f2949f 0x27f2529c53b145d) (w 0x296632282ad0552 0x297652985f1101d 0x10a52fc5f1105d 0xf8c54f4a738a7a)) (q (w 0x19c00a813b0626 0x22d40fd84170322 0x1b1c48586990d72 0x164c0dc81870d96) (w 0x297c517854d1286 0xccc52184a1056e 0x7420c3ca5d147e 0x172456641918732))) (q (q (w 0x16bc1468a588d8f 0x14e42a689430b26 0x28bc29e80430a6e 0xe642d346cb91c6) (w 0x1b1c56685cd0596 0x1e045298a2f0a6e 0x1e0429786c70d96 0xe66517853714a6)) (q (w 0x6864a181a11469 0x14dc0a981910595 0xb2a297ca2f0a7a 0x172c29789fd03c2) (w 0x1e0437d81a1159a 0x28bc29b894314a6 0x7a436541e18732 0x7840c388e28a5f))))) (q (q (q (q (w 0x2bdc1cc85690416 0xc7c1a78367089a 0x14e44a1842f063a 0x28bc29e80430a6e) (w 0x276c2af86ca830f 0x28bc3c089e10b9e 0x2a5452741e19466 0x27ec3748569045a)) (q (w 0x16942d483290a5a 0x238c0f085790b16 0x28fc51989430f02 0x10c29b8a430a72) (w 0x7860c38a2f0a7a 0x28cc4f0826f130d 0x28bc29e87810a6e 0x14041b789f28733))) (q (q (w 0x8b42b986eb0d92 0x162c19484a10732 0x28cc4a187810af2 0x14dc5218539147e) (w 0xe660f08187145e 0x28bc2b285610341 0x250c51d85688343 0x2cac19445a7945e)) (q (w 0xe640d085a70a5a 0x28cc3c0818703c2 0x244c2e74187945e 0x250c2b485a506ce) (w 0x14445158a2f1466 0x17420f0c781030e 0x15943c081a10a5e 0x8e437341a1945e)))) (q (q (q (w 0x2e64527436782d6 0x10c47181b906ce 0xd9e51f84a10416 0xe6603285f10e59) (w 0x15cc377890b03fa 0x28cc517822d115e 0x278a297c20b14ba 0xdbc1ee8af7089a)) (q (w 0x1ae428385710cb6 0x18d431b86c51326 0x2a54527816b03f6 0x10c52e8a330a5e) (w 0x16342bc820b0a7a 0x7840d084a10b52 0x250c3c081870a22 0x14dc5218539147e))) (q (q (w 0x16ac57b452f945e 0xe1c1c880690212 0x27c118869d131a 0x16e42b885730626) (w 0x297c52e854d1466 0x4f451f84a10416 0x62c52780430366 0x14bc0d7858113fa)) (q (w 0x290c2bc85a906ce 0x28bc29c853d0a6e 0x14440f081a10b1a 0x62e3c08943030e) (w 0x1bbc485839903fd 0x5ac4fe82270316 0x28fc52e8a4f0b02 0x16a41b3820b0086)))))))) (q (q (q (q (q (q (q (w 0x15e43c089430b1a 0x7840c385110342 0x14e429e85371486 0x62e29781af145e) (w 0x2bda1b3c39914b9 0x584199828901be 0x1a241b381ff075e 0x15cc37786eb1216)) (q (w 0x62c54a822d115e 0x16a4250852f09fa 0x82c0d085790b1a 0x10c0c3851103c2) (w 0x14dc29e8a3f1486 0x28bc4a187810a72 0xa620c3ca5d1466 0x61c4388a2f154a))) (q (q (w 0x28cc581418b9466 0x290a0d0ca53072a 0xb3c29b82bf0372 0x6820f0c8e3145e) (w 0x61e0c383630316 0x16b20c5c28d0849 0x8945a342bf8f7e 0x12402681f1022a)) (q (w 0x27f42338385009e 0x172c14686450cda 0x16b42da80430b1a 0x294c29c85370a7a) (w 0x11fc23d85930a9a 0x28cc23189e109de 0x1264718781030e 0x1e0451384470b6d)))) (q (q (q (w 0x1244a141f1830e 0x25aa112ca2f07ba 0xbcc165804f0392 0x13c353436388ce) (w 0x14dc4b543678016 0xd8c4fe866d06ce 0x294c0f8822508ce 0x28cc23189e109de)) (q (w 0x28bc1ee8943030e 0x278427788d10f02 0xf744a18a3308c6 0x89651781870f02) (w 0x27f21cac537145d 0x294c1b183670cda 0x1244a18781030e 0x28cc4f084ef03e2))) (q (q (w 0x118c23d8395070a 0x294c3c08a2f1286 0x278427788d108ce 0x28bc0c3878108c6) (w 0x27e2024ca331286 0x16b451f85790942 0x61c52185110a72 0x1e04293836f1286)) (q (w 0x250c0c385ac86c7 0xe542e48464872b 0x28bc2af878106c6 0x10409f4363844a) (w 0xaec26285070136 0x181c44e86c903c2 0x6e418786ef0dd6 0x238c02186b70ae2))))) (q (q (q (q (w 0xbcc29e84a103a6 0x15e452189fd059e 0xcf429b86df0baa 0x139c2fe89e1147e) (w 0x250c26884ef09e2 0x4fe3c08a5f1466 0x17540f481a10ad1 0x1e0418e847b0a62)) (q (w 0x1c1406f82b28343 0xd74566842b0b6a 0x17540f485690a6e 0x54c0f8818714a6) (w 0x1e040d085fd063e 0x16b20f0ca331286 0x37c31e42b38b96 0x191455f83ed1176))) (q (q (w 0x14f42da8043051a 0x164c2a685390a6e 0x181419ec943030e 0xc7c0f082b30ba2) (w 0x61c51981a10bfa 0x68647187811286 0x92447184770679 0x61c0d089fd0cda)) (q (w 0xace4a1878103e2 0xacc2e7858b0679 0x6844fe866d0492 0xd8c09f81f111c6) (w 0x61c51782250092 0x261a0d0c7811286 0x14dc29e87a715fa 0x11944fe866d06ce)))) (q (q (q (w 0x7c40c385cf03c2 0x28bc1128049027e 0x6844a1878106c6 0x123c1a1814683c3) (w 0x172c33f82c90cda 0x16b42da87a71166 0x278423b85370a7a 0xd8c09f81a103c2)) (q (w 0x28bc0c387810092 0x1265198943044a 0xfa209fc5670b6d 0x1daa0a3c32913c2) (w 0x61e02487e90eba 0x1b5a0d0c0491575 0x2af20f0c55d1572 0xcc426141f18426))) (q (q (w 0x1d044ac88b6844b 0x1a6c20e42b38bba 0xcf602487168663 0x21aa1a1c2130e81) (w 0x12443e435d8c4e 0x122c43d88ce86c7 0x4ac3a583678a46 0x49440f4395903e)) (q (w 0xe641ca87688733 0x1cac096881e872b 0xb3c3e24395872a 0x2a1c23481030422) (w 0x1ee41ca842f01ce 0x2c141b3872b103e 0x44c06488cf008a 0x11609781151252)))))) (q (q (q (q (q (w 0xb3c01680b1093d 0x257c185808b051a 0x1ab410886690c22 0x60c1ca80490932) (w 0x13440683c7008a 0x184467807d0096 0x44c08a872b0192 0xf5c494836700de)) (q (w 0x207c58287b9025e 0x1160578104805b 0x16d2045c02d0e95 0x1772058c5ad04c6) (w 0x2ae438840e78d92 0x1e22081c5130bc2 0x260c21041058426 0x17b403083950e96))) (q (q (w 0xd0446741838426 0x19440681190192 0x60c594870f0e56 0x1843dc87d102d6) (w 0x98e55c86a48307 0x207a1b3cb690931 0x84c44941838306 0x1ee43e883998092)) (q (w 0x12444941838306 0xe5416786e087af 0xfa604c87b90d42 0x184407e80650111) (w 0x2b3c3708895101a 0x1da439583d10a8a 0x4143a5812f0266 0x1ee410985ed072a)))) (q (q (q (w 0x60c41287d107d2 0xa4c0454089903e 0x1d3c3a0808b8ed2 0x92a07ec7d1072a) (w 0xf4424c41058156 0xd0e2f783428307 0x207c1f4c3c50935 0x2ae2210c395085e)) (q (w 0x150c04444258092 0xd6451e881e888f 0xb9c2ad85590296 0x15e438585c305fe) (w 0x111c41385130b62 0x1243fd878f1042 0xa3c148890f051a 0x109438386d70fa2))) (q (q (w 0x11a44754447905a 0x108440f880d092e 0xe54223842f132e 0x1d2c48780491046) (w 0x109435287d10526 0x127e2a4880c888f 0x222210c0890842 0xac441244e78a92)) (q (w 0xbcc4338a170f3e 0x77419d85d50da6 0xd4c1b6855d0a22 0xf1424d823706b6) (w 0x11b423884e7101a 0x1e3c410809908d2 0xa3c14a83950ff6 0x111c21085b90dae))))) (q (q (q (q (w 0xa4c3a584250d4a 0x111e024890f0fa2 0x207c22386dd093d 0x10943528089072a) (w 0xa4c3a5802d0ed2 0x8b416444478fa2 0xb3c38988dd04e6 0x111c1ca865f0612)) (q (w 0x2ae404c87d10092 0x11a423044478092 0x20b4239857c88c3 0x12842c4449f8ed2) (w 0x10843c882b1104a 0x127c2dc82f305de 0x1d2c37a802d103e 0xa54147826d0676))) (q (q (w 0xc24185890f0526 0x1e3c4108099059e 0x111c2a687d1072a 0x1c1c352865f09f2) (w 0x139e024871312c6 0xe74412857904b5 0x96e27c81530562 0x11a43a085530931)) (q (w 0x144412d85d504da 0x6bc0e285030f22 0x15343e883950596 0x177436484470112) (w 0x108404c871312c6 0x16341ce425b8092 0x2b1412d439d82b2 0x153427c839d0112)))) (q (q (q (w 0x279c1e588ca84b7 0xb8c0a585ff0cea 0x87410c843d0882 0x243c451861d0612) (w 0x1fec3c788211056 0x108602487d1072a 0x126a1b3c3671131 0x279c221c3cd0886)) (q (w 0x86417185ff06ce 0xa4c3c48309043a 0x2084210825b0e96 0x1f441ca87fb0f1e) (w 0x139c352865f0092 0x4c403b810e84b7 0xbac12888690172 0x1e24184821d0432))) (q (q (w 0x1da4016874b0526 0xe543c7882104b6 0x26404482b70fa2 0x43e2dc865f0092) (w 0x87c1e887c90305 0x1241ca810f0e56 0x43e27386d70d4a 0x5d20c1c21f16e9)) (q (w 0x87410c83670886 0x1d2c1498789140e 0x20b424f8513005a 0x1fec3c78821021e) (w 0x111c2a687d1072a 0x1a9432f84f90092 0x12455c881f0e0e 0x5d61678362821f))))))) (q (q (q (w 0x2240878543104d 0xbbc52585d08113 0x96e0448b12821f 0x13921b3c1951541) (w 0x225440f442184da 0xc34174808a8887 0x22e3e883950616 0xa4c21f8a4911c9)) (q (w 0x11cc3b4802d0e96 0x1fec3c7882108de 0x3bc09f44478fa2 0x279a077c58b0ba6) (w 0xc24016876913ee 0x20ac48787bb0912 0x834223882d01de 0x1fec3c78821041e))) (q (q (w 0x208c14c87b9072a 0x11a40448829103e 0x3bc415402d885e 0xb407e88a3105a) (w 0x2ae4352865f0fa2 0x225423488230532 0x20a440f8891085e 0x96c1dd83950112)) (w 0x5b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,76472675234545006165819424),(4,1026919682631073927),(6,1080962878159519856),(7,41210936217144999832746000981840109600),(8,657604719695413264),(12,10847144907794660253719),(14,14362820694),(16,101167351849095),(17,118761685377159),(18,68915671629080378624761991),(20,1035937327380496551),(22,64685242908140326804439119),(24,74961887142613322904313953),(25,455612715245090992391564951686),(26,128103306305670),(27,74962256289190918019350625),(33,1425454),(34,8117288054694513631372),(36,129),(41,1035927976296177703),(42,9039895505146307911820),(47,11806479189566281744401),(49,12322888955985366491143),(55,12282208409),(67,1040432681274458250),(68,117659958911062),(69,96721961595359390979506224),(76,117660227911766),(80,11142099159290017587238),(82,954879131560116373),(88,9187523502580377649304),(89,14430101639),(90,10201727009),(96,1116992773615460380),(98,824256598410469415),(99,846779546564911238),(104,1040450275608486035),(115,2973824),(116,12323397936965059477583),(118,113811735830675),(121,84122774093878),(129,563013732679901244),(130,116010692018355),(132,1121521666105204940),(134,2028456387020017684960776139390982),(135,1139540460647653546),(156,80273610948643),(161,91819019944070),(162,94018043199622),(163,1139536063742148755),(164,1917155),(165,14905419600110310195234),(166,92918531571846),(167,95117554827398),(168,99515601338502),(175,194620672491619),(179,11806425144171730042905),(183,34154183757651457591156758),(184,76169927396920719559073873),(185,11806461172968749006865),(186,12683968544),(193,13577366650333239713809),(194,1035923583082487942),(195,11806753962473153822752),(196,1035927981531652230),(197,1121514518809747513),(200,1053959972227219627),(205,69520097640890996886749318),(208,4026990624),(209,118209782194321),(212,131957033476281),(213,118207634554904),(223,247605539200129040543652315146),(224,2150183021712667094620374800023562),(225,10994736881380184383498),(232,1053937981860438154),(240,576522881690370096),(242,8117414164281381068948),(243,13892763783),(245,66498447071048940081250442),(246,130304678666410),(247,963870386017198219),(248,38689795660247137419386912),(251,837770698043023529),(252,851282596503937190),(272,2271877479334687806636249575604240),(274,13208337187768711700553),(276,14161174670),(283,2434136767347830231678982132613144),(286,102816284008587),(287,11289668611578937106450),(292,102266796671155),(293,100067639189650),(294,102266662445202),(301,117659959418966),(302,16644964481),(305,2891904),(308,16980197533),(311,14765629579),(319,12322888959833724805134),(321,76473192009125538680692874),(331,69520097640890996886749327),(332,1085492868750647441),(333,100615448510550),(341,1932092624492609558),(344,1121523315305160857),(345,38690090848689662831493152),(351,75264635318065312367788238),(352,4722848400468722704410),(366,960671695881713977011655163933),(373,2515266397298923014271456770277404),(379,1139514620849135674),(380,53330273763357),(382,1103503417425625244),(385,136901546647641),(397,14794739153262386675778),(406,38689205287875036433350678),(407,1040456872678277270),(408,1932092074401251350),(410,103375480398456633684475911),(411,15772385419),(413,15089945614031377539106),(414,428),(415,11437508292489815449622),(416,14362992779),(417,62126165450784),(418,1139547061341618381),(419,972895730905047175),(421,5050891987919620723782104919621766),(422,1657386792259280913),(430,70376529477682),(431,8412710711340798935190),(432,75264487744112170787610774),(433,4026925088),(434,9335106446426121814154),(435,2271889873848535090615370587144226),(436,14362951819),(438,13577312604388730871887),(442,1486230763086635018),(443,4722848401019082522671),(446,8486493184035741163654),(458,14362001441),(459,1720525),(460,508963386433069070),(462,9335174029561348718773),(468,1504246261309063238),(469,1504246261309063182),(470,1504246261309030414),(471,1504245711217672206),(472,977399328853983289),(473,8892294512816187121750),(474,128107534688406),(475,68723436568618),(484,927820695659610193),(489,1026937277300465809),(490,38687840053155602192711712),(491,463901001410535438),(492,76171514195260712118804647),(493,837768498281513018),(498,1522263958689046546),(500,106390195001530327132397600),(503,1121523865060548665),(513,9187577548526832779416),(514,76171514195260712118812839),(515,9298262516566905512115),(517,963873686901153926),(519,1116993322700849286),(523,1540279456911474758),(524,1540279456911474710),(525,1540279456911376406),(526,1540278906820018198),(528,59822521210098784730594229708680224808),(530,413),(534,1040449725516800150),(541,117657945710681),(543,123314123386405014953541657),(545,7895782974883298410528),(549,1026940026482163865),(551,3481903),(553,136354006221005),(554,96218006102151),(555,13355924648406880313355),(559,15906521293),(560,13556752467),(570,307039356319737415769300418588),(572,8486470663288824971407),(576,76473450448206100000374941),(579,100949106403997718168330257),(580,12987052816778052313120),(581,10537279627),(582,846779546565206150),(583,9335079424828693086347),(584,4103505916690493054526937070523963172245274690),(586,12987084341976316444752),(587,12987084341976316444704),(588,12987084341976316379168),(589,12987084341976047943712),(590,846779546498138258),(593,14362951826),(594,1884387),(595,1053955572636999818),(601,1441220604195176496),(606,297137347494716228791800496162),(608,15772336267),(614,1117012018358452376),(615,124524082295749764014538784),(621,117661636903051),(624,7627077366491404415415201427030088),(625,13282196222757367775272),(630,842269349062525062),(634,626472924366146514227314466984),(635,13355929156955920621615),(637,576487143736950822),(644,61055476693919191173169174),(645,8634067137725466263756),(647,11745304711),(650,11806492698165737947153),(653,139100838666349),(654,96217536315537),(655,76473192009120588999245958),(656,277331515939561726010775109666),(657,10268844167),(658,13429788193594314162220),(665,113809252540462),(666,1135037413930541228),(683,487304290122605574901487157182466651111458),(693,13652112894997371207764),(695,9298262511619103187123),(698,1085497268139065425),(704,139100771688618),(708,112443752373287389384572978),(711,968375087236792467),(712,68727597662268),(714,85772108693537),(717,118208238592135),(725,255041945181199821217651351566),(733,152227352245898735853438927594419108287899711962807457989662466120),(734,11745280135),(736,594267742928275589939755794544),(747,1396182408629755942),(749,127558852591782),(750,3473536),(751,136355549028477),(761,14351864145614343323654),(762,118209245290641),(763,14499438098204019736582),(764,14315123789751604543522),(765,14942159955973048975366),(766,9335174027361922941128),(767,15089887040847405711394),(768,1080977169931051089),(769,9187577558973267247304),(771,3547451),(772,10067517579),(774,3318031),(775,6863013050369096958087),(777,503638508511075218679651362702857299361826),(778,138554572284025),(779,3186971),(780,968389380350853254),(781,3318043),(782,38690090848694061414940704),(783,14647165183078376472610),(784,14794739135668052885538),(785,963870386017124491),(786,116011027480723),(788,10884029392041627942946),(789,2150183023526277184971203076702218),(790,594273485251992125911155195951),(791,1040450275608289415),(793,11142189231282564939793),(796,4722830383870988599310),(797,788210208736026657),(799,112443752373287389384835154),(801,8634044615876420984970),(803,684627416971264024),(804,8633913996085943459883),(805,3547447),(806,614054529363309102598229131288),(807,3350841),(808,1135020366264647741),(809,118210050777259),(810,968374534997622918),(811,128652524994593),(812,968374534997680271),(813,108202661326189092844003375),(814,80273610948675),(816,7600842267176534622342),(817,1080952430986657816),(818,128653061865505),(820,3547457),(821,118209513709706),(822,1121528812863414441),(823,837770147146154130),(824,14647165200672710262850),(825,1630361895557636173),(826,14942313105852063088706),(827,15052993570294320398402),(828,1135039063197065312),(829,11806492730052850417711),(830,96723215973969597569564704),(832,3187019),(833,950361788238839958),(835,8855121755855695503393),(836,3481935),(837,3514703),(839,3187027),(841,1035908187906162790),(843,3383639),(844,3449175),(845,3514711),(846,307042983687456028022492430370),(847,8486322008206566809616),(848,12617998496),(849,1080944184179867760),(852,5792962266562240233496),(853,13429788193594314154028),(855,702641815480746012),(858,128656686186643),(860,3449191),(861,842273197890289810),(862,102816552403090),(865,1035927977034801206),(866,3416427),(868,3481963),(874,1116972981198831736),(876,9187577558973266985127),(877,59822521210098784730603259450071048264),(878,12987016787981905813536),(879,139104060407989),(880,62126433886240),(881,13577348635934797389872),(882,576493741612130330),(886,15827815375333176762400),(891,1053922586415644778),(893,1139547610761617589),(894,231453774987314),(895,102816283967549),(896,3367548648892260790728930442054176270729756678),(897,34155733486843123370377230),(900,8855473083357954695207),(902,131951865233441),(903,10268844174),(905,3440768),(906,139100771582109),(907,3506304),(908,14020520895449146466411),(910,124523824041332732282142752),(911,1026919683100868776),(912,16443482301),(919,810742502202146832),(926,9334894767896645533840),(927,1135044010866049236),(928,70372502667296),(942,11806492700365767835677),(943,563012083009781840),(957,576491541783379985),(958,136351656902713),(962,837749804301860922),(964,53330005327897),(966,927821796849270862),(968,963869287847886934),(970,80273610948704),(972,2454431560583041301546289728946210),(973,7822338331537795268742),(975,576519583088295974),(977,136349643120727),(979,1053958323832209555),(981,936862535235256395),(983,1135006073687965820),(985,1441220604195110944),(987,1139547609419407541),(989,136353804386393),(990,7896134288640320413774),(991,8597218685024632193230),(992,837770698043064486),(993,576514084792107040),(995,12987016787981636993041),(1011,1117010367815032890),(1055,68727597629496),(1074,783705507583754289),(1075,13429788191944845393964),(1076,576491542320398358),(1077,3408000),(1078,8296332496021207130562548075782162),(1079,1504253408134668358),(1081,1026919682631098536),(1082,8855364996965891448886),(1083,1117019159009239136),(1084,1117019161626460249),(1085,10268860561),(1086,70372771102752),(1087,55497419007051623021921723318199173186),(1088,3449209),(1089,36574175471422334782791712),(1090,1080992019110232231),(1091,1117012018828288152),(1092,3383599),(1093,13872496542763753201752),(1094,68723436552224),(1095,13577366650333239574576),(1096,576514084523606048),(1097,4722830383871055749134),(1098,576514084792041504),(1099,70376529608786),(1100,53332488683545),(1101,1711436585998450748),(1102,3481959),(1103,14362468491),(1104,544999334170386520),(1105,66524144861216),(1106,12987070831177098764368),(1107,4722911480553876881456),(1108,11142297321521979711530),(1109,2515288693821595256373964144181282),(1110,1441214006924009504),(1111,8892357563211104788625),(1112,1080949679992578107),(1114,11142315338119512449038),(1116,544988887132012576),(1117,14429905038),(1118,1396182408629731366),(1119,932356183070220359),(1120,118211527385238),(1121,1135044011470029001),(1122,1121523864993988761),(1123,14429716633),(1124,576493741612023834),(1125,544988887400448032),(1126,13892968608),(1129,6715258910908740976686),(1130,576527279736946744),(1131,3514721),(1132,34155733486838174024327200),(1133,1441220608355901472),(1134,3449143),(1135,3416379),(1136,851266649558089786),(1138,1441205211099496473),(1139,1134987379708313724),(1140,28455182449),(1142,16980238541),(1143,127006076756103),(1144,657604169670852686),(1145,111225787599529900205940815),(1146,563012083009732650),(1147,2535581007851665260734022372622370),(1148,4722875442959758254112),(1149,563012083009585200),(1150,2089335797133173826439968242941962),(1151,563012079788089376),(1152,16980418780),(1153,10738606219),(1154,819735405792378934),(1155,1228833),(1156,136129065544308750253478729796626371854365),(1157,3547439),(1158,13577312604388663763017),(1160,1040432131183337622),(1162,1117010367546597430),(1163,316941969755201819257287737366),(1164,3416445),(1165,14429839495),(1166,136351656443961),(1167,13892968598),(1168,13892845707),(1169,14315123807345938333762),(1170,16980418748),(1171,11745362059),(1172,10738671763),(1173,576519583088328746),(1174,13577366650333038239821),(1175,7140022271288023457899419850735648),(1176,824241204979908742),(1177,11745280139),(1178,1414163272303042586),(1179,38687840053155601924227086),(1180,12282232979),(1181,102816552444043),(1182,3383631),(1183,12359895043470191624224),(1184,16711983288),(1186,544997681010171936),(1187,130305953980587),(1188,138548934582331),(1189,623996742056120819229735452728),(1190,1035930179346415677),(1191,188431),(1192,4722911480553876947000),(1193,9298276037806114144312),(1194,128649773473888),(1195,4722929486155286315037),(1196,3481969),(1197,1026941675883823304),(1198,8855256877040266960950),(1200,1612347497450889254),(1201,3449203),(1202,968389381894357081),(1203,10537345174),(1204,14429692057),(1205,128656954998922),(1206,8855401009271242760281),(1207,13577312604388260962351),(1208,108202698242195238399959087),(1209,69520097645399546329940136),(1210,4103511361042210280158765329497078970909524002),(1211,9298194954321929101383),(1212,75264635363083714307678375),(1213,9298276032309361516649),(1214,1135037413930401964),(1215,12282126478),(1216,1163297),(1218,8486470661088258187398),(1219,1053945129088696458),(1220,1085497268139327537),(1221,1040433780853498025),(1222,2170465435547780508135207559380998),(1223,13872528070708245995576),(1224,100615448510488),(1225,3416435),(1226,828762948495401098),(1227,1121521666105114777),(1228,11142315338119445266446),(1229,828762946549137542),(1230,38687840053155602192662542),(1231,9150548929847785488473),(1232,1504311682318065678),(1233,1892398),(1234,56524034368044643432644747),(1235,138552156962972),(1236,1396148323836420118),(1237,123324084749819051956928562),(1238,1139544861445783740),(1239,100067572031634),(1240,411078048925822023393198867443441444667426),(1241,69521167655635012883234963),(1242,10537320593),(1243,138555109974133),(1244,1720413),(1245,761939),(1246,11437445227251558113302),(1247,9298276004824792498293),(1248,1117005969499996217),(1249,8412557571359201657000),(1250,13208332681418425950255),(1251,1360112928539418638),(1252,138554908500148),(1253,60486364449180741083376461566812971040),(1254,297137347494716231541116469282),(1255,8412557571358597644445),(1256,11806492734450561318944),(1257,18777373921608059924081185396179214370),(1258,103366643605651),(1259,11806492736649853075488),(1260,792357796324418884868403224608),(1262,1666385743700254775),(1263,12282232985),(1264,139103523545288),(1266,14430060691),(1267,123314123386407213708361757),(1268,927840490828922958),(1269,16980263069),(1270,1072111387911986396603986739214),(1271,589390329183402363656569190938310137233422),(1272,8486430115490425069607),(1274,134704537428114),(1279,564555065922452715531917860897),(1280,1360112928807854094),(1281,3121280),(1282,96718788498665282604367901),(1284,15772303567),(1285,131953073455153),(1286,131951059410991),(1287,9298275989428407902297),(1288,1035926881885814886),(1289,7896048737294931320966),(1290,8486470663288824971398),(1292,10738589831),(1293,11806492730052850343968),(1294,136351858401432),(1295,129758144315562),(1296,1121523865061097589),(1297,11437247068317056942099),(1298,130872123606985967155937327),(1300,136903694032953),(1302,119311374639250),(1304,16711983320),(1307,9187577552375257735339),(1308,16980467917),(1310,122408351372412926619615298),(1312,1441218407722090521),(1314,316941969755170293510409076768),(1315,13356005721448725102666),(1316,15089999657227509891106),(1318,9298280537014742220980),(1320,1080966172666945587),(1322,9335151511563212128460),(1323,12550750269),(1325,100949106403997718168084494),(1328,203426094538802),(1329,123315045737123898500644930),(1330,100616052613262),(1331,8486475169637500305608),(1332,113810192122001),(1333,2535548817784198423396314847182882),(1334,8486331036855090659496),(1335,13208413754460270772294),(1336,824256049930616982),(1337,1974318),(1338,931005869658613443843792371808),(1339,1040432681274515591),(1341,100949475365906288218857546),(1343,4464634531777024884761),(1344,14765711507),(1345,63145794043468081231188187460934246448),(1346,411078048925814595148352666896638757109794),(1348,11745362065),(1349,1053937981860438159),(1351,1914089222441812010),(1352,145657470096019569166547312004427082432546),(1353,1486230763086635051),(1355,1802323),(1357,203426093613138),(1363,1802315),(1364,15906603213),(1365,113811735707783),(1367,1310743),(1369,626472924366164552817562976456),(1372,3383424),(1373,70372771168288),(1375,1035943925054292115),(1376,792729753094307879),(1377,85771571437601),(1379,118761685926041),(1380,1053959974374490250),(1381,13872496536165609562167),(1383,3539072),(1386,13208332681419566997542),(1387,972895730301067417),(1390,1139547610493149365),(1391,1310735),(1392,9298240005716868702286),(1394,9150404814659709632569),(1395,616564265785070719723181252782),(1396,1139547609687875765),(1397,9150404798711757217846),(1398,123616354661145993307029538),(1402,968376736504135827),(1404,1121523865061089449),(1407,1062978719843696715),(1408,911200342474988358849300062256),(1411,10537279630),(1412,13892821137),(1413,114852675792881974466011165),(1414,129205167079563),(1415,1116992771535577142),(1416,139103523455176),(1418,14315123789751940145186),(1419,13429788193594314203180),(1420,11806492700365566509081),(1421,14905419600110645796898),(1422,12550840490),(1423,594245071879327059109264850984),(1425,13208350699117684908079),(1426,9150639005135377129515),(1427,139100771664029),(1428,10268860558),(1430,7748560355297534009482),(1431,14564368594),(1432,8855491099955487432747),(1433,1950085030084952078),(1434,8855274904080005603375),(1435,76473745533047689356681368),(1436,109417084343102678267330634),(1437,14429610126),(1438,1080947480969617441),(1439,8855473044873370263623),(1441,9150512885652569923662),(1442,98416425255046),(1444,114852675792886373519163437),(1445,14429716627),(1446,9150422813660022513722),(1448,1396148323836420134),(1450,9298086840441269624910),(1451,11806492700365230940177),(1452,9298239962829606887517),(1454,9298122867041077305433),(1455,15369437304),(1457,8486186877131357364311),(1464,623997044287575754777094971572),(1465,916151800548483178192161341490),(1467,100616052547719),(1468,968374535937212561),(1469,9150512881256066572303),(1470,13892763787),(1471,117657543237771),(1472,100616790794378),(1475,6774919088359350094986369808326673),(1477,15680196381248863199246),(1478,594281947880267333963476230187),(1479,707145415577878624),(1481,842273747645841542),(1482,1135024762164027481),(1483,118209782341771),(1485,1117024663345430617),(1490,100949475365906288218857486),(1491,36574175471422334178689049),(1493,1360149213027319846),(1496,837753100084658209),(1497,1080990368030638219),(1498,100615851237521),(1499,69521167570066619963170950)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2512262 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x209c59186b90e25 0x25f429a8aa881df 0x144428181af03da 0x209441384a10132) (w 0x14dc2ee86c90a72 0x22a07ec0891052 0x20b407e85690416 0x14e441280ef09a2)) (q (w 0x2ae432f87d10f72 0x96c04488290a6e 0x1cac08783b28117 0x224c0fd8065035e) (w 0x14ec406820b0ac2 0x3f629c882502d6 0xe9423284690885 0x15a4288850106de))) (q (q (w 0xe5404c808b01fa 0x1e7c250853b101a 0x3bc268816b104e 0x1f443dc8539104a) (w 0x17743648acf1216 0x96c04488290a6e 0x1cac03289c68117 0x2b3c485808b005a)) (q (w 0x14ec412880d02d6 0x22441487d10a72 0xb6024825b0f72 0x2cd2044ca030b8d) (w 0x22e0ff8201171a 0x26621884330ced 0x3be1e183bf0ced 0x225207ec0490f85)))) (q (q (q (w 0xd8a087c5e308e6 0xaac38b413f85aa 0x1a6c19e41ed8666 0x96e024889083f7) (w 0x222155c0f30225 0xf740c5408985ae 0xe962a380368317 0x321d9c17d0919)) (q (w 0x5dc1d982ef05e6 0x3413085c0877f 0x2dca130c17d02ee 0xa34143822d07b2) (w 0x2b3c4b186690612 0x150c38682cf0e26 0x5fc13082f10092 0x1a8a130c3b3077e))) (q (q (w 0xa2c49982470b7a 0x8f4351426184c2 0x9f413080d501b6 0xe9441b423d84c2) (w 0xe96130804901b6 0x9821d9ca4d0b69 0x25e21dfc23d132a 0xb14247840504ce)) (q (w 0x984423828102ee 0x72c2a383a5047a 0x1c842314267877e 0x340d285af13ea) (w 0x82412082cb03d2 0x37c03d8267050a 0x2c1d2823d04c2 0x141a006c3bf0396))))) (q (q (q (q (w 0xa543fa40e781ce 0x8f602487408413 0x98658681cf0d75 0xc4418a85011009) (w 0x2c3d3896a84cf 0xe9617a82c8858b 0x23ea1dfc37b143d 0x255441943d9878a)) (q (w 0x100e20384028887 0x27241f683fb0b61 0x111e21b871a87f7 0x1062246caa90ba9) (w 0x1c4c34c87c31376 0x1396109888e893f 0x15ba273c0db1725 0x2cba02ac40700aa))) (q (q (w 0x90406f824707f6 0x7b4395440784fa 0x101c22c44fd8e62 0xecc06f84ef0196) (w 0x452203c27d0482 0x1406581371426 0x13c438f84e701be 0x9f412089410766)) (q (w 0xbc402c80548a4f 0x15c2b1809080ab 0x32c01a88af00da 0x149c120871f000a) (w 0x1c7c20385b100aa 0x250412083b309e2 0x118a02ac4e704fa 0x15e1658b2705fa)))) (q (q (q (w 0x27d402b82c30815 0x123c0a984f10b5e 0x91c4a080df00aa 0x156273800504fa) (w 0xeca02bc96d106d 0x1660d282230e7a 0x118a0a9c517037d 0xd2c24783fb0806)) (q (w 0x90412389411766 0x154002828104fa 0xda426081490196 0x15627380df0682) (w 0x26940f480590e3d 0x2dfc08a894100aa 0x37c065840b0586 0x1413e8241048e))) (q (q (w 0x84c430405589ce 0x18041e4883680b3 0x6fe1ac89cc834b 0x105a0f4c0550511) (w 0x10d4445422387ba 0xa064d781d084fb 0xb0e18f858b1359 0xa1217ec435092d)) (q (w 0x2c14141e983d2 0x88e19982228507 0x4621a0c1330225 0x7a21a5c07f01b6) (w 0x4621b4c179055a 0x84c59843c993aa 0x100e48186f687f7 0xd12203c007176d)))))) (q (q (q (q (q (w 0x1c4c2440b88f6 0x139e2f289d688f7 0x24a2293c5ef1435 0xc9c161452f825e) (w 0xfa62f683e88587 0x2812018c5e90061 0x17b426745318bde 0x70609e81c0899f)) (q (w 0x255a1b3c4ad06cd 0x179c45345358bc6 0x436189810c8abf 0x3a130c00b04c1) (w 0x17c430e400f8bda 0x158e0ec89ca8ac3 0x252a0f8c5ef03e1 0x17ac00145678c2a))) (q (q (w 0xc2e024830a8007 0x2542018c5930061 0x28c451b456f8bce 0x2262f280888afb) (w 0x23e227ac2a909e9 0x3644d9458d8bda 0x3e2c9800e8b4f 0x159a069c0d306c1)) (q (w 0x152402143618b26 0xb7e16f8b488acf 0x18ca2d4c0650e69 0x10122d7c72d10ca) (w 0x2e2c2ee440582aa 0x16f6108872c8b6f 0x5c644881710f85 0x29c22e0cbb10fd1)))) (q (q (q (w 0x21dc53a41998332 0x97612e88371072 0x217a104c2090f95 0x217a2e1c7dd052a) (w 0x98c49745c78b1a 0x172e14a84e68b93 0x1d2440d8b43174d 0x98a2e9c8151032)) (q (w 0xba43fb42638092 0x105a2f0c9490ec6 0x2cfc40c45e38666 0x125c34384948bcb) (w 0x1f6405d8752892b 0x1cb22f3c5e30832 0x486561876b0242 0x1fca2f4c4510851))) (q (q (w 0xdac07845eb878a 0xe2c188887e86d7 0x4bc08a438b8752 0x17be505887c8bdb) (w 0x125c24d83c114c5 0xfc0ea81c08c03 0x40a0e0c2bd0576 0x274442d41d58af6)) (q (w 0xb543b346058fb6 0x18560dc88168c23 0x176a30ec1b91191 0x84c2ad462782c2) (w 0x18d61578a768c67 0x171e40d85c71071 0x17e231bc1251071 0xa3c1488b150142))))) (q (q (q (q (w 0x6dc03386388143 0x18f605e8a22836f 0xe261c483910a01 0x63e0cb818f0989) (w 0x13ec32f826d0965 0xb5c0dc8ab906ee 0x1cec092874c8c8b 0x1a1e08e876a8cff)) (q (w 0x1a9e3f884a10fdd 0x224235bc6c30fb5 0x6e445446bb886a 0x1b1e0248ace8d87) (w 0x1b2e1e381291121 0x79a373ca190229 0x110c59c46e981b6 0x1dc2375c837106a))) (q (q (w 0x1d02174c85705d2 0x23fc41d46ef9416 0x2182382c7e9106e 0x1c307470b876e) (w 0x10ee21d8a7e8c1f 0x222014c0290855 0x1c3644688950aa6 0xace10982b31171)) (q (w 0x1cca388c06d0221 0x4a4008473d843e 0x4a606b80dd0356 0x1c423a7c451158d) (w 0x23fc35147118262 0x2d8c419476991ce 0x140c2b683b68f03 0x40c47486c90a26)))) (q (q (q (w 0xd64548456d85ae 0x1564148838f0ada 0x23a44ac84b311f6 0x40c1fc8acf0cd2) (w 0x1e3e289808905ae 0x13fc1d485451035 0x4c20d44ff8d16 0xdd41f285fb075a)) (q (w 0x13fc2bb8a47013a 0xd541ad84d510aa 0x212440487a90cee 0x1b2438b869b0d16) (w 0x177c435899311d2 0xb5c08183f90a9a 0x1fd40de85130112 0x12f20dec6950d0a))) (q (q (w 0x6f418c86730942 0x22447486c90aaa 0x52c3fa85130676 0x212410e87a90432) (w 0x3bc2a4881a837b 0x8e449a81bd0ebe 0x84c2b6833b0086 0x212440487a90f1e)) (q (w 0x15342ef8acf0c0e 0x22416b810307f2 0x3be3fa885b0a26 0x9d40dec0b9120d) (w 0x3bc147822f09ce 0x177c567864b0cd2 0x189a077c7f50a9a 0x4c4350422f8656))))))) (q (q (q (q (q (q (w 0x83c15087408633 0x11a449f83aa8543 0xdd6233846306de 0x17521d5c3911155) (w 0xabc14343e5928e 0x40c12b8aba8837 0x235225ec33b1492 0x283445a44ff8092)) (q (w 0x119438c82ca8adb 0x291c281836f035e 0xf842bb45df8a26 0x1b3c2f98671046a) (w 0x1544292869d0d9a 0xf400b81dd032a 0x258410084fb06aa 0x177444e8acf1216))) (q (q (w 0x39c1c6886b1326 0x34420342358942 0x3460118931010a 0xd562cd8b4b0c8d) (w 0x3a408d89ed0d19 0x2c021f0c0df0226 0x2de2292c2cf05fe 0x122c1aa45519272)) (q (w 0x189e0f7871086ab 0x19c65bb89390d51 0x1a1605a8b090cfd 0x8e45a881f50575) (w 0x14fc2db87528d1b 0x1d243a5849312d6 0x129c32344938152 0x14fc0f68752894f)))) (q (q (q (w 0x1d243a58493094e 0x1a142f880b90c8e 0x189c373811500c2 0x46c08980b50ce2) (w 0x19fc1aa867f0e9a 0x1f72249c11b016a 0x245a253c7570176 0x4622dbc333078e)) (q (w 0x25f42b4447988f2 0x189e19587aa8be3 0x247a338c94f04f1 0x1dc08c467f968a) (w 0x1a5644f8ac88d0b 0xf0c2ae830511a9 0x12455c86d709ba 0xa8c47b8a828787))) (q (q (w 0xcec0248307053e 0x2ec24944dd8cee 0x1f941ec87f28d53 0x19ea366c7f70fe2) (w 0x1240f0467b8092 0x8e414781c083c3 0x1944f841c18326 0x16a440c47178d3e)) (q (w 0xc36024830c8b53 0x126a183c049060d 0x12424b449b8092 0x168602485a0892f) (w 0x16722d1c0490b45 0x1242cf459d8092 0x156e024855a8b3f 0x12622acc0490ab1))))) (q (q (q (q (w 0x1242e244998092 0xc2602483088b8b 0x263a2aec0490ab9 0x12452247198092) (w 0x1d2e02488688e83 0x1c4a270c04909c1 0x12443547138092 0x177602485dc8f1f)) (q (w 0x26723d5c0491631 0x1245ab47b98092 0x1e7e024879e8f87 0x22523e2c049112d) (w 0x1241bb47c98092 0x1f46024892a86ef 0x145227dc04909f5 0x12419645158092))) (q (q (w 0x2086024892e865b 0x1b92411c049126d 0x12458546e58092 0x1dee024877a904f) (w 0xf5201bc049006d 0x12428443d58092 0x18e602486388a13 0x25d233ec0490cf9)) (q (w 0x1244f648658092 0x21ae02489ee90d3 0x7b23aec0490eb9 0x12407341ed8092) (w 0xbf602482fc81cf 0x13f224fc049093d 0x1240b844fd8092 0xd76024835c82e3)))) (q (q (q (w 0xb7a438c04913b1 0x1242e442df8092 0x125602484948b93 0xb022f7c0490bdd) (w 0x12430042c18092 0x181602486048c03 0xa820dbc049036d 0x12430e42a18092)) (q (w 0x1bbe02486ee8c3b 0xaca386c0490e19 0x12431942b38092 0xdd602483748c67) (w 0x1b2a322c0490c89 0x12425e46cb8092 0x1aee02486ba897b 0xf8211ac0490469))) (q (q (w 0x1242db43e18092 0x138c0ec88a88093 0xd6c33a86bf0296 0x113c319855d0726) (w 0x212440487a912b2 0x22c43f941d98426 0x14f444285b48727 0x16d2271c27b02fe)) (q (w 0x25cc13d84cb8996 0x28c078819d09c6 0x91c13d8243014e 0x29c051836a814f) (w 0xabc3db85b5049a 0x3c643b834c814f 0x1e5406a82070511 0x20da0cec07f00f6)))))) (q (q (q (q (q (w 0x1cb411e821f0a7a 0x67415780b5051a 0x1c4a0cec97f00ee 0x283c41d420791ba) (w 0x9ac32986bc8487 0x216c3a78754849b 0x150c0d082950526 0x2c7416682cf020a)) (q (w 0x2d2c08d826b0596 0x35c08c8205049a 0xa4c0d0427b849a 0x8143128618869b) (w 0x13e4321824c86d7 0x93612683eb04f6 0xdaa13dc6551209 0x9ec06b81191236))) (q (q (w 0x24ea126c91b049a 0x50a126c24d172e 0x9da0a1c91b1266 0x8e43a54207840e) (w 0x17742508a8e86d7 0x16de48586c689c7 0x18663b9879f0ee1 0x18963f8879f0fdd)) (q (w 0x1562321c4d312c1 0x26aa0dfc55b037e 0x55427a46538676 0x1fbc59187ca89eb) (w 0xf344e9474f8fe2 0x21fe23480fc90fb 0x1622442c59b171d 0x16343f2488b8de2)))) (q (q (q (w 0x1f3a447c7f30fd2 0xa4c1b548918b1a 0xb021b5c7570fba 0x122c15542c18472) (w 0x224e36587228557 0x21fa44ac5350fc1 0x1f4c09287d3085e 0x229e08f8534912f)) (q (w 0x1f4a44bc8970ec1 0x22ae3b0842f0a6a 0x1272001c77d0005 0x1f7224ecae91502) (w 0x14b6167852d0dc2 0xd8c1dd89890fb9 0x173c2d2825b0dc2 0x10bc24e82cf0a5a))) (q (q (w 0x1f5c08487d30086 0x1f4c08f824d112e 0x22543b084510e86 0x11443a187d3023e) (w 0x1f3a08fc761085e 0x14b62c6849d8a8a 0x14b42d2c5390fb9 0x1f4c3b08125085e)) (q (w 0x1f5c22580028a5b 0x1492001c7df085e 0x228437086d70af2 0xd143ee8883084a) (w 0x49445587e10006 0x1f7c29687d90fa6 0x225c1268043023e 0x1f72001c761085e))))) (q (q (q (q (w 0xb54370811f8816 0x83434e43458f96 0xbe415084e3053a 0x153429c87d90342) (w 0xe1c3e582d50efe 0x10c32481250fb6 0x23b41f487ce8817 0x1f74293866711ae)) (q (w 0xd1422887430816 0x1d8416a842f024a 0x10c00187e10f96 0x78c1df43458fa6) (w 0x14ac36f85d505f6 0xd143e9812510fe 0x1f840018761085e 0x11b443e811e83c7))) (q (q (w 0xbe407e825b053e 0x1dfc3ea87df0342 0x1f2c16a842f0f9a 0x1f7208fc761024a) (w 0x96c14e887d0a7a 0x1dfc3ea81a105f2 0x49416a842f0f9a 0x1d0c3b087cb08da)) (q (w 0x3f4001811f08a2 0x1f4c3b0842f024a 0x68208fc7e103c6 0x112c3e9877d024a) (w 0x1d8416a87d70212 0x14d2001c0030f96 0x47c3b0842f024a 0x1332001c7d30006)))) (q (q (q (w 0x16343ee411f863a 0x14dc29d850a83c7 0xd16234800308a6 0x14e43ec86b70db5) (w 0xb43ea87130d72 0x1f3c2c987dd0006 0x1f3c1e086750d7e 0x11c43e687d50a76)) (q (w 0x1f741a2853708da 0xe3b0842f0936 0x14442a981750ba9 0x119435b836f0a02) (w 0x177436487db0a8a 0xc1f487cf0a82 0x98c234842f0936 0x24a448189048007))) (q (q (w 0xa0bac7230a46 0x3f2001c761024a 0xc3b0842f024a 0x48c0ba40038fa6) (w 0x229c29a87430236 0x1f843b0842f0fa6 0x1df441f40038006 0x197a091c42f0fbe)) (q (w 0x24120bac307084a 0x46c494806d00e6 0x4b43e942639302 0x1772131c2630e46) (w 0x4ac3e943078d12 0x29aa131c2630e86 0x8442d54345832e 0x102e09287e8877f)))))))) (q (q (q (q (q (q (q (w 0x1d8a266c6370eed 0x10842c4440b8816 0x18842ff86f10d82 0x155a210c28f0522) (w 0x24740c3450b841e 0x9d400c82728a4b 0x9d621a856e8033 0x14ae249812b0d0d)) (q (w 0x1192296c1691319 0xde61bc800308fa 0x256a2a9c53b0fb9 0x1f4c07e84690fae) (w 0x14022d5c263085e 0x1f6435b84e31526 0x1f7434085130fb6 0xd3c2a2853b1246))) (q (q (w 0x1f6c3e787cd0faa 0xe3c3e785410b56 0x11ac3c786c504b6 0x98c21787d301fa) (w 0x14e454b85e68b57 0x11a42d583c50fba 0x10bc131825b01fa 0xb438986990fa6)) (q (w 0x16ae3eb89970212 0x1f542f383df08e9 0xf043ee85390f9a 0xc07d842f078a) (w 0xb44cb838f0fa6 0x12742eac7d70212 0x96c38986990b56 0x98c21787d301fa)))) (q (q (q (w 0x17542a087ce8bcf 0x96c38986990b56 0x98c21787d301fa 0xf7c1fc87c48bab) (w 0x175435b847507f3 0x3ec3e687d5079a 0x96c07e838f0006 0xb43e9842f04c6)) (q (w 0x179c2d587d70212 0x8961ac82248bab 0x14dc35b83f908ea 0x179c3ec85d50fba) (w 0x1f54084802d0b56 0xc07d87d70f9a 0x98c12d80fd071e 0x1c4c35c87d3085e))) (q (q (w 0x1e6416f823e8b57 0x15cc2ce824f07c6 0x2c3c41f86410f8a 0xfe411284750cea) (w 0x1dfc3ea87d90d6e 0xe3c00180fb0f9a 0x10bc131825b01fa 0x258c35c88810fa6)) (q (w 0x1f7c3c789190e26 0x29ac0ea42258fb6 0x65c33a86bf09c2 0x2c3c41f859d06b2) (w 0x1f343bf87d508d6 0x1f7c1c787d3085e 0x98c2c685a483ab 0x11d211fc42f0fa6))))) (q (q (q (q (w 0x1df438c84ff06b2 0x3ec3e687d50246 0xe3c38988810006 0x10bc3e980fd04b6) (w 0x892091c7df04c6 0x16ac1d1849d0a82 0xf1c1558722844b 0x4bc01682250f9e)) (q (w 0x1f4c12d87d70896 0x48c0018263085e 0xbd424641238b56 0x89609180030906) (w 0xdbc3e8823f0fb1 0x11943e787db0c92 0x1ec411288ed1472 0x48c00187e10906))) (q (q (w 0x4d609a82aa844b 0x1a442b584a103a9 0x22042ce83590636 0xe1c3ea825b0fbe) (w 0x11ac38989630f9a 0x10bc3e98b0f01fa 0x48c229840d04c6 0x57c29b895c83ab)) (q (w 0x1a442b581d50fb6 0xd6451e831b0d62 0x11ac44089630b3a 0x103407e871304b6) (w 0x10bc3ef8453161e 0x1f4c13187cd0faa 0x7561128123070e 0x98c09183791121)))) (q (q (q (w 0x1ada11fc7d3085e 0x8fc3ee85370b4a 0x16942dd87d8849f 0x1ae40ea85930fb6) (w 0x1e3c362871312c6 0x1a4451e86bf049e 0x154c3e783c10636 0x11ac3ea825b047e)) (q (w 0x1f4c131842f01fa 0x1f340918387044a 0xdec29483a083ab 0xf1c391805b03aa) (w 0x8fc3ee85530f9e 0x3f412d84690776 0x1f4c0018263085e 0x25a408f41d58246))) (q (q (w 0x4c4449422588a6 0x3742a481170f9e 0x1d0c3e9842f00fe 0x48c0ea822508a2) (w 0x15243e7423f8006 0x10bc09887230d96 0x89422887430fa6 0x896001812303aa)) (q (w 0x8944938b4b04f5 0x462112c1d5047e 0x96c49388d301e6 0x10bc1128459025e) (w 0xc743e9800304c6 0x7540f981230646 0x1fc31d87948007 0x78c3e9407b80f6)))))) (q (q (q (q (q (w 0x1c4a03fc2630f9e 0x4b43ca412392c6 0xb4c30941d58022 0x8963de880e83c7) (w 0x1dea11fc4470e59 0x1d343e9872d0526 0xd0c253424f816a 0x262a155c74b0d52)) (q (w 0xc220bdc17b03d2 0xcc419e42df852a 0xde6082896a8663 0xbea1bdc24d0085) (w 0x17440ad815d08fe 0xbee48084b70972 0x1e6a1d0c51309c5 0x1cbc291848b1252))) (q (q (w 0x114e1468174888f 0x6bc28383a70c71 0x9ac0b5879f0d7a 0x1b1442184a10086) (w 0x2a2c08a44598f1e 0xa340d082cd0236 0x55c1648a6d059e 0x22643a8448d82b6)) (q (w 0x1cfc1578469085e 0xf744db84630766 0x123411685770ae6 0x1c4c4b184590fae) (w 0x284440982c50942 0x14f429c853b1086 0x20c425a83270a6e 0xece0ae815b02ae)))) (q (q (q (w 0x25ca22cc28d16bd 0x1f5c0ae815708a6 0x10c3f682d70c8a 0x186c07d80f888a7) (w 0xdbc0208b1b134e 0x1874073809b0466 0x6e422984a106ee 0x14dc29c88431422)) (q (w 0x1fb416b853d0086 0x12a419287af0766 0x56c0ae81570f2e 0x1d4204dc2fb0083) (w 0x8e409587d700de 0xbe41bb83630ede 0x26a1d9c0431062 0x82c2ba409b856e))) (q (q (w 0x12dc25a83630f92 0x4944808469059e 0x1fb449282f50ede 0x10641880410136) (w 0x46c0968a890e5d 0x56c0ae81570137 0x38430744539062 0x20c42a3803701c3)) (q (w 0x10c1468b710082 0xbec3d788ff09ce 0x211c3f684250cbe 0x5740ab815b0082) (w 0x4b42a8872e891b 0x5740ab848d0236 0xe62246c83102b6 0x334088804300c2))))) (q (q (q (q (w 0x46c09584530ea2 0xe6602088471062 0xe6427382df08b1 0x1ebc16b848d0fae) (w 0x1fb4212865f05f6 0x5740ab815b1422 0x12f44868a628733 0x20043cb84a90a26)) (q (w 0x104423821d1062 0x11642a1884288b3 0x1c3447f87b30086 0x10442387ed1062) (w 0x56c0ab82fb0f5e 0x197c36b809b02ba 0x55c4188a11084a 0x9f204dc15d02b6))) (q (q (w 0xa344a08b5f137e 0x1e4404d80430cf6 0x109432f86f90732 0x10442388311422) (w 0x55c17d87af05ae 0x26e3f6815b02ba 0x151c04d427d8a7e 0x10c10983b28137)) (q (w 0x211c13e88430136 0xbec3d782d70082 0x1fb40ad815d02ae 0x1d444b4876e8137) (w 0x9f6418812b024a 0x3a126c24d0135 0x15144258ae5068e 0x1b7421788130b66)))) (q (q (q (w 0x20c425a84b901fa 0x5740ab8343051a 0x1094352827d02b6 0x104423824d0086) (w 0x15641e68344801f 0x1e5c25485bf0c66 0x1b8410988311002 0x109436b827d0686)) (q (w 0x104423824d0086 0x176442742fb801e 0xb3c007846905f6 0x9f412680430dc2) (w 0x10442384b70972 0xcec04c825a801f 0x6841b1825710fa 0x211c40087970952))) (q (q (w 0x11bc235800f0f22 0x5740ad81570f5e 0x11a448080411062 0x150c421810308a6) (w 0x24043d78041108e 0x5740ad815708d2 0x4b42238750849b 0x10c370811b0256)) (q (w 0xc9c1928321049a 0x11cc3b78041108e 0x55c23489010f5e 0x106418815d02b6) (w 0x13c02e80a50215 0xc642318465025e 0x56c0ae86a10596 0x1041678327064a))))))) (q (q (q (q (q (q (w 0x24043d784730ede 0x55c04d84691062 0x267a020c15d02b6 0x55c0ae842f1462) (w 0x20c407e800f02b6 0x24a43a8400f8082 0x1b9c245879b0256 0x494096876f0e5e)) (q (w 0xc94190800f0236 0x56c0ae8157064e 0x10dc284400f9062 0x2414323829b0256) (w 0x18405c863901e6 0x106299807d003e 0x6e402085451421 0xb341ed85410dee))) (q (q (w 0x5140a78151029a 0x1f429988f1168a 0x1174054801f0746 0x1c41e983b88083) (w 0x1c61a187f280bb 0x17204dc28d0685 0x282c185405d801e 0x1af4140898681e7)) (q (w 0x55e5ca88628217 0x56e19183fd03d5 0x128438982390df9 0x241437b86930f0a) (w 0xc7c1ff860282bb 0x2a406f84da83d7 0x4ac04d899a849b 0x9344c887950d46)))) (q (q (q (w 0x36c05485490086 0xd0c2b3424d8a76 0x9f429d883684fb 0x1d3412687d30526) (w 0x10c0b5816e84fb 0x6ac2a489050d26 0x2a405c86a30a8a 0x14ec1c080dd049a)) (q (w 0x28b40f583ec82df 0x7ac3dd849e83d7 0x2a4016827d0172 0x9340b7853b0a8a) (w 0x22d4108801082df 0xb3403080790f0a 0x7ae2a48043022a 0x4cc0088211027d))) (q (q (w 0x51416681eb0f0a 0x1bdc363890b0086 0xe041bf8b450a92 0x460b780a90192) (w 0x44357812f03d5 0x2d1437b86c71216 0x3241bf8381028a 0x572008c0a902de)) (q (w 0x151412680a907ba 0x20dc10a86c282bb 0x20d439688330fd2 0x1b1c3e4890b0fa6) (w 0xee41dd83d302df 0x11a4126815d004e 0x14ec2a2846507fa 0x150400885490086))))) (q (q (q (q (w 0x1504054810b001e 0x128a013c24d0a92 0x140a085c0110152 0x20dc2ef84c9046a) (w 0x20d4221883300a6 0x1b143c987fd105e 0x6bc3e486b90e0e 0xeec38984250f1e)) (q (w 0x42c21183b90d7a 0x150423284690152 0x15142a480430a76 0x5ba085c24d0022) (w 0x108c1dc805d0776 0x9341fe84690022 0xcc445f816e80bb 0x17401680e30266))) (q (q (w 0x10c01380050216 0x15042a485450a76 0x2a41ee80b9022a 0x442328469049a) (w 0x4600884650082 0x56a013c12f124d 0x4a44ff83ed0802 0x1e54008811b00f2)) (q (w 0x2a40a8814d029e 0x4408d8115001e 0x464c080108083 0x42020c0410102) (w 0x1e7a008c04100fa 0x13c4462404182d6 0x168c2bd815680bb 0x1c5c59940e38b3e)))) (q (q (q (w 0xca2085c4fb0d8e 0x3c2254129801e 0x54600789e0829f 0x17f2004c00f0011) (w 0x3c084415b801e 0x5760078ab28213 0x1c7a0b7c00f132d 0x3c58841eb801e)) (q (w 0x936007832e842b 0x9213ec00f1385 0x3c1af4025801e 0xa6e00788728503) (w 0x273a14cc00f0531 0x3c0a342fb801e 0xc66007848e828f 0xb72007c00f0901))) (q (q (w 0x3d41bb85f305b2 0x5a4160823901ee 0x940f440f582c6 0x1eca012c1590552) (w 0x3de16b84e70382 0x48c189831513b9 0x22742ee41c18fc6 0x1ed216ec4c905b3)) (q (w 0x14dc402853d0082 0x10618785391006 0xc8618a830f1389 0xb3c310829102e9) (w 0x164c31f85d10de2 0x84c18b87870ffe 0x15dc11887c50af2 0x104403871312c6)))))) (q (q (q (q (q (w 0xc5e4058313062a 0x202414a86ff02e9 0x291c1168511062e 0x6bc0d985770a02) (w 0x177407389630d92 0xc4c18a83110e26 0x5d602088070426 0x1ae4190853f1005)) (q (w 0x1ed40ba88050e26 0xc5e0eb862a82eb 0x39a0bac1750381 0x1504402826702a6) (w 0x130c2bb84d70462 0x177435c89630d92 0xc4418782b70e26 0xc4c00087ff062a))) (q (q (w 0x104403817503e6 0x99a000c8030382 0x130c1d4854f0a86 0x177435c86890d92) (w 0xc54188830f0e26 0x104403880302ea 0x15da000c0010ff2 0x48e11680418246)) (q (w 0x60ba85470001 0xf820a9c47702b9 0x19745cb87b50422 0x10bc214802307d6) (w 0x4c439383c70e82 0x22ec08980610236 0x1f3406f8311061e 0x21a436340238002)))) (q (q (q (w 0x1fe404187b50422 0x46c45d80610046 0x37c08981310e4e 0x105a011c0010f9a) (w 0x20e189830f03f6 0x106a0aec0230ff6 0x20243a380cb0246 0xc540ae8435086e)) (q (w 0x1fec00087cd0626 0x4c454440238046 0x8e01187fc8247 0x8b418983150081) (w 0x1d1c065841b0083 0x20c21a84371012 0xb72041c0010f9a 0x201a0aec315061e))) (q (q (w 0x24443da83430a72 0xa340b0815d1006 0x37c02082870516 0x1d9409280830ff6) (w 0x1ff400087cd0046 0x8e18383ae8003 0x22020c0610231 0x15fc1b3400986d2)) (q (w 0x462041c5a30b42 0x5d606e815d80e6 0x7061a182ab0fb9 0x774109820f0d39) (w 0x1c5da866083f7 0x1d72133c0d50016 0x170c0d0428b823a 0xaae212865f0a4e))))) (q (q (q (q (w 0xb7640c89c10685 0x1f642af83c50fa5 0x762187c2130fbe 0x171c1e286dd07ea) (w 0xc3c4a28291123a 0x235c2ee834304aa 0x76616e82ab067a 0x403480670be5)) (q (w 0xae452b87f280d3 0x2c540348201035e 0x9cc451809704a2 0x1c2442f85c304ee) (w 0x76442287a50fba 0x113c38988dd05ba 0x16720ecc2ab0bba 0x94626c84c306a6))) (q (q (w 0x7da187c04f0945 0x9400441f7855a 0x50456a879c8013 0x1e0441240258276) (w 0xc4e35d881a8623 0x9fa18ac4370935 0x7f2190c819034a 0xc9602185a91416)) (q (w 0x261a193c3930341 0x27ac1c94329801a 0x20dc0d28374865f 0x46408d813300c2) (w 0x1c0058b451272 0x20621a2c8190156 0x20dc0d2806106ea 0x1c019811b0232)))) (q (q (q (w 0x2c5a280a30a3a 0x9640aa80ab000e 0x2d141a043478492 0x1dd21a0c0070016) (w 0xcc0978a0d0f86 0x109432f83410e6a 0x55412c83470086 0x2d1405183450492)) (q (w 0xce3f980070016 0x28e41b80570929 0x1094352846308d2 0x55601988190156) (w 0x2c5a2824d08f5 0x254a124c0ab000e 0x125441b424d8b86 0x2cea0a7c42f029e))) (q (q (w 0x109c19583af00c2 0x118c1b78469029e 0x1a2c40c839708ce 0x554212833d0d4a) (w 0x2ac003800b168a 0x55648f8042829f 0xddc19782d710c1 0x8b40aa88590fe6)) (q (w 0x2824003800b168a 0x19fa0a7c0ab029e 0x14b20aac0070016 0x14540fe81ff051e) (w 0x1e439a8a0d0ef6 0x197c422811900c2 0x42ee844f084a 0x21640aa8043120e))))))))) (q (q (q (q (q (q (q (q (w 0x2c5a280931412 0x53c12387dd000e 0xe5c14041558156 0x2c0038b4508c6) (w 0x198c08942598156 0xb3c07981a10526 0x109432f87dd0596 0x241c4b582470a86)) (q (w 0x2d14055814f02aa 0x28a079c0070016 0x113c19281130266 0x73419e85dd11ae) (w 0x1c5a280f3035e 0x25ac40c846308d2 0x53c055800b02aa 0x88c41440f384b2))) (q (q (w 0x206421789e508ce 0xb342a0857d0a1a 0xcf434d88530592 0x10720a7c0f30a7e) (w 0x17920e6c79f04e2 0x2a42bb81cd123e 0x2794233882907ba 0x39c34d899306de)) (q (w 0x214c250833d0f1e 0xca44c387dd0a8e 0x6bc005814f10b2 0xca20a7c0f3059a) (w 0x10a0e6c00b048e 0x12840738b3101da 0x1514504885910a6 0x2824233836f039a)))) (q (q (q (w 0x88e054891e81db 0x2ac16482cf0bde 0x2a403c811884b3 0x9c4483825884e3) (w 0x18411442598152 0xc962db88b48503 0x28342a0804310b2 0x9643f982230086)) (q (w 0x3b4111c2710502 0x88c4f5870a81db 0x3d4338899884b3 0x1f7411c82590eea) (w 0x1c4c22788dd01da 0x1e940218b310bba 0x88c5048859108a 0x3b62a480010fe6))) (q (q (w 0x3d60d0811b1199 0x1c8407a814f0b85 0x73423182c9059e 0x55407682231412) (w 0x2c079898681eb 0x88c50480f501da 0x3d607982c881db 0x404042887b016d)) (q (w 0x2b408c82650812 0x2b6231800b000e 0x30c3ee834d0ead 0x2c16680ad1702) (w 0x7cc07680f5059e 0x24a459e8836815b 0x10a056c0ad0236 0x3b400580ad165a))))) (q (q (q (q (w 0x20dc02b86ca815b 0x26d44b387350eae 0x151c1908852816f 0x20a40058007010a) (w 0x3b419e868b07d6 0x406056822900c2 0xa741a882a1163d 0xef420b846d041a)) (q (w 0x28c0fe88e5062a 0x10c3ab883700ae 0x1dd4080868510f6 0x1840d7811b016e) (w 0x113c11482cd0226 0x177432f86a50d36 0xfac4148425067a 0x206405683dd0152))) (q (q (w 0x3cc07a82cf01da 0x244420d8036815b 0x218423f8106816f 0x139c16780af025e) (w 0x109432f81a1064e 0x1262079c0ad0fe6 0xbe410b825b1212 0x21143d28837034a)) (q (w 0x4cc3ba80010e6a 0xa3c1488113025e 0x20a41f585e881eb 0x241c07985c301ea) (w 0x109435280ed04d6 0x3ce06180ad0fe6 0x20dc0428033016d 0x1f7449c81331652)))) (q (q (q (w 0x2c00380c301e6 0xc9a019c0ad01da 0x163c488828d04ce 0x2b4076824908f6) (w 0x2de49c811b01aa 0x11c410683c1163d 0x28c17c831508da 0x99c1508775106e)) (q (w 0x1a9407688190086 0x197c49c811b0f56 0x1d5c05687f3084a 0x3ce05b88290066) (w 0x1a1441b81a50629 0x46c05b882901e6 0x1a9407680d51272 0x2de0198757084a))) (q (q (w 0x1b2c414842f01d1 0x20dc0d280b9094e 0x2064098836b0e6a 0x2d2c3ab833d0d16) (w 0x129c14588290eea 0x2dc3ee836b0526 0x109432f80330eae 0xce05687f301da)) (q (w 0x17ea056c0011319 0x424840b78002 0x3b6000847481d3 0x19d2079c0010635) (w 0x449140f58002 0x53e00086768203 0x17da0aac0010be5 0x443641cd8002)))))) (q (q (q (q (q (w 0x92600088f68447 0x28f212cc00111f9 0x438042658002 0xa060008a6284e3) (w 0x10fa145c00113cd 0x4435431b8002 0x8de00082368643 0x21f204cc0010131)) (q (w 0x430043298002 0x8d60008234865f 0x119a000c00109b9 0x461c08b7d0022) (w 0x1f6c3f885cb10b5 0x554080434190ba 0x84403281fc868b 0xb6616c89608423))) (q (q (w 0x1264168b5d0091 0x2ee416875b0176 0x9fa1a3c065077d 0x20b41e3830715be) (w 0x239c2768050869b 0x119428789a7073e 0x2bb404c40519652 0x68412d82170436)) (q (w 0x213442e813f06e2 0x150c3fb83c70f5a 0xea41b780510bc2 0x10c09787790666) (w 0xf1c05d834d068e 0x9fa028c307105a 0xf1c0288061060e 0x10413f4051905a)))) (q (q (q (w 0xf1c05c8041860e 0x32c02040bb905a 0x1443f080bb0092 0x262020c3c7105a) (w 0x2f4209822310de 0x65c16888648093 0x78411e83630dae 0xcfc2d04051884a)) (q (w 0xdcc22b40bb852a 0xaec01f82bc842f 0x22744b18420807f 0x1c4c11e84a105a6) (w 0x228c44683630bba 0x86e3d2884510b2 0x235c20c89bb092d 0x88e32f86670d2e))) (q (q (w 0xaea13fc1550bf1 0x237430389a90602 0xaf611c87130d8e 0x8a11ac23509c5) (w 0x29443ee40238666 0xcfe1ad89cc860f 0xc2c18683e904aa 0x15ca1a3c65f0d4a)) (q (w 0xd5c11b434d897e 0x156c0ef834686a3 0x5840ff435b8aba 0xdae5a5888486bf) (w 0x52a1bac05304ed 0xc943f4437f84ca 0x3740894325906a 0x6ac08943818236))))) (q (q (q (q (w 0x2d2c1c086af023a 0x240c2ca411d8236 0x47608d811d118e 0x1a8a077c0ef10c5) (w 0x4ac1b543818066 0x4744b48493016a 0x19ac166411d8236 0x3740988b4b028a)) (q (w 0x81a1c9c48b136a 0x2e40d5816b0526 0x151402181170d26 0x166c482854900f2) (w 0x1a8c29b86f68357 0xf5c31c82130372 0x2d2c3c28adf0d26 0x1441a983ac840f))) (q (q (w 0x251410983c50b1a 0x1a8a028c33d0d16 0x2c1c03080510a72 0x47402182070976) (w 0x1e3409c8785120a 0x166c5a5848b0356 0x2b02028c1a30262 0x2e432582770416)) (q (w 0x45c36382930f12 0x1442fa807706aa 0xdac2458905028a 0x68c098859b1696) (w 0x16343ab40518726 0x231421783b10e92 0x4e6146811d0b6a 0xd42da81a70161)))) (q (q (q (w 0x69e37384028347 0x44c061848b0ded 0x9b415d41ab8dce 0x1a42fc80a10362) (w 0xa4414783010642 0x1dca034c90b060a 0x199432b81250356 0x35c21441ab8236)) (q (w 0x5c3cf420787d6 0x7140214015802a 0x82e1468186838b 0xc2a136c2d31361) (w 0x11fc3b5430585a6 0x1a6405d84188643 0x214a05dc88111ba 0x3da1a9c8150b1a))) (q (q (w 0x1e3c46f84250cbe 0x1fa1aac8ff01ef 0x434198436b922a 0x1b7417e881a821b) (w 0x6631480188727 0x80610083fb03fd 0x1fd4104883f0fed 0xe662a18042872f)) (q (w 0xe7e10f83d10e39 0xd1e1e283470ab9 0xea625684af0ab1 0xebe1de846f0931) (w 0xa742ff831b065d 0x11cc2c8429d875e 0xc6e3fb87630bc2 0xd1a05bc0b70c61))))))) (q (q (q (q (q (q (w 0x87400c43b18dae 0xec21d9c2d305a2 0x217a182c65f060a 0xdb217ec2fd0726) (w 0xb7a1b6c4ad095e 0xf7410a42df8766 0xd9e1b384fe8727 0xec609d8bab0f49)) (q (w 0x3ba1d9c8ff1039 0x3a21dec5c3052a 0xefe36b843d0882 0x1b74244843d01d1) (w 0x3a61b683c50b1a 0x228c14a894505bd 0x20f43ce87d90472 0x2374212865f10a6))) (q (q (w 0x146428142df8e26 0x2b5c12143d1836a 0xaa0abc42f02ae 0x1d6c03a802f019e) (w 0x168c2c682a5103a 0x25ec431803102ae 0x2e41ee89648057 0x1d2c2bb856101c6)) (q (w 0xac3f08239052a 0x29bc39c81610656 0x12844bd839f0c86 0x215c431885d10c2) (w 0x258c35c84250df2 0x1aac073402b8e26 0x1bd42c482b90a06 0xb4416985ff0da6)))) (q (q (q (w 0x140a017c71312c6 0xb6203ac1b503ba 0x8f40178195031a 0xeaa067c4a10342) (w 0xbfc371855d03be 0x38e269829f0546 0x2c5c21e80f50da1 0x1f2407e838906ae)) (q (w 0x1b84071834282af 0x16341df88ca832b 0x10e41e141b5884a 0x4a20eec11d072a) (w 0x87418642438b16 0xeae2f587e485b3 0xfba16cc29105b1 0x1d7c08184e709a2))) (q (q (w 0x1134573410385ae 0x2534161800e877f 0x1124533400f859e 0x3dc42e43c387ce) (w 0xedc42b40f79082 0x1b5c1ad836287a7 0xf7454d435b884a 0x4e21edca670c06)) (q (w 0x2d44262829309a2 0x237409d81410f3a 0x173a1f0c7130d72 0x15e41ee8a5508be) (w 0x1eb21f7c5730aee 0x4f40a087a111ea 0x22d40d5832487f7 0xffe2bc835c87fb))))) (q (q (q (q (w 0x1f820d5c1ab1069 0x1f6c3ee864911ea 0xb6c1bb44098d6e 0xe8411a42db8466) (w 0x8d419c80ac846b 0x189426b823b0462 0x1fac0b5874f04f2 0x1fc43e587ef0f06)) (q (w 0x8d638986b911ba 0x73603581cd0c15 0x17d40d243398026 0xe2a209c5c90f92) (w 0xf1436e833306da 0x18fa1c5c4330862 0x16b41ee84d10ebe 0x15aa20bc593057e))) (q (q (w 0x1a3c37884170af2 0xf6c1a7810101e6 0x1b7421783f50ce6 0x1fcc353888f0756) (w 0x258c19e88d70fd6 0x10343c786c50e26 0xdcc00a810c8203 0x1b74219804910de)) (q (w 0xeac1998a7b174a 0x1fac3f787f3111e 0x9419e88d70d16 0x1632024c7130d72) (w 0x11cc413410d8716 0x105e0af857686e7 0xb8429a83030b89 0xb86212870708e6)))) (q (q (q (w 0x15ec5a8834d0b3d 0x8e41f743038472 0xfbe2888afe869b 0x6220bbc1770085) (w 0x5f4021418983e6 0x2160f9808482fb 0x10a0e8c1f303a1 0x5fc02141cb8396)) (q (w 0x1de03b804282ff 0x10a102c2050085 0x7cc2a542038406 0x8ae0f9822a883b) (w 0x1e9a0c2c1f30309 0x7cc55f442383e6 0x66e0f9819a884f 0xd92218c93b0085))) (q (q (w 0x7cc14b436583e6 0x10e622a8042852f 0x25ca21ec1f314d9 0x7cc203443f83e6) (w 0x11064938042880f 0x10a223c1f30a3d 0x7cc4c344499266 0x113654480428897)) (q (w 0x169a0c8c1f30321 0x7cc141445383e6 0x115646680428507 0xb12006c00d0085) (w 0x17d402142c583e6 0xd2e1a5804288af 0x10a22cc1f30b5d 0x7cc2f7445d8a3a)))))) (q (q (q (q (q (w 0x11ae0f986ee88bf 0x342014c1f30051 0x9c02140d183e6 0x50e0a18042804f) (w 0x10a0cec19d0085 0x7cc133407b80f6 0x48e091804284cf 0x10a0f9c1f3077d)) (q (w 0x7dc02143bf8826 0x10e070804283ef 0x1a4a070c11d0729 0xe5648189290a46) (w 0x90e27482430b61 0x6d219cc03d0671 0x1fca0dac27501c2 0x9d63f487ef04ea))) (q (q (w 0x1fcc1d581b50fc9 0xa543f587e90fde 0x9ac0ec8398836b 0x1d2c05c89070827) (w 0x13e40da8239052a 0x9a20dac5410b72 0x133453d846f86de 0xcf4345841301c2)) (q (w 0x20e440d885f10aa 0x6d629b8541036a 0x2d344a284570e49 0x15bc070802d073e) (w 0x1fbc3f48275084a 0x9ac10487f50fe6 0x2074074885684eb 0x1a9436b88611076)))) (q (q (q (w 0x9d40d0842505ae 0x6d427c8541052a 0x11ce08d84548827 0xa54070843506c1) (w 0xd840298b5086c3 0x9ac363864b08e6 0x104c0da8275052a 0x6d41b08412886b)) (q (w 0x16142c3800086c3 0x9740ee892d05ae 0x20dc40788771076 0x1c1c1b08793105e) (w 0x109432f86d70df2 0x6d4209826b04ea 0x13e41aa4001886a 0x776431885f1092))) (q (q (w 0x19ec034c63d00d1 0x150440d839902d6 0x192c30381dd01c2 0x109436382d70cbe) (w 0x212442f886310aa 0x6d400087f50f52 0x29843df40018a6e 0x9c20dac5b50b62)) (q (w 0x9e431e813d017e 0xae40eec16b1152 0x22a401d831684bb 0x9c63c187ef07ae) (w 0xb4c0ee879d0c25 0xd0c12a82710472 0x197c10986e105b2 0x1b1c325890b084a))))) (q (q (q (q (w 0x15ca0eec71312c6 0x187a18bc4b10956 0x219c13886cf07c2 0x156425781df0722) (w 0x9ac09c84d103c2 0x242c21286d70b72 0x4e612a82130d8e 0x12b441e89711021)) (q (w 0xd0c09c802d03ba 0x9ac0b386e105b2 0x109432f85b90b26 0x6d209cc7130d72) (w 0x2fc0aa41df88a2 0x77c016863d06c3 0x6dc14682930eae 0xc1c5a882790142))) (q (q (w 0x214c3f987091032 0x9ac09c87a5108a 0x258c363864b1216 0xe6427c85410e26) (w 0x25c05b41398002 0x4c09e81d70386 0x2d4413982770076 0x2de0b583d71152)) (q (w 0x2d4416881630c25 0x1fbc3ce823905a6 0x70e109867b016e 0x77e15d81b10c25) (w 0x2de10980b70cf5 0x1f944b783ef14f5 0xd842fc43078fd2 0x18f40d8831704f2)))) (q (q (q (w 0xa4414783070472 0xec09e81af016e 0x13e40b583d71152 0x77a01dc213094a) (w 0x70c1808291051e 0x1fbc3ce883d0472 0x42c984f90076 0x2d4201dc0e10b72)) (q (w 0x1fcc384881900d2 0x9ac01d87a5108a 0x242c21286d70cbe 0x1a2c36386070c96) (w 0xe643898963067a 0xee2a0813901c2 0x1b8416c828f04e1 0x1fac3f980710426))) (q (q (w 0x1b1c48584250cbe 0x9e4009815480d3 0x17e40b583d70c7a 0xaec09e81b10c26) (w 0xc04148828f007e 0xc5c07082130386 0x134451040138472 0xcac1ee84c706ba)) (q (w 0x9e405c842b0852 0x1c4c35c86c70c96 0x77e02887248273 0xb409cc4510271) (w 0x7743ad816b04e3 0x23fc0b3828d10ae 0x197c2c9826b0686 0x1c4c4b18317084a)))))))) (q (q (q (q (q (q (w 0xdcc07c42bb8472 0xa3c30b8521012a 0x6dc372820d041e 0x139c0508279075e) (w 0x1c2440c82d7111a 0xaec43087a510a6 0x192c4b183170a82 0x197c35287071216)) (q (w 0x109436387130472 0x9ac1cc870500d2 0x1a601d800109f2 0x102c09681230e49) (w 0x30c03d40958fd2 0x11340898115016a 0x1354124407b8236 0xeac4b8896f114a))) (q (q (w 0xa4414785410fca 0x1fbc3fb87f3016e 0xec27c87830fd2 0x1a9432f806901c2) (w 0x192c48584250dae 0xe6438986b90d8e 0x197c009886081f3 0x181c325890b084a)) (q (w 0x48e38989630d8e 0x55435983e3082d 0x5ac0b485ff0bf2 0x1d2c13c8291051e) (w 0xfc09e81b1037a 0xc5c09182d7076e 0x181c4b180f90472 0xe6436387130c96)))) (q (q (q (w 0x164c27c806901c2 0x552000c03b0002 0x9e431e80bf007e 0xa4412e403b8142) (w 0xd8c11e88a904aa 0x1a6363864b1216 0x42446183c30251 0x10e4494869281f3)) (q (w 0x14dc0004123825e 0x1fbc32d87e48003 0x629f80008363 0xb440c6813b0031) (w 0x68411e8b5105a6 0x258c18b86c70c96 0x1d2a00cc2390e26 0x12ca0c6c239037a))) (q (q (w 0x19a432586070d1a 0x5a413c41b785ae 0x4cc0f74249817e 0x834168836683df) (w 0x228c0d087a51736 0x13fa12ec2950686 0x20dc5cd86bb06b2 0x9ac016834304ba)) (q (w 0x90c2da425d852a 0x84c2ac424382de 0xeac109835a860f 0xd663c187f30fca) (w 0x78a1b0c3b31031 0xd0c37082d9051e 0x54e18f815283c7 0xb21b3c90d06fd))))) (q (q (q (q (w 0x9ac3f280490202 0x159c3f480010fe2 0x3a4428404984ea 0x20d442c885b102e) (w 0x3a621286d70d4a 0x4061df82fd0059 0x9d638989630699 0x149217ec2df10a9)) (q (w 0x9d4234847f0202 0x9ac07482fd0942 0x16e421286a50cbe 0x3a600080490ace) (w 0x1cf43b98131034d 0x6d4146823d0eba 0x10bc1c5802d040e 0x216440b885107d2))) (q (q (w 0x1b5c352865f106a 0x258c19e868b084a 0x95c4d441018e26 0x1bcc01685890822) (w 0xd5c21780f5057e 0x11a43e480fd0712 0x9d41ee83f30af2 0x192c13585770ae6)) (q (w 0xc5c3c786c50d8e 0x16e438989630472 0x4cc1ca41a78b26 0xa4c10f87530e62) (w 0x214c00c8815060a 0x10940d381410942 0xa3c32941418b26 0x11fc1908187027e)))) (q (q (q (w 0x1e4c41b844304ea 0x3a42c981010282 0xc5c212865f04d6 0x438989630472) (w 0x3a602485670b72 0x4062bb836f08c1 0xac17e830301dd 0x1be41358b73077a)) (q (w 0x258c363864b084a 0xae11c80010e26 0x109435289b90db9 0x258c250857707ba) (w 0xd9a077c2390e26 0xf44289870d0b06 0x12842b980ef103a 0xc5c3c786c50dae))) (q (q (w 0xb6438989630472 0xcfa077c4250cbe 0xc1414788f30432 0x641a9881510ae) (w 0x109436b83fb01de 0x18a00cc59301ee 0x8840aa832f06ae 0x17fc1f9809d163e)) (q (w 0x1b9414782910bf2 0xebc2bb8573042e 0x128416b84e700ea 0x214c430821b1032) (w 0x197c01580190f4a 0xcf434584250d4a 0x258c18b878f0d8a 0x8e42b380f70e26)))))) (q (q (q (q (q (w 0x66024800101d2 0x110c37581010111 0x258c00c86791076 0x43c786c50e26) (w 0x6607480490472 0x46c22086b51591 0x6408d8455023a 0xa4c3a940198002)) (q (w 0x188411d888a8057 0x2eac0eb8015015a 0x135c293828f0402 0x1fcc038816b09a6) (w 0x1fbc353874f0fe2 0x197c13587830fd6 0x1ae4363890b084a 0x64000871312c6))) (q (q (w 0x5ac1468270802b 0x21440e1875503ba 0x109432f826b10b2 0x258c11c83170c96) (w 0x242c3898019002a 0x216c2c980010d8e 0x197c42c894502ce 0x1260008019084a)) (q (w 0x5ac36182ff16a1 0x6fa031c23906ee 0x253410983430a36 0xb4c031885305be) (w 0xddc1d882cf05a2 0x5411c80490372 0x242c21286d704d6 0x16e400c86c70c96)))) (q (q (q (w 0x15dc12987c4802b 0x2f45d58415015a 0x5ac4e284d7017e 0x1d3c3f887f3046a) (w 0x9ac3f587ef0d4e 0x258c35c86c71216 0x12600c80010e26 0x21440098295016d)) (q (w 0x242c212865f10b2 0x258c36386070c96 0x16e400c80010e26 0x4e00a80e10092) (w 0x6e403ac1bd0579 0x38402480130113 0x1f92009c019002a 0xe9c1dd80610772))) (q (q (w 0x1394100832b06de 0x1fdc0b589c5148e 0x1fbc35387f10fe6 0x1b1c48584250dae) (w 0x1e3c36287130d72 0x5600980190002 0x9ac42c82bb0681 0x6400084250cbe)) (q (w 0xf4a024c0150026 0x2de11c81b900c6 0xb5c0b5803b01c1 0x21744288049036e) (w 0x8e418b80b70f42 0x258c00c8013002a 0x1c4c485864b0c0e 0x268c009c0010d8e))))) (q (q (q (q (w 0x6609e83b0802b 0x90c25d88ed06b1 0x1fcc4568209051a 0xee3f484250cbe) (w 0x1fdc28982e7037d 0x59c14787450076 0x84c45686e1128a 0x9ac3c187f10fe6)) (q (w 0x1b5c32f80130976 0xee0008015084a 0x12642c82130c09 0x19f406080610bd9) (w 0x197c10988ad116a 0xb54363890b084a 0x2832060c26b0556 0x217c451825d00a2))) (q (q (w 0xb5402480c10eea 0x197c25d826b0556 0x78c42c4049884a 0x8e418b84250cbe) (w 0x242c00c871312c6 0xffc2e840c18d8e 0xe42888155013a 0x22d42fc81bf02d2)) (q (w 0x84c16c88ad1756 0xc5c21286d70cbe 0x242c00c871312c6 0xb3c16081b90d8e) (w 0x8e41bb82d305a2 0x3a61f689ea813b 0x1cd402880ef8586 0xcc2a288190422)))) (q (w 0xb3c16a809d0eea 0x164c06081b906ee 0x1b1c48584bb0092 0x5400985b90472) (w 0x4ec03b0002 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15772106807),(1,14564114486),(4,1121499123834781831),(6,1080966727187955758),(7,626472924403040011171027271741),(8,1695883),(9,131956831895607),(10,131953878032430),(12,166042362306595),(14,14362820694),(16,101167351849095),(17,463918595677175822),(18,1612415116274950179),(19,86321931575342),(20,69521204589647310141702191),(21,1035911484024496183),(22,14362787926),(23,492749472769620044640452281518257154097186),(24,1035928528602734689),(25,16107331696),(26,128103306305670),(27,9150666050926625734753),(29,1080966169043066912),(31,1414163272303001611),(32,623986461906437495583209160721),(33,968376186748067886),(34,8117288054694513631372),(36,614090803668842084549725118496),(40,14429692049),(41,1035927976296177703),(42,1121499123834839191),(43,1080981568514555993),(44,1135039055814598703),(46,9187564034427402395801),(47,11806479189566281744401),(49,93702893335496070546251823),(52,255045874448277913801855459360),(55,12282208409),(56,8855274856800871374880),(58,32439284351009),(59,9731956782),(61,376865),(63,1080977172481114166),(65,62476170250782487533876831007606669346),(66,7600707155339020124207),(67,1040432681274458250),(68,481917599413035041),(69,747788327911460538984306098190),(74,102258474074145),(76,15052993577442018517068),(77,101712409255968),(78,1139542659602767904),(80,7870322672225898957079418149060642),(81,106394327527096638616862799),(82,954879131560116373),(83,5132066189152294008878099034480790),(86,264949393471234821048244518918),(88,9187523502580377649304),(89,14430101639),(90,10201727009),(91,767614107554511574831888523311),(93,15532703494002704834582),(98,824256598410469415),(99,846779546564911238),(103,492749472769620044640562970988798953144352),(104,4381532845129687776024823055073327),(105,9187559539076192723097),(112,704545),(113,61147003124512628533347503399548428322),(115,58830449360938),(116,1139528367697272978),(118,37480390175749196260900892),(119,9335174015264610295954),(120,111230326025496487155851281),(121,1805998431794724936),(122,1824012830304206920),(124,76171514199764313826771148),(126,53332488683552),(129,6490987632594705109214010131570720),(130,116010692018355),(132,136903762043084),(133,69520835506133846121111594),(134,61151628041264717849776158832346128416),(135,563003285104230429),(142,1761313),(143,136354006147224),(144,10470162465),(145,8486209423169792294958),(148,14228750536),(154,86321931624502),(156,616559126116014589714547228710),(159,32438814507037),(161,968365739173101614),(162,94018043199622),(163,139101912760467),(164,1917155),(165,14905419600110310195234),(166,92918531571846),(167,1837523629186318408),(168,16980353224),(169,9335174029561348923596),(170,1751918947952836614),(171,4036603681094880910121575425590015564813008928),(173,1139547610761756872),(174,10067517575),(175,194620672491619),(183,136903761952921),(184,76169927396920719559032864),(185,11806461172968749006865),(186,14429593735),(187,100616656707630),(189,1121523313157791913),(190,100616522227758),(191,127005875298350),(193,13577366650333239713809),(194,1035920284480225327),(195,11806753962473153822752),(196,1035927981061619759),(197,1121514518204801081),(198,32439351566369),(199,1612345298024603689),(200,1053959972092993583),(202,61147003124512628533347503398608715808),(204,100617193595030),(205,69520097640877802478682159),(206,1121496922394984494),(208,4026990624),(209,9187451426292628529286),(210,131955220938833),(212,131957033476281),(213,15704342561),(216,7261672152791911627048988138987567),(219,15975443350225244577839),(224,594266230589977039943995088928),(226,102815948431406),(229,102815813951534),(230,23575307942155871548686342),(232,1053936882281431087),(234,657604719695413281),(236,74962256289203565623631904),(239,968376185002606608),(240,62129386946608),(242,8117414164281381068948),(243,13892763783),(244,1121499123901980838),(245,98968060395688),(246,463919145969901590),(247,7896026207200690184331),(248,4169432579003828789280),(249,75264192600716640523984943),(251,1121498574078943278),(252,851282596503937190),(253,37480722140563735369343010),(256,91282754872004453815599118),(257,94019452526638),(258,11476787246),(259,14497276051),(260,1116994974383554617),(261,11806753978420099285024),(264,1360130521329647633),(266,16980263112),(273,11843246592869737431062),(274,963883580156223566),(276,14161174670),(277,1080961228892078127),(279,127558851551271),(283,297135835857889432578000748568),(286,3758489632),(287,684626314170916880),(292,11437373169107428827143),(293,100067639189650),(294,9298276037810811961432),(295,819738704729604143),(296,113652235457531251960594505),(300,255045873156951779398740230154),(301,53332220182560),(304,129205167112331),(305,12214255649),(306,14942425704640249831496),(307,927842139089559599),(308,16980197533),(310,3367551376800415157656411500290138221190660130),(311,14765629579),(317,968354193495605302),(318,842273747646120104),(319,247603725516224686323537100806),(320,15053106169082507141192),(321,9335106446426457137199),(325,15052993577442286829597),(331,69520097640877802478755887),(332,132505379938449),(333,98967590625448),(334,479138343840596640478122039811007288967193),(336,25841274978329),(341,9150666024530091565088),(344,1121523315305160857),(345,4464621025927287398432),(350,265742617403465750),(352,481917599413035034),(354,1053955575052918831),(365,563008781253255215),(366,74962256181103973447884832),(368,75262421235833074935398429),(372,1135033560404377661),(373,2515266397298923014271456770277404),(379,1139514620849135674),(380,53330273763357),(381,842273747042107549),(387,1657386792527921199),(388,175925887434784),(389,175925887369248),(390,175925618933792),(391,117659220983947),(392,1035945572240769113),(393,74961001311562375147143200),(394,12986944724889504055321),(395,24831107122),(396,1139513522344231051),(397,9297996768450332860474),(402,8633913948806540812302),(403,8855274910680699306016),(404,279804675603033005058632851490),(406,3579060206902842753046),(408,47834259308566),(410,103375480398456633684475911),(411,15772385419),(412,23576820647231358261919759),(413,15089945614031377539106),(414,428),(416,792357796619918102712984354848),(417,62126165450784),(418,247613398103517339262421909510),(419,560846487607681651636061299322229667151904),(421,12282028078),(424,297135835857889432578336325656),(426,37783101304554360110768160),(429,2434168957718266375670545084858400),(430,7785300018),(431,1360178899908419598),(432,76171182000661426742878240),(433,4026925088),(434,9335106446426121519151),(436,1121499123834757255),(437,9150666042132076609590),(438,1657386792058101839),(442,767592344306610830799523930134),(443,481918149437308975),(444,8634004068086947668106),(445,14429937710),(446,8486493184035741163654),(448,131950657454192),(453,500954136914040568625366293155679532867616),(457,16980181075),(459,9298276008123997814842),(460,1925166),(462,9335174029561348718773),(463,15200662114420499152913),(464,563012083009773610),(466,139100771729565),(468,202317723639856),(469,8855364999164914704442),(470,1504246261309030414),(474,128107534688406),(475,68723436568618),(484,103366643572878),(490,2213825487468602114080),(492,4612194984015663063088),(493,7505108120034717828284770453880930),(498,9335043406478376927403),(500,12987016787981637378080),(508,53882311598165),(510,747786512751271676035192856590),(513,8633796882710530146410),(514,76171514195260712118722727),(515,8486470650642897723439),(516,623994323983120692976801988655),(517,102265050841121),(519,1116993322700849286),(524,1540279456911474710),(525,1121496924475826326),(526,1080992568866095151),(528,4126125166683064166212123992908129399002726434),(529,1053958323831988271),(530,413),(531,1035943925054070831),(534,1040449725516800150),(536,102816552149038),(541,64683139704580399163506713),(542,8486331036855090610223),(543,69520097645399546329890863),(545,128658296299616),(547,76473192009105195299553327),(548,10067468334),(549,1053945129088401455),(551,3481903),(553,8486470661088258187311),(555,118207768829998),(556,91279212552157270794166310),(558,84122707042350),(559,1080943079433035808),(565,1080943079164600352),(567,16979828811),(572,1035946125889749142),(573,1035946125621125267),(579,100949106403997718168330257),(580,12987052816778052313120),(581,10537279627),(585,10200817688),(591,436897548205293590),(593,14362951826),(606,8295815047059457006195102043095072),(608,15772336267),(613,1121523315305283751),(615,15200626076826045120544),(625,59380809392170),(627,1441220604195176480),(634,9335174029561080242357),(635,13355929156955920621615),(637,26391433527334),(638,69521130482871455388450832),(645,3991996744684384869592982791661288652735299618),(657,10268844167),(659,1441214007192444960),(661,10470228001),(663,10537345171),(664,11806479219253095694365),(666,563003285641101341),(683,487304290122605574901487157182466651111458),(685,1657386792527724592),(687,544997684231667760),(689,7383589410300383433029353218596896),(691,1695790),(694,91282754466637057448337422),(704,139100771688618),(710,508960090113040416),(712,68727597662268),(720,1693419988130136120),(721,1693419987324829752),(724,8855364976076176875535),(734,79171280052271),(736,102264782405665),(737,1117024661197946937),(738,1711436585662906428),(745,5030631862445306618670890688569376),(747,1396182408629755942),(749,127558852591782),(750,424),(752,138550948626493),(753,12618036865563303231567),(754,8855473096552094556231),(760,623994626214584615929455706284),(767,15089887040847405711394),(771,3547451),(772,10067517579),(774,3318031),(776,927827290380279867),(778,8634004010904221769771),(780,8634112140176970268700),(785,963870386017124491),(786,8634112156669644849190),(787,936862531476611143),(790,594273485251992125911155195951),(791,1040450275608289415),(794,1121523313090437255),(798,11437373171306787553299),(799,112443752373287389384835154),(803,684627416971264024),(804,8633913996085943459883),(805,3547447),(806,614054529363309102598229131288),(807,3350841),(808,1135020366264647741),(810,968374534997622918),(812,968374534997680271),(820,3547457),(822,1121528812863414441),(823,837770147146154130),(825,1630361895557636173),(829,1441214007192518703),(833,950361788238839958),(836,3481935),(837,3514703),(841,1035908187906162790),(842,1053959974374490255),(845,3514711),(847,8486322008206566809616),(848,12617998496),(849,1080944184179867760),(851,1053968769124950074),(859,1053968768856514614),(860,3449191),(862,102816552403090),(866,3416427),(867,432),(868,3481963),(870,623994323983012606580040876080),(874,1116972981198831736),(876,9187577558973266985127),(878,12987016787981905813536),(880,62126433886240),(883,1310855),(884,13893034119),(886,15827815375333176762400),(891,1053922586415644778),(893,1139547610761617589),(897,34155733486843123370377230),(898,9298239979321207152672),(901,9298239938636793921578),(902,4612194978517769216032),(903,10268844174),(904,86321730297995),(905,420),(906,139100771582109),(927,1135044010866049236),(935,886435798775119776134115835951),(942,1441184320109936669),(948,623994320736079376242646048800),(957,30789479956497),(958,136351656902713),(960,1035911484024758359),(962,837749804301860922),(966,927821796849270862),(967,416),(970,80273610948704),(975,58830784872486),(977,136349643120727),(981,1441184319908610073),(987,1139547609419407541),(988,2213825487468602064910),(989,136353804386393),(990,7896134288640320413774),(992,837770698043064486),(995,12987016787981636993041),(996,53332488618016),(1000,58830784905258),(1011,1117010367815032890),(1040,871584749913088801011032358944),(1041,2213825487468333629454),(1076,130872972157180921396854798),(1080,96723363809133159824875552),(1082,8855364996965891448886),(1083,1117019159009239136),(1084,1117019161626460249),(1085,10268860561),(1091,1117012018828288152),(1092,3383599),(1094,68723436552224),(1101,1711436585998450748),(1102,3481959),(1103,14362468491),(1105,66524144861216),(1108,11142297321521979711530),(1110,1441214006924009504),(1112,1080949679992578107),(1114,11142315338119512449038),(1117,14429905038),(1118,1396182408629731366),(1120,118211527385238),(1131,3514721),(1132,34155733486838174024327200),(1133,1441220608355901472),(1136,851266649558089786),(1143,127006076756103),(1151,563012079788089376),(1153,10738606219),(1157,3547439),(1166,136351656443961),(1168,13892845707),(1172,10738671763),(1180,12282232979),(1182,3383631),(1186,544997681010171936),(1187,130305953980587),(1190,1035930179346415677),(1201,3449203),(1205,128656954998922),(1206,8855401009271242760281),(1207,13577312604388260962351),(1211,9298194954321929101383),(1215,12282126478),(1216,1163297),(1232,1504311682318065678),(1233,1892398),(1235,138552156962972),(1236,1396148323836420118),(1242,10537320593),(1246,11437445227251558113302),(1258,103366643605651),(1263,12282232985),(1268,927840490828922958),(1269,16980263069),(1272,8486430115490425069607),(1280,1360112928807854094),(1286,131951059410991),(1290,8486470663288824971398),(1294,136351858401432),(1295,129758144315562),(1298,130872123606985967155937327),(1300,136903694032953),(1308,16980467917),(1312,1441218407722090521),(1325,100949106403997718168084494),(1330,100616052613262),(1332,113810192122001),(1335,13208413754460270772294),(1337,1974318),(1341,100949475365906288218857546),(1346,411078048925814595148352666896638757109794),(1363,1802315),(1365,113811735707783),(1367,1310743),(1380,1053959974374490250),(1381,13872496536165609562167),(1386,13208332681419566997542),(1390,1139547610493149365),(1392,9298240005716868702286),(1397,9150404798711757217846),(1402,968376736504135827),(1404,1121523865061089449),(1411,10537279630),(1412,13892821137),(1421,14905419600110645796898),(1422,12550840490),(1423,594245071879327059109264850984),(1426,9150639005135377129515),(1427,139100771664029),(1428,10268860558),(1432,8855491099955487432747),(1435,76473745533047689356681368),(1442,98416425255046),(1448,1396148323836420134),(1450,9298086840441269624910),(1452,9298239962829606887517),(1467,100616052547719),(1469,9150512881256066572303),(1472,100616790794378),(1475,6774919088359350094986369808326673),(1481,842273747645841542),(1485,1117024663345430617),(1493,1360149213027319846),(1498,100615851237521)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2512262 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xc5c42c835510b9 0x30638989630472 0x164c1a385451039 0x4c25d87050092) (w 0xb4c21288610dae 0xedc02c801906ee 0x27406082390372 0x4363890b0076)) (q (w 0x2bc1f6403b802a 0x11fc4f581070802 0x14144b783388093 0xbac056851703fa) (w 0x137c2bf80bf017a 0x2b2c33d85a10176 0x9ac3fa82090fce 0x1be436b865f0e26))) (q (q (w 0x1b14363890b084a 0x43f887eb0f1e 0x3a202cc7e90426 0xc8c241805b008a) (w 0x46c2e0840b023a 0xac417b8048808b 0x1c9402c804502de 0x17042058125025a)) (q (w 0x38408e811b0fd2 0xec00987f30b72 0x54363890b0032 0x2f40b1827e808b) (w 0xaf45d582d105a6 0x6e416083770072 0xc5c48581ab07fa 0x8e4124871312c6)))) (q (q (q (w 0x38400086c70c96 0x2cc403a40398426 0x242c00c80450072 0xec00080150d8e) (w 0x1fa42a286cc808b 0x5402282130026 0x1c2a009c7f30002 0xec0d580390372)) (q (w 0x1b1c4858019008a 0x4c11c80150002 0x216447f885c8027 0xe65398012802b) (w 0x1fbc175816b0bad 0x1a7a01dc7830fd6 0x26a45a880b9136a 0x1dec2dc826b0076))) (q (q (w 0x1b1c32582950342 0xe4451820f041a 0xee009853901f6 0xa2c056815709c5) (w 0x8c42ff84d90036 0x1d8c3a78625012e 0x1e0c3f587f10d4e 0x5ac5a88277117a)) (q (w 0x1534000826b129a 0x192c14a81a10026 0x1b1438986b90d8e 0x228c107820d0f1e) (w 0x16e401d81870a72 0x4c212865f052a 0x18c42a401b8072 0x242c01c885b0fea))))) (q (q (q (q (w 0x400d86c70c96 0x6c200dc0130a72 0x63401dc6a70a76 0x11600080e10026) (w 0x46c3f38aaf0175 0x6c38980e1023a 0x12600d8295031a 0x6ac02480890fe9)) (q (w 0x6e01c80010036 0x76c107823105d5 0x192c0d0823d04e6 0x83445440498d8e) (w 0xb8c28540598366 0x10840d0823d0092 0x16e4009854d0d4e 0x5ac3f587830b26))) (q (q (w 0x16438989630d72 0x1fbc00d86c71216 0xe429c80010fe2 0x9c09140498026) (w 0x14ec18e8384804f 0x1dc4388800f04d2 0x6840b580b90e62 0x2d444d4877b0eba)) (q (w 0x1b1c32584250cbe 0x6c02480130072 0xbfc01f400f8002 0x2fc31e806902aa) (w 0x1d540508139005a 0x5ac03182790f42 0x181c325890b04d6 0x258c11c83170d8e)))) (q (q (q (w 0xfe149828d0e26 0x44406680c301dd 0x253445a812f00c2 0x1d4c1bb82cf05fe) (w 0x3c149803f10a2 0x1b1c48580010472 0x14e401c801b0092 0x164210400f8026)) (q (w 0x25435387ef008a 0x4c2a687830fd6 0x40d585930b72 0x258c35c86c71216) (w 0x6e007801b0e26 0x1c4c35c804500f5 0xddc03d4045801e 0x6c11c80450602))) (q (q (w 0x14e400780010356 0x77c18d400f8026 0xe5c3f481730fce 0x2dc007826b0fea) (w 0x197c13583410072 0x1b1c325890b084a 0x142a00dc001001e 0x197c184823d05ca)) (q (w 0x11638986b9084a 0x11414782910aad 0x1fbc3fb816b00b2 0x1e0c3f587f10d4e) (w 0x1b1c48580130a9a 0x400787130d72 0x214401f81b6808b 0xe402280b710ba)))))) (q (q (q (q (q (w 0x242c325801b0b26 0x6e000800f0d8e 0x384009803b0129 0x438986b90036) (w 0x2dc03d801a8073 0x1b1c485864b0072 0x400d81ab001e 0x429c80128003)) (q (w 0x1ccc09387548003 0x4e1918152801f 0x96200dc8ff0329 0xf43e840398126) (w 0x18343e9839f00d6 0xb4c485814b116a 0x1b1c0b6816505a2 0xaac10984fb084a))) (q (q (w 0x19243ef87d90fb6 0x1dfc3ea82630fba 0x159c1d180010f96 0xeec313403b8a82) (w 0x157c53781b90fa2 0x20cc22188350426 0x15043f488371072 0xf62b387130d72)) (q (w 0x1fc442c801b10a1 0x6421286d71082 0xf200dc6c71216 0x1e1201ec03b006e) (w 0x6ec3f587ef0072 0x6c12a81d7116a 0x7f4592846b08be 0x1e403e808b141a)))) (q (q (q (w 0x242c2a0803d00c2 0x2eaa00dc5670d8e 0x6a01cc343018a 0x15b200dc03b0dd2) (w 0x3a01ec06100f2 0x45c53280d50806 0x24e437b400f8236 0x3e08d800f00fa)) (q (w 0x2d43ca848b0ed5 0x1164c0801a807f 0x1f401e89390f09 0x242c08d800f008a) (w 0x150401d801b0d8e 0x6c08d8aab0ace 0xc92007c53b0076 0x280439b401b8b7a))) (q (q (w 0xe442b1403b964a 0x15cc2cb830703c2 0xae435986d302be 0x242c4b18a850bfe) (w 0xb4c151865f0dae 0x1094363871305a2 0x11610986e10686 0xd0c48582d104d9)) (q (w 0x12610986c70dc2 0x122007c545001d 0x1e4c41a88370372 0x29a202cc001105e) (w 0x46c090852b0196 0x18e16787b880b7 0x15cc3e3809f0399 0x10bc0dd80170ae2))))) (q (q (q (q (w 0x2eac10084c90af2 0x5840cf86d915f2 0xe8c27a87c1087e 0x1b1c485833d11ae) (w 0x3c38989630d72 0x2c2439240178ace 0x5c3fb85e10306 0x1b5c2a087f10d4e)) (q (w 0x84c146842506c6 0x1fcc3f787e900e2 0x159c00087830f96 0x39c2378760802f) (w 0x19243ed8213027e 0x43ee86b70812 0x25fc37b40698ace 0x2eac10081b900c2))) (q (q (w 0xd0c14687c102c2 0x13d437480110702 0x159c363890b00d2 0x3e00b8541001e) (w 0x46406a80110ed1 0x1b1c4858015007a 0x150403486e90ace 0x1a8a007c00f002e)) (q (w 0x3a00ac0870136 0x752007c53b0a8a 0x16c49c89211612 0x3c131811b1556) (w 0x8bc1d6400f8002 0x13a40f9401783fe 0x1c8c22b8742807b 0x109403f839f088a)))) (q (q (q (w 0x43ee87df06d6 0x36c337405b801e 0x268c01b800702fa 0x62c11e405b80b6) (w 0x1eac378833b0c7e 0xd3c11b814f01e6 0x164c35b867307b6 0xc3ee87d50efe)) (q (w 0x197c1fa840d0fb6 0x1c4c4b187cb084a 0x3c000878f0d8a 0x1f2432f81031346) (w 0x1f2c02d807f084a 0x21d41cc87db0006 0x1a600087dd001e 0x1f64035caa714f5))) (q (q (w 0x1a2c23489a30fba 0x1a400e833d0f92 0x3c00087cf10ea 0x1ef40378b5480d3) (w 0x32c22e873880e3 0x10642b875b0082 0xe2c3b880270f01 0xc540388041021e)) (q (w 0x1b5c352825b0f92 0x9e19e868b084a 0x1c3403b8b0716a9 0xf141d581a5103a) (w 0x11ec0a14075801e 0x2854341807781be 0x1a406f8043001e 0x29c3e040439346))))))) (q (q (q (q (q (q (w 0x1ee15780cb0836 0x10bc3de80710f6e 0x1c6007825b0f92 0x52a03ec0cb08b9) (w 0xca407a823d031e 0x1d2407e87ab07f2 0x27a40e9807d044a 0xf341e5807509ea)) (q (w 0x20542508071034a 0x1f9440b878b1022 0x197c03489a303ee 0x7438986b9084a) (w 0x16c00783990086 0x1ec035831080e3 0xcf434589a309ea 0x12f2035c42f003a))) (q (q (w 0x1041ec8281043a 0x10cc234806b004e 0x163436e836d062a 0x1ae403883c5004a) (w 0x109438986a50dae 0x3c021801d1346 0x1da013c06900b6 0x3c06f866f02fe)) (q (w 0x32c02b81ec8083 0x58433780438172 0x17941cc88590f3e 0x74007881910a6) (w 0x1a401380330082 0x3c23d40279346 0x1044d180010fa6 0x168a020c0010fa6)))) (q (q (q (w 0x1f43d1874d054a 0x20e407888770e5a 0x43e989a300af 0x109437c86d7101e) (w 0x3c41b8041003a 0x82c2da405b804e 0x1554081406993d6 0xf74034883b111a)) (q (w 0x2e40f68331085e 0x130c0b084d10cde 0x20cc19984430f3e 0x197c007880f0fd2) (w 0x1f4c38986b9084a 0xe644d188350002 0x10400e805b033a 0x401387d3106e))) (q (q (w 0xd0c51481e0804f 0x1f7c00180418426 0x3c01388750566 0x22ea02dc0010fba) (w 0x37c363886900c2 0x1a6013821300b6 0x11941f5804d04f5 0x1f92035c151042a)) (q (w 0x692038c00f0c2a 0x9c18985d30a46 0xdc034801d001e 0xb4c326407580b6) (w 0x65c12a87e7086e 0x1b842c682b303c2 0x403a83c50686 0x9c1098069003a))))) (q (q (q (q (w 0x1240dc804480eb 0x1f9440d878b1022 0xd6a024c00f0002 0xf1410982b30f52) (w 0x1d425d804900ef 0x99c0774049804e 0x3c3f283610c22 0x1d601386e1059e)) (q (w 0x26426b864f054d 0x16340f0831506b6 0x1b8412a84cf078a 0x109436b83a90686) (w 0x242c00c80750426 0x164c19e86c711ae 0x4034801d0092 0x22ea00cc05b004e))) (q (q (w 0x28344344049852e 0x1a606f80610cb2 0x1b1c019805b1176 0x66a03ac0270032) (w 0x2e1c39a804302ba 0x1a2c40c803310a6 0x10e007801d067a 0x8cc238846d163d)) (q (w 0x64c051832d041a 0x4cc05c836306ee 0x4644588775064e 0x1cd4036848b1206) (w 0x130442c8b310422 0x1fcc21286a51032 0x3c00e86c71216 0x1d402188ef0d46)))) (q (q (q (w 0x64019805b004e 0x289407180448033 0xa943a680cb025e 0x84c3c9882f0fa6) (w 0x1b5c1a186c711fe 0x1b8416a876b084a 0x58424584588087 0x10fc3e08179029a)) (q (w 0x99c407883709ea 0x11600087d3001e 0x11425d853f00b1 0xb543b580431072) (w 0xd0c370890b051a 0x1fa441b87050d8e 0x6600080270032 0x9e090806f0169))) (q (q (w 0x2ed401fc12b007d 0x277c249852b01f6 0x9c021c11b16ee 0x1160008263004f) (w 0x99458d40198032 0x223446d82d71136 0x174014828880b3 0x62014c2af08a2)) (q (w 0x83414e405b94e6 0x6202ec88d09ce 0x2e0408c40758a6e 0x1f62bd843a80f7) (w 0x7ea03fc0310da9 0x1d7417c8089853e 0xe341b782690ec2 0x1f6c32484f70a0e)))))) (q (q (q (q (q (w 0x1643f085370d6e 0x1a9438386c90912 0x1f7c21285dd0cbe 0x1dfc3ea87d30f9e) (w 0x3c00c80010f96 0x1824494807e80b3 0x1fe06581330a46 0x22e01880db02b9)) (q (w 0x1d6443182a100b9 0x1fd442487a91036 0xa5c08c40938116 0x7ec185409581b6) (w 0x1eac283802f06e2 0x2c9425084e30542 0x206c42a875910b6 0x22c3fa88490f52))) (q (q (w 0x197c00c854d0b72 0x3c2ee86c9084a 0x235c03f809300fe 0x3c212865f067a) (w 0x61c044813e80ff 0x1fa42dc82690ed6 0xfc407a40898f26 0x17142b882511636)) (q (w 0xb6c2bd888d05ae 0xdbc1b880891076 0x20d427b81b90a0e 0x203c41c88330886) (w 0x197c3f4882f0f26 0x227421287070df2 0x1c4c4b185dd0d92 0x2dec01d4089801e)))) (q (q (q (w 0x1c04a403b801e 0x22403f803b0062 0x16403a86c71216 0xee00c853900b6) (w 0x4cc3048939081d 0xfc24940598196 0x3ec08d86e700de 0x4131800f04ce)) (q (w 0x14aa01fc03b00b6 0x4131811b13be 0x1d4a01dc03f0076 0xfe3a4871b14b6) (w 0x10ac03283c71341 0x7402880cd0e46 0x400787cf0fa6 0x121c09a872280ff))) (q (q (w 0x1f6400187d300fe 0x3c3e785dd0d12 0xd8a03fc05b0002 0xbc283838d03f6) (w 0x1adc3ed864909ee 0xa843d5805d0a6e 0x1a94364807f0e86 0x153421285dd0cbe)) (q (w 0x1dfc3e580450b26 0x6401d87d30faa 0x16c000800f0f9e 0x66a017c0190a72) (w 0x99c00c80df0a72 0x10dc0f6405d801e 0x1fe3c686470d26 0x17c1c783df01d9))))) (q (q (q (q (w 0x3f412d8419079e 0x1f9440882250e52 0x109419e869b0cbe 0x13f202fc01d001e) (w 0xc5401f4089847e 0x17c0448065078e 0x1a9407d807f0916 0x3c2ee8689084a)) (q (w 0x14dc00d403f803a 0x7b4245823f00ca 0xfc40788330f2a 0x99c00c819b0172) (w 0x14e402e801d001e 0xbc00c804500de 0x23bc04a401b80b6 0x16c01782670036))) (q (q (w 0x33c3b9401b801e 0x1adc1c98570805f 0x15e427787e10a6e 0x642d885b505c2) (w 0xa3438989630006 0x6c3b082d50342 0x4131803b0f96 0x10fa000c0010fa6)) (q (w 0x19b42d8843d04be 0x109c25140038032 0x114c024403f88ce 0x3c02d800101be) (w 0xe3411981fa8093 0x128427b83770fa2 0x184440b807105f2 0x203c3c588150ece)))) (q (q (q (w 0x3c2ee86c90fca 0x8f40fa87d080bb 0x1f0401f828d06de 0x130c0b084d115ba) (w 0x1a9c3f883330c4a 0x742ee889d0fde 0x7e40658b3680bf 0x1dc2037c2890f82)) (q (w 0x197c3ae876d005e 0xbe2ee86c9084a 0xfc403388410689 0x178c011879f07c6) (w 0x8cc2ff40238666 0xd8c1bb820f041a 0x25343b888510516 0xdbc19a8023107a))) (q (q (w 0x11a41c783c108ca 0x1a6c34480fd04b6 0x177444e8025067a 0x2b52011c42f003a) (w 0x8c033c8330886 0xa34001806f02c2 0x174012805f005e 0x22742c9854d0b72)) (q (w 0x7400c80750bba 0x1d9c29a881c8047 0xa74419402f901e 0x7b43a9831710ae) (w 0xa1405c80cb045a 0x1e7a02ec28d0512 0x17e42b885d12ee 0x1be3b883330c31)))))))) (q (q (q (q (q (q (q (w 0x17c037853500cd 0xbc012805d02c2 0x8341468003085e 0x17841b181a1041e) (w 0x1a94024801d0046 0x258c2ee889d084a 0x403a800f0e26 0x11401d801b00b6)) (q (w 0x162000c0190a72 0xadc00040038a46 0x6635e8000801f 0x2c74166843106f1) (w 0x904000401b8002 0x8e1228000803b 0x2012c2ef0001 0x724000402f85da))) (q (q (w 0x1160e780008077 0x2024c2c70001 0xb2400040598596 0x17617a800080b7) (w 0x202fc2cd0001 0x72c0004067838a 0x1c6123800080df 0x203ac1c70001)) (q (w 0xbc4000407f85e6 0x3e00788e08113 0x2045c4230001 0xd9400040938862) (w 0x25e3508000812b 0x204cc6fb0001 0x9f4000409b964e 0x27e2038000813b)))) (q (q (q (w 0x2050c4470001 0x2bd400040a78896 0x2be17d8000815b 0x205bc2830001) (w 0x3400040bb8632 0x2f61628000801b 0x205fc9d50001 0xda400040c184c2)) (q (w 0x33e0f48000818b 0x202ac0550001 0xe9400040e18792 0x39e2c0800081c7) (w 0x2074cb1d0001 0x31c00040ed8e2a 0x3460688000818f 0x2077c37b0001))) (q (q (w 0x2400040f19726 0x9a423f83e48003 0x5dc067400980ba 0xe843f0405d855a) (w 0xaa406740f38fb2 0x17403382030536 0x2b24102822880bb 0x24c2b3896b0036)) (q (w 0x15a00dc0ef0732 0x3bc40f86d70df2 0x3401b880f084a 0x6c1a5856714e6) (w 0x26004809a801b 0x2bc01780890535 0x1bc02e807a805f 0x15422480f0806f))))) (q (q (q (q (w 0x6c1a5803700be 0x3cc3ee400d801a 0x3a40f5401b8fb6 0x3201bc05f01ce) (w 0x6bc02c400d9346 0x1760b584fa80af 0x19e2ee844f03f9 0x24f400b406f80c2)) (q (w 0x7c432f84d11112 0x287a00bc213115a 0x5ea03dc383008a 0x173402c4089855a) (w 0x116022833700f6 0x33a01dc03b01cd 0x5c217828d0996 0x2b203dc3c507d2))) (q (q (w 0x22e06c808b085a 0x24e0c083490bb5 0xa34485835f019d 0x84c03d80170d5a) (w 0x96012839c802f 0xa3406784050309 0x29a03dc00d0686 0x2b6006801101e2)) (q (w 0x6bc0a280bf0071 0x3437082cf0092 0x51400c403981e2 0x5d408482070093) (w 0x7c04240d9805a 0x1192073c1150226 0x54400c80a1009e 0x3a600680bd02ea)))) (q (q (q (w 0x3408a806d0141 0xb401e80e881df 0x3a629f8149001a 0x2dc56481750141) (w 0x14fc04480bb001a 0x362074c0e901e7 0xca06cca39008a 0x2ac02d82cf0dc2)) (q (w 0x1072055c0d708f2 0x35e074800d01b2 0x27c06f86590231 0x16342178040813f) (w 0x20a440f83c50083 0x3a406b809f101a 0x9bc094409f801a 0x2f400981510142))) (q (q (w 0x340a4803d001a 0x252009c02d0a7e 0xf600280070496 0x14fc012800d0026) (w 0x28431a81368027 0x14fc00680b701ce 0x5a05bc0890176 0x20a440f872b00ca)) (q (w 0x21a00bc1a5101a 0x1954049862f0352 0x22405d80170116 0x27c006853f0026) (w 0x6bc05580188027 0x5e506802d0216 0x34c0898009026d 0x10440f406581be)))))) (q (q (q (q (q (w 0x5c032880d1052 0x3404f81a50026 0x4cc03686228027 0x2f400680ef0142) (w 0x1034006803d001a 0x16c167845e802f 0x2d1408c403d8496 0x1c020c00d010a)) (q (w 0x3401e800b012a 0x462043c01700cb 0x26c02a81af00de 0x14fc00680b7012a) (w 0x3cc50680890176 0x3429f8025010e 0x1bb44f840878026 0x11a4045c66700a6))) (q (q (w 0x118c0d7830b07aa 0x2fc054805f059e 0x24e0068213168a 0x17c02d81af00c5) (w 0x14c46c89f080c7 0x13cc0d68823051a 0x84c02c8037059e 0x118c23384690a1a)) (q (w 0x8c1098063020a 0x184046808f00c6 0x84c04981190226 0x6240248033028e) (w 0x28e40608087001a 0x149c04583d48047 0x88c18440378426 0x1d5c3ee896d0526)))) (q (q (q (w 0x118c2348037106e 0xc7c02d83ed059e 0x251c04c815b0496 0x6425180b9035e) (w 0x8c003815d0a46 0x4c206800d1472 0x6bc0374023810e 0xb3c02c80e1006f)) (q (w 0x4c012801680c7 0x2ca409b40178046 0x104042804901c6 0x42a011c00d01ce) (w 0x1c037c019035e 0x8e00680c10046 0x21c011802500c9 0x5e0068017141a))) (q (q (w 0xfc078850d00bd 0x3420e800d008a 0x8c01d80008047 0x10340438017083a) (w 0x122009c00d0026 0x24200bc00d017a 0x1cfc27580350456 0x269c20f83e70736)) (q (w 0x1d4023846708ca 0x1c3c0058019009e 0x3400b806d0232 0x14fc0ba80510026) (w 0x7bc08a4023805a 0x5a01ac06d0232 0x8c20680350a7e 0xee0ac81d0802f))))) (q (q (q (q (w 0xfe05380190496 0x14fc01a8017000e 0x5e0068023081a 0x8e0068041014d) (w 0x4ec2ad835b15c1 0x13ec12786d70b52 0x694506842500ce 0x6bc0258119019a)) (q (w 0x2c25d85930032 0x5c00680130046 0xdc00c40458a7e 0x11400380dd0232) (w 0xde0068017141a 0x8c005830f0031 0x8e29f8037002e 0x1c00c803b0079))) (q (q (w 0x5c29f8023000a 0x18c3704017801a 0xde01980238426 0x1944174810d00a5) (w 0x235c34586e11756 0x1b5c363890b067a 0x2d64051403b884a 0x235c01d8819106e)) (q (w 0x4540168131067a 0x1cc2918175035e 0x30401b80490032 0x5c009800d09f2) (w 0xdc20e800c806f 0x2c0204037802e 0x42c0d7801900be 0x3401b8a0d002e)))) (q (q (q (w 0x1c506806e8077 0x3400b80370076 0x1a41098032802f 0x22ec03080df10d2) (w 0x5400640378d8e 0x154187805e802b 0x27201dc06d0232 0xb3c02c805b00ea)) (q (w 0x19a401d8a0d0616 0x5401ec0370d8e 0x5600680170112 0x99c143828d10e1) (w 0x21a2020c07101aa 0x57408c8a0d00c2 0x10400a804581b6 0x4c00686c70cd2))) (q (q (w 0xe43514015802e 0x5842d481fe80a3 0xab450680cf00f6 0xdc028803d0076) (w 0x1b1c33480411216 0x340098017002a 0x5c00686c7008a 0x1cea00ac5450027)) (q (w 0xa4c3ad87570a62 0x44024401790e2 0x8c00640378026 0x92a011c0370066) (w 0x962a080a7004a 0xaa00dc5410035 0x4c4506846b00ba 0x640d7801b002e))))))) (q (q (q (q (q (w 0x45401286c70cd2 0x1c0f380810192 0x3400a8023000a 0x150405640158026) (w 0x4e00a80130dd2 0x14ac01a887b0091 0x7c08e80ed0242 0x5608d8113022a)) (q (w 0x2f402f850d08cd 0x227c0248b450152 0x45400f811d001a 0x5e009811b0226) (w 0x1e405a80c303a9 0x7c00b801b9242 0x4c08d8113022a 0x32c02180b4802f))) (q (q (w 0x4c08d8113002e 0x20e44a287d28027 0x33446b8821106e 0x119408c833d08d2) (w 0x64027804b0946 0x5e009800d0092 0xb741a180771239 0x2ca2011c1d90976)) (q (w 0x2e005887b010a 0x3400b80230065 0x2e6c04140178026 0xc3439a820d02ea) (w 0x1f7425d848902e6 0x1e9441b85c310be 0xb7446b86690df2 0x1b1c212802303b2)))) (q (q (q (w 0x4c0068017067a 0x84c03182aa802f 0x3400880490066 0x16a008c0170026) (w 0xaac0e082cf045a 0x2cc064802d0efa 0x3400b801103ce 0x31c01c40118026)) (q (w 0x1b1c370890b059e 0x1d5a00bc011001a 0xb3c22f8a410006 0x1a8c36380c70cd2) (w 0x5c019883710be 0xe0088013001a 0x117c03382cf00ad 0x4640ae8a0d00c2))) (q (q (w 0x44006800301b6 0x20e42c8800e8007 0xdbc234862d0e06 0x14ac3dd846708c6) (w 0xb3c024800b0152 0x4c0068097113e 0x45400f8061023a 0x2e001811b0226)) (q (w 0x540058b9b0499 0x6c001811d0026 0x44c08a801f004e 0x2c2001c0030236) (w 0x2e04882270aca 0x14e4004847d01f1 0x4dc14c800a801f 0xf9c06681a3001e))))) (q (q (q (q (w 0x119408c8115083e 0x11c02584a308ce 0xc00c8049009e 0x4629b80bc8017) (w 0x2e00680030016 0x3f457589bd10f1 0x4e363864b0172 0x14e400983750fa5)) (q (w 0x334363877d0c96 0x119408c84690172 0x124027804b0946 0x2c001800d0032) (w 0x2c00880028017 0x14dc001400b801a 0x14006803f0023 0x15a2003c00b000e))) (q (q (w 0x6642e688c1076a 0x37c45d837d00d6 0x20aa005c53904d6 0x20e2009c031093e) (w 0x4c3a681a1054a 0x2e406580550f76 0x227c0c8811900be 0x2ec167807f0016)) (q (w 0x3405e80a1018e 0x3ac010400b8a72 0x46408980d1026e 0x1406d815d1592) (w 0x1c00180090016 0x260068011017a 0xd42005c5390051 0x1f2425883f70b32)))) (q (q (q (w 0x561ae81a102e2 0x5441c85911075 0x4dc1c380e50016 0x11a407f822d090a) (w 0x17c16783dd07ce 0x12c063846708ca 0x9ec0898609009a 0x9ac20680df1176)) (q (w 0x14e4009400b817a 0x20ec03e874c8027 0x1543dd80131072 0xb3c02f80b90196) (w 0x227c063804f0232 0x2f40058ac90946 0xbc0f280ae8017 0x60628001001e))) (q (q (w 0x28741da81990be1 0x47c443845b056a 0x3ac09b80a50002 0x3441f3801d0042) (w 0x2b2405381190226 0x1406d815d12d6 0x3405e80090016 0x600880070006)) (q (w 0x6000853b0005 0x45400880bd0d29 0x408e811b001a 0x2d429781d48007) (w 0x45400f80790242 0xc08d89210226 0x2 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h31 h32 h55 h57 h59 h61 h77 h79 h95 h96 h97 h109 h111 h112 h119 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u119 Z3257 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2512262 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4088,(R u1 Z14 1),(R u1 Z14 1)⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2152 98),Z3331⟩,⟨(R u79 Z344 79),Z1381,Z2374,Z3661⟩,⟨Z716,(R u32 Z1618 32),(R (R Z2721 u55 55) u61 61),Z3864⟩,⟨Z963,(R u109 Z1893 109),(R u57 Z2971 57),Z3984⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4116,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1205,Z2205,Z3491⟩,⟨(R u65 Z434 65),(R u32 Z1411 32),(R u57 Z2499 57),Z3749⟩,⟨(R u32 Z791 32),(R u98 Z1737 98),Z2776,Z3900⟩,⟨(R u82 Z1007 82),Z1955,(R Z3094 u59 59),Z4007⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4143,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1262,Z2240,Z3560⟩,⟨(R Z534 u15 15),(R (R Z1473 u31 31) u61 61),Z2610,Z3800⟩,⟨(R u18 (R u1 Z840 1) 18),Z1780,(R u127 (R u119 Z2846 119) 127),Z3922⟩,⟨Z1046,Z2016,(R Z3198 u61 61),Z4028⟩⟩,⟨⟨⟨Z300,Z4164,Z300,Z300⟩,(R u82 Z1325 82),(R (R u109 (R Z2324 u77 77) 109) u111 111),Z3615⟩,⟨Z558,Z1510,Z2670,Z3831⟩,⟨Z917,(R u98 Z1828 98),(R u119 Z2889 119),Z3944⟩,⟨(R u82 Z1103 82),(R u57 Z2074 57),(R u63 Z3266 63),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4099,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1176 u95 95),(R u98 Z2161 98),Z3341⟩,⟨Z377,(R (R Z1392 u95 95) u123 123),(R u63 Z2390 63),Z3684⟩,⟨(R Z721 u77 77),(R u32 (R Z1629 u31 31) 32),(R u119 Z2730 119),Z3874⟩,⟨Z969,(R u34 Z1906 34),Z2991,Z3991⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4120,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1229 u96 96),(R (R Z2219 u111 111) u123 123),Z3498⟩,⟨(R u65 Z447 65),Z1424,Z2541,Z3762⟩,⟨Z795,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2782,Z3906⟩,⟨(R u82 Z1011 82),(R Z1979 u55 55),Z3113,Z4013⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4149,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1283 u121 121),Z2252,Z3577⟩,⟨(R u79 Z543 79),(R (R (R Z1496 u77 77) u95 95) u125 125),(R (R Z2620 u55 55) u59 59),Z3806⟩,⟨(R u82 (R u65 Z866 65) 82),Z1792,(R u127 (R u119 Z2852 119) 127),Z3928⟩,⟨Z1058,Z2021,Z3220,Z4033⟩⟩,⟨⟨Z319,(R u82 Z1334 82),Z2329,Z3619⟩,⟨Z597,(R u32 Z1516 32),Z2681,Z3837⟩,⟨Z934,(R u98 Z1840 98),(R Z2911 u128 128),Z3950⟩,⟨(R u82 Z1113 82),(R u109 Z2097 109),(R u63 Z3270 63),(R Z4056 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4106,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u32 Z1190 32),Z2174,Z3399⟩,⟨Z402,(R u32 Z1399 32),Z2450,Z3703⟩,⟨(R (R u79 (R Z772 u77 77) 79) u111 111),(R u34 (R u1 Z1666 1) 34),Z2753,Z3882⟩,⟨(R u18 Z974 18),(R u34 Z1917 34),(R Z3016 u121 121),Z3996⟩⟩,⟨⟨⟨Z187,(R Z4134 u112 112),Z187,Z187⟩,(R u57 Z1239 57),Z2224,Z3524⟩,⟨Z497,Z1440,(R u34 (R u18 Z2561 18) 34),Z3773⟩,⟨(R u79 Z805 79),Z1754,Z2795,Z3912⟩,⟨Z1025,Z1988,(R (R Z3120 u123 123) u128 128),Z4017⟩⟩,⟨⟨⟨(R Z244 u77 77),Z4153,(R Z244 u77 77),(R Z244 u77 77)⟩,(R u18 Z1293 18),Z2259,Z3589⟩,⟨Z547,(R u32 Z1501 32),Z2647,Z3816⟩,⟨(R u82 Z903 82),(R u34 Z1800 34),Z2872,Z3933⟩,⟨Z1072,Z2031,(R (R Z3225 u125 125) u128 128),Z4039⟩⟩,⟨⟨Z330,Z1355,Z2344,Z3635⟩,⟨Z615,Z1534,Z2691,Z3847⟩,⟨Z938,Z1855,(R (R (R u57 Z2933 57) u59 59) u61 61),Z3955⟩,⟨Z1126,(R u34 Z2122 34),(R u63 (R u32 Z3274 32) 63),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4110,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u32 Z1197 32),(R Z2193 u59 59),Z3446⟩,⟨(R u1 Z421 1),Z1403,Z2459,Z3719⟩,⟨(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111),(R u34 Z1719 34),Z2762,Z3886⟩,⟨(R u82 Z997 82),(R u98 Z1937 98),Z3087,Z4003⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4139 u112 112),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u57 Z1248 57),Z2231,Z3540⟩,⟨Z512,Z1452,(R u98 (R u82 Z2587 82) 98),Z3787⟩,⟨Z830,Z1766,(R u127 (R u119 Z2837 119) 127),Z3917⟩,⟨Z1038,(R Z2006 u111 111),Z3177,Z4023⟩⟩,⟨⟨⟨Z281,Z4158,Z281,Z281⟩,(R u82 Z1316 82),(R Z2271 u112 112),Z3596⟩,⟨Z554,Z1506,Z2655,Z3827⟩,⟨(R u82 Z910 82),(R u34 Z1811 34),(R Z2881 u55 55),Z3938⟩,⟨(R u18 Z1083 18),Z2056,(R Z3229 u128 128),Z4044⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z1367 u31 31) u59 59),(R u109 Z2362 109),Z3642⟩,⟨(R (R Z640 u15 15) u45 45),Z1546,Z2700,Z3858⟩,⟨Z951,(R u109 Z1880 109),Z2965,Z3960⟩,⟨Z1141,(R u34 Z2134 34),Z3323,Z4079⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4091,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1167,(R u98 Z2154 98),Z3333⟩,⟨(R u79 Z346 79),(R Z1388 u95 95),Z2375,Z3665⟩,⟨(R Z718 u77 77),(R u32 Z1620 32),(R (R Z2722 u55 55) u61 61),Z3866⟩,⟨Z964,(R u109 Z1898 109),(R u57 Z2972 57),Z3985⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4117,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1214,Z2211,Z3493⟩,⟨(R u65 Z440 65),(R u32 Z1412 32),Z2511,Z3756⟩,⟨Z792,(R u98 Z1739 98),Z2778,Z3901⟩,⟨(R u82 Z1008 82),Z1958,(R Z3096 u59 59),Z4008⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4144,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1264,Z2241,Z3572⟩,⟨(R u79 Z539 79),Z1478,(R (R Z2615 u55 55) u59 59),Z3801⟩,⟨(R u82 (R u65 Z859 65) 82),Z1781,(R u127 (R u119 Z2847 119) 127),Z3923⟩,⟨Z1048,Z2017,(R Z3199 u61 61),Z4029⟩⟩,⟨⟨⟨Z307,Z4167,Z307,Z307⟩,(R u82 Z1329 82),(R (R (R u109 (R Z2325 u77 77) 109) u111 111) u125 125),Z3616⟩,⟨Z562,(R u32 Z1512 32),Z2671,Z3832⟩,⟨Z922,(R u98 Z1836 98),(R u119 Z2891 119),Z3945⟩,⟨(R u82 Z1107 82),(R u57 Z2080 57),(R u63 Z3267 63),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4101,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1182,(R u98 Z2163 98),Z3384⟩,⟨Z378,(R (R Z1393 u95 95) u123 123),(R u63 Z2399 63),Z3686⟩,⟨(R Z722 u77 77),(R u32 (R Z1630 u31 31) 32),Z2736,Z3875⟩,⟨Z970,(R u34 Z1910 34),Z3003,Z3993⟩⟩,⟨⟨⟨Z139,Z4122,Z139,Z139⟩,(R Z1230 u96 96),(R (R Z2221 u111 111) u123 123),Z3517⟩,⟨(R u65 Z452 65),Z1428,(R u34 (R u18 Z2551 18) 34),Z3763⟩,⟨(R u32 Z796 32),Z1746,Z2787,Z3907⟩,⟨(R u82 Z1012 82),(R Z1982 u55 55),Z3117,Z4014⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4150,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1285 u121 121),Z2253,Z3579⟩,⟨(R u79 Z544 79),(R (R (R Z1497 u77 77) u95 95) u125 125),(R u119 Z2627 119),Z3809⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1794 u97 97),(R u119 Z2855 119),Z3929⟩,⟨Z1063,Z2025,Z3222,Z4034⟩⟩,⟨⟨(R Z322 u15 15),Z1341,Z2341,Z3620⟩,⟨Z610,Z1525,Z2682,Z3839⟩,⟨Z935,(R u98 Z1841 98),(R u57 Z2920 57),(R Z3952 u112 112)⟩,⟨(R u82 Z1119 82),(R u109 Z2103 109),(R u63 (R u32 Z3271 32) 63),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4107,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u32 Z1191 32),Z2179,Z3422⟩,⟨Z406,(R u32 Z1400 32),Z2453,Z3704⟩,⟨(R (R (R u79 (R Z773 u77 77) 79) u95 95) u111 111),(R u34 (R u1 Z1668 1) 34),Z2755,Z3883⟩,⟨(R u18 Z981 18),(R u34 Z1922 34),Z3071,(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4135 u112 112),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u57 Z1242 57),Z2228,Z3536⟩,⟨(R Z509 u66 66),(R Z1441 u96 96),(R u98 (R u82 Z2577 82) 98),Z3774⟩,⟨(R u79 Z808 79),Z1763,Z2802,Z3913⟩,⟨Z1027,(R u119 Z1996 119),(R Z3121 u123 123),Z4018⟩⟩,⟨⟨⟨Z247,Z4154,Z247,Z247⟩,(R u18 Z1297 18),Z2265,Z3591⟩,⟨Z548,(R u32 Z1502 32),Z2652,Z3817⟩,⟨(R u82 Z906 82),(R u34 Z1801 34),Z2875,Z3934⟩,⟨Z1076,Z2041,(R (R Z3226 u125 125) u128 128),(R Z4041 u112 112)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z1363 u31 31) u59 59),Z2345,Z3637⟩,⟨Z617,Z1535,Z2693,Z3848⟩,⟨Z940,Z1868,(R (R (R u57 Z2934 57) u59 59) u61 61),Z3956⟩,⟨Z1129,(R u34 Z2125 34),Z3317,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4112,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u32 Z1199 32),(R Z2195 u59 59),Z3447⟩,⟨(R u1 Z423 1),Z1404,Z2460,Z3722⟩,⟨Z777,(R u34 (R Z1729 u2 2) 34),Z2763,Z3895⟩,⟨(R u82 Z998 82),(R u98 Z1942 98),Z3091,Z4004⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4140 u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u57 Z1251 57),Z2233,Z3542⟩,⟨Z522,(R (R Z1469 u31 31) u61 61),Z2594,Z3789⟩,⟨(R u18 (R u1 Z833 1) 18),Z1768,(R u127 (R u119 Z2840 119) 127),Z3918⟩,⟨Z1039,Z2011,Z3194,(R Z4025 u112 112)⟩⟩,⟨⟨⟨Z288,Z4160,Z288,Z288⟩,(R u82 Z1319 82),(R Z2275 u112 112),Z3602⟩,⟨(R u79 Z555 79),Z1507,Z2656,Z3828⟩,⟨(R u82 Z912 82),(R u34 Z1813 34),(R Z2883 u55 55),Z3939⟩,⟨(R u18 Z1087 18),(R Z2059 u112 112),(R u63 Z3235 63),Z4045⟩⟩,⟨⟨(R u79 Z340 79),Z1369,(R u109 Z2363 109),Z3644⟩,⟨Z671,(R Z1547 u96 96),Z2707,Z3859⟩,⟨Z952,(R u109 Z1886 109),(R u57 Z2966 57),Z3981⟩,⟨(R (R Z1151 u31 31) u55 55),(R u98 Z2145 98),Z3325,Z4081⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4093,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u119 Z1171 119),(R u98 Z2157 98),Z3335⟩,⟨Z349,(R (R Z1389 u95 95) u123 123),(R Z2381 u112 112),Z3670⟩,⟨(R Z719 u77 77),(R u32 Z1623 32),(R (R Z2724 u55 55) u61 61),Z3868⟩,⟨Z966,(R Z1901 u97 97),Z2977,Z3986⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4118,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1224,(R (R Z2217 u111 111) u123 123),Z3495⟩,⟨(R u65 Z441 65),(R u32 Z1413 32),(R (R Z2538 u97 97) u121 121),Z3758⟩,⟨(R u32 Z793 32),(R u98 Z1740 98),Z2779,Z3902⟩,⟨(R u82 Z1009 82),Z1959,Z3111,Z4009⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4145,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1267,Z2242,Z3574⟩,⟨Z541,(R (R Z1494 u77 77) u95 95),(R (R Z2616 u55 55) u59 59),Z3803⟩,⟨(R u82 (R u65 Z862 65) 82),Z1789,(R u127 (R u119 Z2849 119) 127),Z3924⟩,⟨Z1051,Z2019,(R Z3200 u61 61),Z4030⟩⟩,⟨⟨Z310,(R u82 Z1331 82),(R (R (R u109 (R Z2326 u77 77) 109) u111 111) u125 125),Z3617⟩,⟨Z565,(R u32 Z1513 32),Z2673,Z3833⟩,⟨Z924,(R u98 Z1837 98),(R u119 Z2892 119),Z3947⟩,⟨(R u82 Z1108 82),(R Z2086 u45 45),(R u63 (R u32 Z3268 32) 63),Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4103,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u32 Z1184 32),Z2170,Z3388⟩,⟨Z384,Z1394,Z2446,Z3688⟩,⟨(R u79 Z755 79),(R u32 (R Z1631 u31 31) 32),(R u119 Z2742 119),Z3880⟩,⟨(R u18 Z971 18),(R u34 Z1911 34),Z3004,Z3994⟩⟩,⟨⟨⟨Z141,Z4123,Z141,Z141⟩,Z1235,(R (R Z2222 u111 111) u123 123),Z3519⟩,⟨(R Z455 u77 77),Z1429,(R u34 (R u18 Z2557 18) 34),Z3764⟩,⟨(R u32 Z797 32),Z1751,Z2793,(R Z3909 u112 112)⟩,⟨Z1021,(R Z1983 u55 55),(R (R Z3118 u123 123) u128 128),Z4015⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4151,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1286 u121 121),Z2257,Z3582⟩,⟨(R u79 Z545 79),(R (R (R Z1499 u77 77) u95 95) u125 125),(R u119 Z2639 119),Z3810⟩,⟨(R u82 Z901 82),(R Z1795 u97 97),Z2859,(R Z3931 u112 112)⟩,⟨Z1064,Z2028,Z3223,Z4036⟩⟩,⟨⟨(R u79 Z328 79),Z1343,Z2342,Z3632⟩,⟨Z612,Z1532,Z2683,Z3840⟩,⟨Z936,Z1850,(R u57 Z2921 57),Z3953⟩,⟨(R u82 Z1120 82),(R (R Z2114 u97 97) u121 121),(R u63 Z3272 63),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4108,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1192,Z2185,Z3428⟩,⟨(R u1 Z417 1),(R u32 Z1401 32),Z2456,Z3706⟩,⟨(R (R (R u79 (R Z774 u77 77) 79) u95 95) u111 111),(R u34 (R u1 Z1669 1) 34),Z2756,Z3884⟩,⟨(R u18 Z983 18),(R u98 Z1932 98),Z3085,(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4136 u112 112),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u57 Z1245 57),Z2229,Z3538⟩,⟨(R Z510 u66 66),(R Z1446 u96 96),(R u98 (R u82 Z2583 82) 98),Z3784⟩,⟨Z814,Z1764,Z2804,Z3914⟩,⟨Z1032,Z1997,(R (R Z3122 u123 123) u128 128),Z4020⟩⟩,⟨⟨⟨Z275,Z4156,Z275,Z275⟩,(R u18 Z1299 18),Z2269,Z3593⟩,⟨(R u79 Z550 79),(R u32 Z1503 32),Z2653,Z3823⟩,⟨(R u82 Z907 82),(R u34 Z1802 34),Z2878,Z3935⟩,⟨(R u18 Z1077 18),Z2044,(R (R Z3227 u125 125) u128 128),Z4042⟩⟩,⟨⟨Z333,(R (R Z1364 u31 31) u59 59),(R Z2354 u45 45),Z3639⟩,⟨Z624,Z1536,Z2696,Z3849⟩,⟨Z941,(R Z1874 u45 45),(R (R (R u57 Z2935 57) u59 59) u61 61),Z3957⟩,⟨Z1130,(R u34 Z2128 34),Z3318,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4113,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u32 Z1200 32),(R Z2196 u59 59),Z3488⟩,⟨(R u1 Z424 1),(R u32 Z1406 32),Z2461,Z3726⟩,⟨(R u32 Z789 32),(R u98 Z1735 98),Z2767,Z3896⟩,⟨(R u82 Z999 82),(R u98 Z1948 98),(R Z3092 u59 59),Z4005⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4141,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u57 Z1254 57),Z2235,Z3543⟩,⟨Z528,(R (R Z1470 u31 31) u61 61),Z2597,Z3794⟩,⟨(R u18 (R u1 Z836 1) 18),Z1770,(R u127 (R u119 Z2841 119) 127),Z3920⟩,⟨Z1043,Z2013,Z3195,Z4026⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4161,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1322 82),(R u109 Z2307 109),Z3613⟩,⟨(R u79 Z556 79),Z1508,Z2664,Z3829⟩,⟨(R u82 Z914 82),(R u98 Z1826 98),(R Z2884 u55 55),Z3942⟩,⟨(R u18 Z1089 18),Z2064,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4046⟩⟩,⟨⟨(R u79 Z341 79),Z1370,(R u109 Z2364 109),Z3649⟩,⟨Z691,(R Z1552 u96 96),Z2710,Z3860⟩,⟨Z960,(R u109 Z1887 109),(R u57 Z2968 57),Z3982⟩,⟨(R (R Z1153 u31 31) u55 55),(R u98 Z2148 98),Z3327,(R Z4085 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4095,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u119 Z1174 119),(R u98 Z2160 98),Z3339⟩,⟨Z353,(R (R Z1390 u95 95) u123 123),(R u63 Z2388 63),Z3680⟩,⟨(R Z720 u77 77),(R u32 (R Z1628 u31 31) 32),(R (R Z2726 u55 55) u61 61),Z3873⟩,⟨Z967,Z1905,Z2978,Z3989⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4119,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1227,(R Z2218 u111 111),Z3496⟩,⟨(R u65 Z446 65),Z1418,(R (R Z2539 u97 97) u121 121),Z3760⟩,⟨(R u32 Z794 32),(R u98 Z1742 98),Z2781,Z3904⟩,⟨(R u82 Z1010 82),Z1971,Z3112,Z4010⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4146,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1273,Z2247,Z3575⟩,⟨Z542,(R (R Z1495 u95 95) u125 125),(R (R Z2619 u55 55) u59 59),Z3805⟩,⟨(R u82 (R u65 Z864 65) 82),Z1790,(R u127 (R u119 Z2850 119) 127),Z3926⟩,⟨Z1057,Z2020,(R Z3201 u61 61),Z4032⟩⟩,⟨⟨Z316,(R u82 Z1332 82),(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),Z3618⟩,⟨Z595,(R u32 Z1515 32),Z2678,Z3835⟩,⟨Z926,(R u98 Z1839 98),Z2897,Z3949⟩,⟨(R u82 Z1109 82),(R u109 Z2091 109),(R u63 Z3269 63),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4105 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u32 Z1187 32),Z2172,Z3397⟩,⟨Z387,(R u32 Z1395 32),Z2448,Z3697⟩,⟨(R (R u79 (R Z771 u77 77) 79) u95 95),(R u34 (R u1 Z1663 1) 34),(R Z2751 u125 125),Z3881⟩,⟨(R u18 Z972 18),(R u34 Z1916 34),(R Z3015 u121 121),Z3995⟩⟩,⟨⟨⟨Z172,(R Z4133 u112 112),Z172,Z172⟩,Z1236,Z2223,Z3521⟩,⟨Z486,Z1430,(R u34 (R u18 Z2560 18) 34),Z3765⟩,⟨(R u79 Z804 79),Z1752,Z2794,Z3911⟩,⟨Z1023,(R Z1984 u55 55),(R (R Z3119 u123 123) u128 128),Z4016⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4152,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1290 18),Z2258,Z3587⟩,⟨Z546,Z1500,(R Z2644 u123 123),Z3813⟩,⟨(R u82 Z902 82),Z1799,Z2871,Z3932⟩,⟨Z1069,Z2029,(R (R Z3224 u125 125) u128 128),Z4038⟩⟩,⟨⟨Z329,Z1344,Z2343,Z3633⟩,⟨Z614,Z1533,Z2690,Z3841⟩,⟨Z937,Z1852,(R u57 Z2922 57),Z3954⟩,⟨(R u82 Z1121 82),Z2117,(R u63 (R u32 Z3273 32) 63),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4109,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u32 Z1196 32),(R Z2191 u59 59),Z3441⟩,⟨(R u1 Z420 1),Z1402,Z2458,Z3716⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),(R u34 Z1716 34),Z2757,Z3885⟩,⟨(R u18 Z985 18),(R u98 Z1936 98),Z3086,Z4002⟩⟩,⟨⟨⟨Z194,(R Z4137 u112 112),Z194,Z194⟩,Z1247,Z2230,Z3539⟩,⟨(R Z511 u66 66),Z1447,(R u98 (R u82 Z2586 82) 98),Z3786⟩,⟨(R (R Z829 u96 96) u112 112),Z1765,(R u127 (R u119 Z2834 119) 127),Z3916⟩,⟨Z1037,(R u119 Z2000 119),(R Z3123 u128 128),Z4022⟩⟩,⟨⟨⟨Z276,Z4157,Z276,Z276⟩,(R u18 Z1303 18),(R Z2270 u112 112),Z3594⟩,⟨(R u79 Z551 79),(R u32 Z1504 32),Z2654,Z3826⟩,⟨(R u82 Z909 82),(R u34 Z1810 34),(R Z2880 u55 55),Z3936⟩,⟨(R u18 Z1081 18),Z2053,(R Z3228 u125 125),Z4043⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z1366 u31 31) u59 59),(R u109 Z2361 109),Z3641⟩,⟨Z626,Z1545,Z2699,Z3854⟩,⟨Z948,(R Z1877 u45 45),(R (R (R u57 Z2938 57) u59 59) u61 61),Z3959⟩,⟨Z1132,(R u34 Z2131 34),Z3319,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),(R Z4115 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u32 Z1202 32),Z2200,Z3489⟩,⟨(R u1 Z426 1),(R u32 Z1407 32),Z2488,Z3745⟩,⟨Z790,(R u98 Z1736 98),Z2768,Z3899⟩,⟨(R u82 Z1000 82),(R u98 Z1949 98),(R Z3093 u59 59),Z4006⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4142,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1256,Z2236,Z3546⟩,⟨Z532,(R (R Z1471 u31 31) u61 61),Z2598,Z3799⟩,⟨(R u18 (R u1 Z838 1) 18),Z1777,(R u127 (R u119 Z2843 119) 127),Z3921⟩,⟨Z1044,Z2014,Z3197,Z4027⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4163,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u82 Z1323 82),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3614⟩,⟨(R u79 Z557 79),Z1509,Z2665,Z3830⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1827 98),(R u119 Z2886 119),Z3943⟩,⟨(R u18 Z1094 18),(R u57 Z2067 57),(R u63 Z3265 63),Z4048⟩⟩,⟨⟨(R u79 Z343 79),Z1375,(R u109 Z2365 109),Z3651⟩,⟨Z713,(R u32 Z1617 32),Z2719,Z3861⟩,⟨Z961,(R u109 Z1892 109),(R u57 Z2969 57),Z3983⟩,⟨(R (R Z1154 u31 31) u55 55),(R u98 Z2151 98),Z3328,Z4087⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
