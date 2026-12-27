import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s2575691 : Store4 := (node (node (node (node (node (lf 90119) (lf 3959775259) (lf 133605898215603) (lf 835630)) (node (lf 10330428896601853558792) (lf 1646665) (lf 3457297) (lf 15033221216)) (node (lf 56628540203047) (lf 16443416725) (lf 3359063) (lf 56628540203047)) (node (lf 105564995911824) (lf 193520556802136) (lf 10200834072) (lf 105564995911824))) (node (node (lf 4764917767) (lf 68723839311925) (lf 2039929) (lf 136351656640566)) (node (lf 33537051025421) (lf 6241755211) (lf 3260709) (lf 16241279078)) (node (lf 11879653513) (lf 66526963769417) (lf 3260771) (lf 11879653513)) (node (lf 7852171285) (lf 2007269) (lf 10940022812) (lf 7852171285))) (node (node (lf 1225005488064790536) (lf 1581121) (lf 2072701) (lf 12885606464)) (node (lf 15100780697) (lf 6510223433) (lf 3309875) (lf 15100780697)) (node (lf 7315234859) (lf 14765670602) (lf 3482023) (lf 7315234859)) (node (lf 31339772813337) (lf 15906660523) (lf 12214255651) (lf 31339772813337))) (node (node (lf 14161240211) (lf 1646787) (lf 3162371) (lf 917571)) (node (lf 1368227) (lf 63227757748243) (lf 3178821) (lf 1368227)) (node (lf 35737416622125) (lf 16980353237) (lf 3383707) (lf 35737416622125)) (node (lf 136902151184567) (lf 62129454063665) (lf 1335408) (lf 136902151184567)))) (node (node (node (lf 1204359) (lf 103916399583387) (lf 133605831098546) (lf 16912449582)) (node (lf 1269787) (lf 14564335817) (lf 3424537) (lf 138553498501216)) (node (lf 100616656707719) (lf 1540278906820018198) (lf 3539287) (lf 100616656707719)) (node (lf 92487031319405306755432466) (lf 15101305041) (lf 102264782405656) (lf 92487031319405306755432466))) (node (node (lf 9740205152083657170950) (lf 106115557187757) (lf 1693419988130136120) (lf 13087752250)) (node (lf 10537361557) (lf 7315496973) (lf 3309863) (lf 16643981424)) (node (lf 1400875) (lf 136904298930389) (lf 3424615) (lf 1400875)) (node (lf 1396146674501828646) (lf 1612345298024710182) (lf 105563585773596) (lf 1396146674501828646))) (node (node (lf 5570207763) (lf 175926223011888) (lf 8389501021) (lf 12885737536)) (node (lf 12953264273) (lf 7583965201) (lf 3473719) (lf 12953264273)) (node (lf 7315365933) (lf 14094516378) (lf 3309941) (lf 7315365933)) (node (lf 66524816023607) (lf 1663147) (lf 12885426211) (lf 66524816023607))) (node (node (lf 3691192343) (lf 1745097) (lf 3285391) (lf 16644595832)) (node (lf 368681) (lf 14295916691) (lf 3342661) (lf 368681)) (node (lf 62125695688745) (lf 16980353181) (lf 100065222246416) (lf 62125695688745)) (node (lf 106115288604825) (lf 1657386792259289136) (lf 16644333688) (lf 106115288604825)))) (node (node (node (lf 1335435) (lf 103366643761306) (lf 112434676543674628493180980) (lf 13087719478)) (node (lf 10404224881745549475850) (lf 8560262142083443769480) (lf 3408159) (lf 1876080)) (node (lf 7046832169) (lf 48934106603545) (lf 3375457) (lf 7046832169)) (node (lf 133603213598867) (lf 1089996469384528034) (lf 10201251864) (lf 133603213598867))) (node (node (lf 110512261243017) (lf 139100906021037) (lf 136905574121688) (lf 15369453626)) (node (lf 19193348118) (lf 15906611405) (lf 3309867) (lf 138555109113976)) (node (lf 12550774955) (lf 123709622395033) (lf 3211625) (lf 12550774955)) (node (lf 101717107957911) (lf 108807751456828358694338600) (lf 10469810204) (lf 101717107957911))) (node (node (lf 5570453523) (lf 581699) (lf 139104664527037) (lf 138551351017536)) (node (lf 105563586494608) (lf 62128917192721) (lf 3391803) (lf 105563586494608)) (node (lf 15906218155) (lf 68725987057741) (lf 3449251) (lf 15906218155)) (node (lf 35737953542169) (lf 68727060930637) (lf 1597603) (lf 35737953542169))) (node (node (lf 5838659603) (lf 1876181) (lf 3449251) (lf 1876054)) (node (lf 1417385) (lf 6241853525) (lf 3359055) (lf 1417385)) (node (lf 62126769446957) (lf 123709890863261) (lf 9664380944) (lf 62126769446957)) (node (lf 864792845495894168) (lf 7852679219) (lf 12482723886) (lf 864792845495894168)))) (node (node (node (lf 873787397950750854) (lf 35738222026781) (lf 139104933028053) (lf 15369420854)) (node (lf 12550627475) (lf 1679563) (lf 3522847) (lf 16644874360)) (node (lf 11879653543) (lf 66526426882121) (lf 3514795) (lf 11879653543)) (node (lf 3825639475) (lf 958565) (lf 10201464856) (lf 3825639475))) (node (node (lf 5033517067) (lf 139100905906333) (lf 1024115) (lf 136351925076026)) (node (lf 2342934) (lf 22414966854) (lf 3457327) (lf 2342934)) (node (lf 1417261) (lf 14832787659) (lf 3285391) (lf 1417261)) (node (lf 101167352037526) (lf 1941731) (lf 136349911810076) (lf 101167352037526))) (node (node (lf 10403111059) (lf 1663171) (lf 139104597409980) (lf 15033983072)) (node (lf 319523) (lf 123159329734800) (lf 3473729) (lf 319523)) (node (lf 166029477404714) (lf 15101305045) (lf 3219847) (lf 166029477404714)) (node (lf 66524279021593) (lf 16980484269) (lf 1335397) (lf 66524279021593))) (node (node (lf 100615582834835) (lf 6912811079) (lf 3383707) (lf 16643981398)) (node (lf 1368103) (lf 16443416787) (lf 3539279) (lf 1368103)) (node (lf 106114751766673) (lf 9298167940976408625308) (lf 133050571571216) (lf 106114751766673)) (node (lf 4094124075) (lf 63228563054643) (lf 704558) (lf 4094124075))))) (node (node (node (node (lf 155659) (lf 11584825526706189451290) (lf 134156727894226) (lf 917550)) (node (lf 14563877015) (lf 7047159881) (lf 3490065) (lf 15033303136)) (node (lf 56628003266567) (lf 1540279456911474758) (lf 3424599) (lf 56628003266567)) (node (lf 1466419) (lf 193520556802128) (lf 10939990040) (lf 1466419))) (node (node (lf 11208417415) (lf 35738221912093) (lf 66527500640313) (lf 138550679928886)) (node (lf 51129237069837) (lf 7315497035) (lf 3309861) (lf 16643981414)) (node (lf 15637815465) (lf 53332287234073) (lf 3309923) (lf 15637815465)) (node (lf 1499191) (lf 1612345848116297798) (lf 10469359644) (lf 1499191))) (node (node (lf 1225023082331250700) (lf 35738222010417) (lf 8389566573) (lf 123158187999296)) (node (lf 12953297041) (lf 7583965257) (lf 3359031) (lf 12953297041)) (node (lf 4094042157) (lf 14765670554) (lf 3506545) (lf 4094042157)) (node (lf 66524279136309) (lf 15906463915) (lf 12215148598) (lf 66524279136309))) (node (node (lf 14161436819) (lf 1679555) (lf 3187075) (lf 1597552)) (node (lf 1400995) (lf 12470512451469814947906) (lf 3227973) (lf 1400995)) (node (lf 26941189365777) (lf 14832803997) (lf 83572547584016) (lf 26941189365777)) (node (lf 101717107875993) (lf 1657386792527921232) (lf 16241279011) (lf 101717107875993)))) (node (node (node (lf 1335431) (lf 102816351084699) (lf 2007157) (lf 102266795671606)) (node (lf 1946378251) (lf 15638077641) (lf 3244315) (lf 835685)) (node (lf 92370185240710) (lf 1777753) (lf 3293529) (lf 92370185240710)) (node (lf 102816619585683) (lf 123709823844560) (lf 105563317338136) (lf 102816619585683))) (node (node (lf 92919001325703) (lf 106115557187741) (lf 1693419987324829752) (lf 12482953274)) (node (lf 12684861595) (lf 14832738507) (lf 3162411) (lf 16912449648)) (node (lf 32438747504683) (lf 123709622493337) (lf 3457383) (lf 32438747504683)) (node (lf 1396146674501828630) (lf 1908841) (lf 13087506460) (lf 1396146674501828630))) (node (node (lf 1812127763) (lf 175926222979120) (lf 8389500989) (lf 12885819456)) (node (lf 15100747921) (lf 62128917192781) (lf 3506487) (lf 15100747921)) (node (lf 7315234829) (lf 1810525) (lf 3252619) (lf 7315234829)) (node (lf 31339772715033) (lf 15235375275) (lf 12886237248) (lf 31339772715033))) (node (node (lf 5838675991) (lf 1876169) (lf 3293443) (lf 16913031292)) (node (lf 10773348927599370633250) (lf 16309182611) (lf 3162439) (lf 10773348927599370633250)) (node (lf 35737416622097) (lf 139103322218709) (lf 102264245534736) (lf 35737416622097)) (node (lf 136902151184553) (lf 1990771) (lf 16912449571) (lf 136902151184553)))) (node (node (node (lf 1597579) (lf 846779546229620890) (lf 139104933028083) (lf 12214517814)) (node (lf 10537361555) (lf 1663051) (lf 3440927) (lf 16241279077)) (node (lf 3825541129) (lf 53332287348809) (lf 3440993) (lf 3825541129)) (node (lf 837769598262853778) (lf 827491) (lf 123155503644696) (lf 837769598262853778))) (node (node (lf 1812045835) (lf 139100906021021) (lf 136905574121656) (lf 12483084346)) (node (lf 19193348118) (lf 183623811153990) (lf 3359023) (lf 19193348118)) (node (lf 11611234443) (lf 136904298930329) (lf 3309929) (lf 11611234443)) (node (lf 828762948696850582) (lf 108807751488355205353373736) (lf 10469818396) (lf 828762948696850582))) (node (node (lf 82814444134824463330082835) (lf 614467) (lf 139104664395965) (lf 704579)) (node (lf 123155772539024) (lf 123709085556881) (lf 3350935) (lf 123155772539024)) (node (lf 15906250925) (lf 53332555702301) (lf 3506553) (lf 15906250925)) (node (lf 66524816023605) (lf 68727060930605) (lf 704547) (lf 66524816023605))) (node (node (lf 3691175943) (lf 1026937276964864194) (lf 3482023) (lf 835670)) (node (lf 1876137) (lf 7852499029) (lf 3440975) (lf 1876137)) (node (lf 35737416572945) (lf 139103322218653) (lf 123154966773776) (lf 35737416572945)) (node (lf 1116994424628641944) (lf 7718330451) (lf 12885426222) (lf 1116994424628641944)))) (node (node (node (lf 1105927) (lf 68723839311931) (lf 1117027414004498644) (lf 12214648886)) (node (lf 12550627467) (lf 1663115) (lf 3178789) (lf 16912449637)) (node (lf 12416524455) (lf 66526426882073) (lf 3539297) (lf 12416524455)) (node (lf 7852171315) (lf 1876195) (lf 133051108442136) (lf 7852171315))) (node (node (lf 11476885643) (lf 864795044787617948) (lf 1024059) (lf 138550948364346)) (node (lf 19193348118) (lf 1712209) (lf 3506479) (lf 19193348118)) (node (lf 3288703019) (lf 14832787611) (lf 3375473) (lf 3288703019)) (node (lf 100617260679318) (lf 1941707) (lf 138548935098396) (lf 100617260679318))) (node (node (lf 12013723795) (lf 1728707) (lf 139104597278908) (lf 1597541)) (node (lf 352291) (lf 123159329702032) (lf 3506497) (lf 352291)) (node (lf 166029477404710) (lf 15101305037) (lf 3277179) (lf 166029477404710)) (node (lf 94300641405253634983526424) (lf 15906480301) (lf 835619) (lf 94300641405253634983526424))) (node (node (lf 100615582834823) (lf 6912925767) (lf 3178761) (lf 16912449622)) (node (lf 30239724216359) (lf 14832836821) (lf 3162451) (lf 30239724216359)) (node (lf 106114751733905) (lf 1843297) (lf 136349106503696) (lf 106114751733905)) (node (lf 4094124059) (lf 134706483716307) (lf 15033172014) (lf 4094124059))))) (node (node (node (node (lf 9518817198302440800262) (lf 103916399648939) (lf 134156727894194) (lf 16241279022)) (node (lf 14564139161) (lf 5973286921) (lf 3522833) (lf 133055940280416)) (node (lf 88858040197222780681601030) (lf 1540279456911474710) (lf 3473751) (lf 88858040197222780681601030)) (node (lf 32439284441139) (lf 193520556769360) (lf 10200924184) (lf 32439284441139))) (node (node (lf 1122313) (lf 68723839311917) (lf 1693419988130267224) (lf 105565599039546)) (node (lf 51131384569883) (lf 7315529805) (lf 3326245) (lf 16912449638)) (node (lf 15637881001) (lf 66526963769369) (lf 3342691) (lf 15637881001)) (node (lf 31339772796951) (lf 1612345848116297766) (lf 100066027552796) (lf 31339772796951))) (node (node (lf 1225023082331250696) (lf 1441187618913452080) (lf 8389566557) (lf 12885729344)) (node (lf 15100780689) (lf 7584096337) (lf 3408183) (lf 15100780689)) (node (lf 7315267629) (lf 14765605018) (lf 3539313) (lf 7315267629)) (node (lf 35737953558569) (lf 1859787) (lf 12482723875) (lf 35737953558569))) (node (node (lf 116558702747794) (lf 1745091) (lf 3195139) (lf 16241279043)) (node (lf 1466531) (lf 12470512450370236071954) (lf 3260741) (lf 1466531)) (node (lf 62125695688749) (lf 16980353229) (lf 85771570872336) (lf 62125695688749)) (node (lf 136901614297257) (lf 1657386792527921200) (lf 16241680498) (lf 136901614297257)))) (node (node (node (lf 1597575) (lf 103366643826858) (lf 68727597867093) (lf 105565330604086)) (node (lf 3959660571) (lf 15638143177) (lf 3391773) (lf 1876070)) (node (lf 3825541159) (lf 53332287348821) (lf 3244381) (lf 3825541159)) (node (lf 133603213631667) (lf 1859683) (lf 10201096216) (lf 133603213631667))) (node (node (lf 110511187370119) (lf 139101174472891) (lf 136905641238713) (lf 123157785346106)) (node (lf 14832345243) (lf 15906480331) (lf 3195179) (lf 136355683172466)) (node (lf 32438747488267) (lf 136903762026649) (lf 3506535) (lf 32438747488267)) (node (lf 1396146674501730326) (lf 66528037642343) (lf 10469687324) (lf 1396146674501730326))) (node (node (lf 5570224147) (lf 106115490054320) (lf 8389369917) (lf 133053792796736)) (node (lf 15101075609) (lf 62128917192777) (lf 3522871) (lf 15101075609)) (node (lf 11879686315) (lf 68725987057749) (lf 3375481) (lf 11879686315)) (node (lf 66524279136297) (lf 129757540335786) (lf 1597475) (lf 66524279136297))) (node (node (lf 47832447000599) (lf 1745101) (lf 3326211) (lf 15033172054)) (node (lf 1384611) (lf 1089987672217763986) (lf 3162443) (lf 1384611)) (node (lf 62126769446959) (lf 123709890928797) (lf 105562780467216) (lf 62126769446959)) (node (lf 136902151184537) (lf 7852679267) (lf 16912769148) (lf 136902151184537)))) (node (node (node (lf 1335443) (lf 102816283967642) (lf 136905641320661) (lf 123157516910646)) (node (lf 10537361547) (lf 5167996939) (lf 3473695) (lf 16242221170)) (node (lf 7046897705) (lf 66526963769431) (lf 3473761) (lf 7046897705)) (node (lf 1089971177395601554) (lf 860261) (lf 15369175064) (lf 1089971177395601554))) (node (node (lf 2885902347) (lf 139101174472877) (lf 136905573990584) (lf 12483166266)) (node (lf 19193348118) (lf 22415016010) (lf 3408175) (lf 19193348118)) (node (lf 12550758539) (lf 136903761928345) (lf 3342697) (lf 12550758539)) (node (lf 101167352135846) (lf 136904835670185) (lf 10469900316) (lf 101167352135846))) (node (node (lf 12013707411) (lf 680003) (lf 139104127525053) (lf 1597526)) (node (lf 123158188490904) (lf 123709085524113) (lf 3375425) (lf 123158188490904)) (node (lf 15906349229) (lf 68725987057693) (lf 3539321) (lf 15906349229)) (node (lf 66524816023593) (lf 13429788191944442740780) (lf 1335382) (lf 66524816023593))) (node (node (lf 5838659591) (lf 1630279) (lf 3514795) (lf 917590)) (node (lf 1876141) (lf 14564368595) (lf 3457359) (lf 1876141)) (node (lf 62126769446953) (lf 139103053717661) (lf 9664512016) (lf 62126769446953)) (node (lf 1531963) (lf 7718330419) (lf 548910) (lf 1531963)))) (node (node (node (lf 1543577607) (lf 68723570860061) (lf 1135041812513980628) (lf 12214730806)) (node (lf 837755303000948874) (lf 1679437) (lf 3195173) (lf 16913309820)) (node (lf 15637749927) (lf 66526963769429) (lf 3162467) (lf 15637749927)) (node (lf 4094107701) (lf 1908965) (lf 136349643374616) (lf 4094107701))) (node (node (lf 13624369291) (lf 1135011022429847708) (lf 942139) (lf 12885450816)) (node (lf 10537345169) (lf 6510223437) (lf 3522863) (lf 10537345169)) (node (lf 4094009387) (lf 14832722075) (lf 3441009) (lf 4094009387)) (node (lf 1515577) (lf 1941675) (lf 376867) (lf 1515577))) (node (node (lf 14161207443) (lf 1859779) (lf 139104060407996) (lf 1876163)) (node (lf 417827) (lf 1728595) (lf 3522881) (lf 417827)) (node (lf 166029410254886) (lf 16980386013) (lf 3342715) (lf 166029410254886)) (node (lf 106115288719529) (lf 1135037413527748780) (lf 1335398) (lf 106115288719529))) (node (node (lf 83573018345606) (lf 6912794631) (lf 3211529) (lf 15033213024)) (node (lf 56628003282983) (lf 16443449557) (lf 3277139) (lf 56628003282983)) (node (lf 97318323159184) (lf 53332555800657) (lf 138548129792016) (lf 97318323159184)) (node (lf 3959840811) (lf 134706483716275) (lf 827438) (lf 3959840811))))) (node (node (node (node (lf 1138823) (lf 103916399648923) (lf 134156727763122) (lf 16643981358)) (node (lf 7969822186296669536392) (lf 7047028745) (lf 3391763) (lf 136354475212896)) (node (lf 88859811120682653817520134) (lf 1540279456911376406) (lf 3490135) (lf 88859811120682653817520134)) (node (lf 32439284424723) (lf 15101305049) (lf 100065759117336) (lf 32439284424723))) (node (node (lf 9740205152083120300038) (lf 68723839311901) (lf 1693419988130267192) (lf 12482797626)) (node (lf 10478164998020038606868) (lf 7315628109) (lf 3162407) (lf 16241279088)) (node (lf 8560118009301034123400) (lf 103972048137830297449857048) (lf 3359079) (lf 8560118009301034123400)) (node (lf 31339772698647) (lf 1612345848116068390) (lf 102265050841116) (lf 31339772698647))) (node (node (lf 1204243) (lf 175926223011896) (lf 8389566525) (lf 15369502784)) (node (lf 15101075613) (lf 6510223377) (lf 3424567) (lf 15101075613)) (node (lf 4094009357) (lf 120960373571738) (lf 3277173) (lf 4094009357)) (node (lf 35737953558553) (lf 1859755) (lf 12483584058) (lf 35737953558553))) (node (node (lf 1237015) (lf 1679561) (lf 3227907) (lf 16241942642)) (node (lf 1859747) (lf 16309199059) (lf 3293509) (lf 1859747)) (node (lf 35737416622121) (lf 14832738461) (lf 9664053264) (lf 35737416622121)) (node (lf 136901614297241) (lf 1657386792527724592) (lf 16643981347) (lf 136901614297241)))) (node (node (node (lf 1204363) (lf 103366643826842) (lf 68727597867061) (lf 12214362166)) (node (lf 3959644171) (lf 15638012041) (lf 3359007) (lf 917605)) (node (lf 3825606697) (lf 66526426882133) (lf 3318163) (lf 3825606697)) (node (lf 133602945163411) (lf 13060808269526108487714) (lf 13087473688) (lf 133602945163411))) (node (node (lf 92919001391241) (lf 103916399599773) (lf 136904835801273) (lf 12483076154)) (node (lf 14832607389) (lf 15906513101) (lf 3244331) (lf 138554706460786)) (node (lf 10994520700901422022666) (lf 136904298930377) (lf 3539303) (lf 10994520700901422022666)) (node (lf 1396146124410372118) (lf 62129454243881) (lf 123155772080156) (lf 1396146124410372118))) (node (node (lf 5570256915) (lf 1597507) (lf 139104664527069) (lf 136352327729216)) (node (lf 15101075601) (lf 62127843385361) (lf 3211577) (lf 15101075601)) (node (lf 12684992683) (lf 53332555767837) (lf 3424633) (lf 12684992683)) (node (lf 66524279136281) (lf 1941613) (lf 1335363) (lf 66524279136281))) (node (node (lf 3691175955) (lf 1876173) (lf 3350935) (lf 827478)) (node (lf 1417379) (lf 5973385299) (lf 3244363) (lf 1417379)) (node (lf 62125695688721) (lf 139103322218701) (lf 13087408144) (lf 62125695688721)) (node (lf 136901614182553) (lf 7852679251) (lf 12214255662) (lf 136901614182553)))) (node (node (node (lf 1597587) (lf 1548349) (lf 139104664576213) (lf 12214640694)) (node (lf 12550643867) (lf 1486229663507824650) (lf 3490079) (lf 16643981413)) (node (lf 7046766601) (lf 53332287348761) (lf 3490145) (lf 7046766601)) (node (lf 1089973376418857106) (lf 893029) (lf 10201382936) (lf 1089973376418857106))) (node (node (lf 5033385995) (lf 139101174472861) (lf 136904768684216) (lf 133053390143546)) (node (lf 2342938) (lf 22415016006) (lf 3440943) (lf 2342938)) (node (lf 837764100167843978) (lf 1008925627771322520) (lf 3244397) (lf 837764100167843978)) (node (lf 101167352135830) (lf 128108407095464) (lf 133051376877596) (lf 101167352135830))) (node (node (lf 14161191059) (lf 811075) (lf 139104597410012) (lf 15033172035)) (node (lf 1335331) (lf 114912656949392) (lf 3440961) (lf 1335331)) (node (lf 1360113478899417126) (lf 12839492372788570325020) (lf 3187075) (lf 1360113478899417126)) (node (lf 66524816023577) (lf 16980484301) (lf 15033720928) (lf 66524816023577))) (node (node (lf 5838921751) (lf 5839069255) (lf 3547567) (lf 16241279062)) (node (lf 125355869667490) (lf 14832804051) (lf 3490127) (lf 125355869667490)) (node (lf 62126769446929) (lf 139103053652125) (lf 9664593936) (lf 62126769446929)) (node (lf 4094124083) (lf 7718199347) (lf 1597486) (lf 4094124083)))) (node (node (node (lf 2617434119) (lf 35738221977629) (lf 1135043461982748884) (lf 133053121708086)) (node (lf 1286173) (lf 5436448843) (lf 3227941) (lf 917606)) (node (lf 12416589993) (lf 53332287332377) (lf 3228003) (lf 12416589993)) (node (lf 7852236853) (lf 1941733) (lf 138548666662936) (lf 7852236853))) (node (node (lf 1187857) (lf 1135012671898615964) (lf 207816020082746) (lf 13087801408)) (node (lf 12953297049) (lf 7583965261) (lf 3277107) (lf 12953297049)) (node (lf 3020251149) (lf 14161633435) (lf 3457393) (lf 3020251149)) (node (lf 35737953558581) (lf 15906660555) (lf 1335342) (lf 35737953558581))) (node (node (lf 12013756563) (lf 11953940565911115726914) (lf 1139544861982818492) (lf 1597542)) (node (lf 811043) (lf 63227757764691) (lf 3547567) (lf 811043)) (node (lf 1450033) (lf 15101304989) (lf 3416479) (lf 1450033)) (node (lf 106115288719513) (lf 62129722499121) (lf 917539) (lf 106115288719513))) (node (node (lf 1253401) (lf 98531217821732469624815622) (lf 3293449) (lf 15369764960)) (node (lf 30239724199943) (lf 16443482325) (lf 3293523) (lf 30239724199943)) (node (lf 105564995944592) (lf 1585320401323098192) (lf 85772107743256) (lf 105564995944592)) (node (lf 3959840795) (lf 134706483585203) (lf 1876014) (lf 3959840795))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ace2b9816f0bf5 0x17ca35ac39707a9 0x15b235bc16f02ee 0x1ade35b856702da) (w 0xe8a35cc2c50565 0xe9235dc25104ae 0xfa235ec0d901be 0x158429346bf8d6e)) (q (w 0x1b0e2b0848e8d83 0x154425b46c589aa 0x1a1a364c5290d8f 0x1352365c681075a) (w 0x16410746cd8ac2 0x1b4623b84dc8d9f 0x1b4e29485510925 0x125c125847509b5))) (q (q (w 0x1b5e2a8854e8dab 0x1b6e21386d989ae 0x14f62a785510a79 0x144a36ec5610965) (w 0xe1436fc54f0aa2 0x1b8e1d684248dc3 0x2e4372c6c30a21 0x1532374c3850dcf)) (q (w 0x153c21446eb8ac2 0x1584288454f88e2 0x1bbe37283848ddb 0x3ac273850f0945) (w 0x11cc29546f184be 0x1bd637780b48de7 0x130a259c6cd0965 0x158429d46f78dd6)))) (q (q (q (w 0x1bee23b84988df3 0x152c29b46fd816e 0x3ac1ea849f0dff 0xf5437f84e28e03) (w 0x146424143d584be 0x14ea37fc5430907 0x63410647038dba 0x1c1e0b6824a8e0b)) (q (w 0x1c2625c85410929 0xb441c2470b816a 0x1afe1d686be8e1b 0x92c1c2842307d1) (w 0x1c3e26a85110a76 0x1c4607281910031 0x149a389c1c90351 0x1c5e1f187158df2))) (q (q (w 0x2e238cc709016d 0x54422c471b80d2 0x304321471d829e 0xd74328471f817e) (w 0x12e40ad47218c86 0x1c9624a872388e6 0x104c20347278172 0x1cae36280b88e53)) (q (w 0x8ac31d472d8492 0x8cc312472f8ca2 0x62397c72f046e 0x145a398c6550baa) (w 0x1cd626d87338a32 0x13d239bc2490706 0x146427b47398a82 0x131a39dc4bb09ef))))) (q (q (q (q (w 0x1b941c1473d88e2 0x13423a0c0b30e7f 0x19ac00c44d18abe 0x172c00c47438bda) (w 0x196400c45cb8c7e 0x171c00c45d78bae 0xdac13945c78c52 0x7a407b436b86de)) (q (w 0xdbe39a824883d3 0x136231fc4730971 0x6f40d647238e46 0x96412d83408e8b) (w 0x130e2b084c28e8f 0x13523a4c6d90851 0x11d4265474b8986 0x1d3e24b81ad0e9b))) (q (q (w 0x1d461cf83a108ad 0x124c3a9c5510a05 0x14023abc3070eab 0x1d6e2a687598ac2) (w 0x1be4247475d860e 0x1cf4249448f87d2 0xfa423b85448ebf 0x6ba26ec4dd0ec3)) (q (w 0x14223b1c4970e9a 0x170c00c476588ee 0x11dc25e45c38c22 0x1d9e3a984f288ef) (w 0x190430981c90cf1 0x1dae1b282728ed3 0x185430983150c41 0x1dbe3ac85108edb)))) (q (q (q (w 0x3da23ac475092d 0x1b342804497823a 0x190c0e486868d9b 0x156424e47718c2a) (w 0x12fa24ec0eb099e 0x11a6250818908d2 0x12fe33885d501ed 0x832267c4e104bd)) (q (w 0x11622eac0e301ca 0x7a43b9c39f0742 0x17b407b41e98baa 0x11bc25245d58d3a) (w 0x13c415b446f81d6 0x17b62098434894b 0x8323bac09b0421 0x1dde114824d029a))) (q (q (w 0x10d421b83a1092d 0xe84202449781c2 0x83a3bdc39b0ef3 0x1b74288477d845a) (w 0x11e4252477f82b6 0x1012252c51108f3 0x1c8c12447818826 0x1e162b084f08f07)) (q (w 0x1d7c05847878a22 0x1e2e29483a68f13 0x12523c6c4130861 0x1e4615b878f8e72) (w 0xc1a238c4710f15 0x14123b2c4cd0eca 0x1c94058478b8de6 0x131e36384c68163)))))) (q (q (q (q (q (w 0x2e2363c7910171 0x12e625c8473092a 0x17e4392c7570171 0x86c10c85ba8f23) (w 0x18cc10c85b28f27 0x16dc10c86368f2b 0x168c11386088f2f 0x1e6e1d683a68f33)) (q (w 0xada3cec6d50171 0x76a3cfc47309ea 0x17dc00c41db893a 0xe84201449d8b7e) (w 0x38408547a18736 0x18cc04685b28217 0xe741d084328f47 0x1e40c581b68f4b))) (q (q (w 0x1ea6239853e8f4f 0x1eae2fc83150c0d 0x92a3d6c0f103e5 0xb741a447af82d6) (w 0x1c0e38183e48f63 0x1ece09481830419 0x1182263c4c702b9 0x3ac002849b0aae)) (q (w 0x56425982488f6b 0x118c23080048f6f 0x6b437b842a88c3 0x71c0e4859c88c7) (w 0x1ee60e784288def 0xe423ddc1010751 0x13221c8c0e70736 0x5bc1f447bd88e6)))) (q (q (q (w 0x1be427847bf85a2 0x11ce23984d88df3 0x14fa3e0c40b08ad 0x11ce1f3824b08e6) (w 0x1f0e205821708b5 0xd043b5c3610ed5 0x1c0e38181588f8b 0x6aa3e3c2fd0835)) (q (w 0x6aa3a5c2470e96 0x1e260e780690f12 0x8423e0c3cf0f81 0x2641a147c98676) (w 0x1ef63de852a8f97 0x11723e6c2f905d9 0x6a23e7c217079e 0x96c1a447d18202))) (q (q (w 0x155c27d47d384b2 0x13b62ab84ec89f7 0x15da3eac22d08b5 0x5b43ebc60302d6) (w 0x1f5e35b87d68fb3 0x193a3edc7590a75 0x154429447dd839e 0x1f7e1ad83448a53)) (q (w 0xd023f0c35b04e5 0x8742d447e386b6 0x13c637584f0843b 0xd0a375c2ab0685) (w 0x9ca3f2c27305f6 0xd643f047e7865e 0x1fae18d84288fd3 0x5fe0c080f102fd))))) (q (q (q (q (w 0x14ea093c3ab024d 0x1ef40d641818986 0x4941db47bd874e 0xd223f6c431086a) (w 0x18fc0ac47ef8536 0x12f63b084bc8fe3 0x6dc3b0c11b0215 0x623fac1bb0fe7)) (q (w 0x1ed22c1c58f0b06 0x622c7c185030e 0x6340dd40ed81da 0x1fe60c682148fef) (w 0x115a3fdc2290421 0xbd41a047fd85fa 0x17bc0e385848fff 0xdbe1b783809003))) (q (q (w 0xd12401c5190a85 0xe02402c3650532 0xd7422d4807862e 0x10c409284349013) (w 0x11a623480ea824b 0x202e05a87550609 0x203622b83bf0805 0xd22407c6e50701)) (q (w 0x1ac05a46eb8dd6 0x204e0c684089023 0x20560d5875f0171 0x106a40bc227048d) (w 0x1d24123481987fe 0xe2c06282d68e93 0x85240dc26d04d2 0x1dbc1c243cb8796)))) (q (q (q (w 0x41240ec3070edf 0x4161d483a3075e 0x207e198832b04e5 0x2da3f3c3290fcd) (w 0x23405a46ef8dde 0xc94370842a9043 0xc5c3ab46e1875a 0x92a411c81100d6)) (q (w 0x200c28b48258d6e 0x209e0c684049007 0x1d360d5874d0a0d 0x2e2414c75f0355) (w 0x20b6182882b8eaa 0x2d2417c2c507c5 0x20c603b87578eae 0xe12419c1350ff1))) (q (q (w 0x10ec30448358582 0x4240f181b8906f 0xe0440183e29073 0x13a6274825e9077) (w 0xe8a41ec0890169 0x1dc05c47178e2e 0x210628c8506907f 0xe2c421c0cb05ad)) (q (w 0x133626f84cc908b 0xd0417f83b90805 0xb141c148478776 0x1b9637280b69093) (w 0x42a425c2c507cd 0x21360da81b70046 0x9cc15882ad0681 0x211e2ff85f7108e))))))) (q (q (q (q (q (q (w 0xc0a427c2d10705 0xb1413d83e30fb6 0x150428a83848fb7 0xc0a29fc3e30a7e) (w 0x2d23b7c2c50ede 0x1264082885180ee 0x146c28c84df0a5a 0x6c1aa83830a2e)) (q (w 0x26c04b80190b46 0x12a41c7843b0be2 0x97c273850f0a46 0x9ec3b78313061a) (w 0x16fc2de85f5058a 0xbac16e83eb0bfa 0x180c14e85f90c02 0xac415683450112))) (q (q (w 0xb9c13983d70c12 0x17ec2ff85f7108e 0xac4157838a820b 0xd1404488108933) (w 0x140c2a884930edf 0x1f9c17c87ec90a7 0x214c181485584e6 0xc2c199858504f6)) (q (w 0xab415882af0716 0x4142fc82dd10aa 0x18042ff85f7108e 0x214e0658584855f) (w 0x97c28e855709c1 0xb0c206838f09c3 0x14b41f186e30746 0x158428c853b0a9a)))) (q (q (q (w 0xeb418185010a0e 0xe3c38b450784f6 0x159c28782c90a46 0x97c2c280cb09ce) (w 0x141c18c830f0636 0xf5c30485f904f6 0x17f42de85f5053a 0x211c16e83cf07d6)) (q (w 0x181c30183ad020a 0x9ca082c601055e 0x17dc2ff810505ce 0xeb41d14105908e) (w 0x144c3a98304855f 0x1c5e0ee81b48a0f 0x91a271c4e304bd 0x104c22b48478f32))) (q (q (w 0x216640b85f290af 0xb1403b873f1079 0x1bac14c83410696 0x180c2ff85f704e6) (w 0x1f8a39fc5ef0bf2 0x216e2fd87e38532 0x17fc2fb82730e7e 0x21763b588568e7f)) (q (w 0x4741db485f8c12 0x79c03d81b690c3 0x63400c88230b0a 0x10ec2f8809b0132) (w 0x1bac04485f90b7e 0x9ec2ff85f704e6 0x216c39f86010bf2 0x217c2ff85f704e6))))) (q (q (q (q (w 0x16fe08285ff0bee 0x97a39fc38d0745 0x143c13c84e789ce 0x3ac1c684a30746) (w 0x1034207810f0806 0x1b8c21583e90816 0x14642a9852d0a86 0x20ec1bf83d30a2e)) (q (w 0x17ec3d582c5075a 0xa641a0834b06b6 0x18042fe85bd0bea 0x17fc2fb8273053a) (w 0xa762df86070c06 0x1f122dfc1d7048d 0x9cc14e86090532 0xf5214ec5ff0bee))) (q (q (w 0x1b7c2124145828a 0x216e3c383829047 0x218e163885f856a 0x13d42a08495016d) (w 0x224432c2b709eb 0x21a6252838490cf 0x21b618a886b84f6 0xf143f682fb0681)) (q (w 0x21c604d834890df 0xd0c439c34b0705 0x100c2ff886e90eb 0x207220ac29d082a) (w 0x21de2c2886f80d6 0x1b8a43cc0770355 0x180c278c6b909e2 0xa4c2fc87ab04f6)))) (q (q (q (w 0x180420a86070682 0x21ee14e82ff0816 0xc6c035875d0849 0x180c2c2827b075a) (w 0x21ec2fd85f9108a 0x180420a860704da 0xa7417f82fd0816 0x1eac162837e8ebb)) (q (w 0xd041a583590bf6 0xe8c29385610a22 0x180c2fc83ad04f6 0x181c14e8601078a) (w 0x1d74201838d082a 0x10560eb86e0853b 0x1d7630082af0c05 0x1b8a376c6ed0a4d))) (q (q (w 0x145c28c85530886 0x115a221c83b06fe 0x9ec35c451786d6 0x154e173829c8a33) (w 0x1ae62ff85f70fc2 0xb4c41dc0cd0d7d 0xc6c1c585850576 0x14ec28283030616)) (q (w 0x149c29585610a82 0x1ae42fc827b0eba 0x180416e855304e6 0x17fc2fb829d071a) (w 0xd6c3b745278c06 0xc0c28185510926 0xccc2fc858504f6 0x181c3f688550616)))))) (q (q (q (q (q (w 0x17fc1fd83c50a4e 0x180414e82dd0bee 0x14ae3ad83028a4f 0x17c22a9c1c70495) (w 0xffc1058517106e 0x219235cc5f70bfe 0x180413d838b0576 0x16123b7c08906b6)) (q (w 0x1b8c30383331022 0x15842a8854d0926 0xc2c18185010a06 0x1ae4202840b0ede) (w 0xd6c1e683450112 0x17e4139827b0532 0x4142fb85ff05ce 0x180c300829d05ba))) (q (q (w 0x78421a45018a4e 0xe4612e83908a07 0x65a293c05500c9 0xe8420d419781ca) (w 0x10761d0841c8837 0x4da0cac0e50329 0x96c176413781c6 0x64e072819285db)) (q (w 0xeda20fc3a1083d 0xe7c1ee43b7873a 0xf7612087d6873f 0x1f1a2b0c25b0f99) (w 0xe8440c46b98742 0xe661cc84108edf 0xa5a13fc25104fd 0x36c097429784a6)))) (q (q (q (w 0xec61ca83b0825f 0x6221d9c3950765 0x954172418981ba 0xb8e12a82e285cb) (w 0xe3a083c0d9020d 0x1ec41c40df81be 0x10461b6881a871f 0x12235c46b0009)) (q (w 0x1194002446d88da 0x16233800488cb 0x3aa029c48700a5 0x127c07544678936) (w 0x126e25080ea890f 0x97a075c4a301d5 0x156c21f425f89ca 0x10fe2ae843e893f))) (q (q (w 0x14a246c55f0919 0x154424440538abe 0x12062a084808913 0x1472242c4df0909) (w 0x155c27544a18aae 0x129e2ab84a68947 0x12b2255c5570955 0x156423244ad8ab2)) (q (w 0x137e2a5851e88cb 0x121a002c54b0009 0x152c27144878a96 0x139629c852089c7) (w 0x97a24dc5390935 0x143c23f425f8a72 0x13ae28784fe88ff 0x11aa27fc50f0a15))))) (q (q (q (q (w 0x143c273446b8a1e 0x11b6269846c89cf 0x62070c0e10031 0x35c00c40e781ce) (w 0x38e071801881af 0x62072c0e50031 0x173c00c40ef81de 0x142e2ec801889a7)) (q (w 0x62287c5dd0031 0x178400c451d8bca 0x14862d080188a3f 0x3da00cc5e90031) (w 0x4407b400b8016 0x5600a80f68023 0x37a07bc5d101ed 0x1dba06fc39304ae))) (q (q (w 0x974073425785f2 0x35e2e680d681cf 0x142a127c24f09a5 0x197407b44d38cb6) (w 0x142e32f850e81ef 0x147a287c6670a39 0x16ac290451d8cc6 0x6633480188a3f)) (q (w 0x139a0f4c22d03d1 0x1b8a290c319061e 0x2c072452b8a56 0x86412345398022) (w 0x152e0eb824a8a83 0x1546004805d0fe9 0x10222abc7670571 0xae22acc40505f2)))) (q (q (q (w 0x894237455b89ea 0x1adc3cc82488abb 0x16863d483e68abf 0x10aa2d5c46d0a49) (w 0x12722e6c24b0db2 0x127600880150016 0xb2427ac4f50569 0x1746116845c8b9f)) (q (w 0xc1404482dd0685 0x1776035880a8bb3 0x9ca2f0c6d1108d 0xd662fb85ff06b2) (w 0x17962ff81eb0939 0xc122f4c2f908b5 0xf3c1f1465b80da 0x14ce27385328cbb))) (q (q (w 0x19a618d806b1059 0x153412387c30851 0x1b6628487590da2 0x1d9e18d88430b09) (w 0x177424983ef0a9d 0x1b642f0454f9022 0xd0c16e83050a12 0x1ac0eb854f0112)) (q (w 0x33c06585f30b0a 0x17fc13982d70822 0x1d9c28086050bee 0x17861ac838b0bf2) (w 0x181a3b3c4390c11 0x10f42f845e18bc2 0x10e43048809045a 0x2240eb854e8edf)))))))) (q (q (q (q (q (q (q (w 0x1f1c3b785f28f8f 0x17e42c2830b0686 0x178417a832b05fa 0xd642fb85ff04e6) (w 0x178628086050c0e 0xf4e1e983d10de1 0x49422b83d90939 0xd12378c5ff0832)) (q (w 0x1bc43b3476f8112 0x9cc1ac85e10652 0x140430285f70bfe 0xd6620c84568653) (w 0x178616e82930681 0xe8a26ec4dd0495 0x18c2a8476784f6 0x1adc2a585848aa3))) (q (q (w 0x31406380c10be6 0x1f1e20d84568a97 0x12723e6c7330709 0xddc139449d8bfe) (w 0xbec3fe437586ea 0x13417243778f8e 0x97a026c303060e 0xb7427e829d0502)) (q (w 0x17d42fe8303009a 0x14341ab404d8c0a 0xb141c2425f89c6 0xfa4153814486af) (w 0x13f61d6814587c6 0xe02286c46f0a69 0x4da29ac2470e6a 0x22437747d7829e)))) (q (q (q (w 0x1fba3fac34b0686 0xa6c1a247ef8136 0xfbc37147fd8136 0x1d6436b83031023) (w 0x1d7240cc5110a26 0x14ac28283ed0de6 0xdfc3fa82dd0606 0x9ec30182c51032)) (q (w 0x1eac2fc86070c02 0x4c424e43ed8c0a 0x206637d80b88feb 0x206e162806b0dd1) (w 0xe02416c22d0421 0x102c27845078a0e 0x13c61498603101a 0x13c41a0480d8c02))) (q (q (w 0x22405b44f18c02 0x10ec2788608906f 0x13c6300827b0be2 0xa744068269083d) (w 0x2036303818d080e 0x22440688310bdd 0x180413d83430682 0x17e43d583ed09e2)) (q (w 0x12941bf43ed8c0e 0x180c13d84a5858a 0x18043d583ed0696 0xa4c15c43ed8bf2) (w 0x203616282b689e3 0xc0c28287390c06 0xfb4300827b05ba 0x8521f6c5f90f56))))) (q (q (q (q (w 0x18417647ab832a 0xa643f18839868a 0xc0a3f1c26d06b6 0x157c2f9484384f6) (w 0x214c3cc85be8abf 0x152e2a585f30abe 0x16fe11481310421 0x1e6615f83d107c5)) (q (w 0x1484026840d0dc5 0x1d7406f85230f32 0x1ea4300827b075a 0x13643ac86c10dae) (w 0x17f42a584d509ae 0x10e42fc86070bea 0x180c1f685fb0c12 0x152e13d86008a43))) (q (q (w 0x159c03582c90d8e 0x148406680cf0b0a 0xfb42fd85f90c06 0x1d761eb87c68a43) (w 0x17ec194826d0a42 0x106c404484587da 0x1b441248217108f 0x17cc35b83e70a8a)) (q (w 0x214e29083ed0bf6 0x214c423c22d108d 0xaec16a843d0be2 0xf3c302838b0c06) (w 0xfb42fd85210f8e 0x153a429c84504d2 0x75c36c806b0bb2 0xcc42c285210be6)))) (q (q (q (w 0xc2c1f685fb108a 0x211c302860710a6 0x17ec290843d0be2 0x2114134860507da) (w 0x17ec290835d0bf2 0x6340da454f87da 0x1f0e3e182468bb3 0x1e142c2853b1075)) (q (w 0x9ec36382b700d6 0xaec30186070c02 0x17ec2a7850105aa 0xfb42fd838b07da) (w 0x9ec3c846c78bf2 0x16142fc830b00d6 0x153c28086c70662 0xd7430083ed0bf6))) (q (q (w 0xfb61f685fb0a42 0x9ca290c3550705 0xada1b1c36706c6 0x1b1e162854f84f6) (w 0xec23c8c2c50c05 0x784126483b8a66 0x211e0cb81ba908b 0xb8617080710611)) (q (w 0x9ca429c27b0571 0x215619a832d865a 0xd0243dc41d0869 0x7bc24e48399072) (w 0x16140a283ab086e 0xe1417883170626 0x11042fa85fd0706 0x21f60f68436828b)))))) (q (q (q (q (q (w 0x20ea10dc21b048d 0xf8c1f382830222 0x21fe27b88528223 0x22061ec823108b9) (w 0x1ce42a185150289 0x516162851910fe 0x1bc40a282931071 0x220430086030bf2)) (q (w 0x18242f883ed0bf6 0x117410483cc828b 0x82614c880507ae 0x834108805f0329) (w 0x21fe11980d48de3 0x181421c843d0289 0x220e2a78600828b 0xe0c28888858f0a))) (q (q (w 0x5142fc834b0f22 0x82419641458bf6 0xb144378585066a 0x18041c8827b0c06) (w 0xfb42ff85f70bf2 0x152c43742098616 0x1e4419a85850bf2 0x51418582090ed6)) (q (w 0x10e421e86090be2 0xfb42ff85f70bf6 0x1e1415a41458c0a 0x17cc35b824b09aa) (w 0xaec30181bd0bca 0xb5421e85f11102 0x20e414983ed0716 0xd743f1832904d2)))) (q (q (q (w 0x51430284390c12 0x1f8c194828b086e 0x10e4304835d0716 0x8260a283ed0c0a) (w 0x51410487e30fcd 0x5161f685ff0bee 0x1172104c18b0375 0x10da194c3d90472)) (q (w 0x20942f9432d83ca 0x17fe098820c8bef 0xbac2044791831a 0x221e0aa845a904b) (w 0x10d2444c0690169 0x634107488b83ce 0xa7419a8876911b 0x1e7c282429d8616))) (q (q (w 0xb1414e82dd0606 0x180413d830b0bf6 0x180c2fc814507da 0x220c1be804c853b) (w 0x37a1bec3eb0a96 0xe8c3cc84e189c2 0x13cc3c285290a76 0x1294189830d056e)) (q (w 0x17f4162860104f6 0xeac30483eb0bea 0x11e429d44a58bf2 0x1804224827b07c6) (w 0x17e430182c5094a 0x2032252c6090756 0x216c2fd85f90a96 0x1e6630185fb058a))))) (q (q (q (q (w 0x17ba3cfc2c50f3d 0x11bc0de81bf0bb2 0xea40b8824701f2 0x44406f85f3075e) (w 0x148c43e83e307ce 0x139c2c285290a76 0xc5c279878509d2 0x1414026837d0626)) (q (w 0x17f4162879f09b2 0xfac21085bd0bea 0x1124226843b0be2 0x17e42a58351069a) (w 0xa7425286090f32 0x180c0a283ed0bf6 0x116c0aa849c809b 0x4943cc834b10ae))) (q (q (w 0x51414e804d0826 0x1fd41e6404d87da 0xacc1d18293071a 0x16fa088c7850d82) (w 0x197214ec5e510ce 0x135426c81110f52 0x6f414e85f3102e 0x514280832f086a)) (q (w 0x932088c3ed009a 0x63442643138452 0x205c065880086fb 0x57c18985f30abe) (w 0x182426a853b07d2 0x12741be84790b46 0xeac3048111085a 0x18042fc827b076a)))) (q (q (q (w 0xa2c1c5835f0b46 0xfb40a28501065e 0x1b0c05c4111809a 0x20021d7c06b0753) (w 0x135440b81bd06fa 0x32c2f98585075e 0x4441648567019e 0xe2c2fc835f0b46)) (q (w 0xed4145843b0be2 0x1340a28501065e 0x17e2088c60907da 0xa7442c444d910a) (w 0x6f41c5835f0b46 0xa7614e855e893b 0xb5414e80c70bed 0x152c22684d5093a))) (q (q (w 0x44421b81bd0bf2 0xfb40a28501065e 0x134304843b0be2 0x13541d785f8853b) (w 0x168c2c285f3102e 0x159c1af80cb019e 0xa7415d82c90716 0xcbc0888437037a)) (q (w 0xfb402681450a02 0xe2a088c6030c12 0x10c4145829d86ba 0x140419781110826) (w 0x1361f68145009a 0x1fb2088c123076d 0x11620a2c2690832 0x1dc3a243af87b2))))))) (q (q (q (q (q (q (w 0x113618b865a87db 0xd663b5835904e5 0xe0224ec75d04e5 0x5d423744a58dbe) (w 0xda422d417182e2 0x157e04d88328a97 0xe120c8c1910429 0x208c1c24567862a)) (q (w 0x168e03b880a8b0b 0xfa20cfc19f084d 0xeb41f445bd9006 0xdae1b5849c8bcb) (w 0x107224ec06305d9 0x17ce21985f185fa 0x8422dec5bd0709 0x75c31045f7826a))) (q (q (w 0x180621d860a8bfb 0x14d2301c2270491 0x562304c32503ae 0x59c23344b38966) (w 0xdb4139465b82c2 0x59c075436d86e2 0x442e1437182c2 0x84236fc619002a)) (q (w 0x2c36f4745812e 0xbf417a84028dbf 0x1e6617d87e08ebb 0x1e7e1a280610681) (w 0xad2392c06b0e49 0x186436f47e18f0e 0x5b41d685cc8dbf 0x110e1d684428b9b)))) (q (q (q (w 0x18442e187111049 0x62421d83988feb 0x6260cd84c10a92 0xafc15982a307c5) (w 0x1b0429d852d09ee 0x18b40c686848337 0x10a151c43b0872 0x1dac1a143e3890a)) (q (w 0x152607c815a8983 0x56a400c41d0fd9 0x1bac3f244bd897a 0x200e02d80e48fcb) (w 0x1ed2411c1930811 0x5bc2b547b5827a 0x219e3d2869890b3 0x6a22a9c16d0aa5))) (q (q (w 0x107243bc4d50986 0xac41e6488388a6 0xe7a442c299068a 0x5b43db488f82aa) (w 0x224e10b87b69123 0x21c417682f70689 0xbde17b82ec90e3 0x130244ac1010d01)) (q (w 0x1f4c13483610bd2 0x17a607c81568983 0x116419c82050799 0x11543e4489788ae) (w 0x116c10383448f93 0x225c1dd83bd0f92 0x101420180630326 0x10ec35547c98826))))) (q (q (q (q (w 0xb2443248978c6a 0x1c0e0b687029133 0x190432187db0c91 0x12e40ae47038e06) (w 0x190c11388908973 0x19223edc6890b5e 0x5b41ef86410a9e 0x144423b878502b2)) (q (w 0x1c0c3ed83810a36 0xd141a5835b06ce 0x9cc1d5830b05ba 0x100c12d875d051a) (w 0xb241f4435b873a 0xd6e1ad804c87bf 0x1cf40d780770ce9 0x1a7c080815d096e))) (q (q (w 0x60c026835b0c3a 0x8141268299080a 0x10bc3e481290416 0xe7412d875d04e6) (w 0xa341db81930246 0xd6e202840300c6 0x185229fc2c50a7d 0x1f841c24703912a)) (q (w 0x221413947db858a 0x100c12d875d051a 0x5b43ce47e1873a 0x5b403b872c9123) (w 0x16bc321866d044e 0x225634186150d12 0x14fc30e85a30ce9 0x9ec39245a3912a)))) (q (q (q (w 0x1a7c2cc86751137 0x227e03b8304913b 0x227c32085530b21 0x124c361875309aa) (w 0x226c2c34553816e 0x22742a986130c36 0x4142d183330aa7 0xa6404b83cd079e)) (q (w 0x64c18582dd0f92 0x224202840300c6 0x1f84103824d0756 0x48c20280630326) (w 0x9cc1ad842f076e 0x100c12d875d051a 0xa643ef4105873a 0x1b43b281ae86b7))) (q (q (w 0x1654338810104f6 0x154a217c6190d1a 0xf341ed800b03d6 0x1ff4044820b01ca) (w 0x1f9c3cc829906b6 0xcbc1998501085e 0xc2c16e825b0306 0x18c08284330326)) (q (w 0xcda217c403080a 0x155c1814085810a 0x1f34265450184f6 0x19b408082c50352) (w 0x132e30985f90cea 0x165c036874d0899 0x113633986810c36 0x18522a9c7d10099)))))) (q (q (q (q (q (w 0x1ce42a9861d101a 0xc0c2848505099a 0x1134265830b04f6 0x60c2178085066a) (w 0x6f43ae830b05ba 0x101420181050866 0x16fc0f58538810b 0x18d404685b4820b)) (q (w 0x18b421d8688885f 0x132e03b8814889b 0x154e30680770c81 0x1b4437d82470172) (w 0x168e16282b48aaf 0x1a7a3a6c55709f2 0x1d3433a876590a6 0x13444a855709f2))) (q (q (w 0x8441c58217045e 0xa4c19f8339020a 0xe7429c8131037a 0x416031819304b6) (w 0x1512117c4cb0c39 0x19b219fc82f0dfa 0x19d22abc6150996 0x6f42ab833f045e)) (q (w 0x844044833b0716 0x4141e683cf02aa 0x14e409887ed0516 0x10c40c983ab073a) (w 0x1f240428435024a 0x100c031825b0306 0x223c1084085880a 0x146423884f2820b)))) (q (q (q (w 0xfcc1d1422f84f6 0x9ec3ac86c10606 0x44005850e867f 0xd2c2e843f38d2a) (w 0x2c2e34471879e 0x155e00a86310022 0x171e22c82ff0835 0x542e5474d88ba)) (q (w 0x191e323800b0022 0x107e2028559083d 0x10a22acc2c70705 0x18c1a444a5894a) (w 0x192413d86408f33 0xf642e388808f9b 0x8c437845c78462 0x1f7e44384568fa3))) (q (q (w 0x11623f0c1eb0015 0x21dc122480d8826 0xb4c16a827290ef 0x10d4146886085a7) (w 0x218421b48878866 0x221c20e82fd04d2 0xb6413382da911f 0xb6e1d683e485b3)) (q (w 0xff41c8489582da 0x1d161198744913b 0xf9a44fc22d0499 0x2723e7c2490f9e) (w 0x7ac44f48a1807a 0x22963b5845a9147 0x56a453c0970685 0xd2c22e473b8e76))))) (q (q (q (q (w 0x18e418d85889153 0x188418d85869157 0x22be0f08436915b 0x22c618a831b0b25) (w 0x22c42ce83170d0d 0x19b419285909163 0xffc03181969167 0x22de3d483de916b)) (q (w 0x22e6134826d05ad 0x22c645888b30cf1 0x6e40da805b032d 0xe7419b84309167) (w 0x22ee13583a104e2 0xe5412882771075 0x22f6162861c9077 0x1cda45fc2c50ddd))) (q (q (w 0xbfc44147378432 0x21861ce88609107 0x62229cc0150a71 0x9c40a2418987e2) (w 0xfc618b886e828b 0x221a260c2710981 0x9ec41d486f8f4a 0xf4e1cb83d29077)) (q (w 0x14e23f2c7d30fc9 0x18c42ab453981ee 0x1c004809c8aaf 0x221e0658588813b) (w 0x15f23d6c7ad0499 0xb1c2b248c1858e 0x140e3f385029187 0x42a462c27b074d)))) (q (q (q (w 0x1a92463c1970012 0xeb435848c984f6 0x14341d848cb8d4a 0x233616485728a1b) (w 0x233e35083ad0d59 0x2c00880150031 0x9ec23c48d18d32 0x234e0c6841e88f3)) (q (w 0x112167c2cf07a5 0x5407343d38dfe 0x1bfe1cd800b0022 0x15e246ac2f90839) (w 0x22b430948d78592 0x200617f880091b3 0x83a46dc3ad084d 0xd123ccc0990f32))) (q (q (w 0xe441e648dd812e 0x5e40bd853891bf 0x176401181b691c3 0xcec22d4023831a) (w 0x1c142e348e384ae 0x10d2472c2290262 0xc22473c41905f6 0xa2421b48e984f6)) (q (w 0x63420e42898516 0x17ce2f988ae91d7 0x17c621985f1086d 0x73c18d806d08c5) (w 0x4400a858288c7 0x16562ca800b0b2a 0x23b600a800b01c5 0x7840ee86ff083d))))))))) (q (q (q (q (q (q (q (q (w 0x1b26364815a883f 0x23be0dc807b01a5 0x10ca478c43d0aad 0x14cc1d948f38826) (w 0x14ce116820c8767 0x1a8247ac22d08b1 0x187a47bc633087a 0x164247cc60b087a)) (q (w 0x34a47dc07700d2 0x4043de48fd86d2 0x5400585d68f7b 0x1ac31548ff8022) (w 0x1ac30949018b12 0x23fa47dc8fb0b0e 0x2c28548ff8cfe 0x1a363468011002a))) (q (q (w 0x1c9a1f9c01507e5 0x40435149038202 0x1b9c42449058c42 0x242603b81ac920f) (w 0x1732485c08d1111 0x164c45885cd83ae 0x243e1188790921b 0x91a488c16d0491)) (q (w 0x61c0d74913838e 0x7840da41878096 0x245e21e8684922b 0x246634484390d09) (w 0x16b248dc16b0f39 0x10c22a5c67b0a96 0x192a1cec3a1073a 0x18aa35bc7d90d6e)))) (q (q (q (w 0x10e433b47d98876 0x1576110855c923b 0x164248fc0c10b21 0x19ea490c1d70196) (w 0xd34274491d923a 0xc8441a434d86a2 0x7340e1846e906b 0x1dd609a87749247)) (q (w 0xf523ecc7d90cf5 0x10f433b43d5854e 0x249e060866c924b 0xf7a494c08d0b59) (w 0x334336492b82ee 0x23406385ac925b 0x24c60398460925f 0xf9c1c183cf1151))) (q (q (w 0x136426d87a90e66 0x24ce36180b69153 0x24de046893589aa 0x212249ac9350491) (w 0xf9249cc4db0e66 0x1f061d684270f82 0x222436184d51225 0x24f6492862a9277)) (q (w 0x116a49fc08d016d 0xb1437049418826 0x115c15d865c8dc3 0x1976185840b0716) (w 0x12fa4a1c6e50705 0xa343b54945846a 0x20324a3c5ed11e6 0x12fc21e867707b2))))) (q (q (q (q (w 0x252e080815c9293 0x24c24a6c39f11bd 0x37c1d2493180de 0x3fc07d858e929f) (w 0x252a2c7c12b025a 0x1b74261871303fa 0x1da4080824709aa 0x1da630986410cf2)) (q (w 0x23ca4a8c16d0ce9 0xe9412383ab037a 0x12dc36e852909aa 0x4040fe895102ae) (w 0x19dc3e4838d0c26 0x1f643208769087a 0x21724a9c62b0bf2 0x164419a885507ae))) (q (q (w 0x21dc0de81c70bda 0x10f433b895312a2 0x195433881010ed2 0x1f642fc86130c56) (w 0x1c4a3b4c6730c82 0x19cc08088950302 0xda422e83cf0cea 0x17e4309867903ee)) (q (w 0x8642d682170fb2 0x606320862b0ed2 0x10f42a584130ced 0x1da410b82190302) (w 0x1f64220862b0c82 0x152e1f286748303 0x16aa389c3ad0ce9 0xe941d380df0042)))) (q (q (q (w 0x13942a383988043 0x109c21580df063a 0x1b5c2948399874a 0x151c25b894a8a8f) (w 0x61408086790882 0x404385815c830b 0x7f40c281a503fe 0x1f64336843d0e26)) (q (w 0x184c33c862b0bf2 0x194c0378020830b 0x17e430981010ba6 0x9f4029846a834b) (w 0x5740968201034a 0x68429184eb05c6 0x10ac1cc80df063a 0x15341d283a7084e))) (q (q (w 0x1314261863f0de6 0x174c32981a90992 0x184c080866d0882 0x18ac21e87130bf2) (w 0x14e0c287d90cf2 0x6bc0c3808f0041 0x134439e85290406 0x194c4a584b5096e)) (q (w 0x56a010c1010ba6 0x24c40d7408f82be 0x37c1d2852f099a 0x4ac49184670a4a) (w 0x70c0e68021025a 0x404389818500a6 0x184c2e9866f0ca6 0x18ac21e86790bf2)))))) (q (q (q (q (q (w 0x25144a440218ce6 0x14ec417405383d6 0xe9442e86c1079e 0x17b447983ab051a) (w 0xe34339810100a6 0x19d421e86770f92 0x18ac32a86710042 0x19b43ec85f90c26)) (q (w 0x4ac0ab40218302 0x1c4c4a7412b8286 0x18c0c9412d87d6 0x1b7429d854a82af) (w 0x4ae0a181490256 0x1bcc2a6819f0731 0x50e0d484c90986 0x4b4297847702b9))) (q (q (w 0x4ac0a189230a4a 0x174c33781010e26 0x19cc33b84410c26 0x7dc33687d90bf2) (w 0x18ac21e802103f2 0x14c4a389408257 0x10f433b812b0cf2 0x19c40c08021042e)) (q (w 0x863ec862b0caa 0x4ae06687890b21 0x242c096c70902b1 0x15c42c885ad02de) (w 0x7f406780cd018e 0x60433a85f90c26 0x184c095862b0042 0x840c0892f0cf2)))) (q (q (q (w 0xf5c3f3412b8c56 0x4ac02988570bda 0x10f433b835d0302 0x195433887d90042) (w 0x79425f40218c56 0x4ae03c873080a7 0x17b4479828d0221 0x250414683748223)) (q (w 0xe9a0a1c5ed11e6 0x7e40ac418181f2 0xf3c42b41858492 0xeac1b783e50696) (w 0x61e2f688f30616 0x64e42b834b1091 0x10f43d481870ced 0x24920c3c24909b2))) (q (q (w 0x1b440c241438286 0x1c3c1f486dd0a8a 0x5b43398679075a 0x61633a82c50bf2) (w 0x1ccc1ec81930ced 0x61c26d8053087a 0x61e010862b0492 0x16b412581bd0285)) (q (w 0x61c10b82191152 0x19d40b682c5030a 0x18ac32a86710bf2 0x50e3ec86410cda) (w 0x16b20c2c9210ae1 0x92c10c81d7123e 0x63c41241878492 0x61e4a881868327))))) (q (q (q (q (w 0xf5c02987e70bd9 0xf7c0c287c080a7 0x13641d686d70f52 0x19e40c3867309ae) (w 0xd7431586750bf2 0x61632087d90286 0x19040c289510bf1 0x61e1dd8838830b)) (q (w 0x1f7c029419f8832 0x10f433b841310ae 0x8431586550ce2 0x50c3ec818506ba) (w 0x50e0e4824680a7 0x24220c2c83f0c19 0x53c11f41a18ebe 0x2420d2c20f042a))) (q (q (w 0x572048c0050916 0x10e435641cd8e12 0x80e0c184ca83ef 0x95612882550611) (w 0x92a13ec12d107d 0x21420b9c1c502e6 0x1eea171c0771052 0x1004042437584f6)) (q (w 0x5ac396408587fe 0xe0418a857a8733 0x230c2b343a58ab2 0x23042b344278b72) (w 0xe9421383550d62 0xb1c1628576874b 0x122e18a880e884f 0x12d63a184390a1d)))) (q (q (q (w 0x1ac217fc2ff11d5 0x1b43a544b783ee 0xa3419b44c3838e 0xbee21a843305f6) (w 0x161a262c4c7035d 0x162a263c6f70bfa 0x167a264c6f70fba 0x10e42cd44d18872)) (q (w 0x152e03586e68a8f 0x167a2a6c06b0171 0x10e42ea45598a8e 0x3dc00888ec8b57) (w 0xbc0f7808681ef 0x74c11180ea805f 0x5b4383824903aa 0x1bde3d086948bfb))) (q (q (w 0xd1a1f9c69507e5 0x83c22e82570786 0xda4119809708b6 0xd1e2d0849484af) (w 0x5b416288a90e0d 0x1c260b6884a8b43 0x149a070c0e10369 0x89c35543018602)) (q (w 0x1cd438345278b6a 0x139c1b8470b9092 0xd4c1a784e88e27 0x1d0e10f82468e6b) (w 0x1d2e24a81f90fe1 0xe9a3afc43b0c59 0x1cec2a746c98d92 0x72429a473b8202))))))) (q (q (q (q (q (q (w 0x4340ed4769862a 0x92c0ad821f0446 0x1e2625d84db0492 0x1edc26a82011265) (w 0x7ec05b47a18492 0x1d2e3d0874b0f83 0x6e238cc71902b1 0x56c12580f9037a)) (q (w 0x118408984668f43 0x91c38385268227 0x38607280e088c3 0x23123eec8eb0869) (w 0x128432d47f18202 0x196e49c82488943 0x1b7e36f81c911a1 0x1172407c2390aad))) (q (q (w 0x5428e482586d2 0x14ea008c0110016 0x561d683e908f2 0x10f43124479858a) (w 0x212e21d86249053 0x18d243bc2350dfd 0xd54483485990b2 0x19c33a867b0b5a)) (q (w 0x22a60b783de912b 0x155e2ab843b0ba9 0x230621e843b0d5d 0x230431d84390c6d) (w 0x16ec04685ce9187 0x231621d86ab0afa 0x5bc2b5808d0ac9 0x24a4315442f885e)))) (q (q (q (w 0x1ccc05b83a511d7 0xa6c07643a588ea 0x20c0dc48ed84b2 0x247e17d845a9217) (w 0x1bba008c6910021 0x16642c482c5011a 0x23ac05b49218afe 0x18d421e86a69247)) (q (w 0x24be13d869e9253 0x14ca40dc81b0e4a 0x1dcc499c53901ee 0x25161d686489273) (w 0x251e2cf83250d61 0x16224a4c54d0b3d 0x1bec4a4843b0a96 0xdec458454b8a36))) (q (q (w 0x252e03588209293 0x166a4a7c43b0ad5 0x254e2c48951887a 0xfca41bc8370b7d) (w 0x8040ae49558872 0x48c2ec85f292af 0x19424acc1dd0232 0x109c374484b9096)) (q (w 0x1e0629c878092b7 0x17b43ae83b5066d 0xf1c409495d91e6 0x6462a880590322) (w 0x8c0db895f80fa 0x21dc3ae4961831a 0xbec1468941066e 0xcde20988f30bda))))) (q (q (q (q (w 0x34a3aec3171035 0x9340bc8153104a 0x8a611487909037 0x5f2412c8e11099) (w 0x211440d884d11c2 0x21de116877303c2 0x229c10784c10939 0x1f6224ec09706d2)) (q (w 0xd2c4a149638eba 0x250e1a483410112 0xf340aa81530499 0x10ec33541338266) (w 0x107c4b049658c52 0x259e0c6841f8452 0x17524b4c07f12c6 0xb1c2bc495592aa))) (q (q (w 0x18e421d86b092d7 0x1aac21c86a692db 0x1ba616286e892df 0x238418949718cea) (w 0x23c12649738a72 0x34c28d822b08ee 0x23e1bd8427070a 0xe1428d86fb106d)) (q (w 0x25a44aa896f058a 0xa3443d422b92c6 0x7842f983b704d2 0x21ee162896e906f) (w 0x253644288ed1299 0x25324b8c06712e1 0x62c1268205040e 0x6e40db81090232)))) (q (q (q (w 0xe440ee80f112e2 0x25a43ae89630456 0x2536374896e8457 0x251a4bac4390cf5) (w 0x1fc41b81f783ee 0x251e115832512d2 0x220c10382f90685 0x223c126841d122a)) (q (w 0x3cc1858959086a 0xc944a381f703ba 0x1fc4b489630456 0x8ae11a881a83ef) (w 0x23aa20ec75d12e1 0xe1412686e5046e 0x19d425f82c50232 0x206e0dc837b0456))) (q (q (w 0x206a1d7c235075d 0x10740fb875d00fe 0x206e209886e883b 0x19cc33a86e10cf1) (w 0x1d7420e81bd03c2 0xdec2f688b0883b 0x78445849478616 0x10744a3c37b128e)) (q (w 0xfca20ec1f700fe 0x240cb43f391e2 0x22cc08e810b109a 0x10f43564197915e) (w 0x10743ae893c92c7 0x77401180e2883b 0x204c07b825b0aa2 0xec3b98229078e)))))) (q (q (q (q (q (w 0x8b4382818d041e 0xf1e0fb841d0453 0x6e447080f9011d 0x21144b8808f836e) (w 0x25a6116877303c2 0x19c4ad817b1049 0x8b43b9889f011e 0x23c0ee8932811f)) (q (w 0x25a411687730b8e 0x220405685be904b 0x2134470853901a6 0x78442288af0246) (w 0x1ff2499c22d0ee6 0x46429c49698696 0x1dcc44f81b70372 0x24cc4a44971845a))) (q (q (w 0x1fc1bd88250616 0xf1c0fb841d0eba 0xe1419f851083ef 0x10ec2cf433f858a) (w 0x10760fb83c78b12 0x1072412c15302f9 0x3241e349338192 0x10be217815a92ef)) (q (w 0x1bec0dc80b701f2 0x256c28d806708ee 0x109c05f8979870a 0xf4288887492f7) (w 0x200c05c81330d86 0xa3c043806700f6 0x22d444e830104c2 0x1e944268539076e)))) (q (q (q (w 0x22bc05f8435084e 0x4ce20e897b0616 0x3c4091823d1089 0xc2c45780bf0266) (w 0x7dc4bb841d12f6 0x8f61d687be8267 0x1aac35884790d49 0x2fc20e43018876)) (q (w 0x10742138978883b 0x19cc2a1823c88f3 0x25b418a83a50ae2 0x11e420e8133112e) (w 0x213446388b28267 0x4ce4998132874b 0x7dc09981df078d 0x9340af81588267))) (q (q (w 0x22d41a0441d846e 0x117408c87170776 0x8ac1b4817d08b6 0x2fc061824d06f6) (w 0xca2115c133046e 0x8ac0ee859506d2 0x8ae09981f7017e 0x7dc11589471241)) (q (w 0x7dc2c489510266 0x17b440d890a8653 0x153c33c447983be 0xb1405b84950e72) (w 0x16e404686a90d46 0xca411584790c72 0x3244ad45438266 0x1b9423b89568e2f))))) (q (q (q (q (w 0x109a3dfc3850a36 0x6e407c87bf0192 0xca40ef871700ce 0x12543d484fc8e2f) (w 0xb1437280b71092 0x19d4329866f0ce6 0xc74190831511d6 0x150c11584410e2e)) (q (w 0xb1443641338266 0x18d4319862b0e2f 0x1a82099c5430266 0x18ca2a1c6a70d8e) (w 0x150c21e86350d8e 0x32421780b68a87 0x2e403381b901f2 0x10be0ef84770df6))) (q (q (w 0x10bc27c85431279 0x4ce11583290266 0x151a115c9630c71 0x4cc0fb859f12ce) (w 0x22bc2af80188653 0x1e9c0db811d0106 0x6342ec802306fa 0x10be099832903be)) (q (w 0x10d42b082ff0685 0x24540dc82070106 0x20dc4ac888f049a 0x4cc0ef87a50f4e) (w 0x10be194842f096e 0xbde3fe82f70fdd 0x32444a831512b5 0x10bc0c681b700ce)))) (q (q (q (w 0x4cc19481df017e 0x23bc31f85488a87 0xf405b80e1092a 0x54c46f808904b2) (w 0x4c42df897302be 0xdec4aa80f50626 0x150c42687a7017e 0xf6099832903be)) (q (w 0x81c1e68885073d 0x6e408c824d040a 0x2532189c0f1036e 0xc4c0338895062a) (w 0xe4405f842f11da 0x4cc0ef87a70a86 0xf6194803d071e 0x634382877701ed))) (q (q (w 0x20b2189c22d0ee6 0x20940a685d1015a 0xca6069889f02fa 0xf4457830b011d) (w 0x12c048408f8266 0x2dc05c8103006a 0x11dc37d815b083a 0x23c2ce823d0a8a)) (q (w 0xca409185990b2e 0x16340698563013e 0x7d40fb837b0b02 0x4cc01e889f02be) (w 0x27e19e88de811f 0x20940a685d1105a 0xf444f831302fa 0x238c4a1423d8266)))))))) (q (q (q (q (q (q (q (w 0xef41dd882d084e 0x6d404188af0e9a 0x48c078822d12e2 0x8f404781190bb2) (w 0x23e01e8133113e 0x8f609480890e31 0x23c4708533041e 0x8b43b9889f02be)) (q (w 0x1652047c03d0266 0x77c0f081dd11ca 0x4cc0fb803d011e 0x166418b8674807b) (w 0x162418b862a811f 0x8cc40741338876 0x16e02d86ce83bb 0x14320fbc00f05ed))) (q (q (w 0xe5c1ea42f7872a 0x37606e858e8627 0x842194c2330939 0x1e94447433d867a) (w 0x7de0fb88c2877b 0x215a1eac2750521 0xcdc17d895d0772 0xf448c43378826)) (q (w 0x10340ec82ce883b 0x10ac1f283e9081e 0x10f431641d9884a 0x167c4648724859f) (w 0x233c0ec440f8872 0x124c24a86d70f52 0x1a9c0b7806b0172 0x1abc2bc85e30b36)))) (q (q (q (w 0x12dc48e840f0cca 0x247418d855883b3 0x33c06684b703b2 0x107c31641d9883a) (w 0x764344843b0546 0x1acc393440f807a 0x6d403380f90d06 0x77c06482a3036e)) (q (w 0xa8e01e8689081e 0x259c207c27b0c65 0x1d4c18388c90876 0x240220fc0b90926) (w 0x1ac2cf843b12ce 0x1ac418d859e885f 0x107c4b388ab0876 0x76415180cd085e))) (q (q (w 0x10ec4b3862a883f 0x3340ec841f0cf6 0xca406941d98546 0x4a4044882c8547) (w 0x11dc37d8159016e 0x1b2c1e783e50a8a 0x227c0af86830e9a 0x8b401e82a303be)) (q (w 0x226c2c941df83b2 0x1a040ef80c91162 0x1a14167803d0cda 0x22e41c541df807a) (w 0xd7440486b90836 0x77c06781d9045a 0x15e421e856a8547 0x18cc40883048653))))) (q (q (q (q (w 0x10f445586390c6a 0x1a9c46788a8883f 0x1b5c3a987a9083e 0x1ac05c8493092a) (w 0xa8c49e832912a6 0x77e0ef80cf019a 0x19b445887250b25 0x16bc04688648547)) (q (w 0xa8c064871f119a 0x1a0c114827b0c5a 0xf4120866d0d02 0x2282120c1d903be) (w 0x10241a18341031e 0xb741ae8341078a 0xc2413d86a28547 0x124c3a982a30cd2))) (q (q (w 0x2262151c06b0172 0x16242cc808d04f6 0xa8c2bf85630b2e 0xeb40b788b68547) (w 0x248c33a8673092a 0x8a415186790ae2 0x90406380cf019a 0xc0a0ecc1d903be)) (q (w 0x14dc18584e305be 0xaa41d586b5086e 0xf7c1f382870296 0x1d4c29d80450086) (w 0x13e42798785090a 0x1a04466827b0a9e 0x195c0f085730d66 0x1104342866d0cfa)))) (q (q (q (w 0xf40ec841d0d06 0x227c0bd88768297 0x52c064843d0c5a 0x7640f08685083a) (w 0x20c4b0414b807a 0x17640db8777092e 0x1a243af81e1031a 0x20e01e81d90296)) (q (w 0x52c0418479066d 0xe2a041c1d903c2 0x1f9c28182d705fe 0x62c03e800d0fc6) (w 0x4741da89150372 0x7843d285f3106e 0x20c0ec80cd019e 0x67c2e8411d9186))) (q (q (w 0x474116835d1012 0xd620a5c1d90106 0x211422887e30e8e 0x21bc19783870232) (w 0x52c4598197074a 0x20c0ec81e10f4a 0x7844b04119823a 0x52e39c854e823b)) (q (w 0x23141f482c90ad5 0xeac1a482930eca 0x1f9c28188af07fe 0x1f4006809d06b6) (w 0x3e448a81b9031e 0x31c0f087a50e4e 0x125439c87a9023a 0x764066842f0172)))))) (q (q (q (q (q (w 0x1aaa04ec083019e 0x216421d857d02de 0x65c04e87d8832f 0x33408c811d019e) (w 0x100a04ec1d90106 0xee43f3811d84b6 0x104c1c3845707ae 0x1e9408c809d0bda)) (q (w 0x20e04181d903c2 0x194a04ec2c90a9d 0xd743a8411984aa 0xb6c29e86e2832f) (w 0x77e0c580e483b3 0x78631583150c59 0x19ea041c0830099 0x1aaa114c689062a))) (q (q (w 0x10e435842418872 0x1a7c0b7857484ab 0xaa604688988547 0x23fa16bc9170c59) (w 0xb7e25f88d1062a 0x18d219bc43d0c65 0xc54341435b887a 0x18e220ec6a90cea)) (q (w 0x24940f0441f887a 0x78616b822b062a 0x172c28e85cd0b05 0x20c0fb842f8a16) (w 0x1146026837b1162 0x1743e5834b120d 0xd5a23cc96f00ce 0x57425d849d8e66)))) (q (q (q (w 0x4a423c81b301f2 0x62c4b78099042a 0xdec4588451009a 0x1c1c4a2842a88a3) (w 0x146c28986d10dae 0x1344b7887b070a 0x20c4618451037a 0x1fda228c37b1162)) (q (w 0x257c23cc18d0fe6 0x152c1ab445188a2 0x11440418053112e 0x412228c37b1162) (w 0xa6c09a88df110a 0x822082c3910136 0x82603c87a70ec2 0x114410481050969))) (q (q (w 0x111c222836e820b 0x157c07388d28723 0x41622881050412 0x764225844906dd) (w 0x76621d83910c66 0x18ec041830100a5 0x134425816d03b2 0x41444b81050106)) (q (w 0xc0618a805283b3 0x416041810503b2 0x20cc0ecc29b10e1 0x162c3ae86408723) (w 0x172c04d8390888f 0xf3c46f407980f2 0x4d43ed853f0526 0x82432483ad0b96))))) (q (q (q (q (w 0x190203cc07908f2 0x20c2238079062a 0xb141d4870e80f3 0x117a1c8c06702da) (w 0x25a41b743a9879e 0x85c2fb444b82da 0x112e03c804d0896 0x10bc0c5887f041d)) (q (w 0x4141bd80830896 0x2642174451809a 0x13404184510136 0x4a4449442f9292) (w 0x762228c215041e 0x117e41981d9801e 0x844107818b01c5 0x92424e84da896b))) (q (q (w 0x112c3e984b5042e 0x112e026807902da 0xbcc273449d8136 0x144437185fd0702) (w 0xb2c16686d709aa 0x2d437a84930d86 0x1cc419f850e8597 0xeb4165806708f2)) (q (w 0x134c06b824f0a3e 0x127404c80970a16 0x13403c844b0112 0xe4423c81d881af) (w 0x17a20ecc079009a 0x78c26a81b30dba 0x8c409480f70492 0x12d410a8671042e)))) (q (q (q (w 0x4ac39880170316 0x1e40b6810503b2 0x35c18a842f009a 0x26c04c873080f3) (w 0x1e606b831500f2 0x18241a585510685 0x35c104859881af 0x147400b84b5042e)) (q (w 0x1e4041864b08be 0x26c04c851c81af 0x141a03cc07901ae 0xd241a282dd0696) (w 0x4ae368870681af 0xe042d4808d0dc9 0xa6c1a2834b06d2 0x76621e864c8367))) (q (q (w 0x6ce31283010365 0xeb40b682c50b79 0xdba0f1c04d0602 0x8261a583690f2a) (w 0x8241a282930fb5 0x6cc0f1830102da 0x1e402681050106 0xd24175864c8367)) (q (w 0xc043ed8293087a 0x1e404185cb0c4a 0x20c0f1424f8366 0xd0c180820883c7) (w 0x142c21e86a105d6 0x41404181e30c66 0x93c0b681b300f2 0xc0445f4105809a))))))) (q (q (q (q (q (q (w 0x41404180790112 0x14443ac8842820b 0x107416e834b0702 0xa6c1a4834500a6) (w 0x1a7c03c808306f6 0xd3c38941b3820a 0x24d41c28381057a 0x86434786610bbe)) (q (w 0x107405b86c30a22 0x1444123883503a6 0x86405b86c309aa 0x6cc04480950b6a) (w 0x20c325804d06f6 0x6ce03c81050c6a 0xbac20483c50691 0x18d421e86a7031e))) (q (q (w 0x6f40db41e38a3a 0x16d420582190e92 0x10f43538093080e 0x17c02c80610602) (w 0x192c0d9851d03c6 0x41403c86350106 0x1e61b4834280c3 0xb1439b816d0c0d)) (q (w 0xd141a583690b72 0x18e421d829b0d62 0x1142082c64f08be 0x640c5860702da) (w 0x1aa4041864f020a 0x1e1c28c41b380c2 0xd241a582931092 0x6cc11582eb0686)))) (q (q (q (w 0x1aa433c81050032 0x41604180610d46 0x18404c809b0031 0x13dc3c441b3820a) (w 0xfc4303816d0a9e 0x68c33c82c504f6 0x16e435186970bce 0x20c32786a9012a)) (q (w 0x78e0b68934812b 0x864041864f0c0e 0x25400c80930b72 0x41404481b30c72) (w 0x20c030864f0d52 0x232421d840e80c3 0x19441aa85a8812b 0x6ce055845a820b))) (q (q (w 0x82616e834b0681 0x86613383d70a2d 0x8ae007809b10e1 0x93e13682ad1071) (w 0xab6383816d0e45 0x1fb2165c16d07c9 0x5b426e42cd9002 0xc06264860c85e7)) (q (w 0xcfe32489030c19 0xd3e03481c70f39 0x9121b7c069120d 0x15141ef424582da) (w 0x15d408085688723 0x10be2888356878b 0x112e34f81010c39 0x2e222fc16d02b1))))) (q (q (q (q (w 0xb2425e449d8e9e 0x12d6325856d0d6e 0x14da25bc0690939 0x132606f86b509be) (w 0x127225bc101096d 0x442269c069039e 0x1bfc3c04111823e 0x223401d8704823f)) (q (w 0x137e362891089bb 0x131208ec25d0239 0x1d5418444c58202 0x19cc265861a8a07) (w 0x184c48186728a0f 0xc7c19184e88a17 0xc8e1688044863f 0x2e2286c78f0b45))) (q (q (w 0x74089412d825a 0x2dc0258033028e 0x67405c8043008a 0x7c08687b4803b) (w 0x56c0ac804b006a 0x1bec23b80b9016e 0xd42364033833a 0x56c0ac804b003e)) (q (w 0x1b0c36e80b9016e 0x51e08a82f68227 0x1b4412580330491 0x1b4423b87a08067) (w 0x13543e187ea85ef 0x75c24986c30dae 0x4a43b7871888db 0x144e1e7829311be)))) (q (q (q (w 0x56405b8201087d 0x14ec23b86fb0226 0x199428983e70a8a 0x21a2089c2b50bc6) (w 0x85c1d4443f858a 0x1b443d482490e12 0x5b41c2851b0a2a 0x89c48843a9858a)) (q (w 0x145e36682468a27 0x2e228fc16f02b1 0x7940db453788da 0x14fe28180ba8a7b) (w 0x150e2ce80cb0af5 0x13e2180c4c70601 0x22427a44c79032 0x178415c45478526))) (q (q (w 0x12543a987390612 0x152641f80770926 0x152e14980890ab5 0x190c31685410b5d) (w 0x18a421e86668ab3 0xc6c03583048ac7 0x16060bb83e68af7 0x1c1a2c1c6d5016d)) (q (w 0x24c2259c16d0966 0x174c28580b70116 0x119c2c6c6130ca6 0x11d405e85ad0446) (w 0x7140df84bb0b22 0xab40ad8783038e 0x174c337864102da 0x7162fc86130202)))))) (q (q (q (q (q (w 0x227c33d835506dd 0x164447d850b02be 0x19b406180c90b5a 0x184c01081c5019e) (w 0xa1c01440218bf2 0xb4419184bd022e 0x5bc0ad84bb0906 0x3ac0df82ac8187)) (q (w 0x19043c181730446 0x1b7426a85d30cde 0x30c496816f02b6 0x1634045847b08d6) (w 0x2dc02586530ba6 0x4040ad84bb08ea 0x142c034807311f6 0x17e4010857102de))) (q (q (w 0xb4449340738c26 0x19041568783003a 0x23ec03985ad017e 0x194c2e9866f0a16) (w 0x56c25d84750906 0x404010857102de 0x7633985f90c26 0x24b2010c0630329)) (q (w 0xeb40b784bd05a2 0x7b406486790ae2 0x1cc47d849c80e7 0x17e430986730202) (w 0x19ca039c01d037a 0xab42fc86130202 0x740de80730c82 0x11c41f3401d8bf2)))) (q (q (q (w 0x23d2039c2d1109e 0x157412340c3879e 0x1f5419d840681d7 0x5ce14c88dc822f) (w 0x182a00ec01d0ce9 0xc6c39241c5887a 0x18e40e486248647 0xc2417782e4880f)) (q (w 0xd744614471860e 0x1ccc424868488eb 0xd2c48884db08ea 0x1c640fd87b688f7) (w 0x142e0b6874a83f7 0x7ec05b81f909bd 0x1e7c2b044df82da 0xd140d983690682))) (q (q (w 0xb404341b386d2 0x117411b864c805b 0xda430283bb0a16 0x6ce0d986a70c6e) (w 0x1d1c13983d708b9 0x1f6a11bc63106d2 0x104414982d703c2 0xbe420c82fd0f8a)) (q (w 0x18d431883690e8e 0x10f41b4823708b6 0xeec1a242378366 0x115a17ec0ab06d2) (w 0xbf4055807905f2 0x201217cc23706d2 0x8dc17c82730156 0x10f431883690e8e))))) (w 0x15c04342378366 0x21540f782ed00ba 0xc613482670062 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696149510),(5,125355869667463),(8,11544100976),(10,4464621029226292314160),(12,1116972981198831736),(14,1491030),(16,133055068422323),(17,1094477526137757831),(22,65289410679054060817121415),(23,75263602025642968384438417),(24,616567287988871729611703394457),(25,130869909619371662828232738),(30,106115153797167),(38,46),(41,12886425686),(45,103366643605651),(48,136351723864161),(57,7464798320403150999799123879002129),(60,139102315061402),(65,1581239),(66,1121529912039489715),(71,83570400698457),(72,163425615864559321056148537350),(74,138550948061255),(78,1504264404861640721),(79,1090000867028189339),(88,216198623187386390),(97,1139544859096866925),(107,7453178213453494149142),(110,247607957310063223079140941863),(111,23757471843),(112,7158165463545855164550),(113,873792345753075846),(114,873796743799586950),(115,124804368777350),(117,1012731670813146649329471389730),(118,873791246241448070),(119,873793445264703622),(123,125355869692072),(130,9298023790046486437952),(131,10847144912192706764806),(133,11275657350),(136,1139547611231297705),(137,6774924037094167430458802979602479),(139,76473561196214090435281051),(140,22951780374),(142,16376553667),(143,9335174031210213376168),(146,136905573990569),(147,6789194545579405934697),(149,1950120765420929071),(150,26391433527318),(151,1342104577746755594),(153,837753101964025945),(155,102266125508746),(161,1441218405574606903),(162,139104932790485),(163,297137347494716231541116469282),(165,233653133828176),(171,116010960470195),(184,123616834470152191827386402),(185,120960037904541),(191,12886352016),(192,1612380482799722566),(194,1288135058758754368),(195,133056813564116),(196,1819518576525467666),(200,1094477526070386835),(201,133605830877331),(202,133053122240658),(203,16980418785),(205,1616854395612930118),(207,9335174032310665060572),(208,1292580925569687590),(210,9298023807094353002650),(217,1139543759115231346),(226,102266796138550),(230,157783073046566),(236,133053792387131),(237,2434136757675242939008448914014232),(238,1139514620849135674),(239,7158178974346951868550),(240,1117025763528753241),(241,508942496047685658),(244,9334921798841869369497),(251,16913416331),(253,292766414593712170),(257,98412129615927),(260,13556752467),(268,9335151504965538259138),(269,1441220604597854264),(270,7084252354570109820987),(276,1135030259722166361),(277,133054464483467),(279,34155991790804699544371238),(283,1139543760054993053),(286,94018646442031),(288,16912375920),(290,11806425149670160793647),(295,133056813564109),(298,138555109081203),(299,1139547057717338269),(303,307039356319737415769300418588),(318,391843407372607530),(319,12027736550504451858438),(324,136903225057464),(331,181424519471114),(334,139103322177744),(337,79171682705455),(340,508945244759498769),(342,508942495779250214),(343,13208413754460270772294),(357,13577312604388730609711),(358,76171514204266814345248968),(359,123157785501792),(361,8412728724089973784721),(363,133055940870240),(364,15034097808),(365,13577348635934797389872),(367,1117015864434294873),(368,1540294300318351379),(369,391843957598208026),(370,1522279351851835410),(374,133055135768722),(377,4169432579004432842799),(379,15975704609032015052847),(381,9187577550176569983128),(383,9298262516566905512115),(384,1116998272919207993),(393,37480722217142522764345388),(399,123314123386405014953541657),(401,66526292525081),(404,133053390389264),(406,1121523865061089449),(411,12483190886),(414,995407130697097386),(415,7084369414624242950166),(419,1292595222710714416),(422,123315045737123898500644930),(423,35737819283481),(427,193521630584920),(428,76473745632148872733720770),(429,12483190896),(433,1026942224498704541),(437,626472622208469602207538938050),(438,8412728729037172129949),(439,508960090381279257),(440,122105197422654854925770786),(442,13208332681419566800943),(443,9335169527061367455961),(446,1094477526137757864),(455,100616656593031),(456,1945617168410738705),(460,292766964282212369),(462,16711983320),(463,138554371571884),(466,1089973376754573480),(468,626471412470475264000929570863),(471,139104597057709),(472,13282196222757367775272),(473,2434166482744992868098160277864488),(475,15638003880),(478,1135044011536875687),(482,819734300173066256),(483,138550948593688),(485,1022428728394137754),(489,1661872246186188808),(490,8560262142083443261511),(494,9664208945),(495,1657386792259026961),(497,1950102622337900556),(502,1396217595149344806),(504,436896997980028953),(505,133053390618792),(515,9150449853946866901047),(519,102260420436026),(522,36574175471427284195876889),(525,136355885498580),(526,136354475147353),(527,136351925076083),(531,9664471121),(535,226506979418200),(543,62128917250118),(545,309521583996816496009782427728),(547,105563317608512),(549,100063074705447),(550,138553499009120),(552,6899884008967802060847),(559,1360149214235320362),(560,11807051200046479900719),(561,4464580488031405129753),(562,14499438098204019736582),(563,14315123789751604543522),(564,2312442300355490579888528234397714),(565,14942159955973048975366),(566,86749762600709384632279065),(567,15089887040847405711394),(568,103375628089502813068115986),(569,4169450593402942324784),(570,133056008265914),(571,3547439),(572,1094477526070378630),(573,599229779028360029217321615407),(575,3318025),(576,3481873),(577,3514641),(578,3547409),(579,14647165183078376472610),(580,3449113),(581,1292599620019126359),(582,3416349),(583,1292595222442278960),(587,1121515066820493479),(588,130307229155533),(589,14794739135668052885538),(590,30790016876566),(591,219910647988282),(592,107295856132375647535620130),(593,3187015),(594,4464634536726975152184),(595,3186983),(597,3186987),(598,3219755),(601,508942495779250218),(602,7084198299829709168678),(603,463901551636111385),(604,25841342136342),(606,4169432579003291918374),(607,11544100950),(608,139102516641946),(609,3210026235790281293849),(610,3800277004654618165270),(611,2744342),(612,4575306000567517151276),(613,47832514355250),(614,3547447),(615,14315123807345938333762),(616,138548666589208),(617,66524144779289),(622,1094478076094898315),(623,508942495980576794),(624,34458075653734221088358466),(625,14647165200672710262850),(626,3285347),(627,14942313105852063088706),(628,15052993570294320398402),(629,3318099),(630,3187019),(632,22416023622),(634,5369315354),(635,3514703),(637,3187027),(638,500916249596007452038377671161135122415682),(639,3318105),(640,463919145969926218),(641,1292580927314640918),(643,100062403690546),(645,62126769528879),(646,157787502682186),(647,1089951383434608754),(649,11806479219254303776797),(651,188570606731320),(652,12322934004627232448586),(654,80273610948720),(655,1360149213027319825),(656,1585335794821365789),(659,1134992875521056829),(660,3449191),(661,299616552525258930575983132742),(665,1139516821147631786),(666,3579082729848245289016),(667,76472675203001115532795926),(668,125356339462312),(670,1121496924475957398),(671,391858252255805462),(672,1441187618846343197),(673,1117016410699268112),(675,13624369232),(676,120952118100023),(677,13624369222),(678,19193847833),(679,183625354764368),(680,14161469587),(681,105565330604055),(683,138550948757672),(684,96722330575308749361905720),(685,4966629402),(687,133603213631627),(688,134706416476306),(689,16241942714),(691,1585333595798167632),(701,1540297598853333017),(704,13577312604387119996945),(705,35737886392346),(706,4464634540575601393744),(720,76471494575357098660921391),(721,183626025934922),(725,138550009200755),(735,106115422855322),(737,819735405792378934),(739,1139547061408456877),(743,62127373238289),(744,1139540462862344379),(746,138550009200764),(747,1008886590141939808),(748,1094477526137757862),(750,396364601467551769),(752,14764630091),(754,13577348635934461657136),(758,1139547611231617208),(760,1135044011537268920),(767,103366643826861),(768,102266796220470),(769,1441220604597764125),(799,3481903),(803,105564660367424),(813,4169401060404111048752),(814,911200341774156197037389709401),(838,11544100966),(859,105562780344367),(861,196819561537603),(862,196819561537571),(863,111228259602855062919766096),(864,3383655),(865,3383583),(867,1504264404861722711),(868,3837386676579334479910),(872,3547457),(873,2941215),(875,3449209),(876,103674724075314193145274424),(877,1445722008624889912),(878,3383599),(879,9150404810261393842233),(880,4464621029226963206169),(882,2891802),(883,2891798),(884,62128917250070),(885,14094540954),(886,2941281),(887,53332220182554),(888,1089974476467519658),(889,3481959),(890,436897547735482390),(891,15369650290),(892,3023183),(893,3547423),(894,3547162),(895,15235121320),(896,307042076661049923723839471650),(897,1008906378531954727),(898,1094478076094898346),(899,1441214007528063023),(901,4169401060404111015983),(902,1585329197751664657),(904,8965991420966902775942),(906,3023207),(907,544997684231807063),(908,26391433527322),(909,19193585689),(910,139104596893867),(912,995401079087431744),(914,48384350666777),(915,26391433494550),(916,1139547611231568050),(917,2629654),(918,35738154827798),(919,851266649557827642),(921,3514721),(922,123314123386407213708361757),(924,3481935),(925,3800421136335905357871),(926,3449143),(927,1612413468148555846),(928,436899746758737942),(929,1441187618644992029),(930,139100771664029),(931,1802435),(933,35738087718959),(934,1139547061408858300),(936,16980418780),(937,3449175),(939,396364600662245398),(940,3383639),(941,3088727),(945,1292563332980850710),(946,183625958744138),(947,1612345848116297815),(948,36573585126071831024336951),(949,1139536064882999490),(950,1117015865104736310),(952,9150593972441799458873),(953,16980418748),(954,12617998475),(955,869297544769192109),(956,133606032556210),(957,16309330098),(958,1139516821147631770),(959,194067023912998),(961,292766964349526054),(962,3383631),(965,2941271),(966,1139547611231748312),(967,2744607),(968,1094478076094898349),(969,1134992872366907451),(971,8929061886975671803965),(972,111063292403859),(973,13208413754460270542886),(974,35737886392342),(975,14765605011),(977,102265051201563),(978,16711983288),(980,3481969),(981,8929066404872709161106),(982,74960522106096258035064984),(983,1441187618644942865),(984,13557252179),(985,103366642786347),(987,292766964349526058),(988,13872496542762075086873),(989,13208332681418425950255),(990,31435871654542306642878486),(992,19193634875),(995,9335169527061367455956),(996,1139547611231699126),(997,120960373448851),(998,12885483584),(999,911220592314652408002562760752),(1000,9335142475223409205418),(1002,1139544860908855483),(1003,103916332474506),(1005,62128917250122),(1006,623997043402050974995499638963),(1007,139104597278893),(1008,9187505475537685807239),(1009,16242188493),(1010,1026940026146586778),(1011,9187505493132019597506),(1012,1026944424931295426),(1016,13208337187767973240879),(1018,73450582312183234219262006),(1019,1094477526070509718),(1020,1094477526070542490),(1021,869297544030929050),(1022,14765482123),(1023,120960843423946),(1025,873796744135131270),(1026,16980222106),(1027,1585320401323089945),(1029,396364601467551766),(1030,1139547611231781052),(1033,1094498968359362743),(1034,30790016974870),(1035,1441220604597829661),(1036,3547158),(1038,3579064714900986707990),(1039,8412728726838417309849),(1040,157234122432534),(1041,8966135548799832473746),(1042,130304007536784),(1043,1099011914909311159),(1044,105565599457344),(1045,2809878),(1046,1139516821147566234),(1047,1657386792527921249),(1048,396364600662482970),(1050,193522167455817),(1052,133055672647882),(1053,36271648796553706417479720),(1054,19194404886),(1055,19193847863),(1056,3514711),(1057,1540287703315832914),(1059,8929061901822569136274),(1060,193521630584924),(1063,1585329197751697425),(1064,157236001693722),(1065,183625354764362),(1066,9187505488733100589209),(1067,1139547611231781084),(1068,837748699420827695),(1069,184174707966032),(1070,76473745663678469782438082),(1071,53332488618058),(1072,15638003879),(1073,53332488568849),(1074,5369282586),(1075,15369437304),(1077,463924093839401040),(1078,544992186270933072),(1081,193528878342224),(1084,1396163716999209010),(1086,1121523865061171353),(1088,139102986395821),(1089,134706416558269),(1091,1013412180471005208),(1092,157233853972505),(1093,1121530462130856089),(1094,1094478076094898330),(1096,508942495779250198),(1099,16912957552),(1100,62127104802833),(1101,56630755123225),(1103,1139516821147680944),(1105,9335174003719671251113),(1106,9335151504963860447420),(1107,120960373448861),(1110,9150404799260976144438),(1112,136354475475033),(1117,136904567423128),(1118,100062068351030),(1120,16913416251),(1121,16913416378),(1124,138546787311687),(1125,1135043453861634153),(1126,1008885488952279121),(1127,1117025756146180201),(1130,138554908754131),(1131,1089950282312196177),(1132,1116992773347287094),(1133,13872496542763753201720),(1134,120959836577949),(1135,133056746307754),(1139,1139547609755197624),(1140,1540287703248683030),(1144,102266125484147),(1145,1139547611231748280),(1147,16241868902),(1148,133053390700598),(1149,12215058455),(1150,1139533865859350672),(1152,102264782405655),(1153,463901001410535446),(1154,1116992771199459367),(1155,62128917282838),(1156,1396163716999208998),(1158,5030592224786859881887208661590063),(1159,1139544308938367149),(1160,1441214007528095791),(1161,1441187618913443865),(1164,138554707279968),(1165,292764765258956817),(1167,76473745668175469655556248),(1172,16241868912),(1173,1657386792259166225),(1175,7516905543),(1176,14351864157160289263626),(1178,35738154827802),(1179,21542428701),(1180,9334921799391759401128),(1181,292766964819116057),(1182,16241868886),(1183,19193618461),(1184,1139547611231649980),(1189,1288077326143430681),(1191,102264246083600),(1193,133053390454808),(1198,626472924476808986261361860760),(1202,16913031354),(1205,1089950282312065105),(1206,138555109621880),(1210,16912375894)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575691,get4 s2575691 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575691 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15e48980690e55 0xcbc16b87db0c69 0x15c305832d0616 0x1f1c1da803112a6) (w 0x1d1c134843d0c62 0x11043978217046e 0xd14149807903ba 0x6cc21e83690156)) (q (w 0x61a02bc36908ba 0x15c11b836904d2 0x2124019851a80af 0x13e4089418782da) (w 0x1a4c33285e30066 0x6ce09487188227 0x776228823d0419 0x774044821703c5))) (q (q (w 0xdaa0eec16d08a2 0x20fa0f1c32b0662 0xe8a11bc0770a06 0xadc16082bd09c2) (w 0x1f7211ec7390de6 0x17c41db8269051a 0x241c28e42f9831a 0x19ac1a5835d0bae)) (q (w 0x19c28784390e8e 0x3960c580e5031a 0xbea17ec6b702b1 0xbd421a42ff85fe) (w 0x352195c8d505da 0x62c19588a7007a 0x39403d82ff031a 0xeec22b403d8362)))) (q (q (q (w 0xbfe1a183450ac2 0x8441b5c3c90691 0x239c17d845305da 0x113c04f42ff85fe) (w 0x67c22d409f85f6 0x81c105809f08ba 0x63401e809f85fe 0x39403d81b10316)) (q (w 0xf40c68918807b 0x1ec0d8818b013e 0xf602680e5031a 0x51413982890539) (w 0x1f8c3d2800d0fce 0xf40c687e2813f 0xd0c2a38340828b 0xe2c15d818b0656))) (q (q (w 0x17c417c83b5059a 0x5143f3818d013e 0x340d8803d0f4a 0x215403e403d81ca) (w 0x15d41138398813f 0x39632486a50b66 0xf2047c08f0d05 0x149c12441458eea)) (q (w 0x5b4328419f8c96 0xaac11542078d56 0x1c4418435013e 0x5143fe87a50026) (w 0x6c40c6818b007a 0x2e43c782b8807b 0x109c4668682813f 0x6c613d843e828b))))) (q (q (q (q (w 0x82e31d893f0b75 0x8ae319843b0d49 0x3da144c2c9056d 0x1b418342ab8236) (w 0x6e217cc317059b 0x1bfc3bc403d807a 0x6343fc814f0556 0x96c409411b8236)) (q (w 0x1c1402d80e301ce 0x6ec08d888c80b7 0x11e2071c18d036e 0x1902073c0090322) (w 0xb208dc58b0bba 0x1c1a016c1e710aa 0x106445241918db6 0xc541c041bb84d2))) (q (q (w 0xf601e81b48557 0xf217fc27b0a91 0x2da195c10903ca 0x16a1a3c177068e) (w 0xcc41c5405b89ba 0xf743c143318516 0x9c40dd43bb809a 0x86613782188377)) (q (w 0xc2127c2b1049d 0xccc0f1403181e6 0xb6130802c83c7 0x6ea137c2c9068d) (w 0x108403041bb84ca 0x866131821884cb 0xb2018c2610061 0x5ac49a402d80f6)))) (q (q (q (w 0x9c636c830484c7 0x45e1168117041d 0x1bfa158c3150949 0x2a403243478462) (w 0x104628680b88153 0x24e2213c07711d1 0x2340584451845a 0x114e13d809e8163)) (q (w 0x12962c481d70c71 0x182a023c0471045 0x55442b4407880e 0x89c31d41559282) (w 0x186a26ec7930b4e 0x7ac11d44e180ee 0x3d41f9450387e6 0x1d64217450d81e6))) (q (q (w 0xa641b28838885f 0x142c026450f84da 0xb1443588f68a4f 0x143c3f382d70a8f) (w 0x230c333893d0d4e 0x8ea287c30b0a1a 0x237c22e814f00ae 0x230c14c83d706ca)) (q (w 0x24f418585468a93 0x15243f382d70c6a 0x10f4314850d0106 0x103c40e45478a1e) (w 0x230a207c635058a 0xbd441c405780ae 0x237a17ac29b0682 0xa641eb845d0fae)))))) (q (q (q (q (q (w 0x254c036840e8a93 0xc2c2868855127a 0x10f42a388f90c52 0xbd42a4440f8a1e) (w 0x103c16b42f586ca 0x143446182f50fce 0xbd6287843d0c52 0xd94402803b0a91)) (q (w 0xa6446183d711be 0xf6428184348077 0x9cc1ac84190376 0x11d41c5828b06b3) (w 0xec17a850d1186 0x230a145c0570ac6 0xec17a850d06b2 0x254a1acc0570ac6))) (q (q (w 0x23e41bf81e7062e 0x8bc3c281010a22 0xd2c149893d0a32 0x1c743ef843511be) (w 0xb1446183d905ea 0x404117801c86ff 0x237c14983a511f2 0x23dc16b83ab1252)) (q (w 0x230c1f9804d07b2 0x254c1b788f8845f 0x24f442d854e874b 0x8bc0a7845d0696) (w 0xb14026837f085a 0xed447b83f307b2 0xeac14582d706b2 0x1892117c9291186)))) (q (q (q (w 0x1e5c23d428b8e16 0x10f414543598c9a 0xb5c1a5805706b2 0xe92145c8c306ba) (w 0x6f4145808310fa 0x8bc49482f5086e 0x230c1ae82d70696 0xf640a7845d009a)) (q (w 0xe2a0a7c8c307e6 0xacc16b82bb08ea 0xace13d82930a32 0x254c0f687070c99) (w 0x6a41ba806d07ea 0x1b442668529035a 0x24f415984f909e6 0x23e447b804d0202))) (q (q (w 0x53c46f892905ea 0x6f446183f307b2 0x7660ec862486b3 0xa2c22e82170489) (w 0x24f2122c1d91186 0x13543c288f70566 0xd64041804d048a 0x53c46f892905ea)) (q (w 0x6f446183f307b2 0x53e11782f5086e 0x230c22e828b0099 0x230c2d0804c848b) (w 0xca40bb84728517 0xb5c1c582d50576 0x24a422e83cf0516 0x6ec13981bd05ea))))) (q (q (q (q (w 0x230c02b80f10a06 0x76428685630076 0x91201dc14f03d6 0x24a417a8431089e) (w 0x140c0f581bd045e 0x230c02b814f01e2 0xbd411784370076 0x53e30086228077)) (q (w 0x14e02980830039 0x1dcc43381ed0475 0xda43b580f51176 0x104c08e842106ba) (w 0x1e2c18441bb8076 0x104c092811e83b3 0x916135803b045f 0x47c0f283b90f91))) (q (q (w 0xf64122833505f6 0x6ec135803b0826 0x91601d880d06ba 0x47c0f580af0475) (w 0x252c2d740af8076 0x1b0c39983810c5a 0xcbc18584d509b6 0x6c4324423b80a6)) (q (w 0x8ec12385590c96 0x14c197830b037a 0x162c29a85928477 0x2bc11c82350476) (w 0xd2c1858335065e 0x6f410b81bb04d6 0x1c2c02640af848a 0x8e62cc858b0b26)))) (q (q (q (w 0xe8c1f282bf0991 0x13413d816d05e6 0x1ccc40386830d02 0x136426d86c10f52) (w 0x11041f5824709aa 0x8ee01d878d0756 0x1c8432483170361 0xd2c11c823b0c96)) (q (w 0x4e40de82170882 0x104c092811f046a 0x14c1ae824504d6 0x6c601d80af0376) (w 0x1f3442486ed0745 0x1c8432487c9071a 0xeac220834b0c96 0x8f211cc03b0f1a))) (q (q (w 0x1a3c330869f125e 0xe041c1830d058a 0x8ec3b386808477 0x136426d86c10e66) (w 0xfac11c824709aa 0xd743c683ab0696 0xec3e4838d00a6 0x6f410b81b103ce)) (q (w 0x2bc092811f046a 0xec0dd826b0826 0xa342f640af848a 0xec0dd80af11e6) (w 0x2f4099859e815f 0xe0c4038381028a 0x1ac183413380a6 0x201c0d8c5110eb2))))))) (q (q (q (q (q (q (w 0x14c04a834b062e 0x11a0ddc0af078e 0xfac184847105ba 0x66c39f40478076) (w 0x11e27584e7008e 0x13ec238804f10a1 0x14bc0cd86fb099e 0x11c29180df0746)) (q (w 0xec1f5862f0c6a 0x66e184814f0502 0xe8c29786fb1041 0x16ec023852301be) (w 0x66c21d869b0d56 0xfac08c83070622 0x53c03682810076 0x404026404780a6))) (q (q (w 0x11c28286f3074e 0x11e057835f029e 0x7440ce80a70b51 0x9c24684890102) (w 0x2e401f84910926 0x11c4027804901a2 0x1494237847f09d6 0x37c07e81030a46)) (q (w 0x1af41d183a70726 0xf1c140803b07d6 0x15f2013c3090106 0x2064297403f929e) (w 0x8ac1d5882b004e 0x155c09c8053012a 0x11c035804d076a 0xf1c0dd844d06be)))) (q (q (q (w 0x25411583ab0696 0x15aa013c0af00a6 0xbf405b82890402 0x11dc37d84f7033e) (w 0x1adc297852d0da2 0xc1c1778326808f 0x21c033882b0612 0x64c291806509fe)) (q (w 0x11c1d1838d01be 0x10841bd835f0196 0xeac140826907d6 0x254115828f051a) (w 0x20c013807f00a6 0x11e01d80af009a 0x121401980450ad9 0x51435b83830a36))) (q (q (w 0x148c23f8029017a 0xe4c06f80fd0206 0x1aec35e83a3074e 0x20c03f828107d6) (w 0x14b439981328093 0x11c1bc844d0092 0x9a4133834b009a 0x14c04a822b0756)) (q (w 0x9e013803b015e 0x11a2023c7b10611 0x80402781990c5e 0x2ec0d7830901b6) (w 0x1bec266884102ba 0x14bc296810f08ee 0x4043de83a70d92 0x10ec317404980ee))))) (q (q (q (q (w 0x124026404f8d36 0x155c09c8027029e 0xed41158053012a 0x2bc01d83eb0756) (w 0x126162864a804f 0x14a032c09500a5 0xcd41c083c70362 0xd2c22684370616)) (q (w 0x206057802700ca 0x9c04087e7086d 0x9e130826704d6 0x212428d86fb0415) (w 0x1a741b1843b112e 0x9c1a5843b0cd6 0x14a040c0af089a 0x20c0a78087907e))) (q (q (w 0x1134424851b0df6 0x3460c3804c814f 0x171402780a70c4a 0x225c027c44d0c4e) (w 0x206057834b0102 0x4040d481fd02b9 0x1944041814f009a 0x1b4423b84cd0a82)) (q (w 0x6f421d88490a36 0x16ec22680810456 0x225c1a583630fd2 0x2bc21d869d12ca) (w 0x6f43e082468103 0x212428d86fb0da2 0x53c1b783c6814f 0x29c328808303da)))) (q (q (q (w 0xd2c226843b112e 0x2060578081004e 0x19441e384dd1275 0x22642be80cf0196) (w 0xd7c2dd8897011a 0x2bc04080650876 0x20c29386508103 0x2bc44b8081029e)) (q (w 0x79c48040818876 0xd2c02740a7829e 0x13e0578081112e 0x9c05c8087014d) (w 0x13c31889650fd2 0xa22043c0af0102 0x1894067856b00ca 0x1b0c39c84d5102e))) (q (q (w 0x18ec44b8087092a 0x9c0de835f0b4e 0x2bc4b2804f0fd2 0x18d2013c0810c62) (w 0x3d42ab404f858a 0x254181408181e6 0xb141c285110eb2 0x29e2178842810f)) (q (w 0xb740298087112d 0xc2c01382990682 0x259442a8333089a 0xc2c39240878102) (w 0x14c0438095078e 0xb6054802c810f 0x152a054c2c5112d 0x2be013834300ca)))))) (q (q (q (q (q (w 0x13cc3a9806b0611 0x19416e805309e2 0x602081c3c7015e 0x10dc0dc822b0756) (w 0x53a099c08703ce 0xc24033813300ee 0x13c427987530a52 0x2bc16e80650206)) (q (w 0x2a41f840af80a6 0x2a61e3844d00a6 0x40e2d3843b0b75 0xb4c44b8899007d) (w 0xd141a0808905ce 0x21c04080a90716 0x2bc01d802712ca 0x1dc29f40a980ca))) (q (q (w 0xb409cc14f0267 0x14c0408267005b 0x2243cf80650152 0xd0417382dd068a) (w 0x60601d8027015e 0xedc21b81e70271 0x14c09b80f10302 0x22403280a9010e)) (q (w 0x2bc1a082dd068a 0x21c21a4137804e 0x9c057834107f6 0x1dc18441398076) (w 0xb7403280531082 0x53c01380af0682 0x1320c0c0a903ce 0x53c0c0852d06ea)))) (q (q (q (w 0x2a4029813903ce 0x20ba09cc38d0456 0xeac22687f10e2a 0xe7c21b814f0932) (w 0x14c07881ef071e 0xf3c11580a9010e 0xb41394181912e 0x1340c0855707b6)) (q (w 0x20409b8139079a 0x194054896500a6 0xb741a280890f3e 0x9c057834105ce) (w 0x3bc2ab402d8076 0x1e7c4b2802d01da 0x6e2016c027015e 0x14fc0a7806703ce))) (q (q (w 0x2a4029810b0266 0xd0416e808900ca 0x9c1a2802d000e 0x6d40a74007815e) (w 0x49424b813307fe 0xb7400380f103de 0x14c1a283410112 0x2bc01d8027010e)) (q (w 0x46a003c0650152 0x22416e83050a2e 0xefc1a2834111f6 0x6f40f581e50f92) (w 0x21541858941042e 0x215c1eb812500a6 0x1d4401d8413023a 0x9ca016c007004e))))) (q (q (q (q (w 0x257414683bf0ffe 0x21543f3802d11e6 0x104c08e8751024a 0xec003885707ae) (w 0x5543a8811f004e 0x1e01d8027000e 0xc14181827b09c1 0xe14160834c804f)) (q (w 0xc54029402d8702 0x9ec03b87bc8077 0x21e0b7873a80cb 0x192c32485e50c9d) (w 0x2a6325856d0592 0xa241d5802507a9 0x120439c892b008a 0x960bb82c90f52))) (q (q (w 0x226a057c4130249 0x33447d40ed8636 0x42e497883081df 0x160208dc0cb0b31) (w 0x5b41f3411d8592 0x4de1ae88808267 0xa0c14283d307d1 0x213c05180428273)) (q (w 0x10e16884830e66 0x28e057839d023d 0x125208fc2e30c29 0x52e05c82c70296) (w 0x11a42558003025d 0x554051414f88ce 0x14e408888a28147 0xca088c413022e)))) (q (q (q (w 0x5ac01941558cca 0x1a9411385b28303 0x10ac09585548327 0xf7a095c1d70636) (w 0x118c343419b8df2 0xb920d4c6150b26 0x146028818909d6 0x1a820c4c0770ced)) (q (w 0x1cf40d781b18202 0x10c25d41b58926 0x10e0b7851f0e32 0x187c03481b51111) (w 0x40425e41b58106 0x235c35088cf02de 0x15e4041861f0d4e 0x213a0dcc6050192))) (q (q (w 0x404353816f0efe 0x8b435783550d42 0x1c9a0ddc0830c3e 0x20c30f81010312) (w 0x6ec126815f0d42 0x3242bc80cd0d0a 0x7b430280bf0b6e 0x6640a741898372)) (q (w 0x6bc0d6816502d2 0x1a4c2f187270972 0x6c405c84930e7a 0x7d4041861f00d2) (w 0x181435381890b36 0x1462068050829f 0x15e40b780690161 0x2c6041861f019e)))))))) (q (q (q (q (q (q (q (w 0x1ab419286e90d4d 0x20c30f8069000e 0x7844b5838482cb 0x1444003837b0192) (w 0x15c2db893f0d86 0x53c0b2859b0c6e 0x147c06e81b482cb 0x187c34986650162)) (q (w 0x18fc04685790106 0x31c2db893f092a 0x3342cd86a7019e 0x18dc30281650d0a) (w 0x153433b40b1829e 0x19dc035872681bb 0x135436180dc829f 0x166c30286a70e0e))) (q (q (w 0x53a06ec0b10c9a 0xf435380f902da 0x1ab40de8605000e 0x3740e3861f03ae) (w 0x376058864d0b36 0x1020a7c7e3103d 0x4bc074813f0052 0x1423284af08fa)) (q (w 0xeec00f804b0116 0x5b428f872d04c6 0x136436e8481003f 0x15e4289822709aa) (w 0xd7c14080cb0b6e 0x1a5433285e30fd2 0x1a9c06e807f0cce 0x1abc30280b10c9a)))) (q (q (q (w 0xa1c02240299182 0x136436e8481003e 0x144c11383e909aa 0xaec0aa85b70a8a) (w 0x32c1c585790182 0x178c35788c10052 0x53c03f86930cca 0x5b434a866701ba)) (q (w 0x1814058864d0d4e 0xe2c15d8112803f 0x5b400f844106ba 0x2c432686050d4e) (w 0x1a5433380dd029e 0xd2c1aa8112803f 0x19942f182c5030e 0x5b400f86850d26))) (q (q (w 0xa630280b10c9a 0xa42db80bd01b9 0x9ec18a83068053 0xa601486a68083) (w 0xd0c149834b10bd 0x21cc1a040458692 0x13d436182930a22 0x1160228089016e)) (q (w 0xc4c12f81410085 0x4e41788449054e 0xb44386884f0266 0x146c2a286a702d6) (w 0xa42bc85e30302 0x2c4326801f0d0a 0x7e33286930c0a 0x45414184230765))))) (q (q (q (q (w 0x10e15287008053 0x6da058c31b0599 0x414b40bd83ce 0x128c276827f056a) (w 0xd4c27e84cf056e 0xe141c18835063a 0x136c3c287a90e66 0x37616284d509b2)) (q (w 0x7a089c19b0511 0x144403941158f92 0xffc3ea40738a76 0xc2c37741338676) (w 0x20c09887d08273 0x53420987ac827f 0x55611680830e3a 0x17444a088250f59))) (q (q (w 0x596078822d0106 0x33409f80cf06ba 0x10a437e855482d3 0x17fa0c4c11f062a) (w 0x8b400e81890306 0x62604181bd02d2 0xd2c15884cb0c29 0x1df40a881830ba2)) (q (w 0x740c48089105a 0x54604181bd02d2 0x22408f86e50555 0x1c741a581830ff6) (w 0x54420587d5022e 0x20c0b4813f003a 0x24144844117837a 0x1dc05c84930e7a)))) (q (q (q (w 0x6f40f681170c42 0x45e041804d003a 0x116419e83fd0799 0x5340a9811f8ba2) (w 0x8b408b8777113e 0x2b40694117827e 0x5a444f817902ca 0x4fc08b81550ff6)) (q (w 0x7cc20983ae815b 0x4fc08b80ad01e2 0x1dcc08840ad8106 0x23f2069c0ad045a) (w 0x1144451817b06ba 0xf0c41c4111815a 0x1bc43ea84190ba2 0x44411680d30106))) (q (q (w 0x15cc043868281a7 0x5142fd86810c2a 0x4b43d988148223 0x4040e78596822f) (w 0x45e3938117120a 0x934080873d07d9 0x2e40af82a30926 0x30a08bc083022e)) (q (w 0x1ea421283e50816 0x5bc24984950dae 0x187430d80b9075a 0x45c45686210ad2) (w 0x8b400e804d11f6 0x30e067808301a6 0x1a0434183ad0351 0x205209fc6870e06)))))) (q (q (q (q (q (w 0x45c0bd824d037a 0x45c374861c822f 0x1144458822d0306 0x23ec061813f015a) (w 0x20c00e80d3009a 0x536374892e822f 0x45c10780890eae 0x4fc458822d11f6)) (q (w 0x7406980c3009a 0x1b430e40c38106 0x4e4148406d8b32 0x444201841704e6) (w 0xee41eb814505b2 0x47c0448773003a 0x4cc0be81210246 0x227c04186f1041a))) (q (q (w 0x2b40f480cd0192 0x2192069c0c3045a 0x3340698275028a 0x6cc06180c90112) (w 0x7a444f815f009a 0x34e04480c3015a 0x1dc168834b0e81 0x198c32c856f0682)) (q (w 0x34c12d82590c22 0x334041801d0112 0x1ca069c0c30192 0x15a2039c51f0dba) (w 0x1cc30a411784fa 0x45c09680770c3a 0x4a40af804d0106 0x33406480d3105a)))) (q (q (q (w 0x2b406181e9113e 0x56a039c083003a 0x1cf407d8909021e 0x2b624a863f0926) (w 0x7a061c35d0685 0xfac3a640d38812 0x45e1ae874681f7 0xb741c683f901a5)) (q (w 0x9ec0ec87f0823f 0x48e394801e8243 0x18ca043c2c9010d 0x7a099c635055e) (w 0xfac20d4139880a 0x54e388801e82a3 0x6520aac401003d 0x104c00f416587d6))) (q (q (w 0x5e61f582ec82d3 0x7a0bdc2eb003d 0x63c00f417d831a 0x6361f585608313) (w 0x7a0c7c813003d 0xfac41c41958fee 0x66e1be801e8333 0xdda0d4c3eb0fc5)) (q (w 0xfac42341ad87d6 0x6ce1f587aa8363 0x220a0dac7f5003d 0xfac2e341b987d6) (w 0x8e011801e8377 0x7a0ecc827003d 0x176400f41e18e0a 0x7b6406801e83d3))))) (q (q (q (q (w 0x7a0f7c85d003d 0xfac46f41f38f22 0x8362f6801e8417 0x1bc2115c3eb0779) (w 0xfac461422d87d6 0x7de1f581f6846b 0x93a11cc479003d 0x243c00f423b87d6)) (q (w 0x216042801e847b 0x2352122c7f9003d 0xfac23a424d87d6 0x97e446801e849f) (w 0x7a018c3eb0061 0x16c00f40e381c6 0x78e1f581e280b7 0x7a073c0e7003d))) (q (q (w 0xfac3e842618ef6 0x8be117801e84cf 0x15a057c0af003d 0xfac0a7405787d6) (w 0x28e051801e829f 0x8200fc55f003d 0x1d8c05d402187d6 0x9a621c86228177)) (q (w 0x712135c7ff0331 0xd5c30e427580e6 0x5b4026427d8616 0x183430e82c50f9e) (w 0x10f43d4860b00e6 0x9f428d85150da2 0x34430e427d8696 0x183430785c10c2e)))) (q (q (q (w 0x662068c27d04ea 0x666136829906ca 0x184430c814f11f5 0xd0a0a7c0d10c2a) (w 0x11b413882dd107a 0x714039860d0602 0x161c310835d003a 0x18640d6823b103e)) (q (w 0x18541ae830b0c22 0x1f9a0a7c14f01a2 0x34430a814f0332 0x34613486110c32) (w 0x53e30683010435 0x71605c80c111f5 0x1b0c26a80c1029d 0x31c3058007038a))) (q (q (w 0x161c47d8536829f 0x31c30686210182 0x1c0a7862306e6 0x23ec263414f803a) (w 0x53c46e8293056a 0x3142b4861d0592 0xe24012414f8182 0x53c24a836d070e)) (q (w 0x183430e88fb0172 0x3142b480c70182 0x15a2012c6110c32 0x27438188d90196) (w 0x1ce43cd8041060e 0x125431087530a52 0x9ec05c80070926 0x15a20a7c01d0c36))))))) (q (q (q (q (q (q (w 0x9406585a50552 0x10fc003876c838b 0x53c47d81c50c2a 0x186c30e85ef04f6) (w 0xcc20a7c60b003a 0x87432841c586ba 0x65c2d5421b89ba 0x5060a0812e843b)) (q (w 0x3cc0de87a50dbd 0x80c130423b81ea 0x65c07a80f30b56 0x12fc32381a30476) (w 0x762101c0f301ea 0x3d41d0839b043a 0x80e101861901e6 0x3cc10181970aad))) (q (q (w 0x5b439d420381ea 0x186402682c50d1a 0x16ac04081d9097e 0x3cc32383a10736) (w 0x1a44101867f01ea 0x85c1a5865a8103 0x3cc32387730ea2 0x5b4101867f01ea)) (q (w 0x3d40798647009a 0x1bda040c0810d22 0x1144478826102ae 0x3cc07a80810106) (w 0x14ac222844282af 0xb7c346827b058a 0xb740428699097e 0x20c2d582610dee)))) (q (q (q (w 0x55c2ea837b0102 0x55e34880f501e6 0x1a4434683ad0241 0x21425f869900ee) (w 0x16ac09c86f705ba 0x18641d0839b032e 0x20c0ab867f009a 0x20607a80f30102)) (q (w 0x1ac2042c75b0855 0x137431240f38452 0x20413940f58436 0x4e604087e68243) (w 0x2152005c0810015 0x20429c41578102 0x76604087e4832f 0x7ba101c0810fc1))) (q (q (w 0x20407b41ef8102 0x78e04081e281ef 0x21e2040c081045d 0x1dc08c421b8ee2) (w 0xae427987530ca6 0xa7208cc25104a6 0x19c04f421d8576 0x198204fc25304a2)) (q (w 0xae427c82f702da 0x18f412982510bea 0x27c08c860f0106 0x29c1f78584813f) (w 0x2a053c2c5075a 0x2ac0f041198656 0x8a606285768157 0x1a0c036808f01ad))))) (q (q (q (q (w 0xd74155868280db 0x24dc2a0408f8696 0x20c32581b7037a 0x26431a805f00b2) (w 0xbfa02cc0930b6a 0x1c3548675011e 0x2dc3618511112e 0x187434f80990112)) (q (w 0x1e444b405980b2 0x208202fc17b00b2 0x1a0c02f85b50916 0x5ec02c83430696) (w 0x19d403b86a90c6a 0x17c061889680bf 0x1c30e817b00b2 0xd74030868280bf))) (q (q (w 0xd0c00488970246 0x5ec02f818900b2 0x54c1e580d280bf 0xd2402f80170012) (w 0x17e007805902f6 0x55c017406186b6 0x130c3b485990d52 0x8b413382170022)) (q (w 0x1162017c2410c3a 0x60c01782050786 0x1a0c1a583490dd6 0x15dc120864b0186) (w 0x30c039868310c6 0xd2c14986750482 0x1843e5818b0692 0x2402a880300c6)))) (q (q (q (w 0x17c02c800f002e 0xd241e48214801f 0x1872017c00f00b2 0x1b202ac76904ca) (w 0x15435480310a7a 0x1561bd82170672 0x1861a283c308ad 0x3c02f800900aa)) (q (w 0xba4090867500ba 0x15602c8805002e 0x18202ec35d00c1 0x17434180550696) (w 0x85410781310022 0xbc039864b001e 0x3e02f824100b2 0x844031805906d5))) (q (q (w 0xbe02c820f00b2 0x17c00781b90685 0x1a7a02ac059005e 0xc42cc806b08a6) (w 0x6641a281210526 0x6e40a880110cea 0x5c120800f0462 0xba4017805f00b2)) (q (w 0x3e02f835b00aa 0x11aa002c09f0009 0x27c2714011813e 0xc604f84ce805f) (w 0x24c202ac09f09d1 0x27c39a4059813e 0x17e04f809080bb 0xc7a019c09f0065)))))) (q (q (q (q (q (w 0x27c0c34061813e 0xb604f802c80c7 0x602014c09f0051 0x27c06e406d813e) (w 0x24e05582448123 0xa204fc00f0a39 0xc5c44d4029872a 0x185442785688157)) (q (w 0x77435540dd8c3a 0x18ec041865102fa 0x6da0a8c1f5009a 0x16e0be802300b6) (w 0x54e33d80770295 0x153c27c806d0099 0x19ec16385eb0d36 0x54c31180830ca2))) (q (q (w 0x5ee0b6803282a7 0x51a022c2c50089 0x92c1ab819d0506 0x51e26a85110492) (w 0xa5a0c0c1650425 0x47a002c00509de 0x4041ba81af0306 0x61e1b485ae823f)) (q (w 0x5720c4c0ab0c35 0x53a0ccc0db01b2 0xf5c0f7414f80ee 0x20fa0cec33502ae) (w 0xc7402a41a18342 0xb140a383e880ab 0xe541cb83e4828f 0xaf41a88382836f)))) (q (q (q (w 0xb6030802c83df 0x1860f781d108de 0x136c04887330acd 0x1643734091858a) (w 0x296052808b1092 0x1d0437a832100b9 0xa54190805480bb 0x17402c84f50dde)) (q (w 0x5d40b88467014a 0x50c1258223043e 0x5b408d83dc80ab 0x3e40d84059809a) (w 0x2403d816d097a 0x16241d68265009a 0x18d431982c5082a 0x182c20380548013))) (q (q (w 0x15c2d380910012 0x18bc20f8441058a 0xb3c21e86350b8a 0x1560a9857c8013) (w 0x10a004c0090469 0x90c16d83e90292 0x10e1d681d303aa 0x10f425281910099)) (q (w 0x102c19b835b075a 0x17611a824f08b6 0x9bc2a280a107c5 0x15ac164817707be) (w 0x11741e7805d0196 0x15c2d3824f042e 0xd6c1d6843d046a 0x19742154057866e))))) (q (q (q (q (w 0x136436b87a911b6 0x1761d6824709ae 0x1642b5806d0721 0x12940eb80cb009a) (w 0xd6c1d6805700ba 0x93c11a862f0b8a 0x2420f843d066e 0xd740c340099052)) (q (w 0x214c01984f880af 0x1714317804d02da 0x28618a843e80bb 0xd741a2829300b9) (w 0x9ec31a80a10c5a 0x14c319863b0112 0x149c354405d8c72 0x1e8c38b85b4814b))) (q (q (w 0x1f6c280869e8237 0x1e41a282dd0526 0xec029811b06d2 0x1a7a03cc08d0112) (w 0x1ac02c411b8a4e 0x142c3a584530d06 0x14c149811b009a 0x29403c8057068a)) (q (w 0x1aaa03cc08d0112 0x17403c80a58a4e 0x1e603b805280bb 0x1a042cb80cb0ae9) (w 0x37c272849e8237 0x2dc24985290266 0x18e4319805304f6 0x7ec0fc82488267)))) (q (q (q (w 0x1aa426f804c8293 0xc0c02c841c82a7 0xa4c1a082dd0af6 0x524047892f0eca) (w 0x14c0a9804d0a16 0x125439c84930ea6 0x2dc361851109aa 0x176004805d0266)) (q (w 0xec15582091085 0x174052863a8077 0x1aa4022868680bb 0x1041ab869e814b) (w 0xa4c01d4041862a 0x1d4c39c85110572 0xee24984950d86 0x18e422680a10c69))) (q (q (w 0x2862208053012a 0x124c1498753008d 0x25431980b908a6 0x11e220808900a6) (w 0xae414f80370009 0x32c01f40058a9e 0x13400284f900da 0x11c025890100ea)) (q (w 0x110402980950142 0xde31985c50c5e 0x18e4226803b016d 0xee02980950c66) (w 0x13ec14b800308e1 0x153c14f803109da 0x1ce424987530ab6 0xc3c018c0b5092a))))))))) (q (q (q (q (q (q (q (q (w 0x18cc31787570632 0x15aa01fc441012a 0x30406580f504c6 0xfc4808441009a) (w 0x18e401b80530076 0x26004805d0882 0x2201bc0750009 0x14a004c05d0876)) (q (w 0x1924327804910da 0x162a01dc0090c86 0x2342d480c10646 0x1ac18d8756807f) (w 0x22642b680cb0b16 0x189402987cd007e 0x24325803b0c9e 0x11dc0cc80328013))) (q (q (w 0xadc13c802e8077 0x125414b873909de 0x28a017c0b90822 0x7f40e6403f8616) (w 0x102023c0bb0166 0x1b0c35187530a22 0x14c41f84c50926 0x80403c81ff000e)) (q (w 0x12426286808093 0x1260ff820100f2 0x1d4c02380411209 0x2d436185110926) (w 0x106003804d00a6 0x1e40208703008d 0x10602680830092 0x14c3b6814f0dd1)))) (q (q (q (w 0x1c02086150c3a 0x32442c40418106 0xeb4316804f097a 0x40400386390c6a) (w 0x1a42c48633009a 0x11e02080830c16 0xbc41508039005d 0x241c37484b90822)) (q (w 0x18b43178047009e 0x182c02681010c6a 0xbe02086330106 0x10604180790c15) (w 0x1c9c269888710b1 0x18e4020804d0202 0x20c319860b000e 0x3340174041805e))) (q (q (w 0xbc04180ee808f 0x13e063802e8093 0x1e8c081805705fd 0x13c017837b011a) (w 0x15ec2f085ce809f 0x1a7c35185970aea 0x1d4c1ae80cf05fe 0xf1a02bc0b50926)) (q (w 0x15c4b680950162 0x2d42498753008e 0x1240038053009e 0x15a2023c02f0082) (w 0x9ec44c8049819e 0x942d28053011a 0x20c023861b0c3a 0x56a017c041005e))))) (q (q (q (q (w 0x15942d9816f0202 0xf4441d40418b6a 0x2c418d8084808f 0xbc004404f84f6) (w 0xaec35f4007800e 0x1a0c48686808013 0xb60f7802c805f 0x1a92029c2650bad)) (q (w 0x7d4003405580aa 0x176039800680af 0x1a039c257000d 0x4d400340758262) (w 0x21604d800680f3 0x1a046c099000d 0x8440034095812e 0x2661098006812f))) (q (q (w 0x1a04dc20f000d 0x85400340a18466 0x2c602b812e8147 0x1a059c17d000d) (w 0x81400340b58316 0x3be1188006818f 0x1a07ac18f000d 0x1ff40034103832a)) (q (w 0x4c602b849e825f 0x1a099c19b000d 0x220400341358b7e 0x53e3e580068293) (w 0x1a0a9c82d000d 0x227c0034171836a 0x5de0dd800682eb 0x1a0bec745000d)))) (q (q (q (w 0x7a4003418783c2 0x63e3cc80068317 0x1a0c8c1f3000d 0x15c02f41958a66) (w 0x66e19e800680bf 0x1a0d8c239000d 0x237400341a5834a 0x6ee1168006836b)) (q (w 0x1a0e6c25f000d 0xf400341d1868e 0x38e0718006807b 0x11a20d9c1b3000d) (w 0x77400341d580ae 0x4de09b800683af 0x1a00fc01f000d 0x8c00341dd847a))) (q (q (w 0x15e02b81408047 0x1a0a0c173000d 0x464003417383be 0x24e04980068233) (w 0x1a073c0e7000d 0x16c003415182a2 0x1e0c0800680b7 0x1db418a84270d45)) (q (w 0x1a22013c01d004e 0x14c00c405580aa 0x169430186228033 0x15b2029c60d004a) (w 0xf20c0c649013a 0x50c35441df8456 0x18520a1c61d0c96 0x7240d041e18436)))))) (q (q (q (q (q (w 0x13541f4819e83d3 0x67e24a86c30f52 0x3ee07d83c3031d 0x188c35280870af9) (w 0x21e4ba84390482 0x22c447d80d7027d 0x21c06480cf003a 0x4fe02e804d0792)) (q (w 0xd241a2824d05f5 0x21c06480cf0792 0x13403a80f703d6 0x13a043c13f00ba) (w 0x188c35288cb039e 0x95421c824109a2 0x13e0a9801d0192 0x232c464816f0225))) (q (q (w 0x13c21c82410afa 0x21c0a9804d003a 0x4941da81d8809f 0x7ac0a781b90866) (w 0x6cc05181970042 0x21c02781350376 0x1d4c01381e0809f 0x612013c01d0e7a)) (q (w 0x9c26b84931222 0xf241a482dd003a 0x8da013c04d042e 0x75c043c60d0f9a) (w 0x31c01383f7003a 0xf241a24027809a 0x572013c02706ba 0x112c0a184d50dba)))) (q (q (q (w 0x4a40268217004e 0x26c07d8164804f 0x72013c04f004e 0x7240324087810e) (w 0x188c35286511196 0x9544ba84390482 0x9c027804d0137 0x31e03b801c804f)) (q (w 0x183408080f78972 0x29207dc04d0c92 0x72404c80210186 0x13544888707042e) (w 0x10a052c45f0dba 0xcc25987b70a8a 0x170430b861b0c42 0x3ec0b68441014a))) (q (q (w 0x10e013804d009e 0x1b7410b84d50285 0x112c007815d000e 0x9c026804f0086) (w 0x1834032801c800f 0x13d2021c3ad009a 0x28a01cc039006a 0x32c32180450042)) (q (w 0xeb425a80430602 0x1924327860d0202 0x86013804d009e 0x12c408d80570239) (w 0x1ea434580110122 0x3fc037803500be 0x1e742c184d90202 0x11040e48707055a))))) (q (q (q (q (w 0x1340b6834f01b6 0x1e0c10b81ba8087 0x1340b68043120a 0x10e0108007004e) (w 0xaec45e829d0c29 0xcc1d6854507d2 0x185c30d80d10c42 0x5b400380db0086)) (q (w 0x6ca003c04d0042 0x26c0138007001e 0x3da003c04d009e 0xfdc04340218252) (w 0x2e4249873d035e 0x192430681010aa6 0x1c9a013c04f009a 0x1340b6804d018e))) (q (q (w 0x12cc0d3812c8087 0x714381405f82da 0x13040a384370242 0x1e7410b813d037a) (w 0x20fc03b86c30e5a 0x15140ab805f003a 0x1a2c1a7803b0b2e 0x108402180d90202)) (q (w 0x9c0b68805000e 0x87430a4007809a 0x13e400e86c70a9e 0x185c30d80d10066) (w 0x9c0b680070b82 0x8430e4007809a 0x6cc003804d0896 0x240a003c007001e)))) (q (q (q (w 0x188c10386a500ee 0x13400389750872 0x47c1844007809e 0xfdc4648308801f) (w 0x124c39e8753035e 0x188c03b810110a2 0x13421c89750d4a 0x652010c0070112)) (q (w 0x5940eb402782ca 0x13434f86490087 0x1c010805d011a 0x2ec1fa8374809f) (w 0x1dc026804f0202 0x22442884930a52 0x9a027c01d000e 0x1b843104027811a))) (q (q (w 0x6f410185870c2a 0x15a40ba80c9019e 0x1d40ac851f02be 0x125431f80270252) (w 0x170c0268089016e 0x1872013c085011a 0x9c306804d0086 0x13c30d861d011a)) (q (w 0x82a003c0070042 0x2c2010c29b00f2 0x129c25581070002 0x4340e9813d08ce) (w 0x1c9c3ce872d025a 0x41c07480b08003 0xd400884a90962 0x5b425982ad0b06))))))) (q (q (q (q (q (q (w 0xd2c0da85a4804f 0x168c42483550526 0x5f201ac51b09f2 0x115404b404380e6) (w 0x1e409780850042 0xf41da88608043 0x222a027c1e5065a 0x15440c6858b0616)) (q (w 0x1f3402280ab087e 0x192432586430c82 0x66c105405f8106 0x1d407783d90292) (w 0x5cc0eb804c80cb 0x46404f80070232 0x1c010805f00ca 0xcc27c86c680bf))) (q (q (w 0x194410386890cf6 0x1a942f5869b0d56 0x20c026843900be 0xc54053405f800e) (w 0x192c32786430c82 0xbc34340658c92 0x5e41b083a8805f 0x22c40178045031a)) (q (w 0x2d40b98197071e 0x134010817703ae 0x1782017c08300ca 0x146c4298843011e) (w 0x1d0a037c4f90a12 0xdc4019407383a6 0x1c4045801100e6 0x1b4437d80b9016e)))) (q (q (q (w 0x16d404f801b00de 0x1aa433a841d0d3e 0x194017868f0bbe 0x20c02680430042) (w 0x1a22008c05f000e 0x25d435280f3014e 0x4421c824104aa 0x75c323401180be)) (q (w 0x4e404f8173009e 0x20c02681a90042 0x4400381370232 0xb840028582805f) (w 0x13e4284801b037a 0x75c019817303be 0x1a6c32882071192 0x25d40fb86a50bd6))) (q (q (w 0x13404184390482 0xe2a002c007005e 0x153c14982bb04d6 0x241c5402f90a6) (w 0x15342c581e30196 0x13e43c286fb0a76 0x19243278641005e 0x261ae80070106)) (q (w 0xf3c15d81ad0715 0xec2a282cb07d2 0x19e4339866f075a 0x5fc093403382da) (w 0x6f4065802b1256 0x1ac01385970236 0xec000854500e2 0xdec2ed868b0d46))))) (q (q (q (q (w 0x600d804d02da 0x1e1401d853b036d 0xcc000802f09f2 0x75c0b981970212) (w 0xd7409b80830346 0x14004804d02da 0x600880070042 0x1bec01d854d00b1)) (q (w 0x19d434f802f09f2 0xd74000868f0c96 0x4402680070106 0x15f406584d08003) (w 0x232c46481130256 0x9544ba8651040e 0x402684390482 0x1c0418011000a))) (q (q (w 0x59c03080ea8003 0x1444002c02d02c2 0x9ec01b400789aa 0x3140c940098096) (w 0x6e0f3803c8023 0x1902010c27b001d 0x55404c40278302 0x11641df83c10692)) (q (w 0x28406a402b82d2 0xae000802b005f 0x141c30a80ab0b0d 0x5a448f81bd102a) (w 0x48c0c1801d11f6 0x202a017c02f0002 0xac044833b007e 0x7447d802f05ba)))) (q (q (q (w 0x6c2015c001022a 0x774073811900fa 0x2bc0f8402f8002 0xbc0154033841a) (w 0xac10c81388057 0x40b4802f0066 0x183425b86488057 0x112c0f4402f8b16)) (q (w 0xbc44886a90c3a 0x13400e88fb0602 0x22407140338056 0x405c80b700ce) (w 0x193c1918640806f 0x1a7a01dc58b0f9a 0x1aa42cc867501da 0x13400080b303ae))) (q (q (w 0xae01580330076 0x144409d846f0059 0x404361833f0972 0x1c6c0e581c100d2) (w 0x162c3288649005e 0x172432286430c1a 0x1a2c00286a4805b 0x127438181010b2e)) (q (w 0x1b0c28884d50f3a 0x1431140338172 0xcc30b86150b0e 0x18fc26a85110332) (w 0x1e7405c84950d86 0x842cb4005809a 0x1d4c39e804d038e 0x6242c340338a52)))))) (q (q (q (q (q (w 0x124c019803b8c2a 0x7447d80050172 0x16015804d005a 0x12bc0ea80030161) (w 0x4ec39e8487035e 0x40419f84930972 0x72c47d81c10e36 0x18342c58649005e)) (q (w 0x13400085c90c8a 0x9440b85a48007 0x441e2402d8c46 0x91c016849d0202) (w 0x2e448d86c309aa 0xc015804d11f6 0xcc2c84011800a 0x5b430e402d838e))) (q (q (w 0x1b0c26a802d00a6 0x23ec02680b90926 0x1400180110056 0x1622386428007) (w 0x16bc2bf85b1000d 0x92c10b81cd012a 0x1b0c26a8817048e 0xdc24a863f0332)) (q (w 0x24a003c04d0002 0x3e411f815d0252 0x4cc0c5805b01e2 0x1a008c04d0002) (w 0x125431f8011037a 0x140008151006e 0xc2002c02b0006 0xb0c17781a50112)))) (q (q (q (w 0x153c184889b018a 0x19043e6802700d6 0x19242c586450166 0x1d4c00080050c96) (w 0xdc24a87390926 0x1182003c02b0006 0x6f438387af0452 0x1b0c31f84d50022)) (q (w 0x1c0268037092a 0xe00180050056 0x53417c400580ba 0x15342498753062e) (w 0x1c0108680800f 0x124c39e87530a52 0x20c00e804d0a9a 0xd2c17f40078006))) (q (q (w 0x16642cb8593120e 0xc041801d000e 0x20c47d801d0076 0x11c1f340078006) (w 0xa8c164828907d2 0x13418880cf0aea 0x12b429840118d3e 0xf9c01c83b100ae)) (q (w 0xa8c164851f07d2 0x1c9413b80cf0aea 0x1084352869f0022 0x125439c863f0f52) (w 0x132008c04d0a9a 0x14a400880218042 0x124c056873d0ea6 0x82008c04d0a9a))))) (q (q (q (q (w 0x165c39e87530a52 0x1405c80110926 0x20c47d801d000e 0x27402440118006) (w 0x187405c84950e72 0x7400380110c36 0x1e001808311f6 0x1ee42bd80510355)) (q (w 0x1a94351831b039e 0x463a9873d0dae 0xc441f0829f0051 0x1fc42a78727093a) (w 0x4408084531136 0x124c24a85290e72 0x14000804d0172 0x20c47d8007003a))) (q (q (w 0x108c3f840058006 0x684284852f060e 0x165c080827b1032 0x7402680050b3a) (w 0x1c001808311f6 0x186c46c889a800b 0x7400380050b0e 0x7b2001c0030106)) (q (w 0x2bc04081d107b2 0x408a819d0002 0x5b439340058006 0x1e32187030d06) (w 0x1eea008c105120d 0x24bc34f883f0da6 0x5b4162819e8043 0x6f421b83ab0172)))) (q (q (q (w 0x46008816d0f3a 0x1c9c06f81bf0941 0x1a3c01080278342 0x4432585df0896) (w 0x460268001000e 0x35c04486e90215 0x4418581570532 0xc0268077000e)) (q (w 0x18a008c005003a 0x1854311861d06aa 0x170430b860d0b4a 0x46002804d0022) (w 0xa604382dd0089 0xeac05c82c5091d 0x5b43ce81bd086e 0x134003804d0052))) (q (q (w 0x9a015c01d00ee 0x112c347802100ee 0x134000864b0bbe 0x9e1b381408043) (w 0x55c00e802b0041 0x460018011004e 0x188c30e817b0069 0x170430b860d0c2a)) (q (w 0x46002804d0022 0x7c073807b01c1 0xc05980bd03ce 0x1cf400740278002) (w 0x206424985090a5e 0x13432487cd107e 0x9c008400f80ee 0x72448287268023)))))))) (q (q (q (q (q (w 0xa4013c16d0f3a 0x740268077000e 0x1e008801d0042 0x5b445e80150039) (w 0x1854310861d0c36 0x4402680070c1a 0x1e1400480b6800f 0xa628d85110df6)) (q (w 0x190c32581051091 0xae26a8511048e 0x85c01586c3006d 0x2c04a81dd0322) (w 0x1ec1c781bd01c6 0x7c07380190046 0xc0008011000e 0x88411281da800f))) (q (q (w 0x1c9c396879d01fa 0x2e001807f009a 0x3e00e800f0c19 0x32c02680c101c9) (w 0x1adc39340118006 0x1c00180cb009a 0x13403b80110202 0x241314011800e)) (q (w 0x89c005800989f2 0x15a42d2816b00da 0x185c31180250c36 0x13400780110b82) (w 0x1400180cb0842 0x126a002c01d000e 0x43c0b181310386 0x1dc08087270342)))) (q (q (q (w 0x183432786490ada 0x402685c90c8a 0x13401380208017 0xb2400a401180ee) (w 0x188430d85690c3a 0x7400580590022 0xc03f84410196 0x150a005c005000e)) (q (w 0x4040f4872702d6 0x1dc06080cb01ca 0x46026800300fe 0x15a403680090731) (w 0x186c2d282270196 0x170430b8623004a 0x74001804d0022 0x14003800b001e))) (q (q (w 0x19c39680a8800b 0x61c081801b042e 0xbf40ad812901f2 0xdc24a87a90c7e) (w 0x13435b80010006 0x1400380030196 0xa002c05d0003 0x102003c0010192)) (q (w 0x1b0c31f85110a42 0x372004c83f092a 0x16940a583550052 0x242e085690c36) (w 0x1540a2801d0222 0x40418003017e 0x3340268007000a 0x974000c0030002))))) (q (q (q (w 0x1600680008007 0x2003c25b0001 0x5c00040098026 0x3612c80008017) (w 0x400380450cb1 0x2c00280090a3a 0x195403b80ba8017 0x19ac21c80d30306)) (q (w 0x41a481170112 0x4040068003000e 0x19ac21c80f502e2 0xc005865f022e) (w 0x40038009000a 0x9a 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2085 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h15 h39 h55 h59 h61 h79 h80 h90 h95 h107 h109 h117 h119 h123 h125 h128
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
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
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u120 := (R u127 (R u119 (R u117 Z2834 117) 119) 127)
  have u115 := (R u127 (R u119 (R u117 Z2843 117) 119) 127)
  have u87 := (R u127 (R u119 (R u117 Z2847 117) 119) 127)
  have good : Claims4 f s2575691 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u61 Z1467 61),Z2958,(R (R Z4028 u87 87) u115 115)⟩,⟨(R Z586 u16 16),Z1799,Z3395,(R Z4135 u115 115)⟩,⟨Z935,(R u98 Z2163 98),Z3716,Z935⟩,⟨(R (R Z1233 u87 87) u120 120),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3920,(R (R Z1233 u87 87) u120 120)⟩⟩,⟨⟨(R u1 Z103 1),Z1513,Z3071,Z4048⟩,⟨Z679,(R u34 Z1910 34),Z3493,(R Z4155 u115 115)⟩,⟨(R u82 Z1008 82),Z2240,Z3771,(R u82 Z1008 82)⟩,⟨(R u18 Z1308 18),(R u98 (R u82 Z2587 82) 98),Z3942,(R u18 Z1308 18)⟩⟩,⟨⟨(R (R Z374 u7 7) u16 16),Z1606,Z3177,(R Z4068 u107 107)⟩,⟨(R u80 Z816 80),(R u39 Z2016 39),Z3560,(R u80 Z816 80)⟩,⟨(R u18 Z1083 18),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3830,(R u18 Z1083 18)⟩,⟨Z1397,(R u117 Z2733 117),Z3983,Z1397⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1730 98),Z3317,(R Z4095 u120 120)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2080,Z3632,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1184,(R u109 Z2361 109),Z3881,Z1184⟩,⟨Z1427,Z2878,(R Z4010 u120 120),Z1427⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1481,(R (R Z2964 u123 123) u125 125),(R Z4033 u87 87)⟩,⟨Z618,(R u98 Z1836 98),Z3434,Z4140⟩,⟨Z951,(R (R Z2196 u47 47) u59 59),Z3724,Z951⟩,⟨Z1260,(R u80 Z2476 80),Z3924,Z1260⟩⟩,⟨⟨(R Z165 u2 2),Z1528,(R (R Z3094 u59 59) u64 64),Z4052⟩,⟨(R u80 Z698 80),(R u34 Z1924 34),Z3505,(R Z4163 u120 120)⟩,⟨Z1023,Z2261,Z3787,Z1023⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R Z2620 u55 55) u59 59),Z3946,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z1630 u16 16) u31 31) u64 64),(R u61 Z3185 61),(R Z4073 u115 115)⟩,⟨(R u80 Z820 80),(R u39 Z2021 39),Z3577,(R u80 Z820 80)⟩,⟨(R u18 Z1094 18),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3848,(R u18 Z1094 18)⟩,⟨Z1401,(R u119 (R u117 Z2742 117) 119),Z3987,Z1401⟩⟩,⟨⟨(R u15 Z518 15),(R u98 Z1736 98),Z3324,Z4100⟩,⟨(R u18 Z890 18),(R u109 Z2097 109),Z3641,(R u18 Z890 18)⟩,⟨Z1189,(R u109 Z2365 109),Z3901,Z1189⟩,⟨Z1437,(R (R Z2884 u55 55) u64 64),Z4014,Z1437⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1497 u95 95) u125 125),Z2990,Z4037⟩,⟨(R Z643 u45 45),Z1850,Z3462,(R Z4146 u120 120)⟩,⟨(R u18 Z983 18),Z2227,Z3758,(R u18 Z983 18)⟩,⟨Z1280,(R Z2538 u115 115),(R Z3929 u107 107),Z1280⟩⟩,⟨⟨Z187,Z1535,(R (R Z3118 u123 123) u128 128),Z4058⟩,⟨(R (R (R u15 (R Z745 u7 7) 15) u16 16) u31 31),(R u98 Z1948 98),Z3524,Z4167⟩,⟨(R u117 Z1058 117),Z2267,Z3794,(R u117 Z1058 117)⟩,⟨Z1370,Z2671,Z3953,Z1370⟩⟩,⟨⟨(R u1 Z426 1),(R u34 (R u1 Z1663 1) 34),Z3221,Z4078⟩,⟨(R u80 (R Z824 u79 79) 80),Z2031,Z3591,(R u80 (R Z824 u79 79) 80)⟩,⟨(R u82 Z1109 82),Z2343,Z3861,(R u82 Z1109 82)⟩,⟨Z1406,Z2767,Z3992,Z1406⟩⟩,⟨⟨(R u15 Z525 15),(R u98 Z1742 98),Z3333,(R Z4117 u107 107)⟩,⟨(R u82 Z906 82),(R u34 Z2128 34),Z3680,(R u82 Z906 82)⟩,⟨Z1197,Z2370,(R Z3907 u107 107),Z1197⟩,⟨(R Z1441 u90 90),(R u61 Z2919 61),(R Z4018 u87 87),(R Z1441 u90 90)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1503,Z3003,Z4043⟩,⟨(R u109 Z663 109),(R u117 (R u109 Z1886 109) 117),Z3467,Z4150⟩,⟨(R u82 Z997 82),Z2231,Z3763,(R u82 Z997 82)⟩,⟨(R u18 Z1290 18),(R u34 (R u18 Z2561 18) 34),(R Z3936 u120 120),(R u18 Z1290 18)⟩⟩,⟨⟨(R u1 Z213 1),Z1546,(R u63 (R u61 Z3125 61) 63),Z4063⟩,⟨(R (R (R (R u15 (R Z749 u7 7) 15) u16 16) u31 31) u47 47),(R (R (R u39 (R Z1984 u7 7) 39) u47 47) u55 55),Z3540,(R (R (R (R u15 (R Z749 u7 7) 15) u16 16) u31 31) u47 47)⟩,⟨Z1076,(R u109 Z2307 109),Z3823,Z1076⟩,⟨(R (R Z1392 u95 95) u123 123),(R u119 (R u117 Z2727 117) 119),Z3959,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z443 65),(R u98 (R u65 Z1692 65) 98),(R (R Z3225 u125 125) u128 128),Z4086⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2061 u103 103) u120 120),Z3617,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R (R Z1153 u7 7) u31 31) u55 55),(R u109 Z2356 109),Z3868,(R (R (R Z1153 u7 7) u31 31) u55 55)⟩,⟨Z1414,(R u117 Z2788 117),Z4003,Z1414⟩⟩,⟨⟨Z541,(R u39 Z1752 39),Z3341,(R Z4122 u107 107)⟩,⟨Z917,(R u98 Z2151 98),Z3688,Z917⟩,⟨Z1222,Z2381,Z3915,Z1222⟩,⟨(R u61 Z1456 61),Z2932,(R (R Z4023 u87 87) u107 107),(R u61 Z1456 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z1468 u31 31),(R (R Z2959 u123 123) u125 125),(R (R Z4030 u87 87) u120 120)⟩,⟨(R u80 Z598 80),(R u34 Z1813 34),Z3397,(R Z4137 u120 120)⟩,⟨Z936,(R (R Z2191 u47 47) u59 59),Z3719,Z936⟩,⟨Z1235,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3921,Z1235⟩⟩,⟨⟨(R u65 Z128 65),Z1514,Z3091,Z4049⟩,⟨Z680,(R u34 Z1911 34),Z3495,(R Z4156 u115 115)⟩,⟨(R u82 Z1009 82),Z2241,Z3773,(R u82 Z1009 82)⟩,⟨Z1341,(R (R Z2615 u55 55) u59 59),(R Z3943 u87 87),Z1341⟩⟩,⟨⟨(R (R Z377 u7 7) u16 16),Z1617,(R u61 Z3182 61),Z4070⟩,⟨(R u80 Z817 80),(R u39 Z2017 39),Z3572,(R u80 Z817 80)⟩,⟨(R u18 Z1087 18),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3831,(R u18 Z1087 18)⟩,⟨Z1398,(R u117 Z2736 117),Z3984,Z1398⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1731 98),Z3318,(R Z4096 u120 120)⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z2085 u45 45),Z3635,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1185,(R u109 Z2362 109),Z3895,Z1185⟩,⟨Z1428,(R (R Z2880 u55 55) u64 64),Z4011,Z1428⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1490,Z2965,Z4034⟩,⟨(R u15 Z620 15),(R u98 Z1837 98),Z3445,(R Z4141 u115 115)⟩,⟨(R (R Z966 u87 87) u115 115),Z2223,Z3730,(R (R Z966 u87 87) u115 115)⟩,⟨Z1273,(R (R Z2482 u111 111) u128 128),Z3925,Z1273⟩⟩,⟨⟨Z175,Z1529,(R (R Z3096 u59 59) u64 64),(R Z4054 u107 107)⟩,⟨(R u80 Z700 80),(R u98 Z1936 98),Z3517,(R Z4164 u120 120)⟩,⟨Z1025,Z2262,Z3789,Z1025⟩,⟨(R (R Z1364 u31 31) u59 59),Z2647,Z3948,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z417 1),(R (R (R Z1631 u16 16) u31 31) u64 64),(R u61 Z3186 61),(R Z4075 u120 120)⟩,⟨(R u80 Z821 80),Z2025,Z3578,(R u80 Z821 80)⟩,⟨(R u18 Z1095 18),Z2329,Z3854,(R u18 Z1095 18)⟩,⟨Z1402,(R u117 Z2745 117),Z3988,Z1402⟩⟩,⟨⟨(R u15 Z519 15),(R u98 Z1737 98),Z3325,Z4102⟩,⟨(R u18 (R Z900 u2 2) 18),(R u109 Z2109 109),Z3642,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1190,Z2367,Z3902,Z1190⟩,⟨Z1438,Z2912,Z4015,Z1438⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z1498 u125 125),Z2992,(R Z4039 u107 107)⟩,⟨(R u109 Z651 109),Z1852,Z3463,Z4147⟩,⟨(R u18 Z984 18),Z2228,Z3760,(R u18 Z984 18)⟩,⟨(R Z1282 u90 90),(R u34 (R u18 Z2551 18) 34),Z3931,(R Z1282 u90 90)⟩⟩,⟨⟨(R u1 Z199 1),Z1536,(R (R Z3119 u123 123) u128 128),(R Z4059 u115 115)⟩,⟨(R (R (R u15 (R Z746 u7 7) 15) u16 16) u47 47),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3536,(R (R (R u15 (R Z746 u7 7) 15) u16 16) u47 47)⟩,⟨(R u117 Z1059 117),Z2268,Z3799,(R u117 Z1059 117)⟩,⟨(R Z1388 u95 95),Z2673,(R Z3955 u115 115),(R Z1388 u95 95)⟩⟩,⟨⟨Z429,(R u34 (R u1 Z1666 1) 34),Z3222,(R Z4081 u107 107)⟩,⟨(R u80 (R Z825 u79 79) 80),Z2052,Z3613,(R u80 (R Z825 u79 79) 80)⟩,⟨(R u82 Z1115 82),Z2344,Z3863,(R u82 Z1115 82)⟩,⟨Z1407,Z2768,(R Z3995 u107 107),Z1407⟩⟩,⟨⟨(R u15 Z529 15),(R u98 (R Z1745 u66 66) 98),Z3335,(R (R Z4118 u107 107) u115 115)⟩,⟨(R u82 Z909 82),(R u34 Z2134 34),Z3683,(R u82 Z909 82)⟩,⟨Z1199,Z2371,Z3909,Z1199⟩,⟨(R Z1444 u90 90),(R u61 Z2929 61),(R Z4019 u87 87),(R Z1444 u90 90)⟩⟩⟩,⟨⟨⟨Z88,Z1504,(R Z3015 u90 90),(R Z4044 u115 115)⟩,⟨(R u109 Z664 109),(R u117 (R u109 Z1898 109) 117),Z3488,Z4151⟩,⟨(R u82 Z998 82),Z2233,Z3764,(R u82 Z998 82)⟩,⟨(R u18 Z1297 18),(R u98 (R u82 Z2577 82) 98),Z3937,(R u18 Z1297 18)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1547 u90 90),(R u63 (R u61 Z3128 61) 63),Z4064⟩,⟨(R (R (R u15 (R Z750 u7 7) 15) u31 31) u47 47),Z2011,Z3542,(R (R (R u15 (R Z750 u7 7) 15) u31 31) u47 47)⟩,⟨(R u18 Z1077 18),(R u109 Z2309 109),Z3826,(R u18 Z1077 18)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u119 (R u117 Z2729 117) 119),Z3960,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z446 65),(R u98 (R u65 Z1694 65) 98),(R (R Z3226 u125 125) u128 128),Z4089⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2062 u103 103) u120 120),Z3618,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R (R Z1154 u7 7) u31 31) u55 55),(R u109 Z2357 109),Z3870,(R (R (R Z1154 u7 7) u31 31) u55 55)⟩,⟨Z1418,(R u117 Z2789 117),(R Z4005 u115 115),Z1418⟩⟩,⟨⟨Z546,(R u39 Z1763 39),Z3351,(R Z4123 u107 107)⟩,⟨Z922,(R u98 Z2154 98),Z3697,Z922⟩,⟨Z1225,Z2435,Z3916,Z1225⟩,⟨(R u61 Z1457 61),Z2946,(R Z4025 u87 87),(R u61 Z1457 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1478,(R (R Z2960 u123 123) u125 125),(R Z4031 u87 87)⟩,⟨(R u80 Z610 80),(R u34 Z1814 34),Z3399,Z4138⟩,⟨Z938,(R (R Z2193 u47 47) u59 59),Z3721,Z938⟩,⟨Z1236,(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z3922 u87 87),Z1236⟩⟩,⟨⟨Z141,Z1515,(R (R Z3092 u59 59) u64 64),Z4050⟩,⟨Z681,(R u34 Z1917 34),Z3496,(R Z4157 u115 115)⟩,⟨(R u82 Z1011 82),Z2242,Z3774,(R u82 Z1011 82)⟩,⟨Z1344,(R (R Z2616 u55 55) u59 59),Z3944,Z1344⟩⟩,⟨⟨(R (R Z378 u7 7) u16 16),(R (R Z1628 u31 31) u64 64),(R u61 Z3183 61),Z4071⟩,⟨(R u80 Z818 80),(R u39 Z2019 39),Z3574,(R u80 Z818 80)⟩,⟨(R u18 Z1089 18),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3832,(R u18 Z1089 18)⟩,⟨Z1399,(R u119 (R u117 Z2738 117) 119),Z3985,Z1399⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R u98 Z1732 98),Z3319,Z4097⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z2089 u45 45),Z3637,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1186,(R u109 Z2363 109),Z3896,Z1186⟩,⟨Z1429,(R (R Z2881 u55 55) u64 64),Z4012,Z1429⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1495 u95 95) u125 125),Z2977,Z4035⟩,⟨(R u15 Z621 15),(R u98 Z1839 98),Z3452,(R Z4142 u115 115)⟩,⟨(R u18 Z972 18),Z2224,Z3745,(R u18 Z972 18)⟩,⟨Z1274,Z2488,Z3926,Z1274⟩⟩,⟨⟨Z176,Z1530,Z3112,Z4056⟩,⟨(R u80 Z701 80),(R u98 Z1937 98),Z3519,Z4165⟩,⟨Z1037,Z2265,Z3791,Z1037⟩,⟨(R (R Z1366 u31 31) u59 59),Z2652,(R Z3950 u107 107),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1654 u95 95) u128 128),(R u61 Z3187 61),Z4076⟩,⟨(R u80 Z822 80),Z2028,Z3579,(R u80 Z822 80)⟩,⟨(R u82 Z1103 82),Z2341,Z3858,(R u82 Z1103 82)⟩,⟨Z1403,(R (R u117 Z2751 117) u125 125),Z3990,Z1403⟩⟩,⟨⟨Z522,(R u98 Z1739 98),Z3327,(R Z4115 u107 107)⟩,⟨(R u82 Z901 82),(R Z2114 u107 107),Z3661,(R u82 Z901 82)⟩,⟨Z1191,Z2368,Z3903,Z1191⟩,⟨Z1439,(R u61 Z2917 61),Z4016,Z1439⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1499 u95 95) u125 125),Z2994,Z4041⟩,⟨(R u109 Z653 109),(R u39 Z1856 39),Z3464,Z4148⟩,⟨(R u18 Z985 18),Z2229,Z3761,(R u18 Z985 18)⟩,⟨(R Z1285 u90 90),(R u34 (R u18 Z2557 18) 34),Z3933,(R Z1285 u90 90)⟩⟩,⟨⟨(R u1 Z211 1),Z1541,(R (R Z3120 u123 123) u128 128),(R Z4061 u120 120)⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R (R (R u39 (R Z1982 u7 7) 39) u47 47) u55 55),Z3538,(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨(R u117 Z1069 117),Z2269,Z3800,(R u117 Z1069 117)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2693,(R Z3957 u120 120),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z440 65),(R u34 (R u1 Z1668 1) 34),Z3223,(R Z4082 u107 107)⟩,⟨(R u80 (R Z826 u79 79) 80),Z2055,Z3614,(R u80 (R Z826 u79 79) 80)⟩,⟨(R u82 Z1120 82),Z2345,Z3864,(R u82 Z1120 82)⟩,⟨Z1412,(R Z2778 u53 53),(R Z3996 u107 107),Z1412⟩⟩,⟨⟨(R u15 Z530 15),Z1746,Z3337,(R (R Z4120 u107 107) u120 120)⟩,⟨(R u82 Z912 82),(R u98 Z2145 98),Z3684,(R u82 Z912 82)⟩,⟨Z1200,Z2374,(R Z3912 u115 115),Z1200⟩,⟨Z1447,(R u61 Z2930 61),(R Z4020 u87 87),Z1447⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z1510,(R Z3016 u90 90),(R Z4046 u120 120)⟩,⟨(R Z665 u79 79),Z1905,Z3489,Z4152⟩,⟨(R u82 Z1000 82),Z2235,Z3765,(R u82 Z1000 82)⟩,⟨(R u18 Z1299 18),(R u98 (R u82 Z2583 82) 98),Z3938,(R u18 Z1299 18)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1551 u90 90),(R u63 (R u61 Z3137 61) 63),Z4065⟩,⟨(R u80 Z814 80),(R u39 Z2013 39),Z3543,(R u80 Z814 80)⟩,⟨(R u18 Z1081 18),(R u109 Z2311 109),Z3828,(R u18 Z1081 18)⟩,⟨Z1394,(R u119 (R u117 Z2730 117) 119),(R Z3981 u87 87),Z1394⟩⟩,⟨⟨(R u65 Z447 65),(R u98 (R u65 Z1695 65) 98),(R (R Z3227 u125 125) u128 128),Z4090⟩,⟨(R u18 (R u1 Z838 1) 18),Z2064,Z3619,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),(R u109 Z2358 109),Z3872,(R (R (R Z1155 u7 7) u31 31) u55 55)⟩,⟨Z1425,(R Z2805 u120 120),(R Z4006 u115 115),Z1425⟩⟩,⟨⟨(R (R Z560 u79 79) u107 107),(R u39 Z1765 39),Z3352,Z4133⟩,⟨Z924,(R u98 Z2157 98),Z3703,Z924⟩,⟨(R (R Z1231 u87 87) u120 120),Z2446,Z3917,(R (R Z1231 u87 87) u120 120)⟩,⟨(R u61 Z1465 61),Z2947,(R Z4026 u87 87),(R u61 Z1465 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1479,(R (R Z2961 u123 123) u125 125),(R Z4032 u87 87)⟩,⟨Z615,(R u34 Z1815 34),Z3403,Z4139⟩,⟨Z941,(R (R Z2195 u47 47) u59 59),Z3722,Z941⟩,⟨Z1247,(R u80 Z2474 80),Z3923,Z1247⟩⟩,⟨⟨(R Z164 u2 2),Z1516,(R (R Z3093 u59 59) u64 64),Z4051⟩,⟨(R Z694 u16 16),(R u34 Z1922 34),Z3498,(R Z4162 u120 120)⟩,⟨Z1021,Z2249,Z3784,Z1021⟩,⟨Z1349,(R (R Z2619 u55 55) u59 59),Z3945,Z1349⟩⟩,⟨⟨Z406,(R (R (R Z1629 u16 16) u31 31) u64 64),(R u61 Z3184 61),Z4072⟩,⟨(R u80 Z819 80),(R u39 Z2020 39),Z3575,(R u80 Z819 80)⟩,⟨(R u18 Z1093 18),(R (R u109 Z2327 109) u125 125),Z3847,(R u18 Z1093 18)⟩,⟨Z1400,(R u119 (R u117 Z2739 117) 119),Z3986,Z1400⟩⟩,⟨⟨Z512,(R u98 Z1735 98),Z3321,Z4098⟩,⟨(R u82 (R u65 Z866 65) 82),(R u109 Z2096 109),Z3639,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1187,(R u109 Z2364 109),(R Z3900 u87 87),Z1187⟩,⟨Z1430,(R (R Z2883 u55 55) u64 64),Z4013,Z1430⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1496 u95 95) u125 125),Z2978,Z4036⟩,⟨(R u15 Z632 15),(R u98 Z1841 98),Z3460,(R Z4145 u120 120)⟩,⟨(R u18 Z981 18),Z2226,Z3756,(R u18 Z981 18)⟩,⟨Z1277,(R Z2513 u53 53),Z3927,Z1277⟩⟩,⟨⟨Z184,Z1534,Z3117,Z4057⟩,⟨(R u80 Z713 80),(R u98 Z1943 98),Z3521,Z4166⟩,⟨(R Z1048 u53 53),Z2266,Z3792,(R Z1048 u53 53)⟩,⟨(R (R Z1367 u31 31) u59 59),Z2654,Z3952,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z424 1),Z1659,Z3220,Z4077⟩,⟨(R u80 Z823 80),Z2030,Z3582,(R u80 Z823 80)⟩,⟨(R u82 Z1107 82),Z2342,Z3860,(R u82 Z1107 82)⟩,⟨Z1404,Z2753,Z3991,Z1404⟩⟩,⟨⟨(R u15 Z524 15),(R u98 Z1740 98),Z3328,(R Z4116 u107 107)⟩,⟨(R u82 Z902 82),(R u34 Z2119 34),Z3665,(R u82 Z902 82)⟩,⟨Z1192,Z2369,Z3905,Z1192⟩,⟨Z1440,(R u61 Z2918 61),(R Z4017 u87 87),Z1440⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1500,Z2997,Z4042⟩,⟨(R u109 Z654 109),(R (R Z1877 u45 45) u53 53),Z3465,Z4149⟩,⟨(R u18 Z986 18),Z2230,Z3762,(R u18 Z986 18)⟩,⟨(R Z1286 u90 90),(R u34 (R u18 Z2560 18) 34),(R Z3934 u115 115),(R Z1286 u90 90)⟩⟩,⟨⟨(R u1 Z212 1),Z1542,(R (R Z3122 u123 123) u128 128),Z4062⟩,⟨(R (R (R (R u15 (R Z748 u7 7) 15) u16 16) u31 31) u47 47),(R (R (R u39 (R Z1983 u7 7) 39) u47 47) u55 55),Z3539,(R (R (R (R u15 (R Z748 u7 7) 15) u16 16) u31 31) u47 47)⟩,⟨(R Z1070 u87 87),(R Z2271 u107 107),Z3813,(R Z1070 u87 87)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2696 u115 115) u120 120),Z3958,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z441 65),(R u34 (R u1 Z1669 1) 34),(R (R Z3224 u125 125) u128 128),Z4085⟩,⟨Z830,(R (R Z2060 u103 103) u120 120),Z3616,Z830⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2354 u45 45),Z3866,(R (R Z1151 u31 31) u55 55)⟩,⟨Z1413,(R u117 Z2787 117),Z4000,Z1413⟩⟩,⟨⟨(R u15 Z531 15),(R u39 Z1751 39),Z3339,(R Z4121 u107 107)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),(R u98 Z2148 98),Z3686,(R (R u82 (R Z916 u66 66) 82) u90 90)⟩,⟨Z1202,Z2375,(R Z3914 u120 120),Z1202⟩,⟨(R u61 Z1454 61),(R u61 Z2931 61),(R Z4021 u87 87),(R u61 Z1454 61)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1512,(R Z3017 u90 90),Z4047⟩,⟨Z671,(R u34 Z1906 34),Z3491,(R (R Z4154 u115 115) u120 120)⟩,⟨(R u82 Z1007 82),Z2236,Z3769,(R u82 Z1007 82)⟩,⟨(R u18 Z1306 18),(R u98 (R u82 Z2586 82) 98),Z3939,(R u18 Z1306 18)⟩⟩,⟨⟨Z353,(R Z1552 u90 90),(R u61 (R (R Z3149 u45 45) u53 53) 61),Z4066⟩,⟨(R u80 Z815 80),(R u39 Z2014 39),Z3559,(R u80 Z815 80)⟩,⟨(R u18 Z1082 18),(R u109 Z2320 109),Z3829,(R u18 Z1082 18)⟩,⟨Z1395,(R u117 Z2732 117),(R Z3982 u87 87),Z1395⟩⟩,⟨⟨(R u65 Z449 65),(R u34 (R Z1729 u2 2) 34),(R Z3228 u125 125),(R Z4092 u115 115)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2067,Z3620,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1182,(R u109 Z2359 109),Z3875,Z1182⟩,⟨Z1426,Z2875,(R Z4009 u120 120),Z1426⟩⟩,⟨⟨Z565,Z1770,Z3357,Z4134⟩,⟨Z934,(R u98 Z2160 98),Z3704,Z934⟩,⟨(R (R Z1232 u87 87) u120 120),(R (R Z2456 u47 47) u64 64),Z3918,(R (R Z1232 u87 87) u120 120)⟩,⟨(R u61 Z1466 61),Z2948,(R Z4027 u87 87),(R u61 Z1466 61)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
