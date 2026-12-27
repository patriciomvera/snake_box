import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2501412 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 11678277678) (lf 548875) (lf 548875)) (lf 100617059377319) (lf 13758980235) (lf 139104933028021)) (node (node (lf 25840603766799) (lf 136353267253326) (lf 25840603766799) (lf 25840603766799)) (lf 25841409253391) (lf 14430134419) (lf 3440927)) (node (lf 47832447000599) (lf 101717107957927) (lf 9150593986187843240136) (lf 3277139)) (node (lf 17044242358287) (lf 139100906021021) (lf 860233) (lf 3473791))) (node (node (node (lf 11208302727) (lf 15704809578) (lf 11208302727) (lf 11208302727)) (lf 12416589993) (lf 15906513101) (lf 136905641238713)) (node (node (lf 113811198697611) (lf 16644874360) (lf 113811198697611) (lf 113811198697611)) (lf 401453) (lf 48934106587207) (lf 3359023)) (node (lf 963853893275631750) (lf 8120639541) (lf 53332555702301) (lf 3514795)) (node (lf 2214846481) (lf 811075) (lf 15906726091) (lf 136349106503696))) (node (node (node (lf 110511187435657) (lf 102266795671606) (lf 110511187435657) (lf 110511187435657)) (lf 90068884532266470469812234) (lf 14027448463) (lf 16980541628)) (node (lf 7674638256168252850312) (lf 92484965266054652776169490) (lf 118211594469526) (lf 3391803)) (node (lf 7969822190145161560200) (lf 32439015923739) (lf 12986944728738600517712) (lf 3441009)) (node (lf 123705863905425) (lf 5839052807) (lf 1135037413930598604) (lf 136349643374616))) (node (node (node (lf 11476885643) (lf 128655343566906) (lf 11476885643) (lf 11476885643)) (lf 4094042157) (lf 123709085573325) (lf 3514795)) (node (lf 12013756563) (lf 12148170901) (lf 123709622509781) (lf 3293509)) (node (lf 837755303000948874) (lf 4094124077) (lf 860261) (lf 3408249)) (node (lf 1417385) (lf 14564270279) (lf 7852417075) (lf 138548935098396)))) (node (node (node (node (lf 1335431) (lf 12483584058) (lf 1335431) (lf 1335431)) (lf 819750800968704162) (lf 1053955576194228362) (lf 1117027413064843444)) (node (node (lf 43432789794827) (lf 15369683030) (lf 43432789794827) (lf 43432789794827)) (lf 1360112928808026126) (lf 7852433491) (lf 3178789)) (node (lf 30238650327047) (lf 101167352135846) (lf 9150593986187843141784) (lf 3424599)) (node (lf 10551960966121102983190) (lf 1135011022027194524) (lf 8121032777) (lf 85771570872336))) (node (node (node (lf 13355835527) (lf 16912769148) (lf 13355835527) (lf 13355835527)) (lf 15637881001) (lf 1695823) (lf 136905573990584)) (node (node (lf 44533509529617) (lf 138554169589866) (lf 44533509529617) (lf 44533509529617)) (lf 97318524493969) (lf 47834326425623) (lf 3506479)) (node (lf 1253401) (lf 94300641405253634983526424) (lf 6510338135) (lf 3424615)) (node (lf 2214830105) (lf 1876169) (lf 8389501035) (lf 10200834072))) (node (node (node (lf 1812045835) (lf 123157516910646) (lf 1812045835) (lf 1812045835)) (lf 102816082649227) (lf 1712209) (lf 3129438)) (node (lf 3422740499) (lf 819754100241744018) (lf 53332287348809) (lf 3277117)) (node (lf 32437673631771) (lf 1414162721943142426) (lf 12986944727638820388896) (lf 3359091)) (node (lf 319523) (lf 118210990497927) (lf 1695919) (lf 10940022812))) (node (node (node (lf 1155085) (lf 14362001475) (lf 1155085) (lf 1155085)) (lf 12684992683) (lf 123709085573265) (lf 3244303)) (node (lf 46731190542357) (lf 16443187381) (lf 136904298930391) (lf 3342663)) (node (lf 85837127663781805736280076) (lf 68723570860077) (lf 1908965) (lf 3539321)) (node (lf 1876141) (lf 15638077641) (lf 203416228479026) (lf 12214255646)))) (node (node (node (node (lf 89070240874630) (lf 14362001443) (lf 89070240874630) (lf 89070240874630)) (lf 3825541159) (lf 7315497035) (lf 66528306077753)) (node (node (lf 43433863536647) (lf 15033213024) (lf 43433863536647) (lf 43433863536647)) (lf 1450033) (lf 6241820693) (lf 3309861)) (node (lf 84023517546404981246148614) (lf 100617260679318) (lf 14094516378) (lf 3244381)) (node (lf 1318945) (lf 3825606689) (lf 1925227) (lf 100065222246416))) (node (node (node (lf 7305658333200028598407) (lf 113261375242286) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 58827026571307) (lf 43435743043599) (lf 68727329366109)) (node (lf 114908697059469) (lf 3691421747) (lf 12617996332616565440534) (lf 3391797)) (node (lf 101715631349911) (lf 136901614297257) (lf 6376054815) (lf 3441003)) (node (lf 6509830173) (lf 125358554317000) (lf 8389501005) (lf 102264782405656))) (node (node (node (lf 2885902347) (lf 136351656640566) (lf 2885902347) (lf 2885902347)) (lf 8633913991695816810658) (lf 5436465225) (lf 3227907)) (node (lf 5570453523) (lf 4094074931) (lf 66526426882073) (lf 3440961)) (node (lf 10404224881745549475850) (lf 102816351084699) (lf 15101198496) (lf 3506547)) (node (lf 1368227) (lf 5436416071) (lf 7315529777) (lf 10469531676))) (node (node (node (lf 95118293049483) (lf 15704342595) (lf 95118293049483) (lf 95118293049483)) (lf 11879686285) (lf 941365585509941392) (lf 3490067)) (node (lf 117108525703317) (lf 31339772796967) (lf 136903762043033) (lf 3244363)) (node (lf 6936696433977169445004) (lf 4094009373) (lf 7047241767) (lf 3391869)) (node (lf 30239724216359) (lf 8560262142083443769480) (lf 8121131061) (lf 14362001438)))) (node (node (node (node (lf 4764852231) (lf 1876003) (lf 4764852231) (lf 4764852231)) (lf 11879653543) (lf 6241755149) (lf 1693419988130267192)) (node (node (lf 113809185431691) (lf 138553498501216) (lf 113809185431691) (lf 113809185431691)) (lf 3288719401) (lf 16443449557) (lf 3162411)) (node (lf 118207768879239) (lf 3825655833) (lf 14094516378) (lf 3375457)) (node (lf 53328528793629) (lf 175925618933792) (lf 1630362445917470794) (lf 117657408552976))) (node (node (node (lf 110510650499207) (lf 15369355310) (lf 110510650499207) (lf 110510650499207)) (lf 58827026554891) (lf 12322848423038629232654) (lf 1711436585662906428)) (node (lf 6493974569610265067656) (lf 32439284424723) (lf 118761685926086) (lf 3473719)) (node (lf 7969714099905612644488) (lf 1531963) (lf 53332555800657) (lf 3342701)) (node (lf 6509830161) (lf 5839069255) (lf 139104127639757) (lf 123155503644696))) (node (node (node (lf 10403029131) (lf 117660227125306) (lf 10403029131) (lf 10403029131)) (lf 3288703019) (lf 6510223437) (lf 3350935)) (node (lf 14161191059) (lf 7852236853) (lf 66526963769417) (lf 3547567)) (node (lf 10537361547) (lf 103366643761306) (lf 876643) (lf 3309941)) (node (lf 10773348927599370633250) (lf 7047094345) (lf 202317387923504) (lf 10469810204))) (node (node (node (lf 918828892453707914) (lf 123159127523406) (lf 918828892453707914) (lf 918828892453707914)) (lf 1433647) (lf 5839151123) (lf 3277083)) (node (lf 17044108140563) (lf 1396146674501828646) (lf 136904298930377) (lf 3490127)) (node (lf 846763051944411276) (lf 103916399665309) (lf 196819561267238) (lf 3359103)) (node (lf 3691372583) (lf 12175202411205714526218) (lf 68727597867061) (lf 15704342558))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12214255651) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 96218610196615) (lf 15772278987) (lf 136905641074869)) (node (node (lf 43432789811215) (lf 138552290541646) (lf 43432789811215) (lf 43432789811215)) (lf 1360113478899417126) (lf 117661972979858) (lf 3473695)) (node (lf 30238650327059) (lf 101717107957911) (lf 8265118743802991411352) (lf 3293523)) (node (lf 52228882915351) (lf 139100905971869) (lf 860201) (lf 3506559))) (node (node (node (lf 13355786375) (lf 16643981347) (lf 13355786375) (lf 13355786375)) (lf 11879653513) (lf 14027432077) (lf 136905641107641)) (node (node (lf 113811198697607) (lf 16912449637) (lf 113811198697607) (lf 113811198697607)) (lf 401449) (lf 52232775721031) (lf 3408175)) (node (lf 963870386017198226) (lf 3825541145) (lf 68725987057693) (lf 3539297)) (node (lf 53328528793617) (lf 11953940565911115726914) (lf 130307900137643) (lf 138548129792016))) (node (node (node (lf 900812294652502150) (lf 12214362166) (lf 900812294652502150) (lf 900812294652502150)) (lf 102816082665643) (lf 13893198023) (lf 16980476092)) (node (lf 7674638256168252833928) (lf 102816619602099) (lf 1777753) (lf 3440955)) (node (lf 1269787) (lf 1414163272303001642) (lf 12986944728738600517664) (lf 3457393)) (node (lf 88521156264080) (lf 98530627489893313900199942) (lf 1067481769849749676) (lf 138548666662936))) (node (node (node (lf 13624369291) (lf 136351925076026) (lf 13624369291) (lf 13624369291)) (lf 7315267629) (lf 114912858316945) (lf 3547567)) (node (lf 14161240211) (lf 16443154611) (lf 136903762043093) (lf 3342661)) (node (lf 1286173) (lf 4094124061) (lf 893029) (lf 3424633)) (node (lf 1482921) (lf 15638012103) (lf 203417436569682) (lf 286750)))) (node (node (node (node (lf 1204363) (lf 1335363) (lf 1204363) (lf 1204363)) (lf 783718705347707014) (lf 1679437) (lf 1135041811574325428)) (node (node (lf 43433863536651) (lf 128657222615126) (lf 43433863536651) (lf 43433863536651)) (lf 11879702699) (lf 6241853525) (lf 3195173)) (node (lf 47830836371463) (lf 101167352135830) (lf 9150593986187708924056) (lf 3490135)) (node (lf 10551960966121102983182) (lf 4094107697) (lf 8121032745) (lf 9663922192))) (node (node (node (lf 11208417415) (lf 100067235512366) (lf 11208417415) (lf 11208417415)) (lf 8560118009301034123400) (lf 44535523139655) (lf 1121530463204868280)) (node (node (lf 82209907429036952849072140) (lf 138555109113976) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 97318457409704) (lf 12617996333166656897094) (lf 3522863)) (node (lf 48932092846089) (lf 101717107974297) (lf 6510338127) (lf 3457383)) (node (lf 53328528777241) (lf 1745101) (lf 7315742797) (lf 10939990040))) (node (node (node (lf 1812062219) (lf 12214640694) (lf 1812062219) (lf 1812062219)) (lf 129205167055019) (lf 53331750412365) (lf 3162371)) (node (lf 5570224147) (lf 837768498751226002) (lf 66526963769431) (lf 3350935)) (node (lf 32437673615379) (lf 103916399648939) (lf 15101264080) (lf 3391859)) (node (lf 352291) (lf 118211393151111) (lf 15705161902) (lf 95667980976156))) (node (node (node (lf 86321394720907) (lf 15033172035) (lf 86321394720907) (lf 86321394720907)) (lf 11611234445) (lf 123709085556881) (lf 3457297)) (node (lf 10182981059645284720658) (lf 16443220149) (lf 123709622509721) (lf 3424585)) (node (lf 88521223397517) (lf 68723570860061) (lf 1941733) (lf 3187075)) (node (lf 1876149) (lf 14027399305) (lf 2007157) (lf 12482723870)))) (node (node (node (node (lf 1105927) (lf 14362632278) (lf 1105927) (lf 1105927)) (lf 3825606697) (lf 6241787981) (lf 66528305946681)) (node (node (lf 43433863667727) (lf 15369764960) (lf 43433863667727) (lf 43433863667727)) (lf 3288719405) (lf 14564368595) (lf 3326245)) (node (lf 100615582834835) (lf 1515577) (lf 1720474) (lf 3342685)) (node (lf 18144022470681) (lf 175925887434800) (lf 59930565173291) (lf 102264245534736))) (node (node (node (lf 9740061028098951421958) (lf 117659421818926) (lf 9740061028098951421958) (lf 9740061028098951421958)) (lf 58827831877675) (lf 12322848423588720623686) (lf 68726792364093)) (node (lf 114910844559503) (lf 32439150206995) (lf 119311441748167) (lf 3359031)) (node (lf 119307817394327) (lf 136901614297241) (lf 6375989279) (lf 3457387)) (node (lf 2214797329) (lf 1630279) (lf 8389500973) (lf 10201096216))) (node (node (node (lf 5033385995) (lf 138550679928886) (lf 5033385995) (lf 5033385995)) (lf 8633859947400709554314) (lf 6510223439) (lf 3260675)) (node (lf 82814444134824463330082835) (lf 7852171315) (lf 66526963769429) (lf 3473729)) (node (lf 102814874558611) (lf 846779546229620890) (lf 123709555343520) (lf 3539315)) (node (lf 1400995) (lf 5973286983) (lf 7047094321) (lf 113260167282716))) (node (node (node (lf 95118293082253) (lf 16643981379) (lf 95118293082253) (lf 95118293082253)) (lf 15906250925) (lf 1008921229187940496) (lf 3178773)) (node (lf 954862087250813074) (lf 31339772796951) (lf 136904298930389) (lf 3342667)) (node (lf 720662262378037388) (lf 8389107757) (lf 6644359207) (lf 3416479)) (node (lf 3154452519) (lf 1663051) (lf 8389566549) (lf 15033171998)))) (node (node (node (node (lf 2617434119) (lf 1335397) (lf 2617434119) (lf 2617434119)) (lf 12416524455) (lf 14027432139) (lf 1693419988130136120)) (node (node (lf 96216999387271) (lf 15704342629) (lf 96216999387271) (lf 96216999387271)) (lf 3288719377) (lf 16443416725) (lf 3244331)) (node (lf 118209782161559) (lf 8120639543) (lf 68725987057749) (lf 3408225)) (node (lf 18144022437905) (lf 581699) (lf 1630362445917470762) (lf 123154966773776))) (node (node (node (lf 92919001325703) (lf 128654538260526) (lf 92919001325703) (lf 92919001325703)) (lf 58827831861259) (lf 114912858300615) (lf 1711436585126035516)) (node (lf 7674566190327676371080) (lf 3959873587) (lf 972895731106496662) (lf 3522871)) (node (lf 7969822190145161576596) (lf 33539064487979) (lf 53332555800609) (lf 3285391)) (node (lf 88521223381137) (lf 5839118407) (lf 139104127639725) (lf 10201374744))) (node (node (node (lf 13624254603) (lf 123157785346106) (lf 13624254603) (lf 13624254603)) (lf 4094009387) (lf 6510223433) (lf 3416479)) (node (lf 10403111059) (lf 93091568025198314593337364) (lf 53332287234073) (lf 3178821)) (node (lf 12550643867) (lf 102816283967642) (lf 15302680738) (lf 3342709)) (node (lf 1384611) (lf 7047159881) (lf 202317119488048) (lf 15369207836))) (node (node (node (lf 1171471) (lf 13825253454) (lf 1171471) (lf 1171471)) (lf 26941189349415) (lf 12470386349580669698066) (lf 3293467)) (node (lf 17044108140551) (lf 1396146674501828630) (lf 123709622395033) (lf 3539279)) (node (lf 846764701413179532) (lf 139100906021045) (lf 196819158614054) (lf 3383707)) (node (lf 3154436103) (lf 12175328511995280900106) (lf 66528305913909) (lf 16643981342))))) (node (node (node (node (node (lf 1138823) (lf 12215148598) (lf 1138823) (lf 1138823)) (lf 100616656707719) (lf 13893197963) (lf 139104664330421)) (node (node (lf 43433863553039) (lf 123159664394326) (lf 43433863553039) (lf 43433863553039)) (lf 1360113478899417102) (lf 1744981) (lf 3490079)) (node (lf 47830836371475) (lf 100617327796375) (lf 9150593986187843240088) (lf 3342675)) (node (lf 52228882915343) (lf 139100905906333) (lf 8121032777) (lf 3539327))) (node (node (node (lf 10134610055) (lf 16644333688) (lf 10134610055) (lf 10134610055)) (lf 15637815465) (lf 15906480269) (lf 136905574121688)) (node (node (lf 783705509597364358) (lf 16913309820) (lf 783705509597364358) (lf 783705509597364358)) (lf 401425) (lf 48934106488855) (lf 3440943)) (node (lf 963870386017198214) (lf 8120639529) (lf 12839366271999003951132) (lf 3359079)) (node (lf 6509830175) (lf 1679561) (lf 1062978719843958954) (lf 85772107743256))) (node (node (node (lf 900812294652559497) (lf 113261912113206) (lf 900812294652559497) (lf 900812294652559497)) (lf 102815948431499) (lf 13893197967) (lf 139104597409980)) (node (lf 1204243) (lf 100617462112403) (lf 53332287348821) (lf 3473723)) (node (lf 17044376608787) (lf 1414163272303001626) (lf 12986944728738600452128) (lf 3482023)) (node (lf 123156108116120) (lf 118211393167559) (lf 1925327) (lf 10469228572))) (node (node (node (lf 13624500363) (lf 138550948364346) (lf 13624500363) (lf 13624500363)) (lf 7315365933) (lf 123709085573321) (lf 3383707)) (node (lf 14161436819) (lf 12685090997) (lf 119311441764505) (lf 3162439)) (node (lf 33537051025421) (lf 8389107771) (lf 958565) (lf 3449251)) (node (lf 1876137) (lf 13490512009) (lf 203417436569650) (lf 1335326)))) (node (node (node (node (lf 1335435) (lf 13825064995) (lf 1335435) (lf 1335435)) (lf 1384489) (lf 5436448843) (lf 2039929)) (node (node (lf 25840603750407) (lf 136353804124246) (lf 25840603750407) (lf 25840603750407)) (lf 11879702695) (lf 7852466261) (lf 3227941)) (node (lf 47832447049751) (lf 828762948696850582) (lf 14161633435) (lf 3539287)) (node (lf 10551960966121102950414) (lf 4094107681) (lf 136904835670185) (lf 10939924496))) (node (node (node (lf 13355901063) (lf 102266258800686) (lf 13355901063) (lf 13355901063)) (lf 1400875) (lf 44535523106831) (lf 136904768684216)) (node (lf 82209907429036952849055752) (lf 1466419) (lf 12617996333166656897046) (lf 3277107)) (node (lf 101715094462613) (lf 136901614297269) (lf 6510338079) (lf 3359083)) (node (lf 2214830097) (lf 1876173) (lf 7315742765) (lf 95667712540696))) (node (node (node (lf 2885804043) (lf 15369420854) (lf 2885804043) (lf 2885804043)) (lf 129205167022219) (lf 5436465229) (lf 3187075)) (node (lf 3422773267) (lf 1482805) (lf 53332287348761) (lf 3375425)) (node (lf 32437673615371) (lf 103916399648923) (lf 123709555343520) (lf 3424627)) (node (lf 417827) (lf 113263121064070) (lf 7315726417) (lf 100066027552796))) (node (node (node (lf 95117487743115) (lf 827459) (lf 95117487743115) (lf 95117487743115)) (lf 15906218155) (lf 123709085524113) (lf 3490065)) (node (lf 86321931657363) (lf 16443154581) (lf 136903762043081) (lf 3162443)) (node (lf 103914654638235) (lf 4094074909) (lf 2007269) (lf 3219847)) (node (lf 1026919682631073954) (lf 15638143177) (lf 8389599349) (lf 548894)))) (node (node (node (node (lf 1543626759) (lf 15033172003) (lf 1543626759) (lf 1543626759)) (lf 7046832169) (lf 7315529805) (lf 66527500640313)) (node (node (lf 81605370723237347941498886) (lf 128657893703776) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 3288719405) (lf 16443416787) (lf 3162407)) (node (lf 118207768879251) (lf 3825655861) (lf 1654938) (lf 3244383)) (node (lf 18144022470673) (lf 175925887434784) (lf 59930564976683) (lf 9664225296))) (node (node (node (lf 84122371432583) (lf 123156980039726) (lf 84122371432583) (lf 84122371432583)) (lf 32438747488267) (lf 12322848423588720623630) (lf 1711436585663037532)) (node (lf 114910844559501) (lf 3959857203) (lf 119311441748119) (lf 3408183)) (node (lf 119309428007049) (lf 136901614182553) (lf 12913153249393488019486) (lf 3178861)) (node (lf 53328528744465) (lf 47834058006599) (lf 7315497005) (lf 113259898847256))) (node (node (node (lf 5033517067) (lf 12482797626) (lf 5033517067) (lf 5033517067)) (lf 8633913990596238000266) (lf 53331750412305) (lf 3293443)) (node (lf 10403094675) (lf 4094107701) (lf 53332287332377) (lf 3506497)) (node (lf 10537361555) (lf 103366643826858) (lf 123709555343520) (lf 3178869)) (node (lf 1466531) (lf 7047028807) (lf 202317388120144) (lf 117658213859356))) (node (node (node (lf 112710479126669) (lf 16912449603) (lf 112710479126669) (lf 112710479126669)) (lf 12684992653) (lf 1728595) (lf 3211543)) (node (lf 954862087519248530) (lf 31339772698647) (lf 123709622493337) (lf 3359055)) (node (lf 846764701413228692) (lf 8389107741) (lf 196819561496646) (lf 3441021)) (node (lf 3691323431) (lf 58829174317131) (lf 8389566517) (lf 827422)))) (node (node (node (node (lf 4765048839) (lf 1876131) (lf 4765048839) (lf 4765048839)) (lf 11342766217) (lf 15906480331) (lf 1693419987324829752)) (node (node (lf 113809185431687) (lf 15705350250) (lf 113809185431687) (lf 113809185431687)) (lf 401455) (lf 1761367) (lf 3309867)) (node (lf 118209782145171) (lf 66524279136281) (lf 53332555767837) (lf 3440993)) (node (lf 2214846489) (lf 614467) (lf 1630362445917274154) (lf 15369109520))) (node (node (node (lf 110511187370119) (lf 136351119769646) (lf 110511187370119) (lf 110511187370119)) (lf 90067113590792198824411146) (lf 14027448523) (lf 16980541676)) (node (lf 7674638247921714299016) (lf 3691405331) (lf 118761685926038) (lf 3211577)) (node (lf 7969822186296669536392) (lf 33539064487963) (lf 53332555735073) (lf 3375473)) (node (lf 123705863938201) (lf 47834057990151) (lf 130307900154029) (lf 15369175064))) (node (node (node (lf 10403045515) (lf 12483076154) (lf 10403045515) (lf 10403045515)) (lf 3020251149) (lf 6510223377) (lf 3449251)) (node (lf 12013723795) (lf 12416622771) (lf 66526963769369) (lf 3195205)) (node (lf 12550627475) (lf 1548349) (lf 1876069) (lf 3252619)) (node (lf 1417379) (lf 99135754527527676485877768) (lf 7852548179) (lf 128653330300956))) (node (node (node (lf 17043571204107) (lf 15369617486) (lf 17043571204107) (lf 17043571204107)) (lf 26941189349391) (lf 14430150867) (lf 3375389)) (node (lf 30238650343447) (lf 1396146674501730326) (lf 136904298930329) (lf 3342673)) (node (lf 18144022454295) (lf 103916399599773) (lf 1908841) (lf 3408255)) (node (lf 3691307015) (lf 13893214411) (lf 112434676557187076642734132) (lf 16912449566))))) (node (node (node (node (node (lf 1204359) (lf 12482723875) (lf 1204359) (lf 1204359)) (lf 100617059360903) (lf 15772246155) (lf 1135043461982748884)) (node (node (lf 25840603750411) (lf 14362124374) (lf 25840603750411) (lf 25840603750411)) (lf 1360113478899384334) (lf 6241820755) (lf 3522847)) (node (lf 47832446984211) (lf 828762948696850582) (lf 9150562459341049888920) (lf 3359063)) (node (lf 10551681742394114621454) (lf 1135011022429913260) (lf 8121032745) (lf 83572547584016))) (node (node (node (lf 11208351879) (lf 16912449571) (lf 11208351879) (lf 11208351879)) (lf 12416524425) (lf 1062963875027697804) (lf 136905574121656)) (node (node (lf 44532435656719) (lf 136355146301546) (lf 44532435656719) (lf 44532435656719)) (lf 97318524526737) (lf 52232641470535) (lf 3457327)) (node (lf 963870385950048390) (lf 8120639513) (lf 12839492372788570325020) (lf 3408231)) (node (lf 18143888220177) (lf 1745097) (lf 1941613) (lf 10200793112))) (node (node (node (lf 1138699) (lf 117659958689846) (lf 1138699) (lf 1138699)) (lf 129205167038635) (lf 936862535504150670) (lf 139104597409980)) (node (lf 1812127763) (lf 102816619585683) (lf 66526426882133) (lf 3522875)) (node (lf 17044376608779) (lf 1414163272302936090) (lf 12986944728738332016672) (lf 3539313)) (node (lf 1335331) (lf 113812943986823) (lf 1925295) (lf 10469269532))) (node (node (node (lf 7453250302387237781643) (lf 13825065027) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11879686315) (lf 114912858284177) (lf 3178761)) (node (lf 46732801122323) (lf 12416622741) (lf 123709622509769) (lf 3211591)) (node (lf 85835946946058649289785356) (lf 33539064504349) (lf 1876195) (lf 3473785)) (node (lf 1482925) (lf 14564335817) (lf 203417436438578) (lf 11677319198)))) (node (node (node (node (lf 1335443) (lf 13825761358) (lf 1335443) (lf 1335443)) (lf 3288670247) (lf 6241755211) (lf 66528306077785)) (node (node (lf 43432789794823) (lf 138552827412566) (lf 43432789794823) (lf 43432789794823)) (lf 792729753094504590) (lf 7852499029) (lf 3260709)) (node (lf 47832446984199) (lf 101167352037526) (lf 1720522) (lf 3211609)) (node (lf 10551960965571011592206) (lf 4094042145) (lf 128108407095464) (lf 95667175669776))) (node (node (node (lf 13356032135) (lf 11677491246) (lf 13356032135) (lf 13356032135)) (lf 32438747504683) (lf 52232104534087) (lf 2072701)) (node (lf 97316511015053) (lf 32439284441139) (lf 12617996333166656798742) (lf 3309875)) (node (lf 119307280507029) (lf 101717107875993) (lf 6376054863) (lf 3391851)) (node (lf 53328528777233) (lf 1876181) (lf 68726792478765) (lf 100065759117336))) (node (node (node (lf 5033287691) (lf 128655075131446) (lf 5033287691) (lf 5033287691)) (lf 6862972516324592599178) (lf 53331750412361) (lf 3195139)) (node (lf 5570256915) (lf 3825639475) (lf 66526426882121) (lf 3408193)) (node (lf 10404098780955983101962) (lf 103916399583387) (lf 15101264032) (lf 3473779)) (node (lf 811043) (lf 1646665) (lf 7315726385) (lf 102265050841116))) (node (node (node (lf 112709673787531) (lf 1876035) (lf 112709673787531) (lf 112709673787531)) (lf 12685025453) (lf 1008921229322191048) (lf 3522833)) (node (lf 99516339658901) (lf 1499191) (lf 119311441666201) (lf 3195211)) (node (lf 86322065875085) (lf 8389107765) (lf 7047241799) (lf 3375485)) (node (lf 1368103) (lf 14564270217) (lf 8121131093) (lf 13825064990)))) (node (node (node (node (lf 2617368583) (lf 15033720928) (lf 2617368583) (lf 2617368583)) (lf 7046897705) (lf 7315628109) (lf 1693419988130267224)) (node (node (lf 96216999387275) (lf 136354475212896) (lf 96216999387275) (lf 96216999387275)) (lf 3288719401) (lf 14295916693) (lf 3211559)) (node (lf 100615582834823) (lf 3825655849) (lf 14094516378) (lf 3318163)) (node (lf 2214846493) (lf 175925887369248) (lf 58830516477995) (lf 113259361976336))) (node (node (node (lf 92918464454791) (lf 11677769774) (lf 92918464454791) (lf 92918464454791)) (lf 58827831894059) (lf 12322848423588720590862) (lf 1711436585663037500)) (node (lf 114910844690577) (lf 3557187603) (lf 118211661586583) (lf 3424567)) (node (lf 6789122479188201341064) (lf 1116994424494424216) (lf 1843297) (lf 3244397)) (node (lf 6509830169) (lf 5302198343) (lf 110016824868412175078228012) (lf 117657945423896))) (node (node (node (lf 9597722763) (lf 113262180548666) (lf 9597722763) (lf 9597722763)) (lf 1417261) (lf 5436465169) (lf 3326211)) (node (lf 12013707411) (lf 7852204085) (lf 66526426865689) (lf 3522881)) (node (lf 102814874558603) (lf 103366643826842) (lf 1859683) (lf 3277173)) (node (lf 1859747) (lf 5973352521) (lf 202317388120112) (lf 123155772080156))) (node (node (node (lf 918828891648401546) (lf 117661569302606) (lf 918828891648401546) (lf 918828891648401546)) (lf 15906349229) (lf 5839167571) (lf 3244315)) (node (lf 1237015) (lf 30239992635415) (lf 136903762026649) (lf 3457359)) (node (lf 846764701413228684) (lf 95509714816837451367415836) (lf 196819561496614) (lf 3473789)) (node (lf 30239724199943) (lf 58829174300683) (lf 68727597867093) (lf 1875998)))) (node (node (node (node (lf 10134560903) (lf 15704342563) (lf 10134560903) (lf 10134560903)) (lf 15637749927) (lf 13758980237) (lf 136905641238745)) (node (node (lf 113811198713999) (lf 16643981413) (lf 113811198713999) (lf 113811198713999)) (lf 3288719377) (lf 52232775721043) (lf 3326251)) (node (lf 118209782145159) (lf 3825639449) (lf 68725987057741) (lf 3490145)) (node (lf 53328528793625) (lf 680003) (lf 1630361895557480490) (lf 128652524994576))) (node (node (node (lf 92919001391241) (lf 138550143057966) (lf 92919001391241) (lf 92919001391241)) (lf 90068884478223274941366282) (lf 14027448519) (lf 139104597409980)) (node (lf 7674638256168252850316) (lf 3959840787) (lf 118761685827734) (lf 3359035)) (node (lf 7969822190145161576584) (lf 33539064422427) (lf 53332287299617) (lf 3408241)) (node (lf 123705863938193) (lf 5302181895) (lf 139104127393965) (lf 128653061865496))) (node (node (node (lf 13624270987) (lf 15369453626) (lf 13624270987) (lf 13624270987)) (lf 7315234859) (lf 101553310987325458780586000) (lf 3482023)) (node (lf 14161207443) (lf 12685058227) (lf 103972048106303450790821912) (lf 3227973)) (node (lf 12550627467) (lf 4094124085) (lf 827491) (lf 3375481)) (node (lf 1482915) (lf 14027399367) (lf 7852548147) (lf 136349911810076))) (node (node (node (lf 17043571204103) (lf 128656685744206) (lf 17043571204103) (lf 17043571204103)) (lf 26941189316623) (lf 14295916691) (lf 3359007)) (node (lf 47830836387863) (lf 1396146124410372118) (lf 136903761928345) (lf 3162451)) (node (lf 18144022421519) (lf 139100906021037) (lf 991337) (lf 3441023)) (node (lf 88858040197222780681601030) (lf 15772262603) (lf 139104933028053) (lf 11677319203))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22b63cd829f1069 0x1e3a457c5630b6d 0x16da458c2a5053a 0x22ce2ea85db04c6) (w 0x22d6229852b0865 0x15d2459c5631165 0x15da45bc39b0742 0xec245cc1c9039e)) (q (w 0x22c42ed48bb87ce 0x22fe0408284917b 0x19fa460c77b0e49 0x15fc44b467f8ef6) (w 0x23163bd86cc9187 0x1d8a36bc6630dad 0x1b4636888c78eca 0x23263b187650e81))) (q (q (w 0x142a465c2a50731 0x13bc1d8450b87ce 0x233e3bd86a0919b 0x1d9438e48d18ebe) (w 0x1d8e2a3871d8ec6 0x234e0d2852d0a8d 0x192246ac57f0c2d 0x1d7a46bc6650ef2)) (q (w 0x1dec3bc48d98ef6 0x2376324871911b7 0x23043af48df8a8e 0x23862bf88d50aea) (w 0x1e2a471c77b0d7d 0x197c39548e588ba 0x1d7a474c57b11cf 0x23ae32488db91b6)))) (q (q (q (w 0x1aca350c8c50d41 0x100c28748d991b2 0x23be189830a91db 0x1cf245dc41b1175) (w 0x23ce3bc88f18ef6 0xec247ac6490bb6 0x1a1a47bc46308ce 0x1d7439b48f98cc6)) (q (w 0x23f62db868d11f7 0xe8c2db88fb0dbd 0x19b6390866c8b6f 0x1cf247dc1f90505) (w 0x50c1ac48ff919e 0x240e14e83989203 0x1e123c1c7830c91 0x1a1e34386490cc6))) (q (q (w 0x241635387450d05 0x241e2bd81ef0621 0x22f2484c119097d 0x8dc14248bd8afe) (w 0x24363f387eb1217 0x243e0d281a10f35 0x151c488c6150bb5 0x1b3438c873d0732)) (q (w 0x245618d82f89227 0x10a48bc3650725 0xf9c25f49198042 0x23c4392491b87be) (w 0x187446485d68e4b 0x247e47186cc923b 0x22ea490c6a5050d 0x144c2a785510926))))) (q (q (q (q (w 0x1d7436f49238a2a 0x249629283a30e22 0x1c6a493c4f10c59 0xd5a494c7710ee6) (w 0x204c008492b8702 0x24be1978136925b 0x1bda38fc7210e3d 0x1c8437c49318e8a)) (q (w 0x24ce32e86b68df3 0x24d60aa81590021 0x24d249bc7730d81 0x4249ac15b1012) (w 0x205c00849399052 0x202640480109277 0x1a4c1d186590dc5 0x1dfe3bf8648927b))) (q (q (w 0x13d41d884610aa1 0x145249fc54f09f6 0x1394466494187fa 0x233632f86a689cb) (w 0x25163698943850e 0xec24a3c31305f9 0x14c4447494988c2 0x14c443b494b8ffa)) (q (w 0x14bc3f8494d8fde 0x424a6c94d0a66 0x253e1d8881d903a 0xbf24a8c77b0d65) (w 0x254436648d991b2 0x16624aac2fd12a7 0x18f24abc55f0ac6 0x1c224acc56b0ada)))) (q (q (q (w 0x256e34087098eca 0x1a024aec77b0e0d 0x201400846819266 0x257e3a28780900b) (w 0xa1c353c6490d4e 0x1aae33186aa92c3 0x258e423831b1119 0x1c624b2c2bb05fd)) (q (w 0x1dcc3b8496792ba 0x25ae330868492d3 0x1c1a4b6c4f10c51 0xc6c44b4707918a) (w 0x1db4345496f9092 0x1aa24b8c1d90d7a 0x198634282870cc2 0x1a16444881303d9))) (q (q (w 0x7b2354c6db0745 0x1a4a409c8a51052 0x179a32cc1d90cb2 0x1452349c65b0e96) (w 0x14a43f94829880a 0x120425e49738a62 0x7440ea831092eb 0x23f647e81d892ef)) (q (w 0xd122a4c9290a91 0x1dec37a49298576 0x1986330818692f3 0x25ee3f385311065) (w 0x25f63fb85311111 0x25fe41885330fcd 0x1f824c0c4050a1d 0x1de24c1c36506c6)))))) (q (q (q (q (q (w 0x23163248397118a 0xdd441f498586ea 0xdd445449878f96 0x15fc2bc49898fba) (w 0x1fec29988809317 0x1fec298888c931b 0x264639285da931f 0x227c4b8c9710651)) (q (w 0x265640080109327 0x424bbc9770021 0x14b43f8480f901e 0x1fe24cbc973110a) (w 0x156444a49998ab2 0x26764cc852d1337 0x224a4cfc2e101e9 0x1f924d0c7f70a5a))) (q (q (w 0x63240bc8170a5a 0x82a482c287120a 0xb8c165420b83a2 0x2696343818c9347) (w 0x269e2b4856d0c4d 0x26a61d483af0a01 0x26ae08982c70615 0x20f24d6c65f0e85)) (q (w 0x11ca4d7c8330996 0x1cb2239c3a70756 0x26ce3af89b18ef6 0x26d62ea88c90c39) (w 0xdac4dbc237068d 0x26ee14d83989373 0x251614d89450731 0x26f61d984750975)))) (q (q (q (w 0x1b0c3a6c7650e99 0x12ee26184ba8d87 0x1cb62eb88f10e59 0x18e24dfc77b0e91) (w 0xf2c01849c18bda 0x25160fc89449387 0xec24e2c9bf0e79 0x1dcc35a49c788fa)) (q (w 0x8a41f849c98e96 0x27363af861c9397 0x26d62d4857f1369 0x94a4e7c6cd0729) (w 0x9a61ab835b04d2 0x1a244e8c76b0c95 0x8e44e9c1d90006 0x17bc30d49d58462))) (q (q (w 0x225429687f893af 0x276e2f687fa93b3 0x144a4eec7730e95 0x26fc3af49df8902) (w 0x26ee36689ba93c3 0x1d2e3a587730e4d 0x1ff24f1c31b114d 0xfcc2cc49db93b6)) (q (w 0xa14350839693cb 0x1934325800293cf 0x19364b4873e8c97 0xd0a4f4c5ed0bcd) (w 0x1dcc35149eb8576 0x27be15d82fa93db 0x1f024f8c35d0729 0xd1a4f9c3190636))))) (q (q (q (q (w 0x744104491f923e 0x270c1f580448413 0x8dc41e42098412 0x16a42cc49f590c6) (w 0x27e615d834893ef 0x2202331c6630d8d 0x7e42bd46c78636 0x75c2b3855a93f7)) (q (w 0x156e4e485e683af 0x159e43c85330fe5 0x176a4fec31b0731 0x18724ffc45d053e) (w 0x23c437a4a018afe 0x23c632f86d28deb 0x159c295852d0fdd 0x18f2501c4030acf))) (q (q (w 0x23c43a14a058bd6 0x1902478c3990e87 0x1ee2503c5eb06ba 0x1fa2504c7a70a5a) (w 0x17a2505c8490a5a 0x234430e4a0d8576 0x28463668398941f 0x182240bc8170021)) (q (w 0x254c17d4a138932 0x169c5024a15872a 0x14b43f34a178bc6 0x5742894a19906a) (w 0x28763a287329437 0xb8c3044a1f8d8a 0x18f417586089443 0x1dcc3974a238c86)))) (q (q (q (w 0xd1c50f859a944b 0x289e24a8482943f 0xd1a4f5c23713d5 0x28a632d835d0d82) (w 0xd0a515c5a70c85 0x23fc1424a2d8cc6 0x1cbe4f6872e91ff 0x27b632e86b705f1)) (q (w 0x1bb237fc76b0dfd 0xfe436d86ed8ed6 0x17b44414a2f8746 0x28ce20185189463) (w 0x9a61ad81d304d1 0x1454287815d0905 0x28de2d4863a946b 0x138427383fd0761))) (q (q (w 0xf1427083b09473 0x120451dc4c1097a 0x12f41f083cc947b 0xf1425f43e18982) (w 0x16a42ec4a3f89ce 0x1ca63b287289483 0x290e013802f088d 0xa0c2bb85930bad)) (q (w 0x138427383b0948b 0x29261e584c0948f 0x12fc20d83df0761 0x13e41d84a4b8a96) (w 0x2936156831089f3 0x17b430d89e10bcd 0x19943a485e2949f 0x75c2d247498ab2))))))) (q (q (q (q (q (q (w 0x18b4174860a94a3 0x15c42cd4a538c4a 0x1a8c39985d70506 0x199432d865f0e7a) (w 0xd1c35f86c10d8a 0x196e11b836b0b52 0x166235fc43b0971 0x254439e46c1942e)) (q (w 0x15f42f586248d8b 0x285e2be862c8e67 0x1cac5224a558626 0x197432f873d0d4a) (w 0x1acc35b86b90cca 0x7e418e857f05fa 0x18a4114858e8cbb 0xa7c32e465f8c4a))) (q (q (w 0x1a962b885d68ccb 0xa12359c4651291 0x86c10546b7919a 0xc44522c30b1293) (w 0x1eae3d5801094af 0x1b6a52cc73d0bb1 0x1b6e1d1800313a2 0xabe15782b913a5)) (q (w 0x15fc0fc89910aed 0x76e0ed80109323 0x2746312856d14a5 0x287a52dc3e90761) (w 0x170c31e4a5d846e 0x153a52fc3b10932 0x762530c5511176 0xf9c2a7493d927a)))) (q (q (q (w 0x126431e4a638aa2 0x299e249850e94cb 0x20ca534c4930905 0x151a535c8310a5e) (w 0xffc28a4a6d88ba 0x2426272890894df 0x254e17d89530731 0x29c641580810f21)) (q (w 0x29ce29880ff0311 0x186a53ac2c50615 0x17b446dc64911b6 0x29e646e854294ef) (w 0x102253dc2770c79 0x29f6289850f00c6 0x11c253fc3750729 0xe9c2a5854f037e))) (q (q (w 0xd042f44a818756 0x259c2a343418b3e 0x13d41d84967895e 0x13cc27c4a8389f6) (w 0xb8c175835489f3 0x2a1e0a48188950b 0x15fc26e87630c39 0x1e1c0ca87a48ec7)) (q (w 0x11dc158893c9513 0x2a362fa86369517 0x2a3e2c0845b0ba9 0xd62548c1910729) (w 0x1a0417d4a9386ba 0x114c2ea46818312 0x2a5e2278546952b 0x1eb210cc2190415))))) (q (q (q (q (w 0x1df43244a99833e 0x2a762918a789537 0x2a7e102832f061d 0x19243b887730ef9) (w 0xe8a3bec6350ee3 0x1dbc31b46e38dc6 0x19244af872a9543 0x15d2395c57f0aea)) (q (w 0x1c2a4afc5d50e4a 0x704238470b8e42 0x1e12551c54b0a9e 0x19241a48aa58cc6) (w 0x235446485d4954f 0x1aee36c86ba9553 0x2aae32482fb0f0a 0x2ab625c802d0979))) (q (q (w 0x20b2557c1b714f1 0x6442a84ab186aa 0x2ad635d82fe9567 0x2ade55683cd0971) (w 0x176255cc4c30971 0x13a432f4abb88a6 0x2afe274854a957b 0x82a475c8eb11a9)) (q (w 0x2b06184830b0056 0x622561c3330f59 0x10842a54ac5821a 0x13e424a865e958f) (w 0x23cc3244ac98762 0x2b2e0e087ac91e7 0x175c30e88b1064e 0x15d2566c73d0ebe)))) (q (q (q (w 0x7043c74acf8afe 0x2b4e06f830a95a3 0xe8a561cac31055 0x261c1ca46df8dbe) (w 0x2a6654c87e695ab 0x20064008011022a 0x163a56bc3ff0a1d 0x17ac31c421f843e)) (q (w 0x1b8637083a295b3 0x2b6e19381a90729 0x185a2dbc2630b6d 0x6943f3471d8e3a) (w 0x12f408a87ac95bb 0x192256fc4c309ba 0x43417d4aa5954a 0x1dec39e88bc95c3))) (q (q (w 0xd123bcc6490ef2 0x2b442a6477b954a 0x20fa552c44908ae 0xeec45a4ad18c7a) (w 0x2b96041818a95c7 0x12fc37b83b3086d 0x26943c080f70e8a 0xc641cc46f78c92)) (q (w 0x1bde04186f695cf 0x267a48cc21d1231 0x75416540d781ae 0x181e2b686068597) (w 0x182a304c56d0c11 0x754164460b8ada 0x93e0e9824e8593 0x952128c1d304a1)))))) (q (q (q (q (q (w 0x74c129425583a6 0x170e2b585c284a7 0x17022c7c5690b1d 0x7544d145c18ad6) (w 0x268e2b68a12933f 0x8fa509c56d1441 0xe741fd423f8396 0xfe61ce83f887f7)) (q (w 0x17f2120c1cb0481 0x73416045fd8aca 0x7fe0e481fe8583 0x8f223dc39f08f5) (w 0xe6c1e1423d8396 0x288608b8a9e8787 0x27524c9c8231325 0x14a44b349d58396))) (q (q (w 0x259e1cf8a8a8a53 0xa32ac6550005 0x193c00146578cae 0x194632880028c9f) (w 0x34a001c6530005 0x1a240ec40d38ce2 0x19c634581d88ca7 0x762344c68d03b1)) (q (w 0x1a440ec468b8d1e 0xb6e35882da83b3 0xf721d1c6dd0745 0x1c5429a43dd8dd6) (w 0x1a363c286488a6b 0xb6a324c7810c91 0x1d941ee42db8ee6 0x19ae3a2866a87bb)))) (q (q (q (w 0x19ba069c72101a5 0x1dac372466f8db2 0x1a463b586948d1f 0x1bba34ac76b0d31) (w 0x1db432746998eda 0x19c63b686708c9f 0x19421d1c76d0745 0x1d7434446518eba)) (q (w 0x1ac63ae86de8d13 0x1a2a001c73b0005 0x1c5c33d468b8e76 0x1b6638b87028cf7) (w 0x1b8232ac7170ca9 0x1b2c34f46dd8e2e 0x195e36586568d3f 0x420e8c1d10021))) (q (q (w 0x71c00841df83be 0x74e0e98010838f 0x420eac1d50021 0x202c00841dd83ba) (w 0x1b7e40d80108d97 0x42370c7e50021 0x209400846e58f92 0x1bbe41080108dd7)) (q (w 0x7b2008c78d0021 0x340f640098012 0x3e00781ec801b 0x2b120f6c4951425) (w 0x7344b347038a62 0x133c26386dc8e2b 0x1c861c586188e2f 0x25a43af85d70c6e))))) (q (q (q (q (w 0x192454d88d7135a 0x1d16010820a8e77 0x1d76006800903a9 0x24f23b2c3630729) (w 0xc9c1cc476b87ae 0x16142c3893c8edb 0x1e0603082528ee7 0x1e1600380df14ad)) (q (w 0x111a3c6c8d70d99 0x23cc2ec47c98766 0x202e3a185d88fcb 0x192240dc18b0fcd) (w 0x208641d89f7143a 0x1904412c2770b85 0x284e45885d892cf 0xe5a545c3730cb1))) (q (q (w 0x1b6a54fc8b1130e 0xe62562c3bd076a 0x6fc2a84ae98f1a 0xe5a576c46b15d7) (w 0x85432c480b9016 0x2bc6326863695df 0xe5a579c6cd072d 0x1b4430e4af58522)) (q (w 0x1c1257cc39915ef 0x244ca47058cae 0x274a57dc00d001e 0x4141b68371064a) (w 0xe5c1cc801500fa 0x25ac366818b0312 0x1f6458878311ae 0x23ba57ec2331279)))) (q (q (q (w 0x16a43f24aff855a 0x2c0645888c48fcb 0x20b2581c05507f1 0x1f2c1b28b0582b6) (w 0x1f9a583ca7f072a 0xc9c5838b09833a 0x2c2e23a8512960f 0x2c3e2568b0d8286)) (q (w 0x2c463f380ff14e6 0x6443c1896b0e16 0x2c5620d850e9627 0x62258bc68714e5) (w 0x2b5258cc78312d6 0x1e341ca4ad58dae 0x12b438383989637 0x1f9c268832701fe))) (q (q (w 0x6fc0de88b10f5a 0x125432047078322 0x1a0615d8680963b 0x29da58fc0f7097d) (w 0x17ac2f14b21864e 0xe54503861a9647 0x1c344ae86d70ebe 0x23544d989f692bb)) (q (w 0x1f24d9c5ed0ab2 0x20bc41b85130286 0x2c02592c78f0ffe 0x22f2580c19106ea) (w 0xd741cb86d3135a 0x1254580883f0c82 0x22c43f387cb164a 0x13443d681c1037a)))))))) (q (q (q (q (q (q (q (w 0x11240c888390762 0x2c1e3c68b06964b 0x12f455680db1329 0x143c2898063164f) (w 0x20e41d88b2988fa 0x1c344ae8ad49657 0x50c2898475095a 0x1eb407f8327162e)) (q (w 0x11c454081c10fce 0x2c940c888390762 0x153c2a58b2b1066 0x1f9c03e87ca8e1b) (w 0x1ffc4178837037a 0x1eb203ec78f0322 0x144c0a1807d1626 0x17142e1407d88d2))) (q (q (w 0x20fc320863d04ee 0x1c1c3e584691602 0x1f424a807d08ea 0x2cac4198b250e1a) (w 0x20e41d8854f0a96 0x1a1c572407d907a 0xd745848b1a8e0f 0xc9c583883f0c82)) (q (w 0x257622485508e1b 0x29ca386c70d0a25 0x1c343d64ad58336 0x1f424984f50932) (w 0x1f641e88390762 0x152c287843d12fd 0x2c0423e897a9603 0x2c04270897a9603)))) (q (q (q (w 0x1f641c83b100fa 0x2c062d985b11279 0x1752479c8f30ba9 0x13cc2a74b078b52) (w 0x2c2641c83b100fa 0x2c4e21e8ac90a1d 0x17fc4b3c9670c79 0x2c960a18512962f)) (q (w 0x1f9c56488f914e6 0x644551868d0f5a 0x13cc59488331612 0x2a8e41c83b100fa) (w 0xfcc564c1430a29 0x2b0e3818ac29613 0xec42798b130a95 0x1f441c8aa31627))) (q (q (w 0x11d41f9850e9547 0x1be425884331657 0x2cb63bf87830e12 0x2312597c4750979) (w 0x1d0c2ed4b3186ca 0x2ca45354b338732 0x2c4c41c83b109e6 0x29ae03e8aa31072)) (q (w 0x2a8e2f585ed15a1 0x1eb23c2c0e50f09 0x6440de88b10eda 0x2b4617586088edb) (w 0xd5a3b6c1bf0ed9 0x2cd60a18b13855a 0x5ec0bb80d501e5 0x2ce601484c0966f))))) (q (q (q (q (w 0x2b4631e8ad10c85 0x1b6a57dc83915f5 0x2b742a24b3b811e 0x2b4259fc453167b) (w 0x84c30c4b4194ca 0x18d25a1c58b0bb6 0x5421c4b458b52 0x12fa1dec3bd095e)) (q (w 0x103c2194b478236 0x5432b4b498826 0x2d2e21b8433009e 0xb025a6c41d0811) (w 0xe442ec4b4f85e6 0x149a5a9c41716a3 0x12aa388c6b10e22 0xeec46a872b0bba))) (q (q (w 0x1c244d78833107a 0x20aa5aac77f118e 0x179c15682f30616 0x236c5abc31301ee) (w 0x34423d4b59895a 0x2c9a5adc5e50bc6 0x144c20383ff09ca 0x26525aec8390a1e)) (q (w 0x143c28a848102b2 0x10cc02783fa96bf 0x107c05d43fb886e 0x2d8e2f688d496c3) (w 0x2d963bf88c7107a 0x16240d88b530e21 0x20bc41b88db0c2e 0x19244d6877f118e)))) (q (q (q (w 0x2d4e3c1871f0a8e 0x169c5b3c57f0ba9 0x19244d68b531546 0x169c5a84aa388a6) (w 0x2a8c24289d715a2 0x231c41e84530a8e 0x26b43c1871f0efe 0x2a8e5b2883f0c92)) (q (w 0x200640081191531 0x2d7448484811329 0x2a6620383ff1072 0x12fc54c811916bd) (w 0x156441d83fb0766 0x20dc35886f10a72 0x1eb426c84d3105e 0x1f2c28f84c309ba))) (q (q (w 0x1d3437c8b5b0a46 0x1aa437f877f0f06 0x20bc41b851f0bda 0x2d4626984d9093a) (w 0x17542ed84170b6d 0x16445a9c57f0b6f 0x2d7641e882f106e 0x19025afc3b3097d)) (q (w 0x2d6c2f5861313e2 0x20bc41b86a90dfe 0x103c2cc46ff8ab2 0x1bfc41e49f1882e) (w 0x1d3434686d7093a 0x15644f8883b0efe 0x28944d68b5d1076 0x2d4441f8a9b0c92)))))) (q (q (q (q (q (w 0x14ec26984d916aa 0x1bfe41e8aa30a72 0x1f2a551cb570959 0x2b7453c4b518362) (w 0x2d6c068870496ab 0x183c0fe85e30bca 0x20ac2ba857b008e 0x2ab408d83b3132a)) (q (w 0x20bc56f84bd0972 0x134c26584c30ffe 0x2cfa068c4dd0f5a 0x1bfe37f87830e3e) (w 0x1452382c5ed1689 0x4f256fc15f080e 0x56c1ab4b3f81ae 0x2d5e04486da968b))) (q (q (w 0xd6c1ac82df0591 0x2da61e483b096bb 0x9345b5c15706b1 0x1454071848296db) (w 0xeac1ff8ad716df 0x1dfc4638b6296e3 0x2a941dd843296e7 0x2a9626184d10f5a)) (q (w 0xfcc3c186f916ca 0x20d441e88330a1e 0x2c843d64b758dfe 0x1be45528b589643) (w 0x1dfc3c187090e9a 0x120c071851507e6 0x1f41d38b7508ea 0x20cc37f883516e2)))) (q (q (q (w 0x1f641e883f0bda 0x17b42d483650c6d 0x20ec54d8969107a 0x1f6416883f00fa) (w 0x2a961518325122d 0x261a5acc6130c71 0x15442a58507037a 0x2dd420d8a3496eb)) (q (w 0x2dc441d85a90c6e 0xeac41e883f0bda 0x1f437f883514d6 0x1c3203eca9b12d2) (w 0x29dc3d68aa308ea 0x1c242a584c309f6 0x20fc2f6877f0e9a 0x112423687788e1b))) (q (q (w 0xe9c30388330e1a 0x20f437f883500fa 0x1f2c4c38ada80fb 0x1f2c0d68a9e8c0f) (w 0x181c565470d8f1e 0xa840ec46078e1a 0xc9415183928e1b 0x18e42fc85f71602)) (q (w 0x1db430345f78c76 0x11342d885d48bf3 0x130c2758b208c0f 0x1db42fc854e8edb) (w 0x20d403e868d0dae 0x1f641e883f0dfe 0x179a2fcc0f7165d 0x1de6289876d88ea))))) (q (q (q (q (w 0x2b424c3c3f30a29 0x29ac51ac4210756 0x20d403e8a630aa2 0x17c43864a9f8dfe) (w 0x275c46d83990dba 0x2b34193858b0b12 0x6443ff882f106e 0x1b5c3bf88c711ae)) (q (w 0x120c27587ad0d1a 0x14542a580e30986 0x169c20e84210a1e 0x1bfc41a807d15a2) (w 0x102c1d58a9f107a 0x2a8e37f883514d6 0x11b432489ad1425 0x2b442d3854b0892))) (q (q (w 0xe9c37f883500fa 0x102428a4a139546 0x120c00580e31597 0x281c1ca4acd94fa) (w 0x1b5c1938adb91b6 0x64403e883d0d1a 0x284c26184fb0f5a 0x2a8c54f86ff106a)) (q (w 0x1bfe32c875a80fb 0x8fa509c3130729 0x151254fc6890d36 0x1bb435448dd91ba) (w 0xeec2078aa387f6 0x122c2298ae30992 0x2cbe1e484be9643 0x1b025bac2bf0bcd)))) (q (q (q (w 0x144c28a847507e6 0xc3c16e82ca8d83 0x130c3144b778622 0x2de61ca8a790626) (w 0x15125bdc3130731 0x4142584b7d88a6 0x112c5ab4b7f88f2 0x10cc21c8477089e)) (q (w 0xeec1de8b7f0956 0x13b427183b0877b 0x151c590854489db 0xeec596843702fe) (w 0x1c7c32489310b22 0x192a590c4530f06 0x20ac35485e7057a 0x151408f84d50c62))) (q (q (w 0x120440089950a8e 0x12e425f87ad08ea 0xefc1db80891532 0x67c2a343bf8766) (w 0x2cb627884c30f5a 0xec2030c061049d 0x2c82127c4ff09ee 0x10ca5abc82f106e)) (q (w 0xfcc2038435077e 0xefe3ff882f106e 0x18cc3e583471609 0x1512582c1430a46) (w 0x16941168b05034a 0x181c2d383bf0a2a 0x20e4529857d0baa 0x24dc3bf874d107e))))))) (q (q (q (q (q (q (w 0x19244d689311536 0x2ca422987830e3e 0x20cc2298b2d00fa 0x1f9c41a807d16ae) (w 0xefe3c1871f03ae 0x10e426280891675 0x113c1dd8b7f077a 0x2dbc28743bd8896)) (q (w 0x1e0c38f88d2960b 0x1892594c4c308a6 0x16dc2be856f1646 0x20042a3854509aa) (w 0x12e425f87ad08ea 0x10cc1d983b71532 0x20bc41b83f3080e 0x2a3a2dbc4530b22))) (q (q (w 0x1ac439a83db1166 0x2d241fd86f10dda 0x3dc24584bf0766 0x114c2a381890a8a) (w 0x16dc28a8143034a 0x20bc41b8b211066 0x1dfc3a6862f0b22 0x25ac32489ad1262)) (q (w 0x2ca403e87830e3e 0xefe1df87e7106a 0x144a2dbc3650729 0x22ce240873582aa) (w 0x179254cc365072d 0x196411e85f5056a 0x2c863ff88370d3e 0x1b8c28d85f30c69)))) (q (q (q (w 0x176412c85831642 0xfd4547859b0baa 0x208422985a907ee 0x1cf42ac882f106e) (w 0x1dfc3a688d70ede 0x20fc41d8a9b144a 0x10ca590c3bf106a 0xeec38586f9077a)) (q (w 0x50c5398ac2877b 0x11d41de83f30a2e 0x18b431285eb0bc6 0x20dc1dd85750afa) (w 0xef64b587ff105e 0xecc2f187330ae9 0x3dc25e84bf08ea 0x20cc36081431632))) (q (q (w 0x1ca43c1807d077a 0x2a6c512877f0e9a 0x1f9c41a81a50ab2 0xef659083bf1076) (w 0xc321dfc2bf13a5 0xcb4313430d855a 0x121c37145178c02 0x20d459483bc9587)) (q (w 0xdfc32143bd8fce 0xdec3204b218b76 0xd3c2d24b298c02 0xffc53785b90c86) (w 0xd6407082c8965b 0x15f42ea4b3b86aa 0x2dbe0eb8b2c96af 0x2e061d383e914a5))))) (q (q (q (q (w 0xe9c5c1c3f31609 0x2dc41dd8a6b0866 0x195c3794b859066 0xfec044808f170f) (w 0x2e261dd8b7f086e 0x2e2e32986950479 0x1e3c37bc6f70fcd 0x153c0c88b7108d6)) (q (w 0x1f9e1de854b0892 0x11243c186f91709 0x1e3c37b83bd0a96 0x6443f38a6b08da) (w 0xef42a584490a9e 0x1e3c37b8b048fcf 0x6441d5846b0836 0xef42a584490a9e))) (q (q (w 0x1dfc3a685e28def 0x18942f58559170b 0x29ac53e83e908ea 0x152c3f3883b0dee) (w 0x1bde1de807d0852 0x22ec2a881911621 0x1eb427984c3160a 0x1e0c385896b09fa)) (q (w 0x1bdc27488331072 0xc4203ec3bd00fa 0xe1432143bd858e 0xcc431646f78b76) (w 0x2c4601f813e8fcf 0x2e361d383ab14d5 0x182a5c7c41b157d 0x16925c8c58f03c6)))) (q (q (q (w 0xe1457d4b9387e6 0x284c1854afb8706 0x2e562d3863e9427 0x62257dcafb16a1) (w 0x10742874b5181fa 0x13340db8546972f 0x2c1a5ccc3330f5a 0x1cc05c4b9b88a6)) (q (w 0x175457d8b94973b 0x2e7e38c873d0a8a 0x2e8647684931609 0x2e8e03e85c51061) (w 0x28ba5d2c4c316a9 0x166c2f98a2f80aa 0x2e9441a4ba78c6a 0x23b624988ec974b))) (q (q (w 0x2c1240dc07b1035 0x17fc32f4ba987fa 0x2644ca4bab874e 0xb4c2fe4995813a) (w 0xec25d6c5e30bd2 0xeac5d44baf962e 0x11c15e86569753 0x200437485e91056)) (q (w 0x12fc1e184750236 0xecc1e9801d0972 0x1ffc41785750aee 0x16a45d34bb19066) (w 0x1f441788371042 0x2a6c51288d70ede 0x200453c4ba79076 0xe8c223848d080a)))))) (q (q (q (q (q (w 0x120437385e3132a 0x12e425f83c308ea 0x15d42bb83b3003a 0x1f4418882f106e) (w 0x1dfc3a687291066 0x178c23a850e9003 0x18942cc85eb07e6 0x1e3c400857d0b9a)) (q (w 0x112422c845b08ba 0x1c643a68a25167a 0x156446b877f1536 0x1f441885c51076) (w 0xd7457d83968f1f 0x1b345cf863f0ba2 0x10345ab48018b4e 0x2a3c2f58ba70c4a))) (q (q (w 0x156441085a90c6a 0x20ec46b876f0e7a 0x2e7e24e8b0496af 0x1c52400c8d71001) (w 0xab4184882b03ea 0x17ac31085e30bca 0x16ac2d6858d1002 0xfcc1fe85990762)) (q (w 0x15dc1dc81ef173e 0x20dc41c857d0aea 0x1ca42ac807d1062 0x2a6c512877f0e9a) (w 0x20062e983988c43 0x29e411d8afb1561 0x20bc1e084a10c96 0x20aa558c22d0ffe)))) (q (q (q (w 0x160c2e687151732 0x89c3548ab10aea 0xfc42d585ad079e 0x110c2cc859f0762) (w 0xab45cf83f307fa 0x178c2f2847708f2 0x1884312862d0bd6 0x20e45ab883f1756)) (q (w 0x1c642ac882f106e 0x1dfc3a6872911ae 0x171441d8a9b144a 0x188603e88310f1e) (w 0x1c6431084491679 0x18865d2883511ae 0x1c562f583130c55 0x2b423c7c1431035))) (q (q (w 0x191240dc3b10b72 0x10ec287464583da 0x1b9c22c83a29563 0x2ec400e85450786) (w 0x178c30785750aee 0x137406887ad08ea 0x2d5426184d909a6 0x156403e882f106e)) (q (w 0x1d3439488d70e32 0x34624e883d0efe 0x16b42eb82590b35 0x15dc36e821103b2) (w 0x11642f785f10c3a 0x20dc475857f08b6 0x1cf42ac87ff105e 0x1dfc39488d70ebe))))) (q (q (q (q (w 0x1504307ca9b144a 0x235c38c80d1135e 0x1b9a068c83b107a 0x2e8c06847ad8746) (w 0x1962068c621106a 0x15da310c2a10546 0x6320fac58703ea 0x1ab41604587821a)) (q (w 0x1ffe15685e88d5b 0x28ba57dc6dd0eb1 0x28944d6859b151e 0x156454d86491042) (w 0x16a403e882f106e 0x147c28d8ba31076 0x28be41f883501a2 0x185a59ec23b0b3d))) (q (q (w 0x1c742a34b558ebe 0x2d5e1ae83968e3b 0x169c2e88b998c86 0x11d428783f30b32) (w 0x2bec5d64b9f8ab2 0x116c5cf85e3091e 0x27742a389f10c1e 0x2a6c3668719144a)) (q (w 0x171441d855911ae 0x34441a882f106e 0x1f44188a2f0c5e 0x2bee4c08b268c1f) (w 0xf14395865f1079 0x178c22385eb0766 0x20e457d84750a1a 0x18b2395c07d1062)))) (q (q (q (w 0x15d42be85cf16f6 0xfcc5d685990942 0x2eac36e8b050eb2 0x20cc4d784cb0992) (w 0x18bc41788371072 0x2092250c5590986 0x2096320863d0842 0x1cac23a85e30bd6)) (q (w 0x1b043c784a115f6 0x28944ee872913e2 0x2a6c3bf86cd12d6 0x20ec2ac88d70f06) (w 0x183c261848b0b8a 0x34441a807d1062 0x96c32c40d1945e 0x183e1d585c28943))) (q (q (w 0x1b342a388010c39 0x1dfc46b871f118e 0x2b74068472b8f06 0x1a1c3c740d1906a) (w 0x20062748b048f1f 0x3445c684c316ca 0x20ec2ac882107e6 0x1f4418883f0b8a)) (q (w 0x3445c686b30a96 0x208603e88311072 0x79c13b86090c81 0x20d627c8ad10b86) (w 0x143c259878f088d 0x20d41fe8941160a 0x17142a881910a96 0x20e45c686b31042))))))))) (q (q (q (q (q (q (q (q (w 0x1f603e883101a2 0x18a2068c5eb0c81 0x198c1a3478f8c02 0x20c607284829043) (w 0x182a41ac46109f1 0x28be31389af8932 0x186256ec41f00ed 0xf2c25f4afb92de)) (q (w 0x194c34a8240964f 0x2e36124835896cb 0x21425cfc4eb097d 0x162c5804ba3864e) (w 0x1d0c520458b8b12 0x2e9e2f68850974b 0x2ec60a5814d0cad 0x2ece190836f0729))) (q (q (w 0xdbc1ca82d70c71 0xa4c14b8652976b 0xd9448f8a988527 0xd7c18f8394923f) (w 0xd6416f835a976f 0x235c1b18af29773 0x3c006880495e7 0xc9432c4bbb909a)) (q (w 0x2efe0ad8358977b 0x19025ddc0091775 0x100c5d04bc185be 0x1454071850e9787) (w 0x14141d38508978b 0x14264268bba8a0b 0x2a0a5ddc4690aa1 0x54c0ba4bc795da)))) (q (q (q (w 0x15fc57c4bc98702 0x20125e5c29d15f3 0xd525e6c09d0132 0x1da5e7c35901c2) (w 0x2f460b9817504ea 0x205a5e9c29f0509 0x13c43dc4bd580ba 0x1ff25ebc31912de)) (q (w 0x28025ecc7fb1366 0x169c2cc8731118e 0x130c2ac8bd91682 0xc7450189d907e6) (w 0x139450484ed0ff6 0x26844cb856707fa 0x29345054bd98a5a 0x8dc4fc834917b7))) (q (q (w 0x17144ec85c91432 0x89c02249f98ace 0x2d5c1aa4045826a 0x8240f182c9026b) (w 0xa0c3fd822d09e2 0xc3c50581f91322 0x56c3e281af008a 0x1fcc4e189f90fd6)) (q (w 0x26741e584bf000e 0x110422489970b8a 0x28643c5829f0286 0x1aac36b85670b92) (w 0x26b452040458cc6 0x17a4321874f0ffa 0x6bc09a82ad069a 0x8dc3f5815b0f8a))))) (q (q (q (q (w 0x1140f78283045a 0x11d43f986d70d56 0x29242e2899d13b2 0x1e2c14f89970892) (w 0x1162b385c91432 0x29042f18a050ff9 0x11409ac7470ea6 0x108428a878b053e)) (q (w 0x286423a844908c6 0x17144ce89d90b92 0xe942b389971492 0x56c0d787c4808b) (w 0x1aac337890d0156 0x11742138069026a 0x6be1888a0a80d3 0xa1c2f481f917b5))) (q (q (w 0x1d1c39e86ab137e 0x169c03489408413 0x117414f82090bb2 0x290c03d809d0f16) (w 0xf2c3f98045088e 0x27642e48a1908ea 0x265c52485c5133a 0x8244ff40458ace)) (q (w 0x1ec04e878b053e 0x142c2bf84471486 0x11427684e50ff6 0x17242e28a19133a) (w 0xf2c25f87f31342 0x159c524847d08ea 0xd741a34045932e 0x1a609a86430cc6)))) (q (q (q (w 0x143a09acab10981 0x26844cb83b108fa 0x205c08f8a0a844f 0x12e428980db17b2) (w 0x4d411384050876 0xec423e87f30ace 0x118c23389971342 0x36c40b41358ace)) (q (w 0x11061b58a5c844f 0x1cc4320874d1645 0x166c3fe850b86ba 0x169c11b8441143e) (w 0x56421387eb0f8a 0x250423a814302be 0x28644ec899d00de 0xf142e485c50762))) (q (q (w 0x159c4d08099088e 0x265c287847d026a 0xf2c04e844680df 0x265c240850e8cdf) (w 0x27e4037881693f3 0x4d42b389970cde 0x27e60f7828680df 0x28640fc88d91401)) (q (w 0x236618e85670b92 0x1fec26080f70986 0xff44cb84b909da 0x29764d0856700de) (w 0x265c08e811f102d 0x2ac452e8a0a9563 0x12e426084ef1412 0x159c1e2806f080a)))))) (q (q (q (q (q (w 0x277436044ef932e 0x13b43fd4a5d944a 0x2d5e2be857f07e2 0x270c5edcab11415) (w 0x2d5c2bb81ef03f2 0x28644ce8a5d0e4e 0x205c04e80390b92 0xf1427784810a1a)) (q (w 0xff409a89971342 0x280c4ec8567080a 0x2f645ed44ef80de 0x10144cb84b90982) (w 0x23bc5004bdb8ace 0x15fc2ba88c10ebe 0x11f425e84c3133a 0x1fec50588ef932e))) (q (q (w 0x38425e84e317b2 0xecc1e5881701b6 0xec423e851317b6 0x1fcc4cb89a109de) (w 0x1bc20283fd1406 0x110c2b344ef8ace 0x26cc3fd4bdd80de 0x120425c84c309da)) (q (w 0x1fec26e89b297bf 0x1ca42bb4be18ffa 0x7e45f2c73117c7 0xec45058b5713ee) (w 0x11f4558801f133a 0x2f8427684b9097e 0x242450485c91432 0x265c4d08bdf102e)))) (q (q (q (w 0xff41f981350fe6 0x280c4ec8567080a 0x2f7427787fd00de 0xc7422e89b480df) (w 0x1e2c3f98ab11416 0x130c4ec87fd00de 0x282427687fb0982 0x26844cb84b909ca)) (q (w 0x143a09ac5671302 0x4d62b3813507fa 0x13be22e8549146d 0x4d42a4c4430a1d) (w 0xaec2f241358ace 0x294c5c8865e936b 0x27164e285d494a7 0x1fec4ed857f0bc6))) (q (q (w 0x1d2e3a585e296af 0x2e025c8c5eb0c55 0x13ba5eec3b109da 0x1fac3e2836b0a46) (w 0x205c0da815f02b2 0x12d427880451412 0xff428a8a530986 0x159c4d08bdd074a)) (q (w 0x1ff4037878b0fe6 0xdae4cb847d0902 0x824277c6ab13f1 0x12d414f8a410e8e) (w 0x172403d8a531432 0x26841d283fd088e 0x265c23e84750ace 0x7cc118865893f3))))) (q (q (q (q (w 0xf0c37485c91432 0x166c2f1801d0bea 0x23044d889bf0aee 0x25cc4af85d50e7a) (w 0x1fd43f185670852 0x1fcc037878b08ba 0x15f44e8495f8b52 0xec427683cf12be)) (q (w 0x11f44d0836b13f2 0x1bc3c5845d16ae 0x27643fe85a90fe6 0x4d423a8997133a) (w 0xf142598a5286d7 0x11742d48b5706d6 0x4d423a847d133a 0x159c4cb89a113b2))) (q (q (w 0x1ff4037878b0fe6 0xdae2e28566826b 0x4d62b385c50269 0x1bc24afc2e30591) (w 0x16b41fc82d30d12 0x178c2f481f30b56 0x26fc141859b0b3e 0x1d1c39e86ab1362)) (q (w 0x8dc03485a70bb2 0x14540a1815f0fd6 0x1fd43f18429008e 0x1a614f845d08ea) (w 0xc4c2f189c905f9 0x25ce312862d0bd6 0x15f44ff87250aed 0x7e433287fb12e6)))) (q (q (q (w 0x3dc25a8a091416 0x205c0228119023e 0x159c2e48a1900d2 0x2764037878b0fe6) (w 0x265c4ce848108ea 0x159a022c13506d6 0x169c5cc40698b92 0x1cfc22e829f0bb2)) (q (w 0x1a450c8a5d0d9e 0xf144848a09036a 0x101428683b1102e 0x11f44ce804507fa) (w 0x159c4cb89a10902 0x2764037878b0fe6 0x12f2022c13506d6 0x2f6c5ec83cb044e))) (q (q (w 0x265c4c0850f0a26 0x23bc3fd40698ace 0x205c5d783b101c2 0xecc1e583c51562) (w 0x1a41fe8bdb1416 0x26844c0850f0a26 0xdac3f98567132e 0x1302022c045026a)) (q (w 0x1a62b389970a92 0x13b444b88d91411 0x282c55681190986 0x143c558881707fa) (w 0x3dc28980db1302 0x159c4cb89a100d2 0x2262034c0450a5a 0x1be2d385a91682))))))) (q (q (q (q (q (q (w 0x4d646a89e10bc5 0x1ec45682090bad 0x10842238a430cde 0x2b4432082770b86) (w 0x4d42f585ed1132 0x11d444b88c300de 0x130c022852d08fa 0x286428684b50966)) (q (w 0x17144ce89d90b92 0x89e2b3899700d2 0x2419889451415 0x15f4313831305ca) (w 0x22b40cd82090bae 0x290c337807b0f36 0x169c21085bf088e 0x12cc23a863d0c82))) (q (q (w 0x172450c850d096a 0x159c03485c5133a 0x11429689a109da 0x265c11384f11412) (w 0x3e415b80d28413 0x1ac4344865101d2 0xfe40ad86f10fae 0x8dc11c823110b6)) (q (w 0x21ac21485990b36 0x14b423a88151122 0x172450c8143008a 0x1a42e2899d13b2) (w 0x1d3c50e87510ace 0x1f5c0c9839681a7 0xd74022852d02b6 0x3a44db885a81d3)))) (q (q (q (w 0x169c2e7864306ba 0x14b42c1858101a6 0x172450c8143008a 0x1b5c2b385c513b2) (w 0x282a074c7530cc6 0x15dc0f781f9061e 0x178c3a788e701d2 0x11d410485eb0c46)) (q (w 0x26742e48a19096a 0x4c2b380690b8a 0x28244d084ed0816 0x3a64cb822709e2) (w 0x175c2bb827b0b35 0x8264d688e7143a 0x28640f781f9035d 0x19ba0d7c5670b92))) (q (q (w 0x175c2ea88ad0892 0x6bc2bb88c10e7a 0x8243a785e9055a 0x2864022852d08ea) (w 0x17144ce89d90b92 0xade2b3899700d2 0x8c42cd872f0505 0x6bc3718659052a)) (q (w 0x178c15682d30be6 0x160c2c080d30bd2 0x3a444c85a9056e 0x13b4278840b1412) (w 0x21ac4d08013044e 0x14b423a88151122 0x286428684b5008a 0x17144ce89d90b92))))) (q (q (q (q (w 0x34e2b3899700d2 0x22643518a290c85 0x22b4040865b050a 0xec421084630f36) (w 0x216c3eb83e7046e 0x1740af8159088e 0x28644ec80d3102e 0x159c4d085c90b8a)) (q (w 0x11f424080450a5a 0x14340a189970966 0x1aac14240d380d2 0x6be501851481d3) (w 0x34c2b384450a29 0x16640f78be4844f 0xfbc461806f0062 0x10141d884ed102e))) (q (q (w 0x89c28a83f307fa 0x34c0d789d9133a 0x11429685671342 0x12d4259847d0902) (w 0x23fa037c069132e 0x2262069ca41046e 0xd742d385eb0c7e 0xd1c2cd85e31482)) (q (w 0x24dc51289dd0e7a 0x8dc14286a3119e 0x114296806908ea 0x26444b98896835f) (w 0x57c5588a0b03f2 0x22b404081af10b6 0x11241f484670f36 0x114296806908ea)))) (q (q (q (w 0x12fc07b81431432 0x89e4cb8567078a 0xade223802517a9 0x159c1e284bf044e) (w 0x89e4cb80690902 0x12042b384b7056d 0x226215bc99700d2 0x11042cd8a1f0a16)) (q (w 0x216c3eb85a7046e 0x1640af8159084e 0xadc25f83cb102e 0x50c50c848108ea) (w 0x27644ce82270762 0x159c2e485150b8a 0x265c034847d00de 0x166022852d1342))) (q (q (w 0x282c0ca81f90cc1 0x57c0ad8ab10fae 0x3dc04081af10b6 0x118c25f879b115a) (w 0xec402c8449087e 0x27640a1899d044e 0x17242e285151432 0x11429685671342)) (q (w 0x1bc4cb806908fa 0x16421e856680b3 0x89e4fb8898835f 0x15dc3938a2514ba) (w 0x15f450c899d03f2 0x282c0d783f10b92 0xf1425f8ab1003e 0x14344ec83b1102e)))))) (q (q (q (q (q (w 0xfcc50183fd080a 0x159c4d0806f00b2 0x265c034847d0902 0x1dda022c0450a5a) (w 0x1b5c46540598412 0xc6450a40698ea6 0x6be16f838880df 0xc141ad42b784de)) (q (w 0xe2618c895286d7 0x18da21fc9550731 0x12041f044458b5e 0x152612d89d28a17) (w 0x2a622b3c24916b9 0x10fa311c2a5174a 0xaec17c443f8632 0x19865eb88488cb7))) (q (q (w 0xf2c5248493097d 0x86c165830a8d47 0x1c965bb820b03c6 0x274a393c8d5112d) (w 0x178a0fdc1fb03e6 0x1b0c2f3472f8ab2 0x1d4614f87928d87 0x15f42f58af10bad)) (q (w 0x22823bbc62d0c52 0x1a543294817934e 0xe6c3d683c29197 0x236635582828f5b) (w 0xa0a477c29d15cd 0x157c4e946a18d42 0x2e1c1fc48ff8742 0xfb41f184be92a7)))) (q (q (q (w 0x1b344a882f892ab 0x1c940138b769323 0x26762618b5e932f 0x27a24d0c5ed0c31) (w 0x8b403349b7855a 0x272622485d880cf 0x144a4ecc3270f6d 0x7bc14149e1963a)) (q (w 0x280e24c862693f3 0x190a504c6b30aa5 0x20d42a84a0b8b7e 0x28660228a158a9e) (w 0xb2a50fc1ef1499 0x134457c4a2985be 0x15642f24a4d864e 0x214049878a94bb))) (q (q (w 0x1fbc04087969563 0x13a44a64ab19562 0xeec21b4af1808a 0x2c7622b85da95f3) (w 0x21225abc0931349 0x4342564b5f83f2 0x1fbc0a487d2970f 0x148c2a14b9990ae)) (q (w 0x2f562298434974b 0x1a325ebc29d0bad 0x2f661b28a2d945a 0x8f611e86550d39) (w 0xd4a5edc2c906ad 0x9240e943538592 0x2400686e097bb 0x2f7e3fb800f0fee))))) (q (q (q (q (w 0x2f8610381170621 0xd525f2c0e50a31 0xdfc59d4be785ca 0x2fae13685c297d3) (w 0xb2a16ec2dd17cd 0x11743b14be781ca 0x81c5bb4763836a 0x2fbe103831097db)) (q (w 0x21125f8c5ed0f45 0x108c03c4bf38776 0xd525fac0b90182 0x37c2894bf786f6) (w 0x2fee2d487f897f3 0x2ff630d84c30a9d 0x2ffe04d80970dc1 0x80c600c09b051d))) (q (q (w 0x26441c94c038552 0x11ac23683b09323 0x18a41f6821e980b 0x87c3164c078c4e) (w 0x301c3058499074e 0xb54209876a9813 0x18d42ea82610426 0x14523b5c5d70c6e)) (q (w 0x30362038c0b82b2 0x303e04c809d0dc1 0xa74608c57f0bad 0x2efe1c08bbe9827) (w 0x2d3e16780c9169d 0x194a60ac4c11299 0xdec31f468f8d1e 0x1145574c178c02)))) (q (q (q (w 0x56c2894aaf8a6e 0x1d2e3a585749833 0x166a479c5a911e5 0x18b43fd4c1b846e) (w 0x6dc18c8ae8983b 0x15644748648983f 0x132c26887b891d3 0x1f0426688969843)) (q (w 0x13743db4c219842 0xb8c5f34c23910a 0x3084611888c984b 0x12e41f18ab69843) (w 0x225426687be9847 0xc2406e82ca984f 0x11242a54c29861e 0x30b608d87f09857))) (q (q (w 0x1fca5a8c19316a1 0x243e487878b0372 0x1cf4617ca2b0bb1 0x30ce22988449863) (w 0x211261aca470aa5 0x16c56e4c378126 0x87e2b4821e95bb 0x1d7204fc09f1329)) (q (w 0x14c45c3475d801e 0x2e1e08f8bee932b 0x2dfa572c53315c9 0x14c42c34b7f8a62) (w 0x2fbe29687828b0f 0x2eaa47fc1cf11fd 0x72c11e4bab875e 0x301e4d38c06847b)))))))) (q (q (q (q (q (q (q (w 0x162a580c5631601 0x7240fd458b8ac2 0x1dce2b0877283f7 0x2e22400c4f31001) (w 0x1c0924b898a66 0x14ac5ea41238246 0x2df62958b7c824b 0x2522b3c00b0acd)) (q (w 0x2ce204ac6510cd2 0x1c0b04669804a 0x2e542ec4b39800a 0x30e6132893c97ab) (w 0x24f261dc5590aed 0x740ff4c3d8b56 0x31061dd8578987f 0x310e16580070415))) (q (q (w 0x1c6e38d8969146d 0xc3c18480dd1451 0x3116603830e9453 0x22a2623c3f30a31) (w 0x15fc4554c498ab2 0x313608e850a9897 0x21e2627c69703fd 0xc1a628c79b08ae)) (q (w 0x2843704c538596 0x15fc45340a18146 0x3400786ea8147 0x223a62ac8a10012) (w 0x8041834c578bda 0x316e06d835698b3 0x1e9a62ec11b0615 0x57c1ad4c2d985a)))) (q (q (q (w 0x22842f688a498bf 0x1bac2f6893898c3 0x3184004800d001e 0x3196161875c98c7) (w 0x2e2a633c4950c15 0x1a2c3644c6984b6 0x31ae27c854a8d93 0x15645674c6d87fa)) (q (w 0x31c62bf861898df 0x2f960ae8be506ad 0x51e0a381450cad 0x195a38dc71b16f9) (w 0x56c28a40fb81f6 0x31941be835898e7 0x28dc3268a4098eb 0x31d663a835a8c9b))) (q (q (w 0xac1028c650615 0x31e631086e298ef 0x9406d805d0dc1 0x31f60f6864098f7) (w 0x1904321860f0c11 0xba632082e90c1f 0xc3a63fc9990bc9 0x18b2013c027004a)) (q (w 0x182a640c3e907ce 0x46c3d34c838586 0x183c1398642990b 0x321e14f878a84e7) (w 0xc2a644c671189d 0xb0c3074c8b823a 0x1dc63b889c0991b 0x27064cc857f0aed))))) (q (q (q (q (w 0x1fba647c11f061d 0x133c30b4c918776 0x18da2c5cb010b16 0x16a42f6857f00b2) (w 0x182c24a8aac80b3 0xdec1ab460b935e 0x1ed429987a6935f 0x29ee53d86409927)) (q (w 0x50c23a86c30691 0x74a1a4c5150a1e 0x203a361c00f0012 0x21f4007800d0012) (w 0x325e0fc8844992b 0x1eda162c2c50611 0x213a64cc10d01fa 0x24ea64dc841046e))) (q (q (w 0x3276006800f0012 0x1ec43f580ff10b1 0x1ebc07f8846993f 0x67c3cd4ca19932) (w 0x340084ca38336 0x32764498c9c994b 0x1a32653c1f90cb5 0x7e442848d991b2)) (q (w 0x32ae08682fc9953 0xa1c141804d0a91 0xa744788c12995b 0x32be14e839691e3) (w 0x32c618c819d0729 0x31c659c2b905fd 0xd14028823e996b 0xb5c0ec4cb78686)))) (q (q (q (w 0x74a65cc5650422 0x21e208ac1150232 0x19044474cbb8126 0x32fe27e854e997b) (w 0x1fc44a681490ef5 0x15b42b486249983 0x242c0fc884e9987 0x8841554cc5850e)) (q (w 0x33262d48c1a998f 0x2fc05d82230555 0xaae18d8ae88447 0x169459685c700c1) (w 0x2ba624c850680c3 0x1a064238ca10d01 0x1b72665c0810fe1 0xdbc5454ccd8a36))) (q (q (w 0x134c26c86dc9517 0x26b42ea88df0b56 0x1341204ccf8c92 0x147c28d86e299a3) (w 0xa0c668828699a7 0x2a5e26c8a9699a3 0xc3a666c51f1999 0xf6430b4cd5822e)) (q (w 0x3366078848299af 0x240c1b0835f1779 0x1fc25dec29d072e 0x8043424cdb8126) (w 0x5c6035817099bb 0x134c53c848f11a9 0x2c025decbbd0dc6 0x30fc2bb4cdf864a)))))) (q (q (q (q (q (w 0x30a261fc57f159e 0x28742cd4ce1858a 0x33962018bc499c7 0x339e26984d91601) (w 0x26c41a38b090b3d 0x5343254ce991c6 0x258c62b8bfc99d7 0x18a25fec62f111a)) (q (w 0x2a445fe4ced89fa 0x171c4454a9192c6 0x16a4671864897fb 0x2086410868c99df) (w 0x2c6a678c1bd1245 0xd12296c52d034a 0x25320c1c9ef0306 0x11a42a94b1b8806))) (q (q (w 0x33d6152879899e7 0x153a5e3cbc719e5 0x1e6267bcaed1506 0x33dc3ea4cf999e6) (w 0x1c0423d4cfb8f32 0x17942f4868b0be6 0x1dec4ee82330296 0x11ee1b28a9b17b2)) (q (w 0xe52380c5c91299 0x1dec55586cd02fa 0x238c0c14cfd91ae 0x33e20c1c2bb12a2) (w 0x1edc0c881a109fa 0x1d7c65883951522 0x33f44a681830d9a 0x1fc41b2852d110a)))) (q (q (q (w 0x2692548c8470576 0x23fc08482ff002e 0x1aec11d82330296 0x2f643bd847b034a) (w 0x221c02288850d1a 0x11ee15d83651022 0x70446b8cf31299 0xa9431b87990ede)) (q (w 0x18a42f585a90eee 0xc643db847b09fa 0xc4c4b18317062a 0xd944238bfd1522) (w 0x32fa23dc7f110b2 0x32c41ca87b70322 0x65c67d88848eef 0x22240c881a50342))) (q (q (w 0x2c72548c19d0f6e 0x33340ec4cf9854a 0x16a45cd8a8f0b06 0x33fe084864a99f7) (w 0x1a12680c4611505 0x30ba681c383070a 0x31e2682c6d3135a 0x10845414c7988b2)) (q (w 0x3426359854a9a0f 0x194a244c4890bf9 0x6f449f45fd8d22 0x1a464448045129a) (w 0x192c0fe810905fd 0x5341a182590ca6 0x24dc35d83150296 0x1a344628cfd0ef6))))) (q (q (q (q (w 0x204444388691536 0x1902685c20d0576 0x1de2681cd0b1a06 0x2a6c3bd89dd0286) (w 0x340c2f588470576 0x11ec44786910fe2 0x2ff23bcc859108e 0x2a6c4ee85e50ab2)) (q (w 0x211c15d86410bd6 0x216423d888f06ba 0x33d2348c6910ef2 0xe5c022893f0382) (w 0x24dc4448a9b1982 0x5241a288e30d9a 0xd8c42382bb0fe2 0x216434887798faa))) (q (q (w 0x3ae24880ea8d23 0x124642382bb10b1 0x1edc4238ca100dd 0x17ac3b6406f8fe2) (w 0x1c0459286808edb 0x19042f585e708ea 0xd744f786b513ba 0x1edc650831900de)) (q (w 0x223c42388590d22 0x2a4424887f108f6 0x11742ec406f8fe2 0x12460a1892888f7) (w 0x153c2a884f51809 0x1a4615d877a8d03 0x2a4435ac29d1661 0x2164419888f0fe2)))) (q (q (q (w 0x27ac445492980de 0x2a6436688e30b8a 0x253414e8a9106ca 0x211c42c87f11252) (w 0x24a6447806f1066 0x27ae34686d716f1 0x1aec15c8cb50ef5 0x52c67542b98d1a)) (q (w 0x33fa65ac65316f3 0x8dc5164ceb8206 0x33d614e8286945b 0x8bc0ec8655002a) (w 0xaec1a182ff046a 0x1aec6538317062a 0x1a3415c89370d56 0x204444388691536))) (q (q (w 0x216442381f9008a 0x1fc215cc06f1066 0x12242f44ca7834a 0x1b1448a44898bca) (w 0x32f2362c1f91826 0x195406585e70bd6 0xa0c1438235002a 0xbfc18b838b03b2)) (q (w 0x1aac35d82bb0cb6 0x7e454d868d13ba 0x18bc408888710d2 0xd7c1b0835d008a) (w 0x20cc42388590572 0x195215cc92900de 0xa0a48ac08d010e 0xa744c84cbd845e))))))) (q (q (q (q (q (q (w 0x1b124c8c1f90576 0xd7415d86430b4e 0xa741c946c59322 0x22344b186c49323) (w 0x211c03788331252 0x32843f846c590b2 0x2534343818e9253 0x33ac32946878fe2)) (q (w 0x153c6838b4099ff 0x8bc67f4d038aa2 0x21a45538687046a 0x24c4a68811110e) (w 0x1dda343c8770fe2 0xaec67e81830d9a 0x1dde0de854e8307 0xa741c44cfd89fa))) (q (q (w 0x33f43db8ca1033a 0x1fc40c183630faa 0x1f520c1c8470576 0x22240a1814919e2) (w 0x2a440de87788713 0xaec4448687127e 0x1edc3f88389108e 0x60c18b83150632)) (q (w 0x1bc419884710b2 0x2c12037c6c50572 0x14b43f841839176 0x21644478365110a) (w 0x136466b88de8573 0x18dc131865919a6 0x235c598875f0ede 0x21a40d283650ee2)))) (q (q (q (w 0x22140228811110e 0x315c3f8888d10b2 0x223415c83250642 0xcc434242b9911e) (w 0x1c3c26f4389865a 0x8dc1a146878746 0x1de656c89ea8d8b 0x1a7c31082b5196d)) (q (w 0x27ae189852c8d3f 0xd9446b876f0ef1 0xa845468cfa8ef3 0x1de4598873d0ede) (w 0x21dc44585a911ae 0x221c43485c90b8e 0xd9444280451022 0x2a3635a88328ef3))) (q (q (w 0x223c02288590ef2 0xb8c60442b98572 0x329c15c4779980e 0x337461442b9910a) (w 0x315e089892c95b3 0xa841af85fd187d 0xe641ca85590546 0x235c3bf86cd0e52)) (q (w 0x1bc1778811110e 0x18a22fec859111a 0x145c300858f07da 0x29e422c8ac2987f) (w 0xad4261865911be 0x95c2f28b850c5a 0x17ac2be85810b06 0x80460385770d0a))))) (q (q (q (q (w 0x221c4348c2903de 0x2a6c4ee806f1022 0x2b0e42c877f0e52 0x244c22c845b1779) (w 0x32de0dd8176977b 0x2ef266bc29d1189 0xa7446b86cd0ebe 0x33761f98446977b)) (q (w 0x1222678c35d1189 0x7ec32c82bf0eb6 0x242c1418211009e 0x277446683990b3e) (w 0x2a6c32486cd144a 0x221c434855911ae 0xd841af82371022 0xa74306862f118a))) (q (q (w 0x15fc47a4cfb9116 0x2a6c512859e91eb 0x235c6184cff8ab2 0xa7422988c506ba) (w 0x171c2e2883310ee 0xc84667870c9863 0x114c2bf88c5064a 0x20cc2e488770bfa)) (q (w 0x2234408888710d2 0x221c4348bbc8e1b 0x21644468bbd9022 0xe2c489470d8e1a) (w 0x21dc2fe845311ae 0x1c3444688330b92 0x22140228bbc8bfb 0x222c2fe8859111a)))) (q (q (q (w 0x17f602288851862 0x1cf4561860117a9 0xe6418988d70ab2 0x1c362298cf11a0a) (w 0x2b0a5dec2011851 0x18a4561c5590c02 0x1b3426183950626 0x114c44588d711be)) (q (w 0x17f42e4887706ba 0x221415c80451862 0x19041898ac297ab 0x2b0e46b86cd072a) (w 0x18842d38a8f0dc5 0x122c1af89f10c86 0x237c561873d144a 0x235c2ac8a9b11ba))) (q (q (w 0x2164408888710d2 0x21dc229870d17aa 0x2214618888b0b92 0x1c3615c85fd008a) (w 0x1c344198cfb10b1 0x22140228c310bfa 0xae64428ca70572 0x17f619381bd0f6d)) (q (w 0x16a454c87431825 0x2a0c2a5470d853a 0x1cce39986368e87 0x3042561c3630fa9) (w 0x2b62390c57f0e42 0x30a21c4c06f0712 0x125453e4ad983de 0x24fc0de8ac297ab)))))) (q (q (q (q (w 0xc9c36b87b7072e 0x222460988f10e8e 0x13e46844ac3853a 0x18f4618cba90bfe) (w 0x2eac6844ca79112 0x33c65138628999f 0x284a682c5c91519 0x2c6436682ad01ee)) (q (w 0x23cc0e0895c9427 0x171c193888b0f6e 0x1b344198799072a 0x2cc446b86b5054a) (w 0x21641b282b90afe 0x1c34445495d911a 0x25342e485c51066 0x223c42c888d12ba))) (q (q (w 0x257627c854e8e1b 0x279e1b28cdb13cd 0x257266dc0f7061d 0x2a32683c55108d6) (w 0x2cc442c4a8d8b8e 0x181c2924d0b911e 0x3dc2be8713150e 0xb5c62286270c42)) (q (w 0x28dc31b848f0bd6 0x1a3439e876f11f2 0xc4c2d4836511ae 0x2044443878d072a) (w 0x21dc1b2853700de 0x2164546888b1a0a 0xae4685870d111e 0x17144a6470d8fe2)))) (q (q (q (w 0x14d2546c88b0f1b 0x279c48f81850d62 0x175c24783d90826 0x290411b890b0c6e) (w 0x20cc54685a9146e 0x233c4b489ad0e02 0x2a6436686cf0da6 0xd9429b888710d2)) (q (w 0xa743808832830b 0x223c38681850a6b 0x28aa0c2c2b910b2 0x28ac60846b186ba) (w 0x235c462873d06ba 0x1a02386c185111a 0x281c30c46818382 0x1a043db8327072a))) (q (q (w 0x235c3cc86cd0ebe 0x223444482a50afe 0x1c360c282b90e1a 0x180456685bf0711) (w 0xd7432086430bfe 0x1c342e485c7118a 0x16845824389830a 0x279e32086430bfe)) (q (w 0x61438688c506ba 0x21641c4883319f6 0x33021c4c70d030a 0xd8c03788d71426) (w 0x1f5442c87f10292 0x20cc68385c9037e 0xe24152829d0f32 0xe2615c88890e1a)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(19,101167351849095),(34,1835103),(44,4612231012812748980271),(48,626468995172747323093038760091),(51,7453178238195995861035),(52,203963165310993),(55,117660227911766),(62,11677712430),(74,1582191371073917348503010435743750),(79,932325396946477102),(80,932341339932188702),(81,136355146186857),(104,16980082805),(105,37782879826509344557883406),(107,116560246309013),(116,1950085030084952078),(117,10183021592041931055122),(125,1012654900665982928595003260938),(138,968367938397724810),(145,117659959230615),(146,1504255607157899278),(154,544999333163630674),(163,123615100178952994481725446),(184,56825417187140972093513867),(193,1026940026415120593),(194,1135024766324490272),(215,1135011021960085660),(227,80273610948643),(232,91819019944070),(233,94018043199622),(234,98416089710726),(235,227),(236,14905419600110310195234),(237,92918531571846),(238,95117554827398),(239,99515601338502),(246,136355885244595),(250,1612355193629237289),(253,247607957051772773401360482314),(255,10846928735012546469894),(260,15680218910243727097903),(261,95668787273862),(268,97318457368710),(271,15638003879),(273,62870562861605474578579596),(275,109417084843002236905455690),(286,163425616307353245215308726278),(287,10994736874783114616842),(288,10994736881380184383498),(295,1121521666105114777),(296,1053944579064430763),(297,1053937981860438154),(298,1053944578930204810),(308,8633918497494601515146),(313,9335169522660099391665),(329,14315123789751940145186),(341,544987235649716256),(343,16616688732438838669006218255830958086),(347,1135011021960126620),(348,123159665131606),(352,11289668611578937106450),(354,828762948898177171),(356,100067639189650),(357,102266662445202),(365,126034796609696959604080660),(366,102816753819818),(372,9335169522660099432620),(390,828762947891413043),(416,916185040805901156987932467227),(420,909790900363083818),(425,56826413423925238221193362),(437,6899906535768877908119),(452,963872581147607072),(465,14499591248083033849922),(478,842273746773524627),(479,16616688732437931974641507283949928454),(481,12027664488512367419398),(494,127243279833567804797796360),(496,968389382431228038),(508,1486230763086635018),(509,827043686533885356516693344326),(543,2029358041783033077782),(544,309517654766519280688571850778),(546,14020088509751536091181),(569,123159598211216),(573,1657384043010195473),(580,112443752373287389384572978),(584,1414215499172503607),(592,123616354679158742481960994),(605,968389381894357081),(626,1026940026482163865),(630,1121521666105204940),(631,1950150451093954574),(636,1121521666642092236),(642,1117015867454570648),(644,819754099772031030),(645,968387179649851526),(651,1139547610493149365),(660,29319698144468883111936022),(662,53330340937759),(666,117654120218673),(676,16616688737389691836617105506075492358),(685,170981843419186),(691,842273197621723275),(707,10551929453568162258958),(709,511805451490984385436834557390216818393122),(711,15638003880),(731,1441220604195176480),(736,138554371817676),(737,130307833036972),(763,63144820480378256014618095235520495650),(764,118761684885527),(766,68009973284952298555621433),(771,1657393389329047629),(772,136355885252788),(773,1135041810701648007),(775,9335169522660099391660),(784,1842027226665984034),(785,4612167947571941343249),(802,9335169523761154588851),(804,3473502),(805,14351864145614343323654),(806,4612167954170420625456),(807,14499438098204019736582),(808,14647012050793696149510),(809,14315123789751604543522),(810,14942159955973048975366),(811,15089733908562725388294),(812,15089887040847405711394),(813,1396148323836420134),(814,36573953894298677317672982),(815,1121530462936432840),(816,8265118744350733107257),(817,3547451),(818,36573953894298126085439505),(820,118211594018951),(821,3481873),(822,3514641),(823,7933036814230610911367),(824,14499591230488700059682),(829,3318043),(831,3383583),(832,125359426314385),(834,963869287847886934),(835,2434136767347830231678982132613144),(836,14647165183078376472610),(837,14794739135668052885538),(838,3539038),(839,12064621012759039246370),(840,423371354281533466),(841,229255959691314),(842,3186987),(844,3219787),(847,67963150223592884314586267566001717282),(848,1445681871819456550),(849,968391031765778567),(850,1657384043144413223),(851,2482270),(852,14315123807345938333762),(853,3547439),(854,14757656497436332810258),(856,16979435581),(857,1026944424327389391),(858,563001634427625504),(859,1914056233065988110),(861,3547447),(863,7969961829225159319755),(864,13652221056708732870754),(865,8412526040113959207050),(866,11585037196439035723823),(867,1117005962520502327),(868,11695686131284848214050),(869,80273610948675),(872,3088705),(875,3547457),(876,3318099),(877,2028448957264014187361744988487686),(878,14942313105852063088706),(879,80273610948709),(880,80273610948638),(881,15052993570294320398402),(882,702641815480746012),(885,1116972981198831736),(886,3187019),(887,1053922586415644778),(890,3023183),(891,139103992914077),(892,3514703),(895,13761721467540317995042),(896,14362730591),(897,10551929453568162258970),(898,1711436585998573660),(899,3468343687822224605201),(900,3449175),(901,3514711),(904,307039356319737415769300418588),(906,1121523865060548665),(907,122408203798455938494070850),(909,37782879903088682245521440),(910,299616552193190518950048956448),(911,3514721),(912,13873608934620694151229),(914,6863013049819341144198),(915,13873068559290258423896),(916,3449191),(917,4464548966684518973472),(918,199568609050672),(919,203417436643410),(921,114857140314784725191172156),(922,14094147731),(925,4612231017761222754398),(929,1026944424058912921),(930,95668787273865),(932,227056936640594),(933,522474737956962374),(934,3449203),(936,837748699420827695),(942,1026919683100868776),(945,4464548966682371235857),(946,1441184320109936669),(949,4237642504136466479389822913818292476390613026),(950,203426094538802),(952,563016480183779388),(953,299613226909222224783682666530),(955,123709554925721),(956,9298280534813504331943),(957,423371354281492506),(958,563013732344250460),(959,3440734),(960,1053937981860438171),(961,3506270),(962,116010759078035),(966,15772336223),(967,1139547609419415733),(981,684627416971264024),(982,247614002861602096447494873094),(996,936862535503691847),(1010,563008783602286640),(1011,1121523865061089449),(1023,203421664428114),(1024,136904298930378),(1026,819735405792378934),(1028,837749804301860922),(1029,486432744248049696),(1031,927821796849270862),(1033,1135006073687965820),(1035,15369437304),(1037,9335169523212539822280),(1038,125903880405126),(1040,423371354281426970),(1042,139104597393617),(1044,13892796555),(1048,117661972979891),(1050,9187505493132019638479),(1110,1008901983707070513),(1111,13429788191944845393964),(1112,11678122033),(1113,14429692051),(1114,1504255607157899334),(1115,24025825347),(1116,24025825315),(1117,1026940026280878283),(1118,1657420330048626768),(1119,11142049619144025038865),(1120,3383655),(1121,136354475090016),(1122,51681073430560),(1123,3449209),(1124,3088753),(1125,11031603344631304355874),(1126,3481903),(1127,3383599),(1128,3088687),(1129,1585320401054597151),(1130,206716307144792),(1131,3383390),(1132,423364756406353958),(1133,544999332895195192),(1134,436900847076114464),(1135,436900846807679008),(1136,544999333163630662),(1137,3383611),(1138,79171347423262),(1139,3481959),(1140,58830180892710),(1141,66528238878808),(1142,129207180632271),(1143,1441182120482701337),(1144,544994932298211360),(1145,563008784273490000),(1146,66526762369072),(1147,1026937277300465809),(1148,3547423),(1149,1360117327257264170),(1150,2515288693821595256373964144181282),(1151,29922832695026112912244742),(1152,103366643761179),(1153,175925618925600),(1154,232747236229651964539936358414),(1155,13208693013374449762374),(1156,8412683683694915035271),(1157,11142315338119512449038),(1158,91280762353385084899541006),(1159,15033565217),(1160,13577348622738778431536),(1161,124523823969273488976773152),(1162,122406174417886809864421391),(1163,1441220604195176496),(1164,109962371203209),(1165,118211527385238),(1166,4464598511777978187824),(1167,4611951757196500664346),(1168,1891538234929102862),(1169,125359426371738),(1170,247617025508219547944967749660),(1171,1121523864993988761),(1172,963870386016665623),(1173,1139513522008596634),(1174,963850593868234838),(1175,55314591967526261657600136),(1176,3481935),(1177,3449143),(1178,86322065752122),(1179,3416379),(1180,1134987379708313724),(1181,1008886590141939808),(1182,2028448957264014187371642338213922),(1183,1026944423991443609),(1184,13893214362),(1185,1914056233065955342),(1186,2066283060075646033934),(1187,1396217593001721878),(1188,101716503879814),(1189,138552827412575),(1190,14362984543),(1191,7822338331537795268742),(1192,3383607),(1193,193141618486400868163327705094),(1194,128107534688406),(1195,199018786103370),(1196,2072805),(1197,2810143),(1198,1121521666641985696),(1199,134702389682322),(1200,423364756406321166),(1201,1117010367546572857),(1202,1396148323769171990),(1203,139104597393612),(1204,3416445),(1205,3514655),(1206,1121530462063755417),(1207,1117015865104793657),(1208,2434136757675242939008448914014232),(1209,616564265231091863081573466134),(1210,118761685434515),(1211,824241204979908742),(1212,3383631),(1213,117659421892654),(1214,15369683039),(1215,113261375381550),(1216,14094557323),(1217,138548934582331),(1218,563001633689305117),(1219,1261643),(1220,1135035759427665981),(1221,196820702117926),(1222,136353267253343),(1223,136353804124255),(1224,175925887434799),(1225,614054529363309102598229131288),(1226,12617969311018801094687),(1227,6863013049819341144207),(1228,15704285214),(1229,128657893646432),(1230,118207567044679),(1231,134702658117778),(1232,1693422187489067064),(1233,136355885293748),(1234,423355959239426062),(1235,16711983288),(1236,1117018616703426774),(1237,842274297670213779),(1238,3481969),(1239,1139513522210095258),(1240,3383659),(1241,563016481056161866),(1242,1666395640378646583),(1243,1666430276807368786),(1244,94905289007684416478355482),(1245,1855513835956600849),(1246,972895727079022663),(1247,3383667),(1248,1612417317579571230),(1249,64987400504012844940984455),(1250,203966655561808),(1251,1026938926702100680),(1252,202324166148144),(1253,65289669010057027776749704),(1254,1855549573910167608),(1255,226503422312480),(1256,1135044010866049236),(1257,2028404384168011861222355525255174),(1258,2170465435547780508135207559380998),(1259,1693419986251063352),(1260,963853891261874233),(1261,138555109056542),(1262,3416435),(1263,14429667475),(1264,139102516641946),(1265,1117021357562339383),(1266,1630414672786972770),(1267,1139547610694729916),(1268,1666400589724663858),(1269,101711335620639),(1270,1896046233139953702),(1271,1396148323836420118),(1272,1630361895557636173),(1273,136349642858551),(1274,9150422825756194070571),(1275,1630371791766306890),(1276,1360178899908419626),(1277,1612342547366469679),(1278,1441218404903419936),(1279,1657381843986931729),(1280,206716306915384),(1281,1121523865128444088),(1282,16980476021),(1283,16979501117),(1284,8412728726289198473376),(1285,139101979771053),(1286,1666385743700254775),(1287,1364657214526783544),(1288,226503153811488),(1290,1121521666642010272),(1291,136903694680169),(1292,1121521665433665631),(1293,14094393491),(1294,3481963),(1295,100615380688935),(1296,100616656593031),(1297,1139547061006139604),(1298,3416427),(1299,134704537428114),(1300,851282596503937190),(1301,16980082797),(1302,3948026603128125538351),(1303,9298280537014742220980),(1304,1135020363916157006),(1305,129206710821018),(1306,139104865624269),(1307,1711436585058926652),(1308,8412728726839155613899),(1309,68917073721256414755258518),(1310,68917073721254765286047891),(1311,1013428127551529110),(1312,1657393389530382384),(1313,936862535503896711),(1314,6752310067380087865478),(1315,1026944424662982860),(1316,968389382498336903),(1317,68917073725762763497234582),(1318,544983386889125913),(1319,4612231002366314741810),(1320,129758144315562),(1321,9298280534815652085960),(1322,136903694032953),(1323,824256600021844102),(1324,226506643734576),(1325,1049464071731683532),(1326,203417436643378),(1327,76473192193791817114255532),(1328,1026944424327340192),(1329,15101141152),(1330,139104060383445),(1331,14564368586),(1332,119311374639250),(1333,1013422079767593006),(1334,12986944728738331623441),(1335,15772262554),(1336,6715398548333900587023),(1337,10551929440923711389721),(1338,828762948898046099),(1339,563016480183746616),(1340,436900847076180000),(1341,16980541613),(1342,128656954998988),(1343,1441220603993653277),(1344,1013428677710037149),(1345,1026944424662892697),(1346,134702725243050),(1347,86441664356061815668711446),(1348,5756068777307792465944),(1349,15089999657227509891106),(1351,202317388062793),(1352,117653515804703),(1353,102815746965565),(1354,1657384043480358991),(1355,106389936675054051289276448),(1356,1441220604195110944),(1357,3407966),(1358,4612122919274195189789),(1359,2150183021712667094620374800023562),(1360,1855551773738893372),(1361,454634856505791655805331191643960242651202),(1362,1441220608355950633),(1363,423370803921633306),(1364,4464634542775094411344),(1365,423369154989801494),(1366,118761685926023),(1367,53332488683545),(1368,113259361722383),(1369,15101198369),(1370,1950088878576943126),(1371,972895731106562248),(1372,118211594469465),(1373,1657384043010449456),(1374,9187577552375861928136),(1375,136904298914000),(1376,828762948696916136),(1377,4564072061724815751704728582873120),(1378,16617114724944771795730637837180223498),(1379,130307229155533),(1380,1654811),(1381,1053955576193826954),(1382,1053959974777635020),(1383,196820702347334),(1384,139104865845460),(1385,950360688727310483),(1386,10551929440373620023313),(1387,15772303565),(1388,837770698043064359),(1389,96723400166658868873986080),(1390,111611974123661),(1391,15772115083),(1392,11437373169657520209951),(1393,1504255607694811210),(1394,10551893412126692425745),(1395,1441182120549810201),(1396,9150688561780017922200),(1397,123709018054801),(1398,123708816728209),(1399,123616539322239865447612450),(1400,136903761969247),(1401,423370803787333661),(1402,175933739204640),(1403,1445722007819452472),(1404,12322848427437078470670),(1405,931005871208383140415272714336),(1406,145657470096019569166547312004427082432546),(1407,100615380738099),(1408,309517956149306867213540851746),(1409,1486230763086635051),(1410,14363033802),(1411,1657393389530579024),(1412,614427),(1413,1261651),(1414,679963),(1415,12617996333166656446486),(1416,65288783422205408773849233),(1417,103366643630131),(1418,14094573773),(1419,1139547610627612876),(1420,423355959239458838),(1421,129206979223647),(1422,1657381842778980369),(1423,118761685827607),(1424,139103993028781),(1425,203426093613138),(1426,1720347),(1427,972895730904776839),(1428,139104932552885),(1429,680011),(1430,1139539913509281979),(1431,972895730502123655),(1432,563001634427633696),(1433,468418345470132256),(1434,103366642786331),(1435,64080005226082965445083276),(1436,102265051635847),(1437,846779546498138282),(1438,13355924648406880313355),(1439,534854176828931903333271257224),(1440,139104865845465),(1441,13873608934620693921833),(1442,103366643826845),(1443,972895730301067417),(1444,12322848430735546228806),(1445,67963555842068352477073370509482319890),(1446,1067481768373346442),(1447,1378133375638200343),(1448,86441664338046867269173273),(1449,61147003124510512691757204122886537282),(1450,1855549574715605080),(1451,3468343696068628963350),(1452,114852565094394337404878905),(1453,13652112894997371207764),(1454,842273197286178962),(1455,1008906378531954727),(1456,62871706699349633019265160),(1457,206716575621208),(1458,2150183023526277184971203076702218),(1459,202318260568144),(1460,8412683688093364576391),(1461,846779545692643467),(1462,1058449279075721355),(1463,139103993176251),(1464,15772336333),(1465,68727597678680),(1466,1666395639304904723),(1467,837770147146154130),(1468,117570471193471488694116358),(1469,175934275977248),(1470,1585320401323024416),(1471,1540278906014392339),(1472,9298280534815652061385),(1473,14363033675),(1474,63778251849810),(1475,968374537145409671),(1476,56831271407082358641471464622040301599),(1477,2028384577127457100133599765872650),(1478,846779546028163211),(1479,1121520016703463627),(1480,1121523865061097589),(1481,1062978719843696715),(1482,139104597016685),(1483,15906521293),(1484,927843788289327131),(1485,13577366647034503503951),(1486,53199119357155448965939336),(1487,1013428126947156118),(1488,1058465223806673098),(1489,1116992766971658265),(1490,106390084249006641569333277),(1491,1116992771535577142),(1492,14362992845),(1493,139104932790485),(1494,112443752373287389384835154),(1495,9335174026262411313352),(1496,123615100291544634567647238),(1497,1441220608355901472),(1498,14020966716625668972576),(1499,1441184319908610073),(1500,102816485294234),(1501,123708950970513),(1502,6863017558368784343209),(1503,139100771664029),(1504,139104596959411),(1505,129207180640463),(1506,1654931),(1507,68917073685200126589739153),(1508,9334894762398818926739),(1509,544983937181933600),(1510,7637771781922016583734),(1511,103366643761299),(1512,61661120465599488792330378),(1513,1360112928807854094),(1514,1103510565862097100),(1515,202317388120111),(1516,563001634427650090),(1517,6936818044912748675218),(1518,842269349062525062),(1519,98967590600734),(1520,824256600088977543),(1521,231454177771558),(1522,111063292403859),(1523,116010960453811),(1524,9334894774494990540970),(1525,130307833036971),(1526,6863013050369096958087),(1527,28723388447),(1528,1134986279055695888),(1529,927841584635502646),(1530,435806883542358030672054009992),(1531,1139513522210095274),(1532,10336002195),(1533,128651249950750),(1534,117659489091670),(1535,788210208870621214),(1536,6494042137350181625991),(1537,788223404620783751),(1538,1026944424327389329),(1539,136905573728423),(1540,9298280534813504340135),(1541,13557276811),(1542,15771869323),(1543,932325396946477086),(1544,202318260568112),(1545,202318260568111),(1546,945869184734249055),(1547,1139547610761617589),(1548,14094393501),(1549,13355929156955920621615),(1550,1044953873154768926),(1551,436900844592824345),(1552,1117015867252736089),(1553,1049457474863251662),(1554,134704335896755),(1555,8634085116382599127127),(1556,837770698043064486),(1557,15101263953),(1558,824241750708305944),(1559,1657463763710378032),(1560,76473745672681270789456079),(1561,927841585306673206),(1562,8412728725739174199456),(1563,7600878243190485016591),(1564,18112759891526742782501747786997104674),(1565,196819762872358),(1566,18112901908010467452966108524538298402),(1567,9335173998771600531624),(1568,1612345847042400294),(1569,6862999541770848895143),(1571,14094123083),(1572,138554169589859),(1573,138555109113961),(1574,968387181864444038),(1575,14462490573459618586630),(1576,1008919575893114961),(1577,56221839838157080735432850),(1578,1116991675178483832),(1579,64684283546847403920375894),(1580,6789226075725204103318),(1581,846779546229465235),(1582,968375087236792473),(1583,102816283967627),(1584,138555109974133),(1585,9298276004824792498293),(1586,8412557571359201657000),(1587,138554908500148),(1588,2028392006581302911773276692037642),(1589,1121521666642018508),(1590,9187505493131415642315),(1591,196820702421062),(1592,206716307144760),(1593,13557522589),(1594,68915671624569631903293594),(1595,68915671629080378624761991),(1596,2028481146123219314910669719347234),(1597,85222285762590),(1598,1139547059328090291),(1599,1666460512772571166),(1600,136903225057464),(1601,9298262511619103187123),(1602,968374535332282392),(1603,79168125919262),(1604,2028374673607142817089751238328326),(1605,968375087236792467),(1606,626472621913141532150424035500),(1607,968375087236694151),(1608,113255536713758),(1609,113259898986520),(1610,927840490828922958),(1611,927841584031326247),(1612,963853886832238615),(1613,8633913996085943459883),(1614,1008905284121591904),(1615,963872585039691799),(1616,963870386016215063),(1617,1008885483583037465),(1618,564555065922452710034360025104),(1619,76473745632147224137424982),(1620,1116992771199459367),(1621,11437373169657520111647),(1622,3367548648892260790728930442054176270729756678),(1623,175925887361056),(1624,1441184869798633497),(1625,11437247068317056942099),(1626,16616688732437931716369072554770653190),(1627,6936682921528952758412),(1628,14905496164052754554914),(1629,8265069139324829949967),(1630,11142099159290017587238),(1631,136904298463385),(1633,16711983320),(1634,91282533276818569756532750),(1635,101716705263788),(1636,13356005718149585920047),(1637,963817602411536399),(1638,122408351372412926619615298),(1639,9335174022963675201743),(1640,747805852612901954708832616486),(1641,123315045737123898500644930),(1642,828762947891437703),(1643,51681073422368),(1644,7896156809390994923666),(1645,101167352037399),(1646,936862535235256395),(1647,2535600814892293826818421094252578),(1648,837770698042949779),(1649,1914089222441812010),(1650,15772278931),(1651,2535600814892773518725530872250402),(1652,15237492543924315054122),(1653,117570471175457090184601610),(1654,1121530462734844057),(1655,563008783870836778),(1656,9187451443888774381714),(1657,1013428677307007121),(1658,166029410222094),(1659,8412728695499181465745),(1660,202317119479825),(1662,136904298438809),(1663,58830180925482),(1664,8412728726838752960665),(1665,9335169519364047372441),(1668,1026944424595849423)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2501412,get4 s2501412 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2501412 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe5c366855919d1 0x2b0c2d3864306ba 0x222c3808833046e 0xae40c283890f1a) (w 0x1c061c4894d10b2 0x33a44d686a50505 0xe5c36686d3119e 0x30c432046a5846e)) (q (w 0x169c352835d0e1b 0x171465388331116 0x22344a688890b92 0x61415c88590e02) (w 0x6161c485350712 0x61415cca910fe1 0xe262f687e0830b 0x31d229ac24916d5))) (q (q (w 0x2cd417d46a582b6 0x194433b81508e03 0x2f23c6c0cd0cef 0xe7c2584a1395ea) (w 0x1b241bb4a8d8736 0x1b261ba87d286ef 0x19da561c3150ca5 0x18b257ac089011e)) (q (w 0x14a259ac3b10b1a 0xed61da84c9089e 0x1e5a294c4cb0f41 0x14a25b5c45d08a6) (w 0x235c4dd45298102 0x30c603a83b09377 0x1eba61bcc370fd1 0x1e9a5d1c9f31746)))) (q (q (q (w 0x40624e8ca10202 0x1b0a622c0930319 0xcd409e46c3801a 0x7e44b04ca7807e) (w 0x330622988de92c3 0x33a63d0831b0f21 0x168e03285a31699 0xc2255dc29d1575)) (q (w 0x126c07a4b4d83a2 0x79c1644cfb81aa 0x341e24d80d69a0b 0x342e290851d0dc5) (w 0x185a277c4ef061d 0xc3a686c5650ac2 0xa1c1cc81ef0626 0x118c03a80ba9a1f))) (q (q (w 0x1cc0bb4d11849e 0x3463289ae9a27 0x345e5458cd29a2b 0x3296004800f1949) (w 0x344a68cc5ff0c51 0x3c40b94d1b870a 0x347e07781369a3b 0x3486077838302e9)) (q (w 0x348e0ac8155101d 0x229a5a6c1d51699 0x2ec466949f593ea 0x2c461978b109a4b) (w 0xa22088c6750221 0xa7415546758d4e 0x349e16b86368d4f 0x18a2694c06b0175))))) (q (q (q (q (w 0x114c3f24c839906 0x34b60d889849a57 0x34be0d881b90f11 0x3102698c1130dc1) (w 0xeec2bd4c4183f2 0x34d62d4887e9a67 0x211269bc3790d09 0xc6c62a46c78d8e)) (q (w 0x6c457945098a12 0x132422788de95e7 0x87610e87449a73 0x1d1605c806b0dc1) (w 0x111a59acbab1669 0x11dc36d4d3b80f6 0x34fe13386c29a7b 0x229a6a0c1f91875))) (q (q (w 0x31c44314d4398e2 0x1fec0a489b89a8b 0x351e43188ab0fbe 0x1e4c3cf80d30f45) (w 0x46c59f8c5c9a93 0x215c04987ea967f 0x1fac06987fc9a97 0x6560ca87d681a7)) (q (w 0x35363c981490f11 0x6de0d281b70f4d 0x353e0cf81990f49 0x353c3d381ab0f89) (w 0x1ed426e88809a9f 0x354e26e88629aa3 0x32923c7c32d0f1d 0x13744554ca58f3a)))) (q (q (q (w 0x354c3d84d558f86 0x1ed45cc8a729aa7 0x356629187de9aaf 0x356e3e184cd111d) (w 0x1e9a6accd591155 0x1e1a0d1c1a3036a 0x68e0d1878b033e 0x2c3a0dacd351105)) (q (w 0x3fc3bf8b190e12 0x20c2587c4cd033e 0x56c60c835713c2 0x130401783e09063) (w 0x1c40bc44c1861e 0x351e6a388a693c3 0x22a21c4c38911a9 0x1b8a6aec865046e))) (q (q (w 0x357e22c845b09aa 0x1e145bb802f0e49 0x12f46b1c4bf1ac3 0x359e1ae81749acb) (w 0x35a63d08bf111a9 0x35ae3ae800914ad 0x15fc4e6c8d71399 0x18242df8bd49adb)) (q (w 0x29d25eac6410c86 0x30246144a758226 0x15fc4ff4d6f934e 0x35c6017820a93ff) (w 0x310e5608c431851 0x1b026b9c45d1481 0x16a43be46c18ab2 0x35de29187049aeb)))))) (q (q (q (q (q (w 0x2d326bcc47b0f41 0x12041654d7b880a 0x309e613888a9afb 0x35fe3d284cd0fa9) (w 0x2e405f83eb0085 0xbb61768cfa8087 0x4021f5c1c91971 0x14bc57c410185de)) (q (w 0x37606e8c5a8a5f 0x2e02295c52b152d 0x72c5c54a978752 0x2e060e58c6895f3) (w 0x33da5c5c1bb178d 0x7341574bc78376 0x2d5e2998b56855f 0x3022418c3811061))) (q (q (w 0x156402c4c09934e 0x1de64d3877880b3 0x2a5a383c5330e0d 0x16e40304a9787ce) (w 0x316e51888d480c3 0x2b2a634c45d1ad1 0x2b2e28984830756 0x145265cc1ef060d)) (q (w 0x99c1294cf79af6 0xc2c5f384c084cf 0x2f9e2d488948983 0x33ee3d084d10f0d) (w 0x35a64e68a771895 0x1e9a6bdc19b0f11 0x64c3f04a899512 0x60c2a84d818ffa)))) (q (q (q (w 0x360e08b81368307 0x35ee54481931af5 0x14ba6c2cb410a9d 0x2a344344d8788ae) (w 0x304446488d4951b 0x362616381d49193 0x216a09ac5590269 0x1ab26c5c8590996)) (q (w 0x1dac30c46ad8006 0x1e6c0ca87f29b1b 0x132c44741959a5e 0xb545c04d2f9132) (w 0x18dc30c821100aa 0x231c2bb85990b36 0x1d0446089b112d2 0x17b42eb873d0e7e))) (q (q (w 0x20ec2bf85a90ab2 0x1cfe41b883d107e 0x1d062bb801d0f59 0x2c7a6c7c1930fad) (w 0x17bc3d64b1f8766 0x1ba637483c29b23 0x1bc634486f107f1 0x2ef26c9c05515f1)) (q (w 0x2c043b54bbd83c6 0x1fbc22b80d29b2b 0x2ac43fc8c870f16 0x365e0a4834481a7) (w 0x36662358a470a9d 0x1fe26cdc6ab1215 0x69c3c5490d921a 0x69e6bd8a890f8a))))) (q (q (q (q (w 0x3272544cb951821 0x35ee3428c550996 0x1fba6cec1ef1381 0x169c4644d579aae) (w 0x218a6cfc5eb0c86 0x7bc4c54da19b16 0x287c2bd4da38766 0x12fc23a83b30bd2)) (q (w 0xb1c6454a1f897a 0xb441078b809917 0x17942bb859b00aa 0x16a42ac89b30c6e) (w 0x15fc41b873f1076 0x1d7c4df89b11182 0x17b446a876112d2 0x16a46bc473f907a))) (q (q (w 0x237a3b0c8ab114e 0x20de3bf88c718d2 0x219241dc559143d 0x15fc4d04a1f96e6) (w 0x235c6aa875f18d3 0x4744ba4d799ad2 0x3696229852e92eb 0x1eac6d3c3271795)) (q (w 0x36ae1ae8cd69b53 0x240a6d6c29d0505 0x2d8c3e14daf8dae 0x35e446b83270ebe) (w 0x36c622487c896c7 0x36ce163811d14ad 0x35e439d82d519bd 0x1ea43d985ed19ae)))) (q (q (q (w 0x134c26c8d550afe 0x337e03e8b6309ba 0x1eec3df85a90ed5 0x134c6aa88b71172) (w 0x1ca430a861309ba 0x35e45b1873d0ede 0x337a3b5c8d70efe 0x1dae3b585c7036e)) (q (w 0xef25b1cb731271 0x32da4a4c9ab1292 0x2a741c4893500d6 0x24f21c4c8d70ebe) (w 0x17bc2d6893590ea 0x209c45488eb1822 0x343462d85c50712 0xc8422c845b06ba))) (q (q (w 0x330439e875f064a 0x35a446f8cd7106e 0x1f414e833911ae 0x20de08989488713) (w 0x25260d28b730ff9 0x1dac41b8b630712 0x1d7c2e48c5a8713 0x25241c488d71982)) (q (w 0x207c4388b008713 0x17145b687d296c7 0x2d8e6968d7516c6 0x9945b188271269) (w 0x184c19285d70ac6 0x14e422984590c2a 0x244c481835d05aa 0x1364269829d19ae))))))) (q (q (q (q (q (q (w 0x235c39e86cd00fa 0x184e08d89768a73 0x132c41b8539125a 0xa742bf85da8a73) (w 0x1cf403e85390a7e 0x14e61c4876b11ae 0x222c2bf85a90e75 0x18846698704906f)) (q (w 0x317418983991a86 0x73c1d0855f055a 0x12f423a85e30bce 0x2ecc2f688370236) (w 0x1b3426c84cb0986 0x277446b876f0ebe 0x46c41d48379536 0x171c41b8d2f1152))) (q (q (w 0x2a6c4ee84c30a6e 0x2c0241bc77f0e52 0x350c40f887105aa 0x35d431a8b430c72) (w 0x1cf426c84d30bda 0x1ff446b876f0ebe 0x171c29f853b034a 0x1dac1c48539106e)) (q (w 0x18841b088c48713 0x123c36e86e303b2 0x15fc45b88b911d6 0xc8422c845b1a1a) (w 0x29e43af8729064a 0x235c3bf8d6911be 0x14e61c48a1f1292 0x14ee18880e516ed)))) (q (q (q (w 0xecc3bf87291315 0x12f429d81ef097e 0x132c0c2811b0986 0xe261c485390ed6) (w 0xef61638a450779 0x14e61ac837f1a29 0x14e629c82451a29 0x7545b682450c1d)) (q (w 0xd641ab82c70586 0x19fc0c641d58702 0xa7422980931226 0xd745ca8c128c6b) (w 0x23ac462873d0bd6 0x1f431cc29d11ae 0x20a46a8476b8712 0x3dc26e87a70c6a))) (q (q (w 0xec241dc15f106f 0x244a1e2c3c51282 0x114c049843712f2 0x1e9c23e83c51aa2) (w 0x12f426e87bd053a 0x14dc61084bf0766 0x1eac41d815f0986 0x1dac26e8c211b66)) (q (w 0xf160db807d0a6e 0xd5c12682451919 0x1f46d5838906b2 0xd5c16381d2848b) (w 0x46c62b483b86b2 0xc1c46789f8926b 0x1b0c1cb832f0d9a 0x22241ae837f045a))))) (q (q (q (q (w 0x36cc41d835b135e 0x91449a8977058e 0xf1403e829d0712 0x25da122c76b0996) (w 0x9140af893502ba 0x9161e2876b0996 0x6c41c481d50f89 0x1f120eac245034a)) (q (w 0x54c370415782ae 0x6940ea81570f8a 0xe5a0abc2450362 0x18d43da41d58d42) (w 0x2f2c19387a71052 0x91603e883701ee 0x46c0c284cb0c71 0x55c03e8389048a))) (q (q (w 0xc842b18c38848b 0x116445b88b9064a 0x244c39489031826 0x1dfc66b86cd0e7a) (w 0xf162bf829d11ae 0x612111cd1b0445 0x18e426184cb1aca 0x55c1c4824500fa)) (q (w 0x118c68e83b082af 0x1ac04c822308ce 0x1fbc22988f48447 0x243c3e287f70446) (w 0xa740d881a5036e 0xe2429b81570322 0x17bc475415780fa 0x23d422d83c509a6)))) (q (q (q (w 0x6ec09b4223853a 0x88c03e424581da 0xf161c1800e8447 0x3b401f8d1b02ea) (w 0x1f1408982450c6b 0x1b840db890f0fee 0x64429b89cd0626 0x69447a853f0afe)) (q (w 0x55c14e82230362 0x6120abc07d0712 0x14fe26184cb097a 0x18e606d89350f55) (w 0x6940d881590f89 0x1dae0ab82230d43 0x1dac37081550f89 0x55c11181a50362))) (q (q (w 0x25c4d2878a82af 0x3dc182828f00f6 0x1dae3108d0a8447 0x219c3e9883788b6) (w 0x237c53c8d0d101a 0x233e46b875f1982 0x21a4443876b16f9 0x1dae43b87d51022)) (q (w 0x1dac25f8da3061d 0x233c26184cb09b2 0x88c1ca83130642 0x1b3438c87290b92) (w 0x235c3bf8291054a 0xd741c08249118a 0x88e124835906b6 0x1dae25f8da316ed)))))) (q (q (q (q (q (w 0x196446282651821 0xc8424786e30c42 0x22e46b688eb064a 0x1ca439e857f116e) (w 0x235c3af8d0d0efe 0x262c0f78b76919f 0x116422d88ce9293 0xd02467c8df14f2)) (q (w 0x101c23a87bf0ab2 0x2c6428a851307e6 0x3dc08d87a71aa6 0x1dac54d89dd144a) (w 0x130c3bf87290016 0x233c265818509ba 0x88e0ab83890446 0x1dae3bf87291291))) (q (q (w 0x252607b8b191859 0x252425f83b30ed5 0x130c26584dd030a 0x50c005815f119e) (w 0xc4c62c42238446 0xd741bf8395001e 0xb1c41d8935135e 0x1dae49687b71112)) (q (w 0xe541898c8b1699 0x13743b5883b06ba 0x235c36688cf0996 0x12fc6d1853a8ed7) (w 0x1eaa49ac11d0a7e 0x13740c289350c26 0x1ca446784c30996 0xe243b586138efe)))) (q (q (q (w 0x25da3b5c22302ae 0x233c26584dd0c72 0x13763b5822302ba 0x88e26e82230c25) (w 0x13760d881a50f89 0x14d4309c1a50dc1 0x137229ac4dd0702 0xb7c170819102e2)) (q (w 0x6944e041718596 0x1dae0d287ee8c73 0xc2c07b8b0b0959 0x132c29b890f02e2) (w 0xc4c3c1870b030a 0x233e0c284cb1ada 0xc4c2bc899d1ad9 0x5c45bb830b03de))) (q (q (w 0x5c63bf87290afe 0x8040d28d1b17bd 0x137429b890f0322 0x252648d83cc926b) (w 0x14d4467811b02e1 0x184c29b890f036e 0x14d61c0883a82e3 0x44c53a8935061d)) (q (w 0x14ec29f48cf836e 0xc4c1958d6d126a 0x14d40db8113119e 0xe240b8800b09ba) (w 0x184a0abc22302ae 0xf120a9c4dd02a6 0x299432086390b76 0x1040f789a90a02))))) (q (q (q (q (w 0x914183813b007e 0x23ac18985eb18ba 0x6443bf87291ada 0x137429b890f036e) (w 0x36c06a80e30a7e 0x1a840a9861301c2 0x356111838902ae 0x166c04c83f300cd)) (q (w 0x34ac2ac888113ee 0x1d84453806b0b52 0x28941ae87df16da 0x2a6c66b8d2d0e7a) (w 0x19e14e88ab11ae 0x166c24485ad0dfd 0x8b412688a70ab2 0xd5c1ac82d5055a))) (q (q (w 0x28944ee835d1206 0x235c54d8cd70d9a 0x14e4106889f1046 0x20f445080670c5e) (w 0x335c1ae883a80cf 0x2362033c83d00ce 0x27d445a859f0ae6 0x10142038881114e)) (q (w 0x1be4512851507e6 0x20f414e87831536 0x33fa071c0d500ce 0x220420188a713ea) (w 0xfcc240888d15c6 0x1e0c37c8bc50a26 0x35403380e30dd6 0x14e463a8d5880cf)))) (q (q (q (w 0x25c5be828f0402 0xa942e487a11102 0x235c46287190522 0x354450835906ba) (w 0x3a071c0670492 0x44c16683070402 0x223458787c11326 0xa8c1898c8b0ff6)) (q (w 0x90c46283950542 0x1b3441d835b06ba 0xb1c45082ef11ae 0x19c06a80e30dd6) (w 0x4ee2e4806681c7 0x12fc3fd80f7150d 0x2b8c21981850766 0x218c3ef851507e6))) (q (q (w 0x349c1ca415388a6 0xd942d4862102af 0x1c443718aa31662 0x1b3469c83bb1692) (w 0x114c3c186f90ede 0x235c38c8b7d0916 0x160438841719982 0x2cc42ec85db082e)) (q (w 0x23c26d8d248713 0x46c4d28b190f82 0x227c439882301ee 0xb7c1708178878b) (w 0xc4c1e2830b0982 0x235c3668365072a 0x229a16fc88110c6 0x22ac28a84070d82)))))))) (q (q (q (q (q (q (q (w 0x1e8403587fb05be 0x5c40c28389054a 0x130c245815302c6 0x22042298cc116fa) (w 0x1be451289dd0276 0x2a6c38c873d12d6 0x21cc41188d70f06 0x3540718863113e)) (q (w 0xb7e0e2804282a7 0x18821c4c3610cb1 0x342c296877b059e 0x1fec1b18af30292) (w 0x220469c817116fa 0x223446b87190276 0x218c44f88731046 0x142a071c0d501c6))) (q (q (w 0x1bac071811d0b92 0x19e06a806702a6 0x3dc57f40e382be 0x1fec58c852d0ef6) (w 0x4ee43187df06c6 0x50c06a80e302b2 0x57437540e380ce 0x54e03380d501c6)) (q (w 0x1bac0a981550275 0x19c0a180d501c6 0x38e0d287fa80cf 0x17a2033c0d500ce) (w 0x2b6a06ac1cd039e 0x20ea09dc8d70d9a 0x3945694153971a 0x7363c2872482e3)))) (q (q (q (w 0x14421e2c2e31781 0x6943fb440387fa 0x14d61898cb88a17 0x1ff229fc4791a79) (w 0x1fe411b891f0e1a 0x1e2c14d81910b8a 0x25f40228a19037e 0x15cc0b68a188ae7)) (q (w 0x25f43f58b3912f6 0x14c40c245738286 0x15ce4a685c90ae6 0x1b4c4b487330411) (w 0xdd42d483970d9e 0x333c02245bb853a 0x16ea31cc94d12fa 0x1a863e287f91332))) (q (q (w 0x1f5444585590b75 0x1122ddc6a10a62 0x6442dd46a18a9e 0x13e431c894b0d42) (w 0x17242e2897b1752 0x15cc0ad897d129a 0x2b1c3214573808a 0x18e602283b114a6)) (q (w 0xc42360c00716ed 0x330c31c86c1069a 0x12fc23e802f0792 0x15cc08f84e9097a) (w 0xab43624573808a 0x7bc366831111c6 0x75611b81d5072e 0x1b063fc85311115))))) (q (q (q (q (w 0x152a362c3fd09f1 0x2ea427c8515087a 0x33242d4872c8d9f 0x1c3622486228dff) (w 0x6fc3f5854b0f16 0x25ec0c285bb0a62 0x1a840c8894b0d82 0x16ee022897d09f2)) (q (w 0x1144be86cf1299 0x2e3c28a46cf8ae6 0x330c23e83c90762 0x47c27484bd097e) (w 0x15ce2b980450d9e 0x6440de8a4d0f4d 0x1e9a367c531008a 0x14c40ea8a4d022e))) (q (q (w 0x340c3d341d5853a 0x7543fe81910352 0x263c4be804500b2 0x7561b185310ae6) (w 0x130c2d383271239 0x340c2a78d850f4e 0x1bfc3e287fd0d9e 0x156414e857f03aa)) (q (w 0x15cc4c7897d008a 0x1fac2e286c10a62 0x25ec4a681850a62 0x1b3e6cf864083ab) (w 0x75237fca690a25 0x1d2a0eac94d0b92 0xc3a24fc49f0946 0x1cf418988c11b3a)))) (q (q (q (w 0x152c22488bd1666 0x1e9c08b81c11506 0x15fc0228191149a 0xdfc36744a38a62) (w 0x1a8453184c314be 0x15cc4c7897d0946 0x75414e80451752 0x2322251c97b129a)) (q (w 0x252c4ed85a9093e 0xa742bf89990946 0x1b042b9898f0a62 0x27645e544a392f6) (w 0x13ba396c4c31506 0x1d1c1898081022e 0x22f459987990386 0x20c42a5844908d2))) (q (q (w 0x1cb4350829d0afe 0x7545d487f11522 0x1142b9898f12f6 0x1f520eac97d129a) (w 0x16a41ba88f10bfa 0x1a840ea894b00b2 0x128c3f88a910e5a 0x263c4be80451752)) (q (w 0x25ec4a686c10ae6 0x25342e2894d0b92 0xff44cb844680b3 0x172435983b103ab) (w 0x1c51f83cb0d46 0x1144ac8059023e 0xf2460284708947 0x29f425f854b08fa)))))) (q (q (q (q (q (w 0x172a238c045148e 0x2ce40b68c7d170e 0x108420e85510a2a 0x11c41d58ad1172e) (w 0x15cc02289590946 0x1d9a238c059023e 0x23542ac85a90412 0x229463082098afe)) (q (w 0x291c53588a1113a 0x752251c4c3008a 0x15cc00384a308c2 0xf2c25f8045147e) (w 0x7562e48059023e 0x13be3fb853310f9 0x2ab425f847d16d1 0x1e9a2fec045148e))) (q (q (w 0x82444146a19b4e 0x1a84299887f1462 0x2ac40d08d488413 0x11246cc80d3053a) (w 0x13bc10481910aa2 0x34e02284eb0986 0x47c0698d631559 0x2fb44bf8573131a)) (q (w 0x47c003847103aa 0x19bc0e140d380b2 0x2e1c1a68c7c83ab 0x14540ad81d50b96) (w 0x108420e84eb0aa2 0xeac5688b97158e 0x15cc02289590bfa 0x7560698059023e)))) (q (q (q (w 0x247414285930bd1 0x26fc3b486ab0afe 0x2972104ca010ebe 0x26fc104829f17e2) (w 0x22a2104ca010ebe 0x1d7c4df820913d2 0x1cfc41f42099402 0x8e407c895288e3)) (q (w 0x2874142818713ee 0x1d4c3a786ab11f2 0x1fec14f85590bd2 0x1e8445588a70f82) (w 0x11c4104882310e6 0xc440d38313055a 0x50c0ad807b004e 0x145433784471486))) (q (q (w 0x128c205846107fa 0x34c19c85730026 0x2e7c51f842903aa 0x130c5248475008a) (w 0x16408f83cb097e 0x276c52e42098b92 0x28c452e46a18ff2 0x1a84299887f0e5b)) (q (w 0xc4c500875f137e 0x81c5c3830f055a 0x263408f84c30b96 0x35c09c46a18ae6) (w 0x301428a815b034e 0xeac0c8854d0836 0xa4459940d7808a 0x14542248351051e))))) (q (q (q (q (w 0x35c2e58a4b0a96 0xc4418783130afe 0x12fc01780290046 0x13bc2fe83ab0d42) (w 0x34c0ea8209131a 0x16408f8573008a 0x34e2e284ee8047 0xa741938a0f050d)) (q (w 0x15fc5588c930986 0x25fc0f78b9f097e 0x2ddc6b08aed131a 0x29bc56b8b390b8a) (w 0x1c02280d30bfa 0x16408f80230ae6 0x34e06985fc81af 0xd440d3c5bd14a1))) (q (q (w 0xeb408f830b18ee 0x69e12381a683ab 0x169c56384c31239 0xc3c1a8831314a2) (w 0xa0a104c0450622 0x130c116861d11a2 0x35ac25f831305ba 0x7bc102802f03aa)) (q (w 0x15fc0d3829d0412 0xffc2e2898d12fe 0x35c06983ad14de 0x16408f80230ae6) (w 0x203a011c0230b8e 0x220a017c6e10a66 0x5e202cc7fd0a66 0x14c437040d381e6)))) (q (q (q (w 0x36c5fc40d7925a 0x82601180d703ab 0x1e14070c0e10a25 0x1d2216ec02314ae) (w 0x2354470875f094e 0x15fc4cc89db093e 0xb7224fc98f0a62 0x363216ec94d0b92)) (q (w 0x26c4463873d0ede 0x26cc4fb84d70e62 0x129e2ac85a90afe 0x8c06b820905b9) (w 0xb7651389668413 0x2c4a68ba91302 0x16f60af85148ae7 0x8244a68405030a))) (q (q (w 0x127e24f86c08d43 0x127a398c5c90e49 0x2ea42b986a10b76 0x82420285c90b7a) (w 0x8264a685c5129a 0x77c08d83371699 0x8244bb802303b6 0x1acc55f41df8046)) (q (w 0xbc0ef84e91756 0x1144ac82090046 0xf841fe8a3a83bf 0x77c08e8481178a) (w 0x114104802312b2 0x11f425a8d0883bf 0x2ae219bc0450a1e 0x1cbc30b83b308ea))))))) (q (q (q (q (q (q (w 0x23044df88c7159e 0x15fc2ac876f0eea 0x1eac1f984a6893f 0x71c40e811b066e) (w 0x17b401186cb0dbe 0x8c377893912ee 0x11f435f850e894f 0x13a455f85738d66)) (q (w 0x129c37585bb808a 0x824011881d005e 0x26cc45044a783be 0xff451e889d114a) (w 0x172425146a187e6 0x13a43508bc48d7f 0x12044ba83e10986 0x8c02284a7023a))) (q (q (w 0xba0efc1df0412 0x17141f044a78b8a 0x8c253811d0902 0x1cc20efc1df0412) (w 0x101419b851502be 0x129e4ac800b0046 0x12d45238b971681 0x2f52350c04512b2)) (q (w 0x2b442e181e704ee 0x28d4365ca7d08fa 0x1cce02286a10a96 0x340ac838513c1) (w 0x145c3f381c301e6 0x5640e145178016 0xfa45d784010a2a 0x2afc2a78c050a2e)))) (q (q (q (w 0x46c3998af11756 0x77c253804512b2 0x2f40e145178412 0x73429d828d1232) (w 0x56402285510046 0x1454275815f00ba 0x10042128ac70842 0x1143658ad1074a)) (q (w 0x8c28b83e108fa 0xa3610481df094e 0x109655f8949097d 0x129c28b828d15e2) (w 0x77c1048023008a 0x16a42208838851b 0x217c3ed85c90ab2 0x50c19b889d114a))) (q (q (w 0x57c0ac87310a2a 0x2c10480230a2a 0xcde0ef8405051a 0x330a220c49f0e09) (w 0x1004287449f89d2 0x11425a8a47094f 0x1cc62ac89f68a2f 0x16a42ea873d1362)) (q (w 0x1fe4299887e8e67 0x26fc23a872e8e7f 0x17541f9873d0a1e 0x16a42bf85ed0e66) (w 0x11f455b47478e7e 0x1d1c4c68a9714a6 0x13bc022854b0892 0x82428b874980b2))))) (q (q (q (q (w 0xcdc14684ef03be 0x26342f681348e97 0x4d602284c309d2 0xf843a4c4750e92) (w 0x16410480230e96 0xa3619b873f051a 0x70a19bc5ed0881 0x145c2a5854f180a)) (q (w 0x5642e381cd0236 0x2b7c287851508fa 0x13bc2038023008a 0x8240ef828d0b8a) (w 0x7361898dae8047 0x229463085a91551 0x1cba0efc57f113a 0x1902104c5a9138a))) (q (q (w 0x2d040f382771346 0x9dc5e185c284ef 0x2c1213bcba91682 0x16f2146c3ab083a) (w 0x120450d44418802 0x1d2e220802f0a2f 0x1d3e42b85330fd5 0x1e2a253c4a714f9)) (q (w 0x143a3b0c7970a66 0x2d023baca7d080e 0x20762748a470842 0x20e642c85310fd5) (w 0x8c3f485331089 0x20ee36688ee8a67 0x10ac243887b0f59 0xcdc09a89b307a2)))) (q (q (q (w 0x291c205849d0e8e 0x15dc567801d09de 0x130c500875f1182 0x1142758c93063a) (w 0x15642bf8533129a 0x15946c841358e7e 0x1754397842f07a2 0x30542d384750b32)) (q (w 0x4d402c86a115a2 0x2b3c2bb83b3003a 0x23044d889bf135a 0x15fc500875f0ece) (w 0x130c24e873f0ab2 0x13bc523840b09c2 0x152c2758c93063a 0x25340228abf131a))) (q (q (w 0x2f2c4bf41358a66 0x324c18e81350b8e 0x154426184eb0322 0x2afc4c685330a96) (w 0x16209ac94d008a 0x143c5a08475149e 0x324c45d8421063a 0x13ac2708a47131a)) (q (w 0x253402284c309d2 0x29f219bc53309de 0x1c3439f442f962a 0x10bc23e8c050ec2) (w 0x64402284ef129a 0x2b4456386ca8d43 0xd7424846cb808a 0xe9420d86390a2a)))))) (q (q (q (q (q (w 0x3dc18989ee8923 0x12441d8891b1902 0x17a43a986bb0cc6 0x1a8402c86cb0ab2) (w 0x14cc15d83370a9e 0x10bc23e84750e7e 0x13bc09a8045129a 0x1cfc31787488923)) (q (w 0x1a8609a894d085e 0x46419a803b0279 0xdfc17681c30012 0x18e455e85150702) (w 0x30141d2841b0e96 0x13bc09a881d0a9e 0xbb65948045129a 0xc4c2f580690e5d))) (q (q (w 0xec41f48c810c4a 0x153c365819105da 0x1d3c3508059103a 0x1d8423a873f0922) (w 0x2534217847d180a 0x1a6022813509de 0x25fc3558ab117a5 0x186c116824b0ed2)) (q (w 0xc743b08a510e9e 0x301421082bb0bda 0xcdc45d898d1926 0x13a427584e1148e) (w 0x13bc4a680450986 0xbb603481350a66 0x144c3ba80db005d 0x253455684bd15ae)))) (q (q (q (w 0xd241168a5081b7 0xcde022841b158e 0x24821a4c31b0a65 0x15fc0fc8619118e) (w 0x171c4bf8ab1053e 0x14cc4c685ed0692 0x36c23e8c050ec2 0x13bc4a6806905da)) (q (w 0x294a217c045026a 0x36c23e842f152e 0x4d4277894d05da 0x2d9a176c62f00d2) (w 0x3dc4f786b9135a 0x206c1a485a71236 0x2534224898d15a2 0xcda1a4c53309de))) (q (q (w 0xcde0228ac7140a 0xc4c4f785eb0ab5 0xfa464080f70c4a 0xd2419b83b11236) (w 0x11f423a85330576 0xbb402c881d01b6 0x1a402284ef026a 0x7e421f4337929a)) (q (w 0x171c649897f053e 0xbc2fe80f70232 0xcdc3a78adf16de 0x120423e8c050ec2) (w 0x20742a780db0322 0x4d403482ed00b2 0x14cc277894d008a 0x16607e87be805f))))) (q (q (q (q (w 0x11427383fd0d7d 0x27d44d68c1080d3 0xce454c891f0da6 0x20fc4f9894481b7) (w 0x169c06d88530f46 0x2bb40b584271162 0x50c011833902c2 0x36e02285510322)) (q (w 0x2bb407e88b10cb9 0x1fac43088630f62 0x8c02281611082 0x16a414f88c8826b) (w 0x213c5d38bcd0f22 0x1cbc02c818682d7 0x23e446089bf1382 0x17b446a87690ebe))) (q (q (w 0x1ec011816b03f2 0x1a0c14f894280b3 0x3f433781870f42 0x1fec3e086eb1952) (w 0x1e8a0b5c02310a2 0x24e407e866f0cca 0x1ff445488530f86 0x36c238816b00b2)) (q (w 0x1742a884a30322 0x50c22385c900f6 0x143c28a84750966 0x130c0118069178a) (w 0x11455f84e709d6 0x5ac41e4059805e 0x5b445886ce80d3 0x11419c816115da)))) (q (q (q (w 0x5860ad81c281b7 0x36a209ac1351059 0x4d40b0809f0cde 0x1ec02e806901b6) (w 0x12cc0a184470b92 0x6445e2850f0a2a 0x25642a88a39148e 0x13ac2618abf00b2)) (q (w 0xbc2e2802f008a 0x211a02cc0450a96 0x8e01187e90a62 0x13e44c784c31365) (w 0x1b044a5897d1752 0xfcc017804500b2 0xfcc4d940698a1e 0x130c0348493160a))) (q (q (w 0xbc5d484f9131e 0x1b044a5897d008a 0x2c6c5d0406980b2 0x9dc034409f805e) (w 0x2ea44be84f9013e 0x152c022802f00b2 0x17140ef4059808a 0x130c2748a471142)) (q (w 0x10f42874069808a 0x36e0178059013f 0x318444e857f0411 0x11f435988a51142) (w 0x16422480db08ea 0x16ea06dc02f008a 0x118403480db1986 0xbc02c85c50892))))))))) (q (q (q (q (q (q (q (q (w 0x20742b94069808a 0xbc02c806912b2 0x17b44a54069808a 0x4d620285bc81b7) (w 0x15fc3998b2b0411 0x36c4a580590892 0x171403486c1131e 0x14c43c540db805e)) (q (w 0x188c41c41618f32 0xa94520416b8322 0x15644fb89b10e7a 0x584224850f07e6) (w 0xbc02c894b08d2 0x5b603486c1008a 0x1bcc32689f107f1 0xaf41aa865706ba))) (q (q (w 0x72c1168055055a 0x27dc2cd85e9073a 0x290439e89b1137e 0x35c00982a50b52) (w 0x11fc2ac816b026a 0x10a4360816d08ea 0x58435980230892 0x286402c894b08d2)) (q (w 0x36c034897d005e 0x8e01785c5008a 0x11844b38495013d 0x25f401180590d66) (w 0x1714017804500d2 0x4044944023805e 0x1162d6893c805f 0x206a02cc375146d)))) (q (q (q (w 0x27e270806992b2 0x30406bc27100f1 0x26e442040db8176 0x223a0b0c84f0f9a) (w 0x5ae3ea888b00b2 0x10220b6c3df0971 0x36407941878836 0x82601188d683bf)) (q (w 0xa60148025097d 0x1e2213bc11b0385 0x1e8a176c1a1032e 0x328c3f943378106) (w 0x21e20d1c1a30f72 0x69444a43498ed6 0x6743d244098ff2 0x14b44b48b58885f))) (q (q (w 0x11c60118a9b14f2 0x124601181f90ce9 0x197a251c33318b9 0x65c21744b39986) (w 0x12e61e48908885f 0x13743eb81970fe5 0x14b622987ee89df 0x1f12298c11f165d)) (q (w 0x10be21787a70352 0x1e42299c6c91105 0x1cc129455b83f2 0x34d42cd457380d6) (w 0x22622ddc88310fe 0x68457245fd97ce 0x1f140d6878a8c37 0x38e07188968c47))))) (q (q (q (q (w 0x18e642481a50fd1 0x2202176c2ed0c45 0x4740e946239462 0x62208ec311170e) (w 0x8c0c641898046 0x12ae01184aa831b 0x150a2a3c0230a8d 0x8c0c545438046)) (q (w 0x63e011818e8317 0x15022a2c0230a89 0x8c25745418046 0x12c601184b0895f) (w 0x244a256c0230959 0x8c21a464d8046 0x10de0118436886b 0x10e2219c0230865))) (q (q (w 0x8c4d244398046 0x197e01189048cbb 0x29e2332c0231309 0x8c53646758046) (w 0x1a860118a768d07 0x2aaa35cc023150d 0x8c46d46bf8046 0x1b26011873a8d83)) (q (w 0x1dfa346c0230d19 0x8c54d46cb8046 0x1b4e01187828d9f 0xfea324c0230c91) (w 0x8c5a543fb8046 0x1cbe0118aa68e1b 0x2d22399c0231631 0x8c03e473b8046)))) (q (q (q (w 0x1cfe0118b3080fb 0x2f623a3c02311bd 0x8c47947498046 0x1d3e01188e88e97) (w 0x1c723a9c0231709 0x8c3b1471d8046 0x1d8e0118c1e8ec3 0x23aa3b3c02311b9)) (q (w 0x8c5a847698046 0x1df6011877c8ed7 0x1dea3b8c0230ee1 0x8c155477b8046) (w 0x1dfe0118cee8557 0x1f923c1c0231459 0x8c35a47ad8046 0x1f9601188c48d6b))) (q (q (w 0x2362416c02319fd 0x8c4b048398046 0x20860118820907b 0x1a9a41fc02315e5) (w 0x8c66b46a78046 0x1a46011869090b3 0x35b245ac0231ad1 0x8c6ba48bb8046)) (q (w 0x23060118ba4917b 0x2a72462c0231399 0x8c54648c98046 0x19e0118066919f) (w 0x88a468c0231375 0x8c66042238046 0x1cae011872a91af 0x311246cc02311e9)))))) (q (q (q (q (q (w 0x8c09d48db8046 0x4ee38584ae8047 0xbe650802f0fd1 0x63246ecccb0f31) (w 0x2040c648df8106 0x238e58f843691c3 0x135626a84db0dc5 0x1cf42a284170bb1)) (q (w 0x2c9a474c4590e32 0x24c21b48eb823e 0x57c1b5828e91e3 0x25542c7436b8492) (w 0x23d60a4818a91e7 0x482482c0f90cad 0x1b6a489c0050016 0xa0a067c487019e))) (q (q (w 0x8442a446db8422 0xa1406380510036 0x1aac0c6818b050e 0x55a00dc2d511f2) (w 0x55e66986591516 0x152611b8a99115d 0x1b5c1cc801b072d 0x1b5c3558d0e8037)) (q (w 0xf8c10f830e923b 0x13c419984bf0c5a 0xc541af8392923f 0x8bc11a865503b2) (w 0xa1c14281f103ee 0x5ea0fbc6d70d56 0x23e434640b5816a 0x2942490c18f0727)))) (q (q (q (w 0x1dbc2fb49298842 0xd9434682090dae 0x24d604c8d288bef 0x29624a1c9690d9d) (w 0x1c4c29249458412 0x252611b872e8a4b 0x22fa4a5c375195d 0x83c54548bf853e)) (q (w 0xa3a107c399072a 0xb1c0e8494d980e 0x254e187830b040e 0x19024aac24918bd) (w 0xb96300862905ca 0x1f24b0c559114d 0x23e40c54975850e 0x1ec66e46fb8df6))) (q (q (w 0x25ee1bf835892f3 0x16f24adc95b0959 0x144a2dec25300ca 0x6fc2a7497d869a) (w 0x2616611862492ff 0xfcc0a186fb0869 0x94237dc50f0a26 0x17e42f342518b7a)) (q (w 0x17e61048a108b7b 0x21024c6c0810315 0x273a4c7ccc5107a 0x6cc46849978412) (w 0x3f40ce843e934b 0x26a61568ae0887f 0x176c4d7c2090e79 0x26ce1dc85749363))))) (q (q (q (q (w 0x26e626880ff0959 0x24424ddc2a50bb1 0x244632485f9135a 0x12c24dfc19d14e5) (w 0xdfc50549c18e16 0x273614e85f8938b 0x62a349c6930d9d 0x24ba4e7c7f111ba)) (q (w 0x61201dc03b022e 0xc5c329492f82b6 0xdf469b49d999d6 0x27ce4448bc693c3) (w 0x5ca4fcc15b00dd 0x359c1ca40b18162 0x63433f86cd1403 0x50409c831301ee))) (q (q (w 0x281603d87f10572 0x20cc505c6a71119 0x76c09f8097066a 0x3b442382b9024e) (w 0x6ec01f89f9140a 0x283e1f88c30940b 0x20cc09f83351415 0xae4502809b004a)) (q (w 0x281601f81bb108e 0x1c8c505c4530a8d 0x21a440888870036 0x130c4f988850572) (w 0x20cc43b829d1423 0x286603d809b013a 0x22344b182b90e55 0x22144448075049e)))) (q (q (q (w 0x287e50284c313e6 0x1b5c04b8caf1065 0x3b4391835d03b6 0x112405888d302ee) (w 0x6ec15c8a1f0186 0x27e401f89f3110a 0x1fc45028a190986 0x2c60768172812f)) (q (w 0x284443b893503b6 0xaa405780b31066 0x281450c80970522 0x27e401f81bb00f6) (w 0x258c39540978fe2 0x2ec03a824f111a 0xae444485470892 0xfc4f988850376))) (q (q (w 0x344443b40af812e 0x6c481809312c6 0x221c05787230dae 0xae444488691022) (w 0x25c3f8803f0376 0x2be15488330522 0xae4657835d17b5 0x283c05d40b380de)) (q (w 0x1b5438f85470892 0x3b4093802d0166 0x2bc0a0813f01e2 0xaa411082251066) (w 0x22140dd82b91112 0x27e401f81e313e6 0x3b405940af812e 0xae448183130282))))))) (q (q (q (q (q (q (w 0xc4096822a8dab 0x76c1f483df0406 0x80e07880ed0762 0xc4c19a872b1119) (w 0x1b5403e82030282 0x1b5c0f182b91112 0x80e22488d30e46 0xec44b180f11401)) (q (w 0x1b5c10183e7049e 0x1ac03a88d30e46 0x2bc06080b90892 0x22140dd82b91112) (w 0x1fc44fc803f13e6 0x12c3c640af812e 0x62417d82fd002e 0x1b3433f8951031a))) (q (q (w 0x4e418980f71402 0xae443488110282 0x6ec0b18339108e 0x1fc44fc806f007e) (w 0xc2101c0af0986 0x1d40ed83b107be 0x88410d80b900d6 0x3c401f81bb025a)) (q (w 0x1d452d412d81da 0x236a10dc0b90456 0x2cc43b86cd0cfe 0x86c154883311ee) (w 0x4fc07b81270056 0x6ec15c8889025a 0x1fc44fc803f03c6 0x3c405784c3012e)))) (q (q (q (w 0xfc2059c20301da 0x4fc0ed83b1005a 0x884112806b00ea 0x3b405980c10176) (w 0x2bc261820301e2 0xfc0dd8889012e 0x25c4f08174812f 0x2be0dd892f00de)) (q (w 0x2bc0778d130d09 0x24bc037809713c2 0x287432440978376 0x16a41048aa0815f) (w 0x27dc6c9859a8167 0x76e14e843e825b 0x2762101c2090e31 0x1ccc2fc837106da))) (q (q (w 0x17e210dc29d10b2 0x27521efc29d0572 0x222c41c821b028a 0x21a440888870b8a) (w 0xc540fc829d0572 0x25c3ea83df062e 0x211c0fc81db0f6e 0x21dc046808711ba)) (q (w 0x76e41987f10126 0x20f210dcd5f0a89 0x76c4198847053a 0xf7e0de855083b7) (w 0xd7442c43e7910a 0x2ebc476862887d3 0x10fe1d583a70bfe 0x151233fc0e50591))))) (q (q (q (q (w 0x282c44246d588ba 0x1c8e15c84c309fa 0xf9a3c6c5c703b5 0x76422483d9199a) (w 0xdcc2ec85d70faa 0x22f431b838b06ea 0x222c2d486290bd6 0x21a440888870f1a)) (q (w 0xc5418b89630626 0x1cf442383190f6e 0xf9e44782090ede 0x23043ea83fd18e5) (w 0x93c391888510ee 0x223c1f384c309fa 0x258c44482b900de 0x1c6442383190f6e))) (q (q (w 0x172443b43e78412 0x1c8e0ed87230f1b 0x22ba419c5c903b5 0x98c31087390e9e) (w 0xf6c1e98a950bb6 0x21dc22985470d0e 0x221c28e85211066 0xc6c15c88691022)) (q (w 0xf9c317873d062a 0x211c18c82090e32 0x20cc5be878c9067 0x1c640ed82b9110a) (w 0x33e2419c7d50412 0x172431688770afa 0xa9422b8c2e9183 0x19042ff86b291b7)))) (q (q (q (w 0x236c43b88ed8a96 0x1e64152839706ba 0x222415c88330d02 0xf9c391873d0d9a) (w 0xc643db82090e32 0x2212419c963108e 0xddc132877708f6 0x25c3cc82a5072e)) (q (w 0x18bc391883302c6 0x1b3438c873d07ce 0xc5c18a87b70412 0x204444389630632) (w 0x1bc19c88470572 0x1b2c16889ec87cf 0xe6413082a306ee 0x58c10486cd072a))) (q (q (w 0xce415c8811110e 0x2243c6447b8c5e 0x20443f8818b19d6 0xd5c0a182b910d2) (w 0x25ac17c82fd055a 0x194c36586d31266 0xd74130836d0546 0x221c36683950732)) (q (w 0x11ec3ea82b91022 0x1bc42381db07ce 0x25c017447b8412 0x1aec3ea879905fa) (w 0x17e43468a7f054a 0x11ec44782090d9a 0xf9e42382b907ce 0x5aa23dc8890d01)))))) (q (q (q (q (q (w 0x5ae3ea888f0a46 0x5ac31785590911 0x1d6c04b847b110a 0xa9431087b70f32) (w 0xc6418d831505e2 0x221c1ae8395072e 0xf9c42382b91022 0x1d343b786cd0b22)) (q (w 0x3442f2478d8d96 0x8b4515859a9067 0x1bc3248a1d1676 0x180630086409113) (w 0x222630085591111 0x1b7468584590ecd 0x13641b681d90cb2 0xe5415182a109a6))) (q (q (w 0x22344b182ab0e56 0xae44348811110e 0x86c557488d908e 0x116c26d85468437) (w 0x1b34444888c91b7 0xbc35f48898f1a 0xa84168c37705a2 0xc643b183950546)) (q (w 0x22243ea80970f6e 0x211c15c8811110e 0x18bc366806f0672 0xa9422e8c2e9113) (w 0x1e3439e88890f32 0x22361528d729113 0xa8410d88db02ad 0xc643b1820f0546)))) (q (q (q (w 0x22343cc80970f6e 0x2224447816b0b52 0xae44348811110e 0x1b342c883e7108e) (w 0x25e3b7873d0e32 0x1ccc066804b02a1 0x1fc4017818d05f6 0x29fc1b781d90cf6)) (q (w 0x221c3db8319072a 0xce442382b91022 0x1aec369896b00de 0x2b9c15082a30d1a) (w 0x211c15c847b0f6e 0x223c04b88850d9a 0x1edc1ef87d482a3 0x290418c83750892))) (q (q (w 0x1e641528399072e 0x211c15c888f02a2 0x25c442873d0d9a 0x1edc39188c082a3) (w 0xe6418989630632 0x76c42382b9054a 0x55e39e87190d9a 0x211c18c847b0f6d)) (q (w 0xbc380876a841f 0x1edc03788470fe2 0xa8423d82d108f6 0x83c2fc83950546) (w 0x54431781570f32 0x1aec3c68097110a 0x221c369868d12d6 0xce442382b91022))))) (q (q (q (q (w 0x1c82037c6cd00de 0x1ba04bc5eb0b4e 0xd743f2406f8412 0x76c0378bfc82a3) (w 0xdec542863e80df 0x76e18e86c082af 0x51a024c0490ced 0x83e0c5818d0212)) (q (w 0x86e1ab878106a9 0x1f92168c9430c75 0x8cc4e943e78322 0x62c1a3804d002a) (w 0x24dc369896b0e66 0x1324371447b8d9e 0xe4c0c5463f898a 0x19ee29187668cef))) (q (q (w 0x1f92380c2a50fc9 0x1d8e0d6872386c6 0xeec09dc13b0da5 0x1e3638586d28f03) (w 0x1df2168c36505a1 0x139c04f477d8bda 0x1e660cb8764813f 0x15d23dbc2910bf1)) (q (w 0x1e0439484c3142e 0x1f561dd85590d96 0x1b3a408ca2f0c59 0x221e2f2884793ba) (w 0x167a444c1970cc9 0x65c3ee40af815e 0x230618d8862911b 0x1a3246dc1970fbd)))) (q (q (q (w 0xd94059492f956a 0x254615d872e926b 0x23e4142818d190d 0x166443849638d56) (w 0x62a4e9c39d0742 0xc5418b8361196a 0x17e43f288f90212 0x194a4ecc68d0cba)) (q (w 0x604675834506be 0x1afc5bc8ac293c3 0x198c15789e10e66 0x22404782af8d1a) (w 0xe644ec8361062e 0x276610486cd072e 0x11ba4f0c41b16c1 0xa944e4446f9502))) (q (q (w 0x27b61c086429393 0x13d627a84fb1035 0x1b2a05ac0b70169 0x33b409040b797c6) (w 0x17c28a44fb89d2 0xfb464149f380ba 0xb0c408858f074e 0x1ccc4ee8c7e93f3)) (q (w 0x1f543fc4a018d9e 0x2c743c54a058fe2 0x1ee40ce87f2941f 0x2e6c3fe41b7836e) (w 0x18a2508c7f90fde 0x285e63384830926 0x1ff43e284cd1191 0x3dc39987a70fe2)))))))) (q (q (q (q (q (q (q (w 0x144c0a18c19036e 0x47c16382c3142e 0x28661818d89022e 0x1ccc502ca050fdd) (w 0x2c943994a1f8286 0x172c21f8483145b 0x18f2517c9a704f2 0x144c28a8a270b42)) (q (w 0x16841a689e68b43 0x1d341ae88328b43 0x28bc4cc86cb10b2 0xab40db8a190b42) (w 0x45c18180f7058e 0x12b2419cd89023e 0x279e36587091616 0x144a50cc29d1481))) (q (q (w 0xb1c3998143142e 0x47c18180f70586 0x45c3dc87f3033a 0x240a517c8331b12) (w 0x266c244885905aa 0x1b340a3874d0eb6 0x168410487330d96 0x28bc31788310fae)) (q (w 0xb1c156860d033a 0x2054435801301ee 0x20cc08b87b90fe6 0x2b2a2d0cd89023e) (w 0xb1c0db85c9143e 0x171c08f811701ee 0xc0c6c485a100fa 0x2bb40df895c8b43)))) (q (q (q (w 0x204411289f89067 0x1f24aec2c30606 0x2acc51649f9853a 0x26fa50fc5d50892) (w 0x222c3df8a2d964a 0x1a3447c8a1f0b52 0x9ac1294a1f935e 0x11241ac826b817a)) (q (w 0x2042ed835d0f46 0x28be03e829d10b2 0x28bc2e487d51105 0x674399865d0286) (w 0x287c44787c31152 0x45c01380f7135e 0x362408f8a17003e 0x1684408857d058e))) (q (q (w 0x1f564ae82c30606 0xa7403e85c91409 0x19245fd89ad0bae 0x47c07b87d50ffa) (w 0xc0c408857d1b12 0x20d45d547d58586 0x31b422348358d66 0x223e4d385cb106a)) (q (w 0x8ac399828b1201 0x2b1c2a8861f0322 0x25f432086430842 0xeac24189c50eba) (w 0x13e45d58acc8457 0x223c2e48a050456 0x3dc16182c70faa 0x7c08f8027060a))))) (q (q (q (q (w 0xc0c2d089a7005a 0x32042a5422b9b12 0x269c27c8bab0762 0x107c50981c2860b) (w 0x2944217841b14c2 0xd741a583810dae 0xeac2dc86430d1a 0x24a2182c9a7060a)) (q (w 0x2dc4115441b8836 0x27e230fcd89023e 0x11244d8822b0b8e 0x15f430f84f90a96) (w 0xb0c11583051022 0x269c00f8117004e 0x8ae6c483030b42 0xc16276824f0241))) (q (q (w 0x8aa2d0c5ad15f1 0x1104182461f93e6 0x9bc3ae82250c5a 0x57c0a9861f06d6) (w 0x8ac00282c3058e 0xc1603e8303134e 0x172a1b5c2790b95 0x8ac182827915be)) (q (w 0x11062798d18860b 0x224a279c4fb0c51 0x2dac62844fb8a16 0x187e39987f28a17) (w 0x33da3eac999110d 0xc14181800502be 0x10a115c2c70456 0x1de2021c00500da)))) (q (q (q (w 0x125c24143038602 0xc2c156877a860b 0x21f41d8481181ee 0x10da443c46d08d2) (w 0x6fc5dd488f88ae 0xccc27e862c9203 0xf441ea85d49253 0x22b432f87f292bb)) (q (w 0x20467d88dc8cbf 0x20464088732915b 0x2b324bec22b061d 0xb22476c4f911da) (w 0x79c5f449f3878a 0x284e26588d4940b 0x285e5f58a050b85 0x1902129cd0504a5))) (q (q (w 0x132c2a14a1f8bfe 0x42c0b28048945f 0x20c46f80ab018e 0x25f4184404995ca) (w 0x59623e85128157 0x45c102832f060d 0xec4276853092fb 0x81419880aa9463)) (q (w 0x126440e8182946b 0x29f20c1c54f0aa2 0x240c03e4a3988fa 0x28f61c08b449477) (w 0x221a51fc1171a61 0x1c6d9488788d6 0x29160038c4c9483 0x129a1dec0070779)))))) (q (q (q (q (q (w 0x26043ba44a79302 0x12e61d284b88eeb 0x182021c1e10085 0x72c54f406187fe) (w 0x273e15c89ce9303 0x170227ac4fd09e9 0xe7c06745c1942e 0x14fe1cf853e819f)) (q (w 0x294a237c3a708dd 0x97c2a44a179986 0x292e30680668a93 0x30fa25cc3a90971) (w 0x13a404f4a4d865a 0x11be1d5846e813f 0x247a111c60d0445 0x183445a491f8236))) (q (q (w 0x293e18d87e8916b 0x120a1b4c3690889 0xf8c10f444582e2 0xcde19b87fc87c7) (w 0x301a528c1e31811 0x19ec6bf4a53984a 0x2da52bc7471ab6 0x363c3dc40b79336)) (q (w 0xf143ae4a599a9e 0x1ec41938862878b 0x225c4618afa94b7 0x297e52787fa94bb) (w 0x1fea460c8c11081 0xc743b04a6198e2 0x1fa43fd87a70f16 0xc6c2db431d8fe6)))) (q (q (q (w 0x2996152878a8ec3 0x2192534ccbb0fe5 0x260e4c187cf06ea 0xe62535c3bb0955) (w 0x1b8c0ec86210646 0x772536c6870dba 0x26545f941dd8a62 0x26562558c910956)) (q (w 0x150c2a3844f19a5 0x14412c89808a87 0x1fea539c3450686 0x2f7a53ac7a7064e) (w 0x248a53bc2a70552 0x1fdc3404a7982b6 0x2a1e2f680b2950b 0x2a3604d80351739))) (q (q (w 0x291c234846f1809 0x1f92237caed186a 0xccc6764a9194ca 0x213c4fe88a69537) (w 0x21cc61e88a693fb 0x15fc2c185811046 0x2a762ed85d90ac2 0x12254fc3bb18dd)) (q (w 0x1b4c3f2866b12d6 0xb9c09c40498c92 0xd8c3e942e7827e 0x211457287908cd7) (w 0x1ccc369810d12d6 0x2a8e11b88209543 0x1e42553c4490aa9 0x18244b34aa98342))))) (q (q (q (q (w 0x1f7a304c3a5074e 0x13e40ee4aab8ed2 0x17fc0af88ed175e 0x2c8453d89c503d2) (w 0x190c1368359179e 0x10f453e41dd86fe 0x7b459089c50a1e 0xdfc321826d06aa)) (q (w 0x29ec0ee89a30a96 0xa742ec41dd83ce 0x1fec26887a68bff 0x1d063a0857491db) (w 0x29f644088d7112d 0x151446984c91a15 0x2ad619387a4955f 0xc5c1498cbd0ca5))) (q (q (w 0x41c6594293862a 0x103420a85989573 0x85c1088576881b 0x6442a8890e9587) (w 0x2b5e2ac886095a7 0x1d1a56dc559109d 0x8dc47d4ae78996 0x10e637c843895e3)) (q (w 0x107653d841d0b85 0x1a741204af38c7a 0x2aa655487e895f7 0x111a57fc3130d41) (w 0x279622485cd13ca 0x1bc2587c1c119e5 0x10462b1841104ca 0x84420885590b35)))) (q (q (q (w 0xa1441c804f0392 0x192450e868d0d56 0x2b0c4ea46f185aa 0x17942f4856508f2) (w 0x8b42cb8355055a 0x277432488e70de2 0xd742fc82d50d9e 0x6a2cbc39d0fca)) (q (w 0xbb42cb46f18102 0xd5423c87fe8b2f 0x20b4561822d13aa 0x277432488e70ab2) (w 0x17e416a87ff8d9e 0x1fb258ac7e506ba 0x1ffa4c6cb15131a 0xb544e7898d0f2a))) (q (q (w 0x255c3f2835d0bf2 0x56c4e782ed0b2e 0x165e3248a1d0286 0x23742b183a10ffd) (w 0x8b4142859d015e 0x1f9416a835d06b2 0x1a34355807d0bf2 0x2f422cec649143a)) (q (w 0x6441768513060a 0x14541f983fd0b3a 0x1b4c4b580130b2e 0x22c421485c900fa) (w 0xa6c37843058b92 0x1e7c3fc81a10b2f 0xc14438889b103e 0x17142e4807d0d1a))))))) (q (q (q (w 0x167616e850e860b 0x1c9a378c46312cd 0x1c9e104875f0e8e 0xc418982071475) (w 0x308408b8035027a 0x126c60c84ef0e4e 0x1bc42f58a270932 0x1b5c2348449013a)) (q (w 0x118c5d788f70d1a 0x167224cc4670b8a 0x118c2e284990876 0x2e0c4fb449992b2) (w 0xebc44e88a50ab2 0x35622cec649143a 0xd4265813d0666 0x125c52b816b022e))) (q (w 0x8243b7850f18e6 0x1c7c2a384c30ece 0x126c31546f18da6 0x45c01a8333027a) (w 0xe4f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(13,8782530966338077492384473463119886),(17,1139477232084254752),(19,101167351849095),(20,118761685377159),(23,117659959230487),(29,6752269527285920596103),(33,53199119357152700186869899),(34,18112901908010467600567090409097199650),(36,14456977242543727874615046402363088913),(44,1711436585058926621),(48,9335110971468037849243),(51,136351723864161),(52,1139547060938899656),(55,14362787926),(62,1425454),(74,1582191371073917348503010435743750),(75,13873609002798535352381),(79,1139539913442271447),(80,932341339932188702),(81,136355146186857),(85,1121499123901980838),(87,58830449360938),(88,5903665253401217884300),(89,68727262240828),(90,7711585796857854591121),(91,1053965465087115302),(103,2028471242300489109506482273075206),(104,16980082805),(105,524943402812058140477972693132),(106,24830951459),(107,918831641232777354),(109,515044717463179285298995609736),(110,103366643605651),(112,14094327955),(113,136354475212833),(116,1950085030084952078),(117,10183021592041931055122),(125,1012654900665982928595003260938),(128,83568722632727),(136,118477903405421912725274630),(138,968367938397724810),(142,64986515114354248252702858),(145,117659959230615),(146,1504255607157899278),(150,492749638679718220995029344153194018996264),(154,13893066891),(157,48384350666774),(163,123615100178952994481725446),(168,12683968544),(169,6936818045462168944774),(171,1139540460647653546),(176,6369256027706776000641441565368346),(178,14430150810),(181,114857251076362892229746774),(182,972895731106586825),(184,116010826260627),(193,1139545411201802400),(194,14362820694),(195,1053957225595887754),(196,1288047087694594070),(197,1288047087694594062),(198,1288047087694561294),(199,1288046537603203086),(202,123155772473377),(209,123155504037921),(211,1058458625931436205),(215,1135011021960085660),(218,1135035762783133774),(219,15033630753),(227,80273610948643),(230,238056682938400),(232,91819019944070),(233,94018043199622),(234,1237139),(235,227),(236,14905419600110310195234),(237,544999332492271641),(238,1139534413333717165),(239,954879131560116373),(246,136355885244595),(250,1612355193629237289),(251,71946493676244855658828510660783128590),(253,247607957051772773401360482314),(255,10846928735012546469894),(257,353),(260,413),(261,95668787273862),(263,8296213649545309759541139105619982),(268,97318457368710),(269,8633923006042299809964),(270,11678310537),(271,15638003879),(273,824232407208828960),(275,109417084843002236905455690),(277,1121499123834839191),(286,163425616307353245215308726278),(287,10994736874783114616842),(288,10994736881380184383498),(290,55616380669045303061651592),(295,1121521666105114777),(296,128654538801323),(297,70728875868538639284846730),(298,1053944578930204810),(307,1053939631262097546),(308,8633918497494601515146),(309,4746598883509989897574609851596936),(313,9335169522660099391665),(315,7932924198948072251536),(326,15906554061),(329,7870322672225898957079418149060642),(341,66524144861216),(343,1115127104275570395223909618900013957127421958),(347,1135011021960126620),(348,14362001441),(352,11289668611578937106450),(354,828762948898177171),(356,100067639189650),(357,102266662445202),(360,68726725247035),(365,126034796609696959604080660),(366,9335106461271743627410),(367,4543695556892443121413238981492870),(370,139104932790453),(371,7969808679346279465096),(372,9335169522660099432620),(374,10470162465),(385,1135044007577411751),(386,64685169143682580933066887),(390,828762947891413043),(398,9150593966942228447262),(411,1134986279256711183),(416,916185040805901156987932467227),(420,123159127375905),(425,56826413423925238221193362),(436,14020088509751536082989),(437,15705161775),(443,2515266397298923014271456770277404),(452,123616354679162591376637986),(457,287),(465,14499591248083033849922),(474,3579060206902842753046),(478,842273747310395539),(479,16616688732437931974641507283949928454),(481,12027664488512367419398),(482,1139536062064197800),(494,127243279833567804797796360),(495,123709018054809),(496,968389382431228038),(497,15637995687),(499,10805018672),(500,12683960352),(501,1819518574713471015),(508,1486230763086635018),(509,100957481266335730660638790),(513,115462614130842),(516,128657893703713),(518,1630361895557537869),(520,269894505384981744420605149194),(525,129206643695786),(526,1139544862050042059),(530,75263934278739566261354630),(535,10470228001),(537,1504246261309063238),(538,1504246261309063182),(539,1504246261309030414),(540,1932087675817869326),(543,9335174022962869821624),(544,1139547610023633080),(546,963886882651308215),(567,8412728725735952588945),(568,37783396411922744837668895),(569,123159598211216),(573,1193225992035504769351963476334033625973735442),(580,112443752373287389384572978),(584,30239724224526),(588,5131979531234698629200946964603015),(591,136904567431383),(592,123616354679158742481960994),(593,1121514516997619865),(595,15705194635),(597,1540279456911474758),(598,1540279456911474710),(599,1540279456911376406),(600,1540278906820018198),(601,136905573990600),(604,118210990121095),(605,968389381894357081),(608,64987363700615384518787222),(618,123314123386405014953541657),(622,10469777441),(626,1026940026482163865),(630,1121521666105204940),(631,15033663521),(633,75264635295529717749399686),(634,9335110972568892022937),(636,1121521666642092236),(637,15369764897),(642,1117015867454570648),(644,9150404814659709632569),(645,123159127916625),(651,14429937811),(658,15052975560844150145052),(660,614061784394123961498654203919),(661,12987052816778052313120),(662,113256207884318),(663,1504250109666910222),(664,972895730502393991),(665,1135020366264647741),(666,824256598410469415),(668,76472970648196653763477643),(669,950361788238839958),(671,247614305056154502556540813318),(672,1585320401323098192),(673,8276094665860160089353458796740640),(674,1585320401323032608),(675,1585320401054597152),(676,7383589410300383433029353218596896),(685,819734300173066256),(691,842273197621723275),(697,8633859946850014077069),(707,10551929453568162258958),(709,511805451490984385436834557390216818393122),(711,15638003880),(715,1072086299601811589398001868817),(718,138554170450134),(720,2211047596191724694479830755115018),(721,130305953980587),(731,1441220604195176480),(733,109417084888092659004588074),(734,13651563510269865246743),(736,1067481768238997686),(737,130307833036972),(763,309521583517151596751792594978),(764,3758489632),(766,1135035763991093344),(767,202317387923503),(768,139104932561077),(771,1657393389329047629),(772,1139547060871700660),(773,1135041810701648007),(775,9335169522660099391660),(777,657601420891791393),(781,1288072926217846801),(783,1008859095236821014),(784,1842027226665984034),(785,1135043459364593742),(794,5132014178744612506526785484234889),(796,123157516566561),(799,123314123386405015691821122),(802,9335169523761154588851),(804,424),(805,14351864145614343323654),(806,15200662105623265411104),(807,14499438098204019736582),(808,14647012050793696149510),(809,14315123789751604543522),(810,14942159955973048975366),(811,15089733908562725388294),(812,15089887040847405711394),(813,1396148323836420134),(814,17594266599438),(815,4543690597876516979978727061635086),(816,8265118744350733107257),(817,3547451),(818,68722698223645),(820,118211594018951),(821,927827290380279867),(822,3514641),(823,7933036814230610911367),(824,14499591230488700059682),(826,53332488683552),(827,17594266632206),(829,563003285104230429),(831,116010692018355),(832,125359426314385),(833,1585320401054203921),(834,963869287847886934),(835,2434136767347830231678982132613144),(836,14647165183078376472610),(837,14794739135668052885538),(838,432),(839,12064621012759039246370),(840,32989308706842),(841,7785300018),(842,3186987),(844,3219787),(847,67963150223592884314586267566001717282),(848,68727597629496),(849,968391031765778567),(850,8412557571358597644445),(851,66524144853024),(852,14315123807345938333762),(853,3547439),(854,1338782651207984607975840436797446),(856,16979435581),(857,1026944424327389391),(858,68723436544032),(859,1914056233065988110),(860,10551803340134145040406),(861,3547447),(863,30790016974870),(864,66528238829624),(865,1026919682631098536),(866,9187505493132019622091),(867,1117005969499996217),(868,563016481660305512),(869,420),(871,416),(872,3088705),(873,428),(874,1585320401322639377),(875,3547457),(876,3318099),(877,11142090152090762821673),(878,14942313105852063088706),(879,80273610948709),(880,80273610948638),(881,15052993570294320398402),(882,702641815480746012),(884,15052930516600733884422),(885,1116972981198831736),(886,3187019),(887,1053922586415644778),(888,2810212434871466054911679532485431432195997728),(890,3023183),(891,139103992914077),(892,3514703),(893,7747992842361058353166),(895,119311374172306),(896,4026794001),(897,10551929453568162258970),(898,1711436585998573660),(899,355801964828901393),(900,3449175),(901,3514711),(902,8296332496021207130562548075782162),(904,307039356319737415769300418588),(906,1121523865060548665),(907,122408203798455938494070850),(909,37782879903088682245521440),(910,36574286156395326617550880),(911,3514721),(912,13873608934620694151229),(913,32438814507037),(914,6863013049819341144198),(915,616564265231609832570635821191),(916,3449191),(917,544988887131815968),(918,111834936401174399147425842),(919,32438948806682),(920,199019994112074),(921,17594266632214),(922,14094147731),(925,1504253408134668358),(927,68723436552224),(928,7261360159862230810430224095346760),(929,1026944424058912921),(930,3570100278510990838546422664577054),(931,53332220182560),(932,68723436568618),(933,68726658236496),(934,3449203),(935,7181221926),(936,837748699420827695),(937,7785431122),(942,1026919683100868776),(944,11806479223651947700256),(945,32438814482449),(946,1441184320109936669),(947,53332488618016),(948,8121122904),(949,10551785325185745502233),(950,203426094538802),(952,68727597662268),(953,299613226909222224783682666530),(954,14094532747),(955,123709554925721),(956,1135044007644520615),(957,32989308665882),(958,68727597793372),(959,68726658187306),(960,48384350740502),(961,481918149437308975),(962,116010759078035),(966,343),(967,1139547609419407541),(972,1441184320109928477),(981,684627416971264024),(982,68726658039856),(987,11878727712),(996,936862535503691847),(1002,128650645487646),(1010,4026925088),(1011,1121523865061089449),(1023,255923412799412638828439634706068001906694),(1024,136904298930378),(1026,819735405792378934),(1028,837749804301860922),(1029,486432744248049696),(1031,927821796849270862),(1032,55617339480852335115362330),(1033,1135006073687965820),(1035,15369437304),(1037,9335169523212539822280),(1038,9335079445721696100561),(1040,32989308600346),(1042,139104597393617),(1044,13892796555),(1046,7181254698),(1048,139102583742621),(1049,1121521666641600657),(1050,9335174022963675144399),(1051,2028481148843302382014290815369245),(1052,26391433527334),(1053,1855513286200786969),(1054,30239791374350),(1055,53330273763357),(1059,371),(1068,4026916896),(1091,1013426478417846350),(1092,68722698215453),(1094,1053928081825472543),(1095,1504245710948802574),(1110,614082942625356764696279244815),(1111,13429788191944845393964),(1112,11678122033),(1113,14429692051),(1114,138546585993272),(1115,24025825347),(1116,24025825315),(1117,8120893496),(1118,68727262240860),(1119,1360112928807968785),(1120,1116994974383554617),(1121,136354475090016),(1122,66527433523256),(1123,3449209),(1124,563003285641101341),(1125,11031603344631304355874),(1126,3481903),(1127,188030850195478),(1128,30789479956497),(1129,1585320401054597151),(1130,206716307144792),(1131,53332220174368),(1132,8120827952),(1133,1116978477548183583),(1135,10551893412126692392977),(1136,10551749296938616537105),(1137,100953275899579284265820174),(1138,79171347423262),(1139,3481959),(1140,1855536377958367264),(1141,972895730905047175),(1142,1116976276444995614),(1143,1441182120482701337),(1144,12322785372643577421855),(1145,128107534418070),(1146,10551803340134145040398),(1147,1026937277300465809),(1148,3547423),(1149,1360117327257264170),(1150,2515288693821595256373964144181282),(1151,29922832695026112912244742),(1152,123708950945937),(1153,175925618925600),(1154,1012654900665982928595003195398),(1155,13208693013374449762374),(1156,8412683683694915035271),(1157,11142315338119512449038),(1158,91282533294896190184472590),(1159,15033565217),(1160,544984488548368416),(1161,117657945956491),(1162,122406174417886809864421391),(1163,1441220604195176496),(1164,109962371203209),(1165,118211527385238),(1166,130872972157180921396854798),(1167,136903627563161),(1168,17044175241230),(1169,125359426371738),(1170,247617025508219547944967749660),(1171,1121523864993988761),(1172,1121523865665069209),(1173,1139513522008596634),(1174,963850593868234838),(1175,30239925518358),(1176,3481935),(1177,3449143),(1178,68727262240827),(1179,3416379),(1180,1134987379708313724),(1181,1008886590141939808),(1182,2028448957264014187371642338213922),(1183,1026944423991443609),(1184,13893214362),(1185,381),(1186,7248412720),(1187,1396217593001721878),(1188,481917599077490714),(1189,1441220603389673501),(1190,75264635110877736591507598),(1191,7822338331537795268742),(1192,32439284351002),(1193,6899911046515867697290),(1194,102816284008587),(1196,2072805),(1197,1292581477406097430),(1198,202317387866183),(1199,134702389682322),(1200,136355146301539),(1201,130871532847269110891069454),(1202,1396148323769171990),(1203,139104597393612),(1204,3416445),(1205,3514655),(1206,1121530462063755417),(1207,1117015865104793657),(1208,2434136757675242939008448914014232),(1209,616564265231091863081573466134),(1210,1360182748199043086),(1211,824241204979908742),(1212,936862535234707471),(1213,1139513521673158810),(1214,824256599686324359),(1215,123709554925713),(1216,262473513392659557448776220682),(1217,138550948626493),(1218,9187577545778121031886),(1219,1261643),(1220,1135035759427665981),(1221,196820702117926),(1223,91282533294900588231122958),(1224,175925887434799),(1225,614054529363309102598229131288),(1226,12618500788002036047954),(1227,4026990624),(1228,15704285214),(1229,128657893646432),(1230,118207567044679),(1231,134702658117778),(1232,1693422187489067064),(1233,136355885293748),(1234,30789479899153),(1235,16711983288),(1236,11437787517865735675935),(1237,842274297670213779),(1238,3481969),(1239,369),(1240,6979977264),(1241,1612345847780663369),(1242,1666395640378646583),(1243,1666430276807368786),(1244,12618117929806504124441),(1245,202317387923473),(1246,972895727079022663),(1247,1288077324264357913),(1248,1932092074401251350),(1249,64987400504012844940984455),(1250,139101979762861),(1251,1026938926702100680),(1252,202324166148113),(1253,65289669010057027776749704),(1254,3758481440),(1256,1135044010866049236),(1257,199027308986435),(1258,2170465435547780508135207559380998),(1259,1693419986251063352),(1260,2028436574840827119644608366379039),(1261,138555109056542),(1262,3416435),(1263,14429667475),(1264,7564079388915934544008),(1265,1117021357562339383),(1266,896331157659330599253745352785),(1267,84668301631510),(1268,1666400589724663858),(1269,101711335620639),(1270,139104060137629),(1271,1396148323836420118),(1272,1630361895557636173),(1273,139100436193426),(1274,9150639005139001606187),(1275,1630371791766306890),(1276,1425457),(1277,1612342547366469679),(1278,96723216208173269390852128),(1279,1657391189835767825),(1280,8633598671542783524886),(1281,1121523865128444088),(1282,1139513522277163178),(1283,16979501117),(1284,8412728726289198473376),(1285,1585320401054588960),(1286,1666385743700254775),(1287,13577452213776477978654),(1288,111230473617514603169456158),(1289,1693419988130209879),(1290,1121521666642010272),(1291,1135044009792274632),(1292,1657393389530382383),(1293,14094393491),(1294,3481963),(1295,139104932765884),(1296,100616656593031),(1297,1139547061006139604),(1298,3416427),(1299,134704537428114),(1300,851282596503937190),(1301,16980082797),(1302,1288144947987603481),(1303,12987052816778924843040),(1304,75264044954698759489904775),(1305,129206710821018),(1306,1121499123834757255),(1307,1711436585058926652),(1308,1053960524600557772),(1310,139100771729565),(1311,824242854582894622),(1312,968376736504201363),(1313,936862535503896711),(1314,118211325911187),(1315,1026944424662982860),(1316,968389382498336903),(1317,100614307520609),(1318,1139547607204798632),(1319,100063678767134),(1320,1135044007644438695),(1321,9187428910495662760103),(1322,136903694032953),(1323,76170222544830296958304288),(1324,1008892088638775327),(1325,1116994972370288697),(1326,13873068559294687772768),(1327,136351656124446),(1328,1693489807118237726),(1329,15101141152),(1330,9664077854),(1331,14564368586),(1332,1008919572671488015),(1333,1540279456911474767),(1334,29231370927457706375785904184748718557442733260832),(1335,15772262554),(1336,6715398548333900587023),(1337,52174349017582079009859655311515041832),(1338,136349642858526),(1339,810745251450986526),(1340,1026944422649266333),(1341,16980541613),(1342,9150593980134220038176),(1343,1441220603993653277),(1344,1013428677710037149),(1345,1026944424662892697),(1346,123705326968862),(1347,68727597785148),(1348,13577943183108990771248),(1349,15089999657227509891106),(1350,435807790716356108556700885127),(1351,202317388062793),(1352,79168863993886),(1353,102815746965565),(1354,1657384043480358991),(1355,138555176919241),(1356,1441220604195110944),(1357,1121530462734835865),(1358,911198830948310562183311654956),(1359,1612355194233479247),(1360,62266394973562410019053594),(1361,481918149437284378),(1362,1441220608355950633),(1363,123709554950225),(1364,100065222246433),(1365,1116978477280198684),(1366,118761685926023),(1367,67797767440828522424378892325744795677),(1368,113259361722383),(1369,15101198369),(1370,702645112874147868),(1371,972895731106562248),(1372,11437373171306787553299),(1373,1657384043010449455),(1374,9187577552375861928136),(1375,136904298914000),(1376,828762948696916136),(1377,196819158507561),(1378,16617114724944771795730637837180223498),(1379,130307229155533),(1380,1654811),(1381,8634040110076361064586),(1382,1053959974777635020),(1383,196820702347334),(1384,139104865845460),(1385,13959823393),(1386,10551929440373620023313),(1387,128655343509562),(1388,837770698043064359),(1389,128655075074102),(1390,111611974123661),(1391,15772115083),(1392,11437373169657520209951),(1393,1504255607694811210),(1394,10551893412126692425745),(1395,544988887064903712),(1396,9150688561780017922200),(1397,123709018054801),(1398,123708816728209),(1399,123616539322239865447612450),(1400,11142315338119982219311),(1401,139104597393611),(1402,1602473784304346536324238242103311),(1403,1445722007819452472),(1404,247605539200129040543652315146),(1405,14905446625006609326090),(1406,145657470096019569166547312004427082432546),(1407,101713215168600),(1408,309517956149306867213540851746),(1409,1486230763086635051),(1410,14363033802),(1411,1657393389530579024),(1412,614427),(1413,1261651),(1414,679963),(1415,1013428677306949777),(1416,65288746528717261354746001),(1417,103366643630131),(1419,1139547610627612876),(1422,1657381842778980369),(1424,139103993028781),(1425,203426093613138),(1426,1720347),(1428,139104932552885),(1430,1139539913509281979),(1434,76473745596113478644859049),(1435,64080005226082965445083276),(1436,102265051635847),(1437,846779546498138282),(1438,13355924648406880313355),(1439,534855084556336815274632355976),(1440,139104865845465),(1443,972895730301067417),(1446,828762946549137542),(1447,1378133375638200343),(1449,61147003124510512691757204122886537282),(1450,1855549574715605080),(1451,355810211233259542),(1453,13652112894997371207764),(1454,842273197286178962),(1455,1008906378531954727),(1458,2150183023526277184971203076702218),(1463,139103993176251),(1464,15772336333),(1466,1666395639304904723),(1467,837770147146154130),(1468,117570471193471488694116358),(1469,175934275977248),(1470,1585320401323024416),(1471,1540278906014392339),(1472,247606446115881703097323814922),(1475,968374537145409671),(1476,56831271407082358641471464622040301599),(1477,8412728721337704718481),(1480,1121523865061097589),(1481,1062978719843696715),(1483,15906521293),(1484,927843788289327131),(1486,53199119357155448965939336),(1487,1013428126947156118),(1489,136351656902713),(1491,1116992771535577142),(1492,14362992845),(1493,139104932790485),(1494,112443752373287389384835154),(1495,9335174026262411313352),(1496,123615100291544634567647238),(1497,1441220608355901472),(1498,14020966716625668972576),(1499,1441184319908610073),(1500,102816485294234),(1501,123708950970513),(1502,837770698043023529),(1503,139100771664029),(1506,1654931),(1507,1026944420635943057),(1508,9334894762398818926739),(1509,544983937181933600),(1511,103366643761299),(1512,61661120465599488792330378),(1515,202317388120111),(1518,842269349062525062),(1519,98967590600734),(1520,824256600088977543),(1522,111063292403859),(1525,130307833036971),(1526,6863013050369096958087),(1527,28723388447),(1530,435806883542358030672054009992),(1531,1139513522210095274),(1533,128651249950750),(1535,788210208870621214),(1536,6494042137350181625991),(1537,788223404620783751),(1538,1026944424327389329),(1539,136905573728423),(1541,13557276811),(1542,15771869323),(1543,932325396946477086),(1544,202318260568112),(1545,202318260568111),(1547,1139547610761617589),(1548,14094393501),(1549,13355929156955920621615),(1550,1044953873154768926),(1552,1117015867252736089),(1553,1049457474863251662),(1554,134704335896755),(1555,8634085150470546735193),(1556,837770698043064486),(1557,15101263953),(1559,1657463763710378032),(1561,927841585306673206),(1563,927841582420713487),(1565,196819762872358),(1568,13208337178971343347759),(1569,6863017558368784335016),(1571,14094123083),(1572,138554169589859),(1573,138555109113961),(1575,14462490573459618586630),(1577,56221839838157080735432850),(1578,1116991675178483832),(1582,968375087236792473),(1585,9298276004824792498293),(1586,8412557571359201657000),(1588,206716575621176),(1589,1121521666642018508),(1592,206716307144760),(1593,13557522589),(1595,68915671629080378624761991),(1596,2028481146123219314910669719347234),(1597,85222285762590),(1598,1139547059328090291),(1600,136903225057464),(1602,968374535332282392),(1603,79168125919262),(1604,2028374673607142817089751238328326),(1607,968375087236694151),(1608,113255536713758),(1610,927840490828922958),(1611,927841584031326247),(1612,963853886832238615),(1613,8633913996085943459883),(1614,1008905284121591904),(1615,963872585039691799),(1616,963870386016215063),(1618,810742502202146832),(1619,75263602025642968384438417),(1620,1116992771199459367),(1621,11437373169657520111647),(1622,3367548648892260790728930442054176270729756678),(1623,175925887361056),(1624,1441184869798633497),(1626,16616688732437931716369072554770653190),(1631,136904298463385),(1633,16711983320),(1635,101716705263788),(1640,747805852612901954708832616486),(1641,123315045737123898500644930),(1642,828762947891437703),(1644,7896156809390994923666),(1645,101167352037399),(1646,936862535235256395),(1648,837770698042949779),(1649,1914089222441812010),(1650,15772278931),(1651,2535600814892773518725530872250402),(1652,1116992772810154000),(1653,117570471175457090184601610),(1656,9187451443888774381714),(1658,166029410222094),(1662,136904298438809),(1664,8412728726838752960665),(1665,9335169519364047372441),(1667,134702188167317),(1668,1026944424595849423),(1669,123314123386407213708361757),(1670,206716307021912),(1675,2535548817784198423396314847182882),(1677,9334831712004035788945),(1679,55617266144289887205113992),(1680,9334867740801054752921),(1681,927827845304074318),(1687,9298167937122211668057),(1689,1612342548507516966),(1693,936862535504150543),(1695,1026919682966642856),(1696,1612347497450496047),(1698,13873068538399537184824),(1699,777502516148493539412450148399),(1701,927843781712404495),(1702,6862891436128740794384),(1706,9298275989428407902297),(1707,708163969013839111175342243872),(1709,9298122867041077305433),(1710,9298212957725321977899),(1719,9298280511723760181428),(1720,109413085282471),(1723,14020088512500315463709),(1725,74961665921321318558793817),(1726,968389930845110451),(1728,1134992876326101017),(1729,55617339931263982684405895),(1731,1504250109599293454),(1732,842273747645841542),(1733,8265105217604838694970),(1738,284383374490713565741235274140450503101979439223078946),(1739,11584825526706189361181),(1741,15975362285431414972430),(1744,9150593984536695742522),(1746,1504255607694811150),(1747,544983936577830937),(1750,166029410254886),(1752,932356183070220359)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2501412 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c9c61387311ab5 0x1c9e2618a350b1e 0x17fc16a825f1539 0x240c6d6829d10b2) (w 0xc40f7820700fa 0x1c9c6108117006a 0x1cf434686ab0dae 0x12143248a1d0412)) (q (w 0x10ec369871f0a8e 0x119c04e86f107e6 0x1124234859d11ee 0x1bc62e4807c8877) (w 0x4e2393c5fd0bfe 0x306407887318926 0x6dc2778117006a 0x167447b843b0322))) (q (q (w 0x11a4104873d0e4e 0x10ee2e284990892 0x19241f98a1d13ed 0x1fe44cc87fd0a2a) (w 0x126626e81a502b6 0x89e44a899b044d 0x89a26ec6ff0a99 0xfcc26e8649143a)) (q (w 0x6442e2815b0a2a 0x2ea401a80da8a9b 0x64424c854d085e 0xc1421d85c5013a) (w 0x1a340e6807c8933 0x7c2e4830f039b 0x153601a80391232 0x2a742cc85cd0ae9)))) (q (q (q (w 0x1cf441682310ab2 0x192450e88e70412 0x1fe44df87be8b3b 0x12142ce86ff9116) (w 0xd640a1854b0a0e 0xa741f986d312d6 0x9ae133826a8b3b 0x30ea393ca43061d)) (q (w 0x31dc12b8a9d13ca 0xebc242803103de 0x1cf42ce85070766 0x192450e88e70412) (w 0x1564393854b053a 0x25ac1ac81430dfe 0x229427c42578da6 0x152c2ac89f704ae))) (q (q (w 0xb541ac81430dfe 0x1b4c4b5885906ba 0x1c9c1f98649143a 0x240c2a6809d0626) (w 0x280212bc68d0dae 0xd640a1818913b6 0xc24156885906ba 0x25ac07b802b0156)) (q (w 0x27dc625459d8da6 0x50c37f85591876 0x1de442c835d06b2 0xf1c01881ef0616) (w 0x1674393825707e6 0x1f4481831304d6 0x2742a680db0382 0x1a3436b86d312d6))))) (q (q (q (q (w 0x17243248a1d11ce 0x56c0df84dc84af 0x10ec2e28ba904ae 0x2fa12bc499060a) (w 0xd741ac82670ae6 0x2742e4807d10b2 0x246400f830e817f 0xd741ac826b0072)) (q (w 0x1f448188590626 0x1a3436b809d0b92 0x9ac54988588073 0x6ec01c426780fa) (w 0x10ec2e2815b017e 0x284a01cc499060a 0x2fe45388a90bda 0x27dc43a88a30ffd))) (q (q (w 0x89c0b580bf0ab2 0x2874104876f0ebe 0x148c02c40bf8c92 0x111c016872680b3) (w 0x2fe16a80be82d7 0x10ec189844302d5 0x140038305013a 0x2bcc4d1854a8887)) (q (w 0x7c16180db038a 0x141878309022e 0x7744ac83c489bb 0x126c4d1813c8ae7) (w 0x18244ac89670762 0x36c1618573038a 0x81401580211582 0x5ac1fe800509ba)))) (q (q (q (w 0x4f224dc09d0b92 0x341c1d881c509fe 0x301c21f857301b6 0x269c560802b0042) (w 0x20c424d8a350156 0x5ac2e483fd0b8a 0xc1404e843b0626 0x2fa010c005000e)) (q (w 0x1de41338859069a 0x71408b80310616 0x95c01c854d01b6 0x172403e80210932) (w 0x5ac1f983fd0886 0x10ec2e280130626 0x140038305013a 0xae48186f08043))) (q (q (w 0x126401cc68d0dae 0x2fe00380050042 0x1b5c01084ef0055 0x2fac4f640218d1a) (w 0x2ea42e28021177e 0x170c5a04021817e 0x7742a5895909f2 0x1c2e2843b0042)) (q (w 0x1418280bf1752 0x276c5304021800e 0x5ac01287268057 0x36e45885f8817f) (w 0x4f63e0819d0ff5 0x1e60f483ad00f1 0x5ae071829d11b1 0x335212bc5970d19)))))) (q (q (q (q (q (w 0xb8c62142678666 0x8141858c0705c7 0x8408b833304ce 0xb8c31442678b92) (w 0xc162e48ac10042 0x10ee42d86b51131 0x10fe281858f1405 0x10fc1f682e30c4d)) (q (w 0x17240108ac1060a 0x273403e42e384ce 0x17240e682e2860b 0x30a20e6c267036e) (w 0x7340f182050662 0x1c5f641cd8042 0xfb627488ea85c7 0x31aa21fcab3072d))) (q (q (w 0x10fc4c1894112b2 0x11a457584691672 0x269c36280be887f 0x2b4c2a585f90626) (w 0x8434686d7087e 0xc4c6b740bf87da 0x12cc0c886030bf2 0x13e41d888350a9e)) (q (w 0xe62221c46108ca 0x1fdc3ce83130342 0x110c05f4461934e 0x1a3436b843f08c2) (w 0x27e205fc3ed0042 0x2fe05f83ed8b92 0xc2a21fc3131399 0x47c524830f14a6)))) (q (q (q (w 0x10fc4d341cd839a 0x1de44e284ec8887 0x2ac56088eb18ee 0x110c0e68021146a) (w 0x1f405f8279087e 0x13c447541cd8b92 0x2fc0e681b704ce 0x23dc4f0866e817f)) (q (w 0xd404e83cb1212 0x45c351819109f6 0x99e1958d1e839b 0x2ec47b80f10169) (w 0x2d65ce807304de 0x3c4195c3c70a01 0x81401d8b110062 0x13ec13380b50012))) (q (q (w 0x27401a81cd09de 0x45c05f8191121e 0x2d624b87308077 0xf61e3803d07e1) (w 0x6da0e6c11f1491 0x2bdc481403b8076 0x12fa1e3c32709a2 0x65c3ed43cb9ae2)) (q (w 0x65c37244438fee 0x10bc34084ee88c3 0xb42232c44305da 0x126639f87670ba2) (w 0x1d1a024c2a50091 0x365224dc29d1222 0x137619083250c2a 0x1c642a085cd0ef9))))) (q (q (q (q (w 0x17b43b444ff8412 0x140c26c84dc8a07 0x1f64104873d0ede 0x146c2f687d10f8e) (w 0x8243af8c708a83 0x1f7c2f685410a9b 0x137463445418fae 0x1f64104873d0ede)) (q (w 0x15ce2f687d10f8e 0x134c26c82090ebe 0x2d522c7c7d70fbe 0x15042c7820909fe) (w 0x13fe3ef85ed0fae 0x15063ef85ed1555 0xf5c30c838b0bb5 0x171c3e5458f8b12))) (q (q (w 0x7043e287890b2e 0x135c3d2854f0322 0x1cf43af858f0ae6 0x130c104868d0ee2) (w 0x1f6445e87dd0a82 0x1f7c2f687d10f8e 0x18cc39044d789fe 0x7043c482a50fca)) (q (w 0x8243af873d0322 0x15444e487888383 0x1cf431987db0d02 0x2dc22a0c1c10412) (w 0x1f742a78a8309d6 0x7043ed85410166 0x1f7c2f684ff09ae 0x70455a8c708383)))) (q (q (q (w 0x1f7c2f682090ebe 0x135e3a587fc8383 0x2ada27fc2a50f3d 0x1ad449c416d82da) (w 0x15ce37a8b1c8a83 0x16a42cd85df0e91 0xd940598649143a 0x163c1ec8afc8b1f)) (q (w 0x1eb42eb83170826 0x1b5c32489ad122e 0xd94059848f0d1a 0x2de22c7c5a905a2) (w 0x1fe0c6818900fe 0x1c72237c1bf08dd 0x165e2e785d119ce 0x17e22cecbb71969))) (q (q (w 0x2b22efc2970646 0x1d1c09584d50832 0x2b6369866d0ece 0x17fc1ed82170089) (w 0x122c32489ad1362 0x117447486d50d06 0x82438c88d10536 0x4ae20a88fc808b)) (q (w 0xbea20cc5a30c85 0x1aec07e8733067a 0x114c33d46038d1a 0x1856199830a8c13) (w 0x189e12181dd1409 0x235c22984a5086d 0x19be116828e8cdb 0x265a341c90509a9))))))) (q (q (q (q (q (q (w 0x188454580b305ae 0x78c0f383c48d47 0x45c1038c53060e 0xb6449e43c5800e) (w 0x186413083d709a6 0x1b2c4638395118a 0x292a1ebc2090d9a 0xcf435f46d5840e)) (q (w 0x8a372c733132e 0x265a268c32709a2 0x66c46f46f58c22 0x15ce2b9888e8dff) (w 0x11d428a83f30681 0x261c4fb471d8a26 0x30ec2e788388e43 0x288a393c64911ce))) (q (q (w 0x1d04567895d0b4e 0x17bc39e88e70f86 0x1da410486490bda 0x130c24e87bb0afe) (w 0x13843de8a470816 0x1efc2ac84e90f82 0x1f0a398c7b50b8a 0x1f043de881b0a06)) (q (w 0x13a427084e70986 0x139e237878689c3 0xd742a8862107cd 0xedc320881d0dc6) (w 0x17b42f78acf0f86 0x1da439482d70bd6 0x1ecc3d486cb118a 0x291c20584c30f76)))) (q (q (q (w 0x1f042bf87310f7a 0x13843df855909d2 0x138623e86fa87cf 0x2a22281c1910a9d) (w 0x1e9237dc35d0716 0x2044398c46f0292 0x1ef41cb82a50f0e 0x30ac2ed47418f4e)) (q (w 0x1a423a4c3e70716 0xa943d787870e62 0x15f43a483970e82 0xf9c3de83130c5a) (w 0x82439e86cd0f4e 0x1e9415284e68e63 0x1e9c3de87990bf2 0x1d042bf874889cf))) (q (q (w 0xc4c39887c11746 0x82439e86cd09ce 0x1cfa273c3e70a06 0x176a398c2a50342) (w 0x1ec23a0c6190722 0x171c3df44e789ce 0x5b424a89668e93 0x1384049807d0b8e)) (q (w 0x11a4602846b0f6a 0x112428187a70f7a 0x2512270c3e70a96 0xe04515477d854a) (w 0x1e1c0e184490efa 0x139c270854b0a9e 0x1d2403e41c387ce 0x1ea415282570f5a))))) (q (q (q (q (w 0x28e2270c7bb0f66 0x1e944a5807d0b8e 0x11a42378c0508d6 0x1a3436b84e10f0e) (w 0x70c3e187a70f7a 0x153c0c8854b0892 0x238c46f41c387ce 0x3342f443e78106)) (q (w 0x196c13d834288d7 0x20c42244e18576 0x20c44044e78f22 0x1d1c3f947498f42) (w 0x434040865e8efb 0x197e4248b5f0f36 0x33723cac0fd0385 0xad41a2479d8766))) (q (q (w 0x184537436786ce 0x269c2768b3480c3 0x1e563ca8c988f4b 0x17a23d9c0831b0d) (w 0x1564365874d1616 0xd6c15685c7114e 0x1f4653285f88f97 0x1f5e2ed83911189)) (q (w 0x82439e858908a2 0x1626049867688a3 0x19de3c5819d0f0d 0x19dc0d981a10f4d) (w 0xaec18a8a728367 0xa0449746778426 0x325a3ffc9510576 0x25d240dc55b010a)))) (q (q (q (w 0x355444c481d9162 0x20d618c89969063 0x3243ac4c30c55 0x1afa154c2a9054e) (w 0x1564671488f8576 0x237643f88b18c92 0x1762471c74f10c1 0x306a47ec7f311ca)) (q (w 0x30ea482c7f91332 0x78c52649098afe 0x21846a0884083c7 0x246622d8c789223) (w 0x215a3abc7570911 0x2112497c85b11ae 0xaec4a4493991ae 0x2516047818e927b))) (q (q (w 0x1f24a4c8c910a5 0x13ac424494b8b8e 0x130c35088c91746 0x21124a8c8510f9a) (w 0x130c4abc8d70b92 0x65c275884912eb 0x8a4c6c7cd0fd2 0x214c4c680239746)) (q (w 0x130c428819712a2 0x25d24c6c7e90f9a 0x21243f484f114b2 0x86a4bac98d09d2) (w 0x145c16486430b7e 0x21342768b6f1652 0x6ac4ba807d07d2 0x13c43d784e91092)))))) (q (q (q (q (q (w 0x21240d589490f9a 0x130c27884e90f5e 0x130c6d341ab8f9a 0x6ac428897500fa) (w 0x1f3427581c30352 0x1cf42f586fa8437 0x2f2c104876910b2 0x21240d8895110a6)) (q (w 0x1f40d588510436 0x6ae3e684c312ea 0x19d43a38321106d 0x212c4288997107e) (w 0xd8c26188431006 0x86e3e681b11082 0x20fc3a3831f1231 0x210c401884b132e))) (q (q (w 0x14740d883630986 0x13c43d787cd1082 0x6c433a81ab0436 0x265a10dc7cd0986) (w 0x13ac0e18ba30352 0xd8c10d884909d2 0x6ae0d588410f9a 0x190a10dca671609)) (q (w 0x16642d385d102a2 0xe9c5828adb07e6 0x213c5d4884d175e 0x1f920a8c649143a) (w 0xc8448c865906e2 0x544428872b064a 0x116c4228d0b0b8a 0x200c42585471416)))) (q (q (q (w 0x14740d584c31086 0x1f340d882030f9a 0x130c0d8867482a3 0x1eba0a8c1510f9a) (w 0x2d04268828d1506 0x6ac037884d10a2 0xba101c1511092 0x54442484d189fa)) (q (w 0x6a4101451d8356 0xa3454187af0f9a 0x54442481ab1682 0x147628e8203909a) (w 0x80c36287811089 0x544424821b0a3a 0x6ac03784c3109a 0x80e5db862082a3))) (q (q (w 0x14760a187330fd1 0x6a425684750a26 0x1b4c38584fd0f5e 0x1f340d5806f0986) (w 0x23240cc87e88d8b 0x130c36286fb9092 0x1b160a888530f9a 0x214c3e684c30df5)) (q (w 0x6ac0a886c509a2 0x22242e786368357 0x2e8c35044d186ea 0x13443f445cf90a2) (w 0x6ac4288ba70c2e 0x214c104875f0ede 0x6ae26187cd02a2 0x185c254856f0ea5))))) (q (q (q (q (w 0x130c2f682090ebe 0x213c49a884089a3 0x12ac5b884751832 0x2a2c3b844ab80de) (w 0x12b423b86e3124a 0x102c25583d509a2 0x212c2758a8300de 0x58c42688431006)) (q (w 0x1b4c38585370356 0x8243af8617042e 0x2e8c26186a10bda 0x12ae261860d0d42) (w 0x1bfc0a184031089 0x11d4419879115aa 0x1b4c4b5870b095a 0x13f40378ca10f5e))) (q (q (w 0x12ac42884e909f2 0x1fa40d584c3109a 0x19745d484e68807 0x213441984f90fd2) (w 0x1e440cd84e90356 0x213427488331942 0x12ae3d781ab0fd2 0x1c2c4dc84751459)) (q (w 0x1fa403786d312d6 0x134625588510f5e 0x12ac42884c30045 0x134423787910336) (w 0x6ac2018853109a 0x340a011c7af0fd2 0x214c01184fd037a 0x8e0d5884d0806)))) (q (q (q (w 0x36407982e106ad 0x124c0d5815b02ea 0xb8626185ce81b3 0x100e0378ca113cd) (w 0x5cc170841f09d9 0xe041bc885303be 0x31cc60c849301b2 0x100c0d5815b109a)) (q (w 0x3660d5815b0986 0xe04201ca8710a5 0x107c427817706ba 0x13c428a885107fe) (w 0x6ac0ad884d09ca 0x2bfc42944ab81b2 0x3b41f78bc9026e 0x306424984830a02))) (q (q (w 0x8c26189e701ee 0x214403781ab02b6 0x2c21f7c4ab01b2 0x144c28a8483083e) (w 0x12ac1f7824f09ee 0x6ac426815b01b2 0x130c3b440b18fd2 0xe5a06cc8510c22)) (q (w 0x116c48c86e30712 0x185c19083250bde 0x210c401884b0c3a 0x1d7c36688511082) (w 0x130c46986750826 0x1fa40d282090e32 0x17e21c4c0231092 0x1844371836115de)))))))) (q (q (q (q (q (q (q (w 0xfbe2f785f10dea 0xf641f780d90d81 0x234c33a84130712 0x21441048719034a) (w 0x130c42188031096 0x21043f480231092 0x1a043d740b18162 0x21240d687910352)) (q (w 0x36642687cd0362 0x3644268bc70c71 0x24c432440d99552 0x3640ce87ae835b) (w 0x298c57441b18fd2 0x214c1b289968713 0x153a1f7c8410362 0x16a4096441f8046))) (q (q (w 0xdcc2e3884f15b6 0xc8c18f882b072e 0x95c15287310732 0x6f40df87af0f22) (w 0x19243668a1d083e 0x200c42588530412 0x4b63f481b11086 0x1f9439e835d185d)) (q (w 0x1e4422482a50412 0x6c4096897f0a96 0xffc639412d8046 0x12ae10b8d16883f) (w 0x20f2042c0851079 0x196c3f544d18102 0xd8c34844e79956 0x1864368839489ef)))) (q (q (q (w 0x1ffc49045018636 0x1ef40d487da8adf 0x7c414c82868353 0x7c60bf8ceb0ca6) (w 0x22c214cc95b0319 0x213c64d85cf8b52 0x31cc429882b0b8a 0xfe231cc3fd0356)) (q (w 0x2b6c45885990476 0xec42498c191082 0x171442785a90356 0x1bb43678a25109a) (w 0x104c28d845b0d52 0x130c0d887470cea 0x212c01188490852 0x2c0c2cc423b9086))) (q (q (w 0x16a44278adb1162 0x212c1e786a90dda 0x171411d884f1086 0x28943a38413108a) (w 0x212433a851b0d9e 0x114c0d884c30046 0x212426181b10e8e 0x114c424423b8046)) (q (w 0x171442245998046 0x21243a385990d83 0x16660d884c30046 0x1b1623b848f0ea5) (w 0x116c2cc8adb0e22 0x6ac0b188431096 0x6c43a386750826 0x1bc01188490986))))) (q (q (q (q (w 0x8ee11d884d09da 0xb022ccc3d91365 0xb3c23c877306d2 0x1abc3a985e50c2e) (w 0x1c4436e8ba70d42 0x212c56d86c50b32 0x6ac0b188431006 0x6c43a386750826)) (q (w 0x231c01188490986 0x25a4365874d0e52 0xb0642788510d9e 0x275c46283d90e21) (w 0x210c42582e11746 0x1b2c46381ab02c6 0x212433a87470826 0x21440d884c30046))) (q (q (w 0xb8611d884d09ca 0xb02058c23b0161 0x1e4422a88450b8a 0x1bc28280b10376) (w 0x6c43a381ab05c2 0x8ec01188490986 0x2b6c37b80608163 0x123c24385e30aae)) (q (w 0x58c421884b0e22 0x214c05881ab0816 0x130c01188490cea 0x116c365874d0362) (w 0x21240d884c30e8e 0x18e449c41ab8046 0x6c40d5862f0162 0x2c601188490986)))) (q (q (q (w 0x130c42481b112ad 0x2122011c0b10046 0x2c60d8884511ae 0xe520d5c0f71239) (w 0x2704369423b8636 0xb8633f85128583 0x10ca1ecc943146d 0x191c452448f87e6)) (q (w 0x15b41ae83650a0b 0x97c12045578ad6 0x18e622485d48b33 0x1422350ca871139) (w 0x7940f58313134e 0x155c4cb46d183d2 0x35f462e46ed90be 0xc4c19387bd0a26))) (q (q (w 0x155c24f88a1132e 0x204237ac1eb10be 0x265c0a186fb8626 0x217c2ab8bdf0dea) (w 0x1bd60f481eb03ca 0xa7403e85c70d41 0x204c24f88a10fca 0x7a40f281eb12b2)) (q (w 0x11d415686928d43 0x1f6c0ad8c1906ae 0x318c350835d06ea 0x79437a89591026) (w 0x1a8624f81e903d6 0x318c368854d1141 0x7ac3508959093e 0x1bb22a6c1e903ca)))))) (q (q (q (q (q (w 0x1afa350c2ef0da2 0x56c5ef810d1626 0x265c1ae83750fb6 0x1b4435089591026) (w 0x7a42a6868505de 0x1c82350c1e503d6 0xdd451287db02b6 0x22742ac89970d9e)) (q (w 0x7ac4ac88130b8e 0xc1618281e903ca 0x252a222c3af0889 0x8443e8acd0b12) (w 0x1dd45ef8143169a 0xebc1d68a1b0a26 0x11140f281eb03d2 0x21342a683050626))) (q (q (w 0x172443e43058d42 0x7bc40b898b0776 0x1b2c18987291852 0x155c350884d132e) (w 0x7a42a6868510be 0x111618281e503d6 0x155c222885900f9 0x2b32182c30510be)) (q (w 0xebc1d685c90b8e 0x13ac5538740888b 0x2f7c0ce87bd0afe 0x111424f8c631142) (w 0x1b2c32488c7135a 0x6440f481eb03ca 0xbf2222c959060a 0x2f7c0fc883d02fe)))) (q (q (q (w 0x213436886cb1266 0x111403e829d060a 0x15360f481eb03ca 0x13ac08d83cb0621) (w 0x1e144f48483055a 0xf2e23a83af03ca 0x204c182819d0f7a 0x7ac0f2844512b2)) (q (w 0x144c365874d0a9a 0x1a8645087f703d2 0x1a142618a6b110d 0x1a8424f8cc30aa2) (w 0xc140c883af15ba 0x1c240f581e503d2 0x144c23a85150d96 0x6a40ef8172893f))) (q (q (w 0x1a860c883af03d6 0x1a8449483cb1141 0x256440983050ad2 0x127c0f581e903ca) (w 0x1d342a684450a26 0xd46c143cb8d96 0x67448b87bd0626 0x5545ef885f129e)) (q (w 0x1e40b7807702b6 0x7a40f283a903d6 0x1de0c883af075a 0xc9411a822f077d) (w 0x1dec4108013059e 0x217c4a78557122e 0xeb41d4815b02aa 0x21bc40c855d075e))))) (q (q (q (q (w 0x7a40f289591026 0x110c0a1829d03d6 0x111403e83051142 0xe1a03cc2090d9a) (w 0x2a6c0d48b3702b6 0xebc2b6807700f2 0x256440983050322 0x794222807d053a)) (q (w 0x1b342a681e903d6 0x56422140778412 0x1de18283cb00ee 0x1e618d84cb0e55) (w 0xb8a0b7c07709f5 0x8d603381a9823e 0x334a171c9190ecd 0x15742d486a3151e))) (q (q (w 0x1dc449886f1032 0x171c44e43058546 0x1ad454c807d060a 0x217c03b88930932) (w 0x7a40f289591026 0x1b3439e84fb03d6 0x2a2a1c3c0770412 0x1f942fc85d7042e)) (q (w 0x20642ae830519a6 0x82439e8a8f10de 0xc1603b88930b52 0xdcc246845914d9) (w 0x22f433a8545176a 0x16a4547830507b2 0x127443788190aba 0x2f7c5f7871f02de)))) (q (q (q (w 0x224c0f481eb03ca 0x1dbc39e86cd00ee 0xea62e3889d0412 0x18341d489591149) (w 0x204c18287048753 0x1dbc1d488a112b2 0x7942e3889d0412 0xc160b781e903d6)) (q (w 0x228428488eb0445 0x2df4261887d0c56 0x224c2b4856d0cea 0x7944e6831300ee) (w 0x1c640b781e903d6 0x88e182807d0412 0x17fc2eb845b0955 0x21bc40c855d0c66))) (q (q (w 0x216414e80771126 0x82439e816f139a 0x1414111830500fa 0xc1403e885906ba) (w 0x88e2b5856d02de 0x2464310863f0e8d 0x15744cb87e505ae 0x88c342886f1032)) (q (w 0x794409851f0a36 0x1dc44981eb03d2 0x2274059816f12b2 0x7944ac88130b8e) (w 0x21620b7c1eb03d2 0x1dc0b7807d09f6 0xc160ef817882df 0x279a1d4c45d1375))))))) (q (q (q (q (q (q (w 0x88c34284cd01fe 0x148c3ed8bdf02b6 0x1dc44989591026 0x7ac0f481e5070e) (w 0x3b42418c18875b 0xeb43de81bb02ea 0xd7431983a9194a 0x56c104873d02de)) (q (w 0x256440985230fb6 0xe1c03b8893075e 0x7940f581e90446 0x130c6618d7a82df) (w 0x1dc0f481e503d6 0x1dc44986750446 0x1de03b84fb02de 0x1a020b7c29f09a1))) (q (q (w 0xa6c35b41e580ee 0x1ec607878b0c92 0x7ae309893a83d3 0x258a111c90f0132) (w 0x239418f80ad0942 0x269434688590bbe 0x1f8c3f687f500f6 0x32143c581b90536)) (q (w 0x37c050807d01ee 0xa1c0f98970815b 0x1f9412d88cd05aa 0x7a4094864911a2) (w 0x1ec52580ad0242 0x943f187f505de 0x37c050807d0536 0x23b2050c78b0372)))) (q (q (q (w 0x2b63708a3f017e 0x12b405687771225 0x1b2c3b187090f8a 0x11d407b807d0536) (w 0x1e2c3f587f101be 0x1c2425684c30b92 0x3dc23a87f10d96 0x12b42618b0f026a)) (q (w 0x1fc451f86cb0e12 0x111a0dcc0f708ea 0xa6e04c81e9880a 0x2eac315857d09ad) (w 0xa6c22488f7092a 0x12b425884c30766 0x17143fc86cb0e12 0xa6e03b87f108ea))) (q (q (w 0x37c14fc4730905 0x1c2425883b303d2 0xccc14d80a10d96 0x3dc3f98a4b0ff6) (w 0x28fc08b87f108ea 0x1e3425640a18372 0x28448980ad0373 0x1fc406f847501ee)) (q (w 0x1fec26581b88143 0x31ec28a40ad8fe2 0x12dc3598405088e 0x28425a88eb0dc2) (w 0x29d20f4c07701be 0x29942fc831309e6 0x12542a584690366 0x12d4475811b03d2))))) (q (q (q (q (w 0x2820f4c0df0142 0x1014370429b88fa 0x28406f84b511d6 0x17e418f8044870f) (w 0x1fd43c585c50ff2 0x1fcc64287e30fda 0xfb408d81e9036e 0x11605085c900fa)) (q (w 0x7a604c88f7088d 0x1b8414d8387008a 0x28425a88eb096e 0x1eb2022c07701be) (w 0x19c44c8895053a 0x1f424a84b312ce 0x23dc23184670b8a 0x111c2e4844908d2))) (q (q (w 0x1972050c07711d6 0x1ec04c87ab033a 0x23ac06f80f70142 0x243a04cc11b096a) (w 0x197403b81911412 0x11404c84b501ee 0x3dc32e40a180f6 0xbb214dc07b008a)) (q (w 0x15c14d819102e6 0x125c022809900ba 0x172405240578142 0x26425a88eb00ae) (w 0x20432e4057808a 0x2ac612405d8366 0x3204316821f0612 0x1e1c19387a10c52)))) (q (q (q (w 0x6cc2fc831300ba 0x46c25a804501ee 0x111c2e4807d053a 0x15e022809900ae) (w 0x37c3d5819d0071 0x46c25a88eb008a 0xe602b84050626 0xe45a6840500ad)) (q (w 0xe606f84b511d6 0x37c08b843f1699 0x3084234854a80af 0x1c2425684c3115a) (w 0x840c2865d0d96 0x1f402b8121017e 0x11423a80f70b92 0x6ca01cc03901be))) (q (q (w 0x6dc02bc42f1202 0x24ec5c5801080bb 0x68402e811708c2 0x11406f8039034a) (w 0x1dc49f403980ee 0x1014605846480bb 0x16c03181728133 0x18e03b81e880b7)) (q (w 0x3dc050cac90e65 0x11620280450132 0xb0449640398072 0xb402283b308ea) (w 0x3dc06f8039096e 0x50c0c887328073 0x10f468085150a9e 0xff43a1404580ee)))))) (q (q (q (q (q (w 0x3dc0228099888e 0x49c012802d0246 0x11603b803901be 0x236204cc0770131) (w 0x1f464380990892 0x1fec03b85c90d02 0x940168123008a 0x11601c80df024e)) (q (w 0x153c24a81310c51 0x11427e80990d66 0x49c012802d0246 0x11603b803901be) (w 0x2663c88d410f3d 0x2965ae825304d1 0x4863fc88e10f3d 0x2f420b9cd2f1155))) (q (q (w 0x94e24181e98756 0x111a14dc0df19b1 0xa6c129850d053e 0x1140028123032a) (w 0x37c0938025005a 0x2d7a0cac1910072 0x12b417e8ca90996 0x1b4c346870b0d76)) (q (w 0x12540a084b30626 0x23dc2338493092e 0x502129c07708ea 0x124c24b8141998e) (w 0xe1e26181b88537 0x1bc23a80f70282 0x49c091801f0322 0x89401e43a981be)))) (q (q (q (w 0x3bc09782258012 0x9c414d83b10752 0x2ec06083fd01ae 0x3640ca8253088e) (w 0x48c03780f70322 0x94016801f000a 0x1f402280df024e 0x36603b80390b92)) (q (w 0x9c41d880ef0449 0x2ec06083fd01ae 0x125c09788f7088e 0x9400f802d000a) (w 0x9c40a040d780ee 0x1452097c0bb0182 0x1f421e82530a3a 0xe1c09741418b92))) (q (q (w 0x11d407b80d70282 0x9400f812300de 0x172402280df024e 0x2f206bc0d90072) (w 0xd6415b81af04ea 0x132c21d40bd86b6 0x1f7a05ec0bd1a8e 0x2b42658da10d72)) (q (w 0x17ac0f68a5d04d2 0x9ac03e80bd12ce 0x198c4b582090ebe 0x1b4c38584ad0d1a) (w 0xff4678806f08ea 0x171400284470a1a 0x2b430f40bd8b92 0x145425981430142))))) (q (q (q (q (w 0x10f447b8467092a 0x4cc09881bb017a 0x48c23a80f701ae 0x49c012802d003e) (w 0x36401c804501be 0xb743fe40bd80ee 0x1e2c3f9845d0f5a 0x14a432e40d78ff2)) (q (w 0x197c513862913ce 0x14341fe829d01ae 0x4cc098829f088e 0x1714091806f01ee) (w 0x37c0938025005a 0xe42e4807d008a 0x351a016c0bd01b2 0x29c405281e90556))) (q (q (w 0x1974259850d0cc6 0x125c4b380a10d1a 0x289c1d383ab0926 0x1403e829d0906) (w 0x25ca06bc5c90b8a 0x130c2be88fd0b26 0x20e43a389b10e7a 0x11746438209015a)) (q (w 0x1fe40fc87f30f16 0x2f401680d70fd2 0x1142e4807d01b2 0x49c23a80f70b8a) (w 0x632016c03901be 0x94370893b0c26 0x9606f80f700f6 0x1b84402816f0021)))) (q (q (q (w 0x1162be89728023 0x321c4d8855903f2 0x48405087e9063a 0x1f400881190346) (w 0x111c2e4844911ee 0x3dc369896b004a 0x12d401c80df08ea 0xb425b847d0b8a)) (q (w 0x1143fd402580ee 0x27fc4d8855903f2 0x1e2c3f988e5190e 0x1e82022c7e90ff2) (w 0x24242be87531722 0x5bc3cf80990ab2 0x251c0fc86cb0e52 0x26634686bb03f2))) (q (q (w 0x6c4050ca710cb9 0x82439e80450132 0x9403185c900fa 0x12d401c847501ee) (w 0x1714016847d096e 0x2640d180a0804b 0x3dc03e80110232 0x4625a80df08ea)) (q (w 0x12c16980cd0d59 0x1ccc3a985e90682 0x213c56d80130cba 0x200c42188050362) (w 0x1b3c51286cb0e9a 0x10142e48010808b 0xb401c85c5004a 0x15641a0893c8023))))))))) (q (q (q (q (q (q (q (q (w 0xbfa031c6ef1012 0x15f448882bb03f2 0x1f4031801f07e2 0x1d3451285c9014a) (w 0x1b3c02286bb0e52 0x4447b868d0d96 0x12d406f847501ee 0xec428683f3096e)) (q (w 0x94202847d07fa 0x1dc01680390b8a 0x8b45ae87ea8023 0x28942f4859f0576) (w 0x1b2c36789990e9a 0x143400887e90ff2 0x37c23a802507e6 0x13ba008c5c50072))) (q (q (w 0x22fa00fc19100b6 0x11f468440259aba 0x4401684b500ee 0xb652f89cc8023) (w 0x146201cc3130611 0x1dc237404582b2 0x18742f6817280b7 0x206c07440638c32)) (q (w 0xec204cc8390d1a 0x1dc27240a180ee 0x2b603b8a46814b 0x2af205ec077138d) (w 0x1dc27c40d780ee 0x3e03b800e81b3 0x22006c0770019 0x1dc276400980ee)))) (q (q (q (w 0x3a603b824e81bf 0x3012090c0770eb9 0x1dc632412380ee 0x4be03b8c76824f) (w 0x2f1a098c0771a05 0x1dc361413380ee 0x5be03b85388283 0x248a0cac0770d49)) (q (w 0x1dc69f41a380ee 0x7a603b88f6835f 0x28520c1c0770305 0x1dc27a422580ee) (w 0x94e03b8a30849f 0x20ca135c07714f1 0x1dc684427180ee 0xa6e03b83c484eb))) (q (q (w 0x18d214fc0770551 0x26a41ab407780ee 0xe5a154c35d071a 0x4bc05542b794ca) (w 0x17e20f3c1e7065a 0x19dc54c42dd85ea 0x283217ac3650b6e 0xc76423839f0742)) (q (w 0x21521c3c1a10bf1 0xe6c4fd431d863a 0x20bc36587290742 0xea612d8b64874f) (w 0x21c44e985a1015d 0x17a42c182b10b8a 0x1ca43a68a1d0aea 0xe6c19c86cb0c92))))) (q (q (q (q (w 0x443683a1073a 0xc741d38279073e 0x17342e389d28003 0x24c450e85750866) (w 0xe6c36586490e52 0x219c1d383a1073a 0x211c2f440018002 0x365a18ec39f0742)) (q (w 0x2ac42a43a786c6 0x1f942fc833d0626 0xc7443587ed034a 0x1b2c394857b03de) (w 0xe6c1d080011086 0x8b40578870875b 0x9fc417828f0b8e 0x292c43983ad0522))) (q (q (w 0x21a42bd811f03de 0x1ccc160872900f6 0xe741cd86cb0cba 0x1fb40d2839f0742) (w 0x3dc43580011086 0xab4394890684ff 0xe6c13f831d0d96 0x9fe00088430742)) (q (w 0x2f61ff80bd0a25 0xe6c3658729159d 0x233a1cec8730742 0xc4431280f709d2) (w 0x15ec45b81ef0afa 0x1c2c15685eb0e52 0x1b4c18e87530d96 0x9fc1cf83a10736)))) (q (q (q (w 0x60008843073a 0x9fe0f38a350281 0x3ee00080f901f5 0x1ee43f980fd0e65) (w 0xc7651a800881fb 0xe1a153c2a71801 0x26f42f44387854a 0x112c2a2439b8aea)) (q (w 0x91c09781d2873b 0x16c0d94247849a 0x2994507424d885e 0x41c782e2873f) (w 0x226402d87a285c7 0x1ff46c0819f0336 0x67e36389cc8337 0x72416e884b0035))) (q (q (w 0x1a345ab8093050e 0xb760008649119a 0x67c4e6829d14be 0x244045864a833f) (w 0xf4c30b408b8002 0x2ef2048c5850aea 0x79c18e438f8662 0xe862d18ad0863b)) (q (w 0xeb60e481cf1a65 0x22021d7cae70ff5 0x456243b195ce 0x240938bf6877f) (w 0x6b60d688f0878b 0xf2e09d842d0e8d 0xbfc1f581fd0ca9 0xfae000810d15c2)))))) (q (q (q (q (q (w 0x112c1dd873b0ecd 0x23c1e586570c7e 0x1be4399865d029a 0x1721f6c0010da6) (w 0x44ea43f1837a 0x10f600087168867 0xa21fc0010ca1 0x432a40038002)) (q (w 0x111600086568887 0x1c42230c00116a5 0x436e44638002 0x11a600086a888cf) (w 0xe8a237c0010dc5 0x432543a38002 0x124e000864e88e7 0x2e2224ac0010e19))) (q (q (w 0x4492449f8002 0x12ae0008b008943 0x8f225ac0011761 0x40fd423d8002) (w 0x51e000814683f7 0x32b225bc0010b15 0x466944d18002 0x13b6000891489cb)) (q (w 0x2de2279c00119d5 0x468544f58002 0x13ee0008af489f3 0x135200dc0010035) (w 0x42fb44d58002 0x7de00081f68a0b 0xaba23dc00108f5 0x410742af8002)))) (q (q (q (w 0x142600089d8841f 0x18fa28cc0010d0d 0x404a451d8002 0x148e0008918812b) (w 0x2aba294c0010a85 0x412b45398002 0x150e000858e84af 0x167226ec00109b9)) (q (w 0x42cb454d8002 0x157600086ac8aaf 0xf5a03fc00100fd 0x468b43d78002) (w 0x15ae00086828ad3 0x7c2024c0010091 0xcfc14240018002 0x1b5c355818b072e))) (q (q (w 0x7c6369868d12d6 0x1c92142c1491041 0x4409a800b000a 0x2e2e484050a1e) (w 0x1f941ca82a519d1 0xcfe34686d7026b 0x213c4308761114d 0x19ec3fe44059152)) (q (w 0xfe22b6c7f30f8a 0x306c05786f30b56 0x213c64d8841088a 0x434082880315b6) (w 0x214a1fcc6cf144a 0x210460d83470d62 0x2b6c4278c9b02c2 0x1a3433181590286))))) (q (q (q (q (w 0x20a40af86cf144a 0x172403e85c50016 0x1604374874e82c3 0x201c48881f9088a) (w 0x13dc3ee4347927a 0x584081834710c2 0x1ca40c5801507f2 0x1b4c365873312d6)) (q (w 0x5640a180470852 0x57c2e285c900fa 0x1faa0b0c00b1052 0xfe63f487f9127a) (w 0x1e4c3d881e510b5 0x1f3c04081930332 0x1bc086856f1242 0x50c1fc81610362))) (q (q (w 0x56400585c900fa 0x206414815f0b8a 0x7e41a382bd05fd 0x15bc4908861011a) (w 0x1b2c394868d0d76 0xa541b380008327 0x207c44d88610fba 0x4240bf8347131e)) (q (w 0x20424e81930206 0x1b2c35586630e52 0xfe40b081b10d1a 0x2c02384290b8a) (w 0x5640a185c900fa 0x118a000c82902be 0x234c39d84c9098a 0x1c6432489310ece)))) (q (q (q (w 0x3dc0c6400b8412 0x5864ce84368103 0x64e3fe81a51131 0x1f0c0ccc4eb0a9d) (w 0x66e0c881930336 0xa5661d88e70c91 0x33a1a3c73b0a39 0x13ea1b3c3d10826)) (q (w 0x62404784f5028e 0x11bc2348393031a 0x226420581a5076a 0x209c45184fd01d2) (w 0xefa074c47908ee 0x102c32e813b0112 0x11dc26188271146 0x19720c4c88308f2))) (q (q (w 0x220c26183938796 0x6240dc43b5833a 0x6741da889901b2 0xa620c4c4c30f86) (w 0x3a444c81a50796 0x130c441818909fa 0xeec5bf84fa81d3 0x6761fb8b3c8313)) (q (w 0x17ec07382b305b5 0xe8c338835f0642 0x39e0ff86970926 0x6e61a180510689) (w 0xa663bd82f30e65 0x1faa159c04d1301 0xe140bd42db834a 0x1c9c458417b80e6))))))) (q (q (q (q (q (q (w 0xeec21c86d285e7 0xed635d868c868b 0x30721dfc11b14e9 0x193418984c30afa) (w 0x8242fc88d71362 0x10d420787668797 0xfe636986f90896 0x44207cc0f90885)) (q (w 0x6c34641118926 0x46401a82e68817 0xed61da865a85cf 0x1b9a207c1c30f71) (w 0x7043f044358926 0x3b40bd800e8383 0x5ee0fc83b4801f 0x225442d8d9b0d19))) (q (q (w 0x30421180b8876b 0x109c2d38c108183 0x82439e86690a1a 0x2ec14884f101c6) (w 0x13bc05280750186 0x243c0db80350322 0x2a1c0cd44239566 0x13bc20f83810812)) (q (w 0xfcc092441f86ba 0x29bc37c8515076a 0x108c0bb841f0da6 0x274148807d0692) (w 0x2ec061807b0136 0x13c405280e300ea 0x243c01a84ef0322 0x272a052cab3036e)))) (q (q (q (w 0x1cc05080090792 0xa405d407380ea 0x4e409f80f100e6 0x46401a80a505ce) (w 0x2acc0db84ef121e 0xb6c42d40738322 0x6cc0cc890e80eb 0x16c21740a58322)) (q (w 0x2960528035036e 0x2ee0c881990499 0x66c3d6841b0811 0xa4421084490c86) (w 0x884004826f035e 0x28406082e7027e 0x4e407880290972 0x13bc0db80a50232))) (q (q (w 0x2ec0c8890f00e6 0x22ec1c889b08053 0x38c26184490afe 0x2ec0db802909e2) (w 0x554288402980e6 0x302c0f540738902 0x1ce277802900e6 0x172a052c8b309dd)) (q (w 0x28402080b9053e 0x17c20080ef01e2 0x1ac00f8001080e 0xa40c880a503d6) (w 0x1cc48784ef036e 0x10bc0f282ec803f 0x7e05d801e8053 0x1063e781970fd5))))) (q (q (q (q (w 0x1ce348838d111d 0x2961c283830019 0x11ba05cc28f00f9 0xf8c5bb40bb8cb2) (w 0x46c5a383330c5a 0x198446b87b48183 0x7c31689270986 0x58446b40c38626)) (q (w 0x3c6104883a81df 0xd0a08cc29d0815 0x194c149822f05e2 0xc541c681f70116) (w 0x22e3558391062e 0x147425783d10a8d 0x12d20b0c51f09ca 0x19044544177811e))) (q (q (w 0x196a0ccc5eb0bda 0x13e41bb8b5b0ae2 0x66e0ec86590db2 0x66c15885bd05f5) (w 0x66430c82150ad2 0x8243af889b103e 0x1a3435d86cf13ba 0x222c26984d90986)) (q (w 0x666130835d0996 0xb8a0cdc5d30c31 0x6643b3819b0be2 0x207c26989fd132e) (w 0x1d7c36682ef1136 0x1d3a0ccc60d0412 0x2ba0cdc0170032 0x1b6a0d7c05100a6)))) (q (q (q (w 0x129424a41f78426 0x90c03e4215820a 0x5be0af816e8443 0x20d2121c313132d) (w 0x20341b3424d86ca 0xe4c33a874710f6 0x1ccc32e804b0032 0x12bc369870b095a)) (q (w 0x1b4c3c0870b10f2 0x9862b488348033 0x4ee00c8c910275 0x2240c580530689) (w 0x1cec2278a6b0a7e 0x42c47c87091262 0x1b2c32486750e8e 0xb6e1dd87810d1a))) (q (q (w 0x27bc173c38b0ced 0x217440382da85e3 0xd9e43188571b16 0x127a1c1c10d12c9) (w 0x2df422983bb0e76 0x1c2c37c83ad070b 0xed636587290da6 0xf8e3fd8a5f0e55)) (q (w 0xd9e0c283670fd5 0x1bac124815f0f95 0x200c16d88448803 0x106e086884b021a) (w 0x23c160873b0a7d 0x208c44f8b7d0776 0x1be410487191102 0x12c26484cb0da6)))))) (q (q (q (q (q (w 0x2df220fc65d0e66 0x114c2528215068e 0x107c4408823113e 0x1b4c37c82090e32) (w 0x106c09d43478996 0x11cc2b084688277 0x14bc2ac808f0aea 0xe1439d8b7f07ee)) (q (w 0x2df41dd8ae308a6 0x116c3a343f7875a 0x12622b80488837 0x24dc10486cd05e9) (w 0x107e35a82f58d9e 0x10860e581c90511 0x2202211c52d0ad9 0x1472213cb7d145e))) (q (q (w 0x343444f4215842a 0x10e60f28792886f 0x113e152845d0c99 0x218c460872b10b5) (w 0x15842b185d688bb 0x112c28f854488d3 0x196426a852888ef 0x1a7218fc477063e)) (q (w 0x8fe11f84818886 0x23e437c84c307cd 0x124e34686d30e8e 0x2dd205ec0bd0a29) (w 0x11bc39980cb0bde 0x194c32c84f508e6 0x234043836113ba 0xc84192845908b6)))) (q (q (q (w 0x126c08c88590d9e 0x114c24d4459939a 0x12d423b851c892b 0x824399808f0e32) (w 0xaba1c9c65d0726 0xa841518089011e 0x2e8a24dc5090cba 0xcfe19f899703ca)) (q (w 0x223a24fc1e50f11 0x12960d8896f021a 0x1d9a257c0350169 0x215c42d84f788a6) (w 0x115622a84928a1b 0x124e42b849510b5 0x1256049829d03e1 0x125443d880d08b1))) (q (q (w 0x2244534811888b3 0x158c54a4511902a 0x129415c45298ac2 0x1e62252c01f00ea) (w 0x1b340a483630532 0x4240c642998412 0x15160e48dac8a5f 0x5de32e81770e65)) (q (w 0x5dc08481030889 0x15a604981188a8f 0x15b644f88231102 0x21744038d4b0231) (w 0x161602d8ab08adf 0x162e04986b51105 0x60e0c188250aa1 0x68c10d8159030d))))) (q (q (q (q (w 0x100a0d1c5510a9e 0x7943d8421b8476 0xfc45dd81b28b1f 0xd8c14245978322) (w 0x119c27c839c850b 0xdb61b681d90cb2 0x292a1cec1430e39 0x2240c544678352)) (q (w 0x194c27984f50b3b 0xa8c084899706be 0x142424d82e70542 0x1f40c2823510a2) (w 0x227c440856d070a 0x82438c88631046 0x1b4c38586f912d6 0x17142d0c68d0cc6))) (q (q (w 0x11822dec591112e 0x235c39e84d309b2 0x114c42e82090a1a 0x16f42c8862f10ae) (w 0xed40c245cb8b8a 0xc4c14d87b4876b 0x132c00c88bb01fe 0x292c2338185076a)) (q (w 0x14ac26984608537 0x14a422988d716fa 0xb8c29184608b9b 0x1cac1af84d309b2) (w 0x211436382ab0476 0x15fc45c85cd10f6 0x18bc22c807d0536 0x1c6436685bd0b22)))) (q (q (q (w 0x1b2c39482090e7a 0x24ea14dc5c50b96 0xd12171ca450352 0x11d41f982c10302) (w 0xeec0a185130a2a 0xa6c288894a88c3 0x119c03e429b8b8a 0x218c24983670a47)) (q (w 0x8d41a3818486cf 0x8d653e856d00fa 0x23540b185ef08c5 0x2ce4209845b086e) (w 0x2b2c2138ae70996 0x116403e8467030a 0x140038367046a 0x1d7c38c862f00ce))) (q (q (w 0x118a11ac29b0412 0x7d426982a106da 0x14ac4f882ab0476 0x215c2868841125e) (w 0x201c431886115ae 0x82438c86cd10ba 0x1c4a1b3c6cb0e52 0x6744f885270a8e)) (q (w 0x15645be848b0532 0x229c4408a7d10a2 0xdb610487191046 0xa84151801d01cd) (w 0x26c4567819d13e2 0x2424295845316fa 0x213c422884b15b6 0x22e451282090e32)))))))) (q (q (q (q (q (q (w 0x39e36587290afe 0x130c0cc85590735 0x666395818501ee 0xaec18d807905f6) (w 0xd9c1b6857f01ce 0x24cc3178235033e 0x2894365874d0e52 0x2ba073c29b0d9e)) (q (w 0xc9404382810822 0x304c48488590642 0x218456b89cd0232 0x1cf442e880710c6) (w 0x8d636587290412 0x21c1af8ac30821 0x21644e680af0b36 0x229c4fa81190ab2))) (q (q (w 0x1b2c394889f1046 0xafc39742fb80fa 0x1ce427a84730a92 0x22e42b186590ca6) (w 0xc94043857f1826 0xd7c1b081f111d2 0xbec42c829d139a 0x4c2e4807d046a)) (q (w 0x82439e86cd00ce 0x1b3c51286cb0e52 0x1a3c1e140138852 0x7415082d9046b) (w 0x8ec03c8d4509b2 0x2b3c48481f50556 0x2b5c42088c108ba 0x2174403886310c2)))) (q (q (q (w 0x1ca4104875f0d9a 0xff44b341f58d96 0x17a42f584750a1e 0x21442ac82bb0bca) (w 0xb66365874d114e 0x2bc1af80870821 0x46460981f383e6 0x172403e8c9b10b2)) (q (w 0x213c4258adb1212 0x22e410484290e7a 0xbee36587290afe 0xc6c03c81990dc9) (w 0xb642bf82fb0576 0x39c214801303ea 0xa6c365874d0e52 0x167c148866e8027))) (q (q (w 0x10b4218807d0bb6 0x82439e88790a22 0x7cc42c407980f6 0x82439e8c13046e) (w 0x7bc03c84290de2 0x2b3c48488c30316 0x216c40a8897073a 0x2894009899b112a)) (q (w 0x1b3c4b587290e9a 0x4e14d86d30d96 0x1862073c4f50ca5 0x1dbc26984d909ba) (w 0x8243b4873d0ebe 0x218c432857f0bda 0x220a0ccc85d100e 0x1c6439e85cd0b8a))))) (q (q (q (q (w 0x7ce2c888ab0412 0x1ad403e85c90b41 0x6141da83b083eb 0x1f431b84670ba2) (w 0x1cfc35a87190ede 0x17b41b285c50412 0x16440cc81f303ea 0x136426e429b8026)) (q (w 0xc6c3b4884b1006 0x265c39e876f0a36 0x17b41b2820908e2 0x6640f981f50536) (w 0x6120f9c5910026 0x1ee415681f598ba 0xc841938a73096e 0x198c151848b0626))) (q (q (w 0x1dc44cb88490ebe 0x1404104868d0e7e 0x1da42bf83650d92 0x225c44c843b0bda) (w 0x7cc42d88151122 0x166a0f9c0130b22 0x20c214dc2330b5e 0xb662618173168e)) (q (w 0x27401a81170061 0x235c19388830f86 0x22ac52582d90c3a 0x11d425d409d9896) (w 0x17a4395806301ee 0x214c15d831b0d7e 0x1e8c0f783b3013a 0x312c2278909159e)))) (q (q (q (w 0x1d7c45588a90ab2 0x1b2c3a687290412 0x16a454784e480c7 0x229c51b809d8d46) (w 0x1dbc39e889f1046 0x207c2ab42d98412 0x17b45d98637150e 0x1cfc2db821305b2)) (q (w 0x1b343b7806306ca 0x7cc00981990412 0x27c424380ba80c7 0x2ecc04883690426) (w 0x1ca451289970ee2 0x1d4c366875f0ede 0x1b2c36783650e7e 0x225c44c85ed0412))) (q (q (w 0x225442d88151122 0x4c0f980631336 0xad4592847a8027 0x1d4c2f28475057e) (w 0x1b2c3a68823113e 0x8cc131859a80c7 0x61407f807e8123 0x6fc05687c10f42)) (q (w 0x15442a583df0ca6 0x17642eb84490b06 0x1f7c32185a70b72 0xd8c1af83610716) (w 0x218c411889f06ba 0x1fc42c894a80ff 0x1b4c4b582090e7a 0x16c1c4864080ff)))))) (q (q (w 0x1f7c0f2897f037e 0xe1c3b2835d0f42 0x1b34431807f132e 0x13c221407f8412) (w 0x1ccc0c580af002a 0x122415f833d0676 0xd8432c81d90eb6 0x1d34369896b06be)) (q (w 0x2c241a040ad8d96 0x122415f85e108f6 0x18c16b86210eb6 0x227c56180ad0fca) (w 0x1b2c3a687291046 0x638ab2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1695883),(1,1805962143481282566),(4,98967590600839),(5,20605062415813225906826670323599138844),(6,98967590600843),(7,626452067739111748440538898577),(8,14161666199),(9,1117015865372704799),(12,67707446353342200230961174),(13,1072086298937728802744458010638),(15,1761313),(16,963884132261617799),(17,14564114486),(18,747791954688919371876713881617),(19,101167351849095),(20,15100772385),(21,1693492014999863326),(22,1116992766300389406),(23,117659959230487),(28,100617260679225),(29,1008920128266493985),(30,70125667467950870095929479),(32,102265050841121),(33,53199119357152700186869899),(34,115462278193291),(36,26297051423409302891913233),(43,123708950904865),(44,1711436585058967581),(45,123709487816849),(46,123708950970521),(48,1139539913509281964),(49,7342846332262518350634049186562079),(51,136351723864161),(52,1139547060938899656),(55,14362787926),(57,265742616799428630),(58,123157785034785),(59,626446022704158281875865084041),(60,4036739808165791985887622189936601575897423887),(62,1425454),(63,626472621950201652930070970399),(64,1288112508703596558),(66,355814610353643537),(69,589421233734336549391709442841101262397458),(72,13355924648405873598509),(74,193132550029904561722414415878),(75,13873609002798535352381),(76,7600878292668575506474),(78,61147023372255981744027074742804824096),(79,1139539913442271447),(80,14228750536),(81,136355146186857),(82,1139514620849135755),(85,1121499123901980838),(86,168799994583187696835446522879174825476127),(87,58830449360938),(88,1008919578443186230),(89,68727262240828),(90,7859263322892843270280),(91,1053965465087115302),(92,792727004046802990),(94,129207046307994),(95,136903090692231),(96,75263602232826695399973010),(97,616564265526766757595572543512),(103,2028471242300489109506482273075206),(104,16980082805),(105,524943402812058140477972693132),(106,24830951459),(107,1121530462735098056),(108,136904298930380),(109,95667175751712),(110,103366643605651),(111,136903762043084),(112,14094327955),(113,136354475212833),(115,2028387053007461865898507810070534),(116,623997043438917406904027439126),(117,10183021592041931055122),(119,827008931539898425213242834958),(120,30239724142617),(124,122404993754203550075928582),(125,15089589791725851959306),(126,8264825944945488822298),(128,83568722632727),(136,212942008510136900825406062598),(138,968367938397724810),(140,3689560502618242146318),(142,64986515114354248252702858),(144,98968060395688),(145,123709286916241),(146,1504255607157899278),(147,842273747646120104),(149,2515288693821595278891962281033762),(150,123707273224246),(151,6899911046515666509959),(152,1139547060267384985),(153,123705595469969),(154,11807033199946923212832),(157,554659403994612256935787102239),(158,136349643374625),(160,98967590625448),(163,15089589791726120427526),(168,1139530014951440438),(169,6936818045462168944774),(171,1139540460647653546),(176,67797768039999964398932169738355474454),(178,14430150810),(181,1117015858259288097),(182,972895731106586830),(183,1139513522344231051),(184,116010826260627),(185,9298276029016866521177),(187,123615579906890551083130902),(189,32439351566383),(193,139103926231200),(194,14362820694),(195,1053957225595887754),(196,6936799509894131853998700535963663),(197,1288047087694594062),(198,1288047087694561294),(199,1288046537603203086),(201,138553498501153),(202,842273747042107549),(205,7180771335),(206,13355924648407215857675),(207,1117005969499742240),(209,8634089654073798426781),(211,1058458625931436205),(212,968376186748395655),(213,130872971697813208642543630),(214,360331405596942367),(215,58830448975883),(216,12214255649),(217,10201727009),(218,1135035762783133774),(219,15033630753),(220,1414163272303001611),(224,138555109376028),(225,123709487775768),(227,80273610948643),(230,968389382498607239),(232,91819019944070),(233,94018043199622),(234,1237139),(235,227),(236,14905419600110310195234),(237,544999332492271641),(238,1139534413333717165),(239,954879131560116373),(241,139104932520117),(242,15100747921),(243,1121499123834855559),(244,116562259992721),(245,1008886590141939745),(246,136355885244595),(248,2176931999320511864846),(250,6863017558368649945174),(251,1360118426701742121),(253,30225064163442769520640010),(255,10846928735012546469894),(257,1012731669890624789261702135833),(260,413),(261,95668787273862),(263,1012721392360838498943123038222),(266,454633859523935209813773013425043617865751),(268,97318457368710),(269,96723363547905143406559264),(270,11678310537),(271,15638003879),(272,102815948431406),(273,8265073670418691309601),(274,136904298848416),(275,13356577745129706356810),(277,1121499123834839191),(282,16617094427677771867898303765843034118),(285,1441218405239021600),(286,17531121683048928624328710),(287,262457192598933338477446643718),(288,10994736881380184383498),(289,12415631392),(290,55616380669045303061651592),(291,71031291813405979613388946),(294,562982392705581081),(295,1139539913442271385),(296,128654538801323),(297,9187446939189165613191),(298,1053944578930204810),(299,3689560502618242146321),(304,20771215915288153484413060086946332697),(307,55315034689386229911437448),(308,8633918497494601515146),(309,123707608793245),(312,136904298438801),(313,9335169522660099391665),(314,123709555376335),(315,7932924198948072251536),(319,9187320822454533054599),(322,32438411845661),(326,15906554061),(329,7870322672225898957079418149060642),(330,7181500454),(332,265742616732360733),(333,13356005718149585920045),(335,810745251450986635),(339,6457139642003507781767),(340,767579347320991775760293568543),(341,66524144861216),(343,136122750940485778154724214206602305159174),(345,262473513392659557448776220687),(347,1441231049622552606),(348,14362001441),(352,47834259308566),(354,828762948898177171),(356,100067639189650),(357,102266662445202),(360,68726725247035),(365,247617327555220523310765047839),(366,6714970653592272502815),(367,4543695556892443121413238981492870),(368,100067639189658),(369,554662124963550977989033410656),(370,139104932790453),(371,777458384895053158769477689390),(372,9335169522660099432620),(374,10470162465),(376,6369444170411205283234907274199062),(377,58827026546726),(378,37782843023093190155943968),(385,1135044007577411751),(386,524950354430772414215911309452),(390,828762947891413043),(398,1121499123834781831),(399,479138343840596640478122039811007288967193),(405,614085967338297850456077557895),(411,1134986279256711183),(415,1117016414860312608),(418,47834058014734),(419,74961001311563475128156191),(420,123159127375905),(425,56826413423925238221193362),(437,15705161775),(443,2515266397298923014271456770277404),(449,11437373171306787553311),(450,58492969225596733634966518818245181471),(451,3758350353),(455,1121498574078992553),(457,20771215915286340353956066274958368790),(461,916183835901998708969251291186),(462,13652220976440625553435),(463,1657403834689511454),(464,9335169510566679634091),(465,1769969634775760968),(467,1414162721943052317),(468,2150183024433192946639856491315210),(470,196818420490275),(471,9150021957557917319198),(478,842273747310395539),(479,9150553435095270105118),(481,12027664488512367419398),(482,76471457997162163891142791),(483,4464580488030868209689),(485,3579028681703773437982),(491,164713947582160565438961470180779509432352),(492,68726658138172),(494,127243279833567804797796360),(495,123709018054809),(496,968389382431228038),(497,9150404769024338821150),(499,6775032974612055878588697816588305),(500,12683960352),(501,51509958094007308731010578846201298954),(502,16617317556468447920791208574851399698),(503,1135009372893020214),(504,123708950945945),(507,487342842400009473692735361835924157890591),(508,436892599731879950),(509,100957481266335730660638790),(512,9150427329907322306680),(513,9297978734809430065206),(514,792357796619918102712984354848),(516,128657893703713),(517,30224916589484681816432654),(518,1630361895557537869),(519,118207701319704),(524,1139523969047036075),(525,53332220125216),(526,1139544862050042059),(527,4612163454967430438944),(528,166029410197518),(529,76170591704893951540723742),(530,75263934278739566261354630),(535,10470228001),(537,264949393471234821048244518918),(538,1472695771055865862),(540,1013412181007876112),(541,9298167921727169224736),(542,14942407690241203429452),(543,1787947744971800582),(544,1139547610023633080),(545,1823976541990764550),(546,1841990940500246534),(552,544983938725650465),(554,7932536844291819167761),(560,47834057662491),(561,37480390175749196260900892),(562,1277985),(564,24696889392),(565,1666385743699992595),(567,1837523629186318408),(569,1751918947952836614),(571,12987070831176561827872),(573,145657469609199642671983077534381105168402),(576,1346594981489491974),(580,112443752373287389384572978),(583,1504313881341321286),(584,30239724224526),(586,355816809309667359),(588,563003285909757984),(589,247611886318976961277103169558),(591,1013395688333213712),(592,30226687684108831536250908),(593,1121514516997619865),(594,74961665795221623402668063),(595,15705194635),(597,37782953631507184999530530),(598,1540279456911474710),(599,64383085141138172070207623),(600,1540278906820018198),(601,136905573990600),(602,15089702383366206349318),(603,62476251402708054862894843430483329058),(604,118210990121095),(608,64987363700615384518787222),(616,411077715827796721407849408258558233034758),(618,15052993577442018426905),(619,1134965936949428254),(622,517290344743233387602987361946531709526050),(624,777520038636113978410867761199),(626,15053106169082507141192),(627,11437819043063127269414),(630,14942074387581001416719),(631,15033663521),(633,14351814606019314769930),(634,14351832620417824284678),(635,53332488609824),(636,15052993577442286829597),(637,195612056885992719552767737871),(639,128652524994609),(641,15101263905),(642,37783396425433544525307938),(644,247611886318976968973818789919),(645,123159127916625),(648,8265069139324829958175),(651,14429937811),(652,297135835857889432578000748568),(654,15052993577442018517068),(657,7932937721839233015854),(658,15052975560844150145052),(660,202316918300751),(662,113256207884318),(663,10551785325735635435527),(664,972895730502393991),(665,1135020366264647741),(666,824256598410469415),(668,8276094658304262991257186722897949),(669,950361788238839958),(671,247614305056154502556540813318),(672,76167713706561581011558432),(673,309517352276634317415189446690),(674,166029410254883),(678,435578046205519662110949182453532078579718),(685,819734300173066256),(686,143617366974359995321851920390),(691,842273197621723275),(692,3689704624953277808671),(693,16617317561419300461217300369379508230),(695,7600896259788017762335),(697,3837278590188277342222),(706,8302003220349417021455),(707,10551929453568162258958),(708,355810211233259546),(709,76169926960018225027604495),(711,1013412180471005208),(715,123708950945825),(716,10994750418568285085706),(718,10551893412126692425739),(721,130305953980587),(731,1441220604195176480),(733,109417084888092659004588074),(736,1067481768238997686),(737,130307833036972),(742,911230258961503493808636682272),(743,8389484586),(764,3758489632),(766,1135035763991093344),(767,202317387923503),(768,139104932561077),(769,18438295717155610491609113),(771,1657393389329047629),(772,563003285037121565),(773,1135041810701648007),(775,9335169522660099391660),(778,1121496924475826326),(781,1288072926217846801),(783,1008859095236821014),(784,1842027226665984034),(785,1135043459364593742),(787,1139534413333651629),(796,202324166148200),(802,9335169523761154588851),(804,424),(809,14315123789751604543522),(812,15089887040847405711394),(813,1396148323836420134),(814,17594266599438),(817,3547451),(818,68722698223645),(821,927827290380279867),(822,100948884998028436179181582),(824,14499591230488700059682),(829,563003285104230429),(831,116010692018355),(836,14647165183078376472610),(837,14794739135668052885538),(838,432),(840,32989308706842),(841,7785300018),(842,3186987),(844,3219787),(847,67963150223592884314586267566001717282),(849,1012672735015357640706493792288),(851,66524144853024),(853,3547439),(858,68723436544032),(860,10551803340134145040406),(861,3547447),(863,30790016974870),(864,129204830715958),(866,53882311598165),(867,1117005969499996217),(868,563016481660305512),(869,420),(871,416),(873,428),(874,824254950284402785),(875,3547457),(879,80273610948709),(880,80273610948638),(882,2176968032515577339926),(888,1695790),(891,139103992914077),(892,3514703),(893,55310570122401846132989978),(896,4026794001),(897,10551929453568162258970),(899,355801964828901393),(901,3514711),(906,1121523865060548665),(909,37782879903088682245521440),(911,3514721),(912,1630387735892942946),(913,32438814507037),(914,6863013049819341144198),(916,3449191),(918,111834936401174399147425842),(920,68723436412945),(921,17594266632214),(922,14094147731),(927,68723436552224),(928,113652604392412726218588193),(930,3570100278510990838546422664577054),(931,53332220182560),(932,9150512881256066441231),(933,68726658236496),(934,3449203),(935,7181221926),(936,837748699420827695),(937,7785431122),(939,120906233110589793607516210),(946,1441184320109936669),(947,53332488618016),(948,8121122904),(949,10551785325185745502233),(950,203426094538802),(952,68727597662268),(955,123709554925721),(956,1135044007644520615),(957,32989308665882),(958,1008854700411584542),(959,68726658187306),(960,48384350740502),(961,481918149437308975),(967,1139547609419407541),(970,1013393482733314071),(972,1441184320109928477),(974,936862531476611143),(978,9335174015815440072873),(985,1504250109599408145),(987,11878727712),(996,936862535503691847),(997,9150427329908933083256),(1000,79168595558430),(1002,128650645487646),(1003,13577348630985652699169),(1010,4026925088),(1011,1121523865061089449),(1024,136904298930378),(1026,819735405792378934),(1028,837749804301860922),(1029,486432744248049696),(1031,927821796849270862),(1038,1360182754641494030),(1040,32989308600346),(1046,7181254698),(1052,26391433527334),(1054,30239791374350),(1068,4026916896),(1082,1121530463204606041),(1094,1053928081825472543),(1111,13429788191944845393964),(1112,7248633898),(1114,138546585993272),(1116,24025825315),(1117,8120893496),(1119,1360112928807968785),(1120,1116994974383554617),(1121,136354475090016),(1123,3449209),(1124,563003285641101341),(1125,11031603344631304355874),(1126,3481903),(1130,206716307144792),(1131,53332220174368),(1132,8120827952),(1133,1116978477548183583),(1134,1053955569750753322),(1135,10551893412126692392977),(1137,1053944572084174886),(1138,79171347423262),(1139,3481959),(1140,1855536377958367264),(1142,1116976276444995614),(1143,1441182120482701337),(1145,128107534418070),(1146,10551803340134145040398),(1148,3547423),(1149,1360117327257264170),(1151,29922832695026112912244742),(1153,175925618925600),(1154,13356496611056107773982),(1156,196820702421030),(1157,11142315338119512449038),(1158,91282533294896190184472590),(1159,15033565217),(1160,108207494769505400435195951),(1163,1441220604195176496),(1165,118211527385238),(1166,130872972157180921396854798),(1167,136903627563161),(1173,1139513522008596634),(1175,8265069188805604884512),(1176,3481935),(1177,3449143),(1178,68727262240827),(1181,1008886590141939808),(1184,13893214362),(1186,10551893411576601034759),(1189,1925166),(1190,75264635110877736591507598),(1193,6899911046515867697290),(1194,102816284008587),(1198,202317387866183),(1199,134702389682322),(1200,136355146301539),(1203,139104597393612),(1204,3416445),(1205,3514655),(1206,1121530462063755417),(1211,824241204979908742),(1212,936862535234707471),(1213,1139513521673158810),(1214,824256599686324359),(1215,123709554925713),(1217,138550948626493),(1218,9187577545778121031886),(1219,1261643),(1220,1135035759427665981),(1221,196820702117926),(1224,175925887434799),(1225,614054529363309102598229131288),(1226,12618500788002036047954),(1227,4026990624),(1228,15704285214),(1229,128657893646432),(1230,118207567044679),(1231,134702658117778),(1232,1693422187489067064),(1237,842274297670213779),(1238,3481969),(1239,369),(1240,6979977264),(1242,1666395640378646583),(1243,1666430276807368786),(1249,64987400504012844940984455),(1254,3758481440),(1256,1135044010866049236),(1261,138555109056542),(1262,3416435),(1263,14429667475),(1265,1117021357562339383),(1268,1666400589724663858),(1269,101711335620639),(1271,1396148323836420118),(1272,1630361895557636173),(1273,139100436193426),(1275,1630371791766306890),(1277,1612342547366469679),(1282,1139513522277163178),(1283,16979501117),(1288,111230473617514603169456158),(1291,1135044009792274632),(1292,1657393389530382383),(1294,3481963),(1295,139104932765884),(1296,100616656593031),(1298,3416427),(1300,851282596503937190),(1301,16980082797),(1305,129206710821018),(1306,1121499123834757255),(1307,1711436585058926652),(1310,139100771729565),(1312,968376736504201363),(1314,118211325911187),(1317,100614307520609),(1319,100063678767134),(1320,1135044007644438695),(1322,136903694032953),(1323,76170222544830296958304288),(1325,1116994972370288697),(1326,13873068559294687772768),(1327,136351656124446),(1337,52174349017582079009859655311515041832),(1338,136349642858526),(1339,810745251450986526),(1341,16980541613),(1343,1441220603993653277),(1344,1013428677710037149),(1346,123705326968862),(1347,68727597785148),(1350,435807790716356108556700885127),(1351,202317388062793),(1352,79168863993886),(1354,1657384043480358991),(1355,138555176919241),(1359,1612355194233479247),(1360,62266394973562410019053594),(1361,481918149437284378),(1362,1441220608355950633),(1366,118761685926023),(1368,113259361722383),(1370,702645112874147868),(1371,972895731106562248),(1372,11437373171306787553299),(1373,1657384043010449455),(1375,136904298914000),(1377,196819158507561),(1379,130307229155533),(1381,8634040110076361064586),(1382,1053959974777635020),(1383,196820702347334),(1384,139104865845460),(1387,128655343509562),(1388,837770698043064359),(1389,128655075074102),(1391,15772115083),(1392,11437373169657520209951),(1393,1504255607694811210),(1394,10551893412126692425745),(1398,123708816728209),(1400,11142315338119982219311),(1404,247605539200129040543652315146),(1405,14905446625006609326090),(1410,14363033802),(1411,1657393389530579024),(1414,679963),(1419,1139547610627612876),(1424,139103993028781),(1425,203426093613138),(1428,139104932552885),(1430,1139539913509281979),(1437,846779546498138282),(1439,534855084556336815274632355976),(1440,139104865845465),(1443,972895730301067417),(1446,828762946549137542),(1447,1378133375638200343),(1451,355810211233259542),(1454,842273197286178962),(1464,15772336333),(1467,837770147146154130),(1469,175934275977248),(1470,1585320401323024416),(1471,1540278906014392339),(1472,247606446115881703097323814922),(1475,968374537145409671),(1480,1121523865061097589),(1481,1062978719843696715),(1483,15906521293),(1484,927843788289327131),(1487,1013428126947156118),(1491,1116992771535577142),(1493,139104932790485),(1494,112443752373287389384835154),(1497,1441220608355901472),(1499,1441184319908610073),(1500,102816485294234),(1501,123708950970513),(1503,139100771664029),(1506,1654931),(1511,103366643761299),(1515,202317388120111),(1518,842269349062525062),(1519,98967590600734),(1520,824256600088977543),(1522,111063292403859),(1530,435806883542358030672054009992),(1531,1139513522210095274),(1533,128651249950750),(1535,788210208870621214),(1537,788223404620783751),(1539,136905573728423),(1542,15771869323),(1544,202318260568112),(1545,202318260568111),(1547,1139547610761617589),(1552,1117015867252736089),(1553,1049457474863251662),(1556,837770698043064486),(1561,927841585306673206),(1563,927841582420713487),(1568,13208337178971343347759),(1569,6863017558368784335016),(1571,14094123083),(1572,138554169589859),(1573,138555109113961),(1575,14462490573459618586630),(1578,1116991675178483832),(1592,206716307144760),(1593,13557522589),(1598,1139547059328090291),(1600,136903225057464),(1602,968374535332282392),(1603,79168125919262),(1604,2028374673607142817089751238328326),(1607,968375087236694151),(1608,113255536713758),(1610,927840490828922958),(1611,927841584031326247),(1613,8633913996085943459883),(1614,1008905284121591904),(1615,963872585039691799),(1619,75263602025642968384438417),(1621,11437373169657520111647),(1623,175925887361056),(1624,1441184869798633497),(1631,136904298463385),(1640,747805852612901954708832616486),(1645,101167352037399),(1646,936862535235256395),(1648,837770698042949779),(1650,15772278931),(1658,166029410222094),(1662,136904298438809),(1677,9334831712004035788945),(1680,9334867740801054752921),(1681,927827845304074318),(1693,936862535504150543),(1696,1612347497450496047),(1698,13873068538399537184824),(1702,6862891436128740794384),(1707,708163969013839111175342243872),(1710,9298212957725321977899),(1723,14020088512500315463709),(1732,842273747645841542),(1746,1504255607694811150),(1750,166029410254886),(1752,932356183070220359)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2501412 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x265c2fc82a30159 0x1fc453855900c6 0x218c45586cf144a 0x18e009889f1046) (w 0x1fe3d184c312fd 0x30442ed82650255 0x15fc19083250716 0x3460688d448177)) (q (w 0x1d7c39e835d0176 0x18c403885d0412 0xa9421c412b8b22 0x6664cb87e514b6) (w 0x1e4c2d682571911 0xc941c581e51822 0x1cf452d831b0642 0x664403885d0412))) (q (q (w 0x2424567801d01a2 0xd74095886115ae 0x1d7c03180130332 0x34636587290412) (w 0xc9c3dd87a90175 0x66612787768257 0x6643e387d90175 0x252a095c5910256)) (q (w 0x4ac10486cd1206 0x4ae104873d06c6 0x25ac14282b311e9 0x169c31c41f38da6) (w 0x6fc5a085510467 0x1e1c0f98ab512fe 0x15fc152829d0542 0xc84104873d0f76)))) (q (q (q (w 0x127a0dfc325064e 0xafc11f424f854a 0x9f412c804d002a 0x1ae447a83a70396) (w 0x198c369896b050a 0x664127423f8d1a 0x265c3f281bf047e 0x4c03185910256)) (q (w 0x17ac3b4412b81a2 0x169c2d58647087a 0x1ea4608818503b2 0x6663df81c30f76) (w 0x1e2434b825703fd 0x7943388acf003a 0x1f1c3ec85591212 0xc6c36587290fba))) (q (q (w 0xc9c192838b0332 0x6fe104873d06ba 0x6fc159c1bd0305 0xc9c192838b0332) (w 0xd8c1ae82090e7a 0x313a0ccc36106be 0x8cc32341bf803a 0x31c426185eb0a96)) (q (w 0x1d7c39e857f1176 0x6660cc835d0412 0xa7433881bf159d 0x1ea42ac89090122) (w 0x2422048c7bf0f76 0x1ec03e828f03de 0x23d411f8aa3045a 0x25ac1278149050a))))) (q (q (q (q (w 0xa4436587290da6 0xc9404882b30fca 0x1f9411d8321064e 0x3440958199132e) (w 0x82436680630026 0x1b3c51286cb0e52 0x22d41c3807e8123 0x82439e89830176)) (q (w 0x1fe2c888271146 0x1f0c3d181330381 0x1f9419382a5047e 0x4c2c8807f132e) (w 0x1fe048886500c6 0x7fc2c4802508bd 0x1a5c27a85ab07a2 0x194c60885db0dfa))) (q (q (w 0xc941c586590ce2 0x1aac104873d0636 0x22a441388a30d1a 0x21941b0835f003a) (w 0x10342d585d4804b 0x12341e9846e81a3 0x17e445a8c710c42 0x8243af835f004a)) (q (w 0x242441388a310ca 0x1ca44548559159e 0xa8464440258d96 0x8ec42c8321064a) (w 0x34401289970fca 0x15644848acf003a 0x209c625807f1152 0x1ca451280911146)))) (q (q (q (w 0x1b2c36786cd0e7a 0x18c00985370412 0x218c35a894a804b 0x16044ae857480c7) (w 0x1a8c4f885f308de 0x16a42ac83d90166 0x28741098063114e 0x1cfc4cb89ad11ce)) (q (w 0x208c43183650c92 0x7bc1864063913e 0xecc23a898b13d2 0x61408d8b47097a) (w 0x16c42d981d9087a 0xc4c4608a5b064a 0x1d3430c86c91766 0x130c366875f0e52))) (q (q (w 0x1da410486cb0afe 0x1fe2f6885d100e 0x23540ec843d0309 0x7d2048c7a90386) (w 0x22e424582ad096e 0x1ad42bf88d514e6 0x18bc11f81c1025a 0x198c36587290ebe)) (q (w 0xc6c18982130d1a 0x1dc42b189970642 0xd94104876f0c6e 0x16a439f80630bda) (w 0x158c20b82630122 0x84c19083270c6e 0x265c3b8875f0ede 0xd942f682090e7e)))))) (q (q (q (q (q (w 0x94009806300fe 0x32415a847a8027 0x1902012c7330ef6 0x1b92031c643012e) (w 0x47c525407f821a 0x18e1ae80628123 0x22415182a1055d 0x130c45d40978a12)) (q (w 0x26e04d807c8257 0x18da0ccc6fb132d 0x13ea0dfc5650ac6 0x7d635f865d019a) (w 0x30420ffc4c709b9 0x235445d86310722 0xae426784508467 0x163c3c9423f803e))) (q (q (w 0x130c22487d6849f 0x15fc0c8854f0aa2 0x1284245823284c7 0x1cf411f86070a0a) (w 0x8ce2bf82090ebe 0x7a4050803d03d5 0x4fc05a80ed0452 0x400884c30272)) (q (w 0xd241fe84ad007e 0x118428a8475193a 0x6442898d211a36 0x1b4c385801f0572) (w 0x50c48784ef036e 0x1714204401182fa 0x8cc1a48193150e 0x65c008819306ca)))) (q (q (q (w 0x694448881501c6 0x177422687408023 0x251425880890a7e 0x1cf400f82b9031e) (w 0x1c2c4b582090ebe 0x7aa01ec23f0da6 0x2c145e2850f095e 0x3dc0bf834507e6)) (q (w 0x6444cd8c0d007a 0x205448784ef036e 0x2b3c2bf81a51122 0xae41dd86cb0e52) (w 0x440718879003e 0xf600981a510b6 0x348409b832f001d 0x55407680770226))) (q (q (w 0x6dc0c8803b03d6 0x1294000890f09de 0x4c0d28193007a 0x224267853e801f) (w 0x63c3c089450962 0x1694204403d8776 0x5fc1a283f30b2a 0x18dc20b85a7007a)) (q (w 0xae40eb85ed0ee2 0x25ac104876f003e 0x205411686d30e16 0xd9441081a51122) (w 0x7ac67285fc807b 0x12942f6803b0c6e 0xd9431782090ede 0x3c01e83490002))))) (q (q (q (q (w 0x69442d80e30022 0x4c4455400f8026 0x1cf41318191027a 0x3c00980118412) (w 0x4f409987a0807b 0x4c0d088db007f 0x7fc3b44077801e 0x1cf442e8d45047e)) (q (w 0xeb4104876f0ebe 0x7c15c86cb0e52 0xd940df8232816b 0x69415c83ad016a) (w 0x1b2c39482090ede 0x17b40098197003e 0x12aa05ac077007a 0x1b2419084cf098e))) (q (q (w 0x2a942bf8c710ed2 0x17b405a8857101a 0x8243af86cd0572 0x1dc01e8013003e) (w 0x1e4c49a879e807b 0x171401f85ed1776 0xf401481910022 0x3e00981a1001e)) (q (w 0x4635584210035 0x4e38983f90a4d 0xe6201ec9af0a51 0x114c42b403f8546) (w 0xf6c58383fa80ef 0x2d634c83a307a6 0x14ba01fc317007d 0x15f438a4131811e)))) (q (q (q (w 0xd943a580b30b6e 0x61426483f68167 0x190c2df8c94826f 0x138c55b41398c02) (w 0x147416d413d88fa 0x33c235844482ab 0x3ec0c68733011e 0x218456b89f109aa)) (q (w 0x1ec402385c709b6 0x29140d480c11012 0x130c3b3880710ba 0x1b4c4b580770e8e) (w 0x289409b86cb0e9a 0x1c6437c870b0e52 0x1b2c367807d0916 0x1d9c3a382090da6))) (q (q (w 0x1de00780770ade 0x1940528201051d 0x564035851502f2 0x29ea035c1c500cb) (w 0x265c19e86930bd6 0x130400684750626 0x62c07b897707c2 0x1b4c4b58a450cba)) (q (w 0x19209bc38f0352 0x1ac021406583be 0x1d4c2ac879f053e 0x129c53d84750bd6) (w 0xa3a006c5c7001a 0x74c0e883130f6e 0x2eac079800d169a 0x4dc03d88d70986))))))) (q (q (q (q (q (q (w 0x29140f182cb0946 0xe3c0d4807708aa 0x114c077400d801e 0x1b4c37c865d01ee) (w 0x1cfc31084e48087 0x1efc4548bb709b6 0x5dc26a406b903e 0x27c441387c30ad6)) (q (w 0x30403585590166 0x114c46b85290986 0x13dc104873d0d9a 0x10c04780890b8e) (w 0x1b3c5128a45001a 0x1f2006c00f00ee 0x3603b800d092a 0x1b4c37c866d0cb9))) (q (q (w 0x14a429c800a8087 0x82439e871908a6 0x6fc0aa400b8776 0x1114005836508ee) (w 0x2dfc021808f0112 0x8243b787190776 0xeb4005c6d30e16 0x340c286cb0e52)) (q (w 0x90c185400d80ee 0x11d42f482ad067a 0x19740c580f707c2 0x1b2c3a686d312d6) (w 0x29403883048087 0x50c5cc851302ca 0x1c4069406b992a 0xd743358a1f1a46)))) (q (q (q (w 0x3254251806b0332 0xe3c42b81e30596 0x29140d4880f001e 0x6640a5809480d7) (w 0x1ac44183650e62 0x21fc2ac80430336 0x6a440780470b8e 0x2914406885704f2)) (q (w 0x76407c8732808f 0xc8c1af83610a9a 0x21643da808d010e 0x1f448f8119139a) (w 0x203443d800f008e 0x1ae42b82090d9a 0x78c28981710595 0x160422d83dc80e3))) (q (q (w 0x1394019851d0772 0x1cc424c82a30a3e 0x185403888830e7e 0x12d43da86670666) (w 0x42c07f814309ea 0x21ec32e818b01ee 0x25ac365880d10ae 0x13145d640338da6)) (q (w 0x144c00c875508ea 0x215c0a1818109ea 0x18bc365874d101a 0x287c09c8acc8033) (w 0x66c00c819906ba 0x18342e3887f0ab2 0x614019838f10ae 0x1c6007800d00d6))))) (q (q (q (q (w 0x2540b0819b0d3d 0xa840a6814b0302 0x1cfc39884990332 0xcc038888306ca) (w 0x1c64406887b04f2 0x1b4c38588570412 0x614007868d0cc6 0x23fa019c00d00d6)) (q (w 0x160c2f18693057e 0x17ac5478bd70a7e 0xd8432186410b4e 0x21c474835d06be) (w 0xa7442c858b011a 0x614019807d0232 0x1b2c39e874d00d6 0x21ec42b880d0412))) (q (q (w 0x287c032400d801a 0x3dc1ae82df07c2 0x187c0cc806d0946 0xe7464e82cb053e) (w 0x2914365874d03c6 0x1e6c03d8895071e 0x171c4cd80430106 0x15a403e81a905c6)) (q (w 0x205444886cf144a 0x3443c800f10b6 0x8b42f5894c8067 0x173c31b82910626) (w 0x17f41b2873f0b6e 0x10c03d80331132 0x6a42e388951336 0x224440a856900fa)))) (q (q (q (w 0x8243b786cd10f2 0xce007800d10b6 0x6642ba85830159 0x171c23088951336) (w 0x1b2c394860d0c5e 0x22442b4807d0776 0x16042504043902a 0x28dc2ba83f50d8a)) (q (w 0x171c44a899b044e 0x22641b281990292 0xeec2b4807d0086 0x1ca45128033030a) (w 0x8243b786cb0d9e 0x224440a885b001e 0x1cca006c00d10f2 0x112c29c403383ea))) (q (q (w 0x2240c484450a7e 0x4c42648b7f0582 0xeec08685870e06 0x201c42b88410276) (w 0x25ac104871910ba 0x1222021c6d30e16 0xc543ad83ed0abe 0x1c0c57081770296)) (q (w 0x1b4c4b582bb021a 0x196365874d1266 0x1ae44d82f51151 0x1941b281bf0725) (w 0x196104876f021a 0x42c25a859d0889 0x11dc1c9851d16fe 0x212c429813b0776)))))) (q (q (q (q (q (w 0x82438c83ad00ca 0x1ca4369870b12d6 0x12d40c5406d8d96 0x1b4c4b58131012e) (w 0x1de23a8b2280e3 0x5da041cab70966 0xf3c237851901f6 0x2b6c4f8819d0106)) (q (w 0x1f424585c7109e 0x8c058856916fa 0x211442588411006 0x1d3410487190c1a) (w 0x1daa047c49d0d96 0x11bc2318519028e 0x2b5c4f88083079e 0x1f424585c710c2))) (q (q (w 0x15bc09884c316fa 0x21744038857125e 0x82438c862f0c1a 0x1b2c3a686d312d6) (w 0x1b3c512808f093a 0x30a052c00f001a 0x196c2bb83190afa 0x1ca449981c9039e)) (q (w 0x122c00940c18d96 0x235c5be809700e2 0xa641048719007a 0x4e369896b0262) (w 0x180c3da40978c5e 0x1e941898335132e 0x18406f82e5192a 0x34e14c87d30dee)))) (q (q (q (w 0x11d44b38b970c79 0x3be2f285e90bd6 0x25c069887f0ab2 0x23c05282bb0182) (w 0x1b3c51286cb0e9a 0x23e00781d7001a 0x2e42288030015 0x147417885b50bad)) (q (w 0x325c2ac857111fe 0x1114032801910f6 0x7241088017062a 0xe0c372804b0296) (w 0x2c08685870e06 0x23c0c2813b0086 0x1cf44b589330cc6 0x82436986cb0d1a))) (q (q (w 0x2e006800f0c1a 0x209a009c8270025 0x72c0e7881f0efe 0xe4c23b82148033) (w 0x200c42980b11866 0x1c64422884b1082 0x19636986f90412 0xf3c3bd81430179)) (q (w 0x213c19484df056a 0xa8435e870f063e 0x146c05a82130166 0xd9424c873f08ee) (w 0x214c05883ef1866 0x212c42088030046 0x1c64366860d108a 0x1b4c37c82090e7a))))) (q (q (q (q (w 0x98428c408f893a 0x4f450b40978916 0xfc5be8097079e 0x219449784770986) (w 0x1b34306885d100e 0x23c24e82090e32 0x1b34059841e814b 0x130c00980b18412)) (q (w 0x294229803d11ae 0xfc04e4013811e 0x220c20f84990e7e 0x4c43d8857101a) (w 0x82439e86cd011e 0xf638080948027 0x325c025814b06ca 0x1c0c4068883002e))) (q (q (w 0x19403683830b0e 0x24cc00981850086 0x2c36986cb12d6 0x2e006800f0c1a) (w 0x1b02021c4d90835 0x10d41e1404b8b12 0x19608681090206 0x23415e82b10865)) (q (w 0x1b2c499865d05fe 0xbcc1e0843280db 0x238c2c182bd0562 0x21740fc891105fe) (w 0x1ca449988611082 0x110c57d408f8d96 0x124441e805104b2 0x14608181090302)))) (q (q (q (w 0x2240c580530249 0x2e6446f8d4c80a7 0x226369896b0e66 0x220204ac52d075d) (w 0x66c29f409d8e5a 0x26140c28da50992 0x17942f485eb08ea 0x2664261819d13e2)) (q (w 0x1fbc15d88d716fa 0x1be43fa87e30fd6 0x1b2c3a686d30e3e 0x1df2052c6cf144a) (w 0x311c05740b38a5a 0x1b2c3a685e908ea 0x27bc07b839a816b 0x1a3435d89990576))) (q (q (w 0x2f6365874d0e52 0x1fac4cc89db1369 0x1e4c3a8808481a7 0x169c5c9408590ae) (w 0x321c558890c81e7 0x80403e40f980fa 0x3fe125807c81f7 0x1f2085c20700f9)) (q (w 0xa2c03e41258492 0x4e613c820a826f 0x1f209ec2790e49 0x300c03e41478ace) (w 0x5565f0807c8297 0x310a0b0cb8700f9 0x9e4520417184f2 0x5e613c83bc82ef)))))))) (q (q (q (q (q (q (q (w 0x8620a9c15300f9 0x9e410e417d84f2 0x60613c826882ff 0x94208ec11d00f9) (w 0x254c03e418984f2 0x63e4aa807c831b 0x1f20cccbff00f9 0x29dc03e41a5951a)) (q (w 0x36e13c80da837f 0x1f20e8c62700f9 0x9e440e41df8f96 0x7d636a807c83d3) (w 0x1f20ffcbdd00f9 0x100403e4201854e 0x6a60d4807c840f 0x3e2023c04700f9))) (q (q (w 0x7c15c407d84f2 0x2a4053828681f3 0x297c0bd894a814f 0x2a600782ef0fd6) (w 0x5ee43285ed1a89 0x18b4314876d1845 0x72c08784d08417 0x7e447d82ff1572)) (q (w 0x23ec02683a88423 0x84210ac807107a 0x273416a82150576 0x1b3414e8859007e) (w 0x1a3435d86ab0412 0x15942af85e48423 0x1cdc06086888433 0x99420a88af042a)))) (q (q (q (w 0x15f44d885d70ac6 0x1cf431782ef0186 0xa7434686ab0412 0x310443d40c185aa) (w 0x30403782110ac2 0x23bc42c803f139a 0x1ca410486cd05de 0x43c23940c18d96)) (q (w 0x16442e280c08187 0x139a060c0a91296 0x120210ec0f903f2 0x72c12d82410192) (w 0xbe417e804d002a 0x7e441e88fb0cb6 0x2b8a114c29d1322 0x216c42b8abb01e6))) (q (q (w 0xbfc061865281e7 0xaec55c822f0432 0x8a418b831501e6 0x23ec02681cb045a) (w 0x75c2c881f9107a 0x1cf436680f9053a 0x1a3435d86ab0412 0x1b2c3a686d30df2)) (q (w 0x3062e280c11296 0x30e3c98123157d 0x1fac061845707cd 0xb02061c4e910ae) (w 0x43438180f3961a 0x215c1dd868d11f2 0x1f440f281008467 0x1a3435d807f13de))))) (q (q (q (q (w 0x5c0e480e680ff 0x39e2c383830e06 0x39c3e28cfd0f4d 0xb9c3f2836106c6) (w 0x23e403f8319062a 0x86434686630d76 0xc5c365874d0576 0x2bb4217407f80fe)) (q (w 0x140c27e80d90366 0x3c412b824e8203 0x3c6403885d0fd6 0x1bc27485c50415) (w 0xbbc4e682110626 0x1b2c3a682190b22 0x30407882bb0152 0xc5410a40f19296))) (q (q (w 0x273414e8859007e 0x1aac10486cd10ba 0xc4c220420b8d1a 0x154411480850246) (w 0x1b340608591044a 0x1a3435d86ab0412 0x3c40c880a91296 0xbfc00a8472810b)) (q (w 0x194c0fc883d1572 0x6e41a181cb045e 0x8a41c68317062a 0xaec10c80f9053a) (w 0x164407880850183 0x1aec35582090d9a 0x1b2c3a6868d0cc6 0x15f45c840859296)))) (q (q (q (w 0xecc23a85790d26 0xbfc07b84bf097a 0x1b2c394868d0d76 0x8562e2800a81e3) (w 0x2262112c85b0fd6 0x86417a87fd042a 0x2142c886cb0e9a 0x1ff210ac2250576)) (q (w 0x171400582258d6a 0x85410580850876 0x13c407842158b22 0x1f0c0fc80f180de) (w 0x1ad447783130422 0x82436682ef139a 0xaec365874d0432 0xd243f1808a845f))) (q (q (w 0x17141c18ab90432 0x1d410e81f90576 0x198c35d821501f2 0x252c365874d0d1a) (w 0x8564bf87a28117 0x1040d082710f25 0x48c17640418fd6 0x2dc406c854e843b)) (q (w 0x2a4045801f0322 0x82c042822e8117 0x2162c880a91296 0x2ae408781b908e5) (w 0x212054c29305fe 0x180c65840858116 0x1b343fe87c30632 0xc33c408b8412)))))) (q (q (q (q (q (w 0x6e4083810f029e 0x1a3433186bf0ef6 0x1fcc26583e28007 0xf8c3f9414f8ff6) (w 0x198c27089168373 0x82e1b286d70d76 0x8fe42d800b0fd5 0xf4c1fd424980ea)) (q (w 0x2f2125c6f308de 0x6e403784c30afe 0x1fec3f58a5f029e 0x2f604282ef001e) (w 0x2143f980a50ff1 0xa6c24440a5817a 0xc543aa82af0ab2 0x1c0c57084f5029a))) (q (q (w 0x1a3435d88f90b0e 0xaec10c86cf144a 0x3ba0dcc6cb0e9a 0x1d34052800b1336) (w 0x21412482bb0d96 0xfd42438524814b 0x89c16880710bd2 0x17f444c88791336)) (q (w 0xbbc0098299102a 0xaec10c86cf144a 0x4e04286cb0e9a 0xfc23b8581012d) (w 0x1ff4508849911ae 0x4c3f987e30fde 0x1cf438c86cd093a 0x29405e860d0412)))) (q (q (q (w 0x1b2c3a682bb0432 0x21e2009c0850492 0x2c08688150936 0x1b2c3a682bb0432) (w 0x235c26180b080e3 0x1fcc3f7852d0ffa 0x1ac009806f00e2 0x92415d8219014a)) (q (w 0x1b2c3a682ef0de2 0x1ca009c0bd010a 0xe0c0e483eb029a 0x3e434686bb021a) (w 0xe4400140718576 0x1c43f183650a86 0x1b3c512829b0bea 0x17a423c82190bca))) (q (q (w 0xaec365874d0ab2 0x3bc0c9400381f2 0x156415d81630006 0x4c204807509de) (w 0x4e04286cb0e9a 0x225445385cd10fd 0x1c6104873d0e32 0x1bc2748bab0185)) (q (w 0xbbc3f5800f0466 0x1b4c37c868d11f2 0x2e02039c0130de2 0xa8457c40a586de) (w 0x2944cb87e5062a 0x21942e789f700aa 0x2b5c430803f00e6 0x289410486cd10ba))))) (q (q (q (q (w 0x9d2039c0850d9e 0x1fc03784e91756 0x21417787f9001e 0x1e5203fc5590026) (w 0x126c3ee84ff0266 0x1fe443f82990a12 0x1d3415d82190ab2 0x1fc04281cf0d96)) (q (w 0x214365874d01de 0x1fe03982bb0026 0x70c052c0e700dd 0x93414d85f50f4e) (w 0x1aec47c82ef0116 0x8643678a250d1a 0xaec365874d0bca 0x25b415080a48117))) (q (q (w 0x1f945488313062a 0x7944c18997026a 0x1aec47c82ef07e2 0x1d3415d82190d1a) (w 0x824366803f0d96 0x2c600789da814b 0x1b3401f80a50115 0x15642f285eb0412)) (q (w 0x4c15d86cb0e9a 0x1cc042807f00d6 0x1ff41b282b6814b 0xe0c00b81b8817b) (w 0x261403780bd0b0e 0xfc04581e509fa 0x82436682ef0032 0x11d434686bb11f2)))) (q (q (q (w 0x15642f285eb0bd2 0xaec365874d00d6 0x15642f280b10c1a 0x214365874d00d6) (w 0x1fc03982bb0026 0x2140c14017814a 0x1ae00b81910026 0x10443188c102f5)) (q (w 0x4c104875f05de 0x34a020c06b002e 0x1ac365874d001e 0x9c43cf4073810a) (w 0x1fe3fc888d0342 0xa400180e90429 0x3e40cb81a1021a 0x7f42c080ce8007))) (q (q (w 0x15d43488a3707ea 0x6741b289f70e9e 0xc3f787fd1922 0x8243b785590bd2) (w 0x3e43678a250e52 0x1b2c3a682bb0432 0x1bc4039801900fe 0x5c03580410026)) (q (w 0xaf43ab4003810a 0x66c009c4330d16 0xc5467a8dad04b6 0x7e42bf8583195e) (w 0x2b5c4888861139a 0x1b34177880710ba 0x1ca434686ab0412 0xc04286cb0e9a))))))) (q (q (q (q (q (q (w 0x7e418980f0802f 0xbbc11487bf0422 0x86435d82090d9a 0xc00b874d0576) (w 0x21434686ab0d96 0x1b3435388ef114e 0x6604280030412 0x7e4578838b0cb5)) (q (w 0x64020c2bb0f06 0x1a3435d86ab002e 0x1d4a00bc62f0006 0x12a421985e905a6) (w 0x160c08781071b5a 0x218404781f913f6 0xbbc42e8ad71222 0x1d34394868d0d56))) (q (q (w 0x6600180850d96 0x1aac10486cd0181 0x1d3434686630d76 0x3e400c80030d96) (w 0x3e400c8041002e 0x1a3435d86ab002e 0x111c42b40178006 0xfcc218844900f6)) (q (w 0x27dc50c8cf50766 0x218443281f913f6 0x1aac104873d15ae 0x289436587290d1a) (w 0x5c00180850d9e 0xbbc11784048033 0xc04282090d9a 0x3e2035c019002e)))) (q (q (q (w 0x82c1b281f90152 0x10440f88a900d6 0x5c00c82bb0432 0x1aec331874d0006) (w 0x21434686cb0d56 0x5e1ed84e48007 0x120a00cc1cb0a89 0x144c0ba849701da)) (q (w 0x9656180248083 0x2c5a035cac30159 0xb3c0f940738756 0x1dec4cb82590546) (w 0x5241b182850fca 0xec52587f2810b 0x3c00187e88117 0x4fc242832a811f))) (q (q (w 0x270c0dd846f0062 0x23940218035022e 0xf7c03d87f300ce 0x19640f7890b0b56) (w 0x1aac5eb84490f8a 0x29d419288390e7a 0x1c8c1af83610626 0x824346857f11b2)) (q (w 0xa7442c89cd046e 0x1fac3f187f50ff2 0x1714378800f0ff6 0x11243ce4031811e) (w 0x273429a8dac814b 0x1fec131808a8153 0x23c01882090e7a 0x17402b4031801e))))) (q (q (q (q (w 0x1aac0fb40578322 0x1a3442c89cd015a 0x6c4425880315b6 0x2104018860d109e) (w 0x1ad400186f11936 0x1fa40d888410b8a 0x122202ec6f10006 0x21c276855d0eb2)) (q (w 0x277416a808b811a 0x31436788590232 0x217456b89cd1012 0x17143068003100e) (w 0x17401880bf0de2 0xcec2f240b18002 0x83441c85eb11fe 0x5c406281ef180e))) (q (q (w 0x2340438b4d1852 0x27741af83610626 0x1b3c42c89cd03e2 0x1bc400080bf053a) (w 0x2c4018805d03c6 0x28ac48240b18c5e 0x2c4512835d0fd6 0x1bc42e286cf10b2)) (q (w 0x31404684328163 0x202408c8ac30b9e 0x21744308ad710ca 0x216416a86cb0e52) (w 0x20e2060c6f1139a 0x21c4518d5d03f6 0x7c41b086b5018a 0xb5400c80c10a82)))) (q (q (q (w 0x1a3442c89cd0d56 0x1faa060c6f1053a 0x1bc405880c1044a 0x17401880bf0b8a) (w 0x2b646d640b18002 0x1740db833303c6 0x1aac03a8409046e 0xc437885c50d1a)) (q (w 0x8dc2e740318162 0x1bc42e280750812 0x165c01880b10326 0x2122018c0b108ca) (w 0xc400187e90016 0x17614e83ca8017 0x343f987ef08a6 0x1d600580311296))) (q (q (w 0x1fec04a85230309 0x80c23740958062 0x27c404183cf0a32 0x1fe43fa87e31332) (w 0x824366849d0c1a 0x28944ee848b0986 0x1b3c46b87670796 0x25401887ef08a6)) (q (w 0xc400687f3047e 0x1d3a058c0750016 0x1e9c648833315b2 0x235c26184cd0f1e) (w 0x1fe43f780b1030a 0xc400687f3012a 0x5a04ac00b00ea 0x1f8c46b84d70d46)))))) (q (q (q (q (q (w 0xa8c3fe84530fea 0x2fec1b2871b1016 0x1fe411f80950ffa 0x343f987ef08a6) (w 0x174005803100ea 0x343f787f308a6 0x26c2005c0310016 0x3614e89cd14aa)) (q (w 0x6140f78a4516ed 0x252c3fc8a9f052a 0x3c3fd857f0fde 0xc4047864911ce) (w 0xac0318996802f 0x2a7c0c28c85064e 0x1fbc3fd894b0ff2 0x3c104875f0e7a))) (q (q (w 0xc4047864911ce 0x15640124017802e 0x5243cc836311ce 0x1f3432486cd010a) (w 0x212c3f4812d0412 0x9600188411006 0x2afa02ec4e90849 0x2b5c03ac08308da)) (q (w 0x215c46f894b0f26 0x1a3447c84e90fd6 0x17407b86cb0e9a 0xc400b80250352) (w 0x11c3f7408f8016 0x2143ee40478062 0x1d2042c89b0ff2 0x13a402d80850ab2)))) (q (q (q (w 0x1e7a02dc6cb0e9a 0x259a03ac7f911be 0x152c54b816d00ee 0x1d342748083074a) (w 0x1d42ac80778d96 0x23e4047804700b6 0x6a402e80f70d1a 0x2c01880251296)) (q (w 0x3cc3994047802e 0x1e4c0f28c9f00b7 0x1fac42b80490776 0x1260c28031100e) (w 0x17601881e51aad 0x2ddc29d80e10621 0x1d9405687c480eb 0x18b418989970b6e))) (q (q (w 0x1d407b87810986 0x7bc2b0857d0b06 0xeb41dd874f0aea 0x9c4042855900ba) (w 0x1b5c32488e70c1a 0x944a5868d11f2 0x156403587e480bb 0x21fc39882a5070e)) (q (w 0x239c406887b0f2e 0x14ec39a406b8c92 0x1e7c3a781ef16ee 0xc403583bb0f66) (w 0x2b62042c6491262 0x32443a781e30626 0x1b5c3fc80bd0fa2 0x16a047c0310d1a))))) (q (q (q (q (w 0x1ac1dd808501ee 0x22202dc0310c1a 0x7bc02d807501ee 0xeec3d9879f0e9e) (w 0x12402e808f00d6 0x192449881850c1a 0xc4012894b008e 0xc2200bc00b002e)) (q (w 0x23b445d40258216 0x18a023c7fb14ea 0x1b2c42c89ad118e 0x1fec3f582250c92) (w 0x36a024c017001e 0x152c0508c810626 0x1bdc03080d91502 0x2c13880170062))) (q (q (w 0xc42b787ea80b7 0x2f402d807c80bb 0xa74558805d03e2 0x75c00b800b04e2) (w 0x8243668649119a 0x1f12005c0310092 0x11a433583630ad2 0x6402e829d10b2)) (q (w 0x19244d688cd0016 0x2732005c0170062 0x15cc3c540178072 0x252c12a80b88073) (w 0x6640df81f5034a 0xd41338007000a 0x64400181b1022e 0x243c296806702d6)))) (q (q (q (w 0x6c43f981b709de 0x1fec018800b0006 0x2a140234049801e 0x124005800f01f2) (w 0x11c39e839e808f 0x15fc01887ef0412 0xe2007c00f0ff6 0x1e0201cc7ef1562)) (q (w 0x15f407b899f10ea 0x15d4187830919c2 0x10243a7855903de 0xeec0db83331296) (w 0x3e432488e70692 0x2c0d8800f0062 0x42c18740478006 0x101c0224049822e))) (q (q (w 0x7ac07b82c108ea 0x13bc00181b1027a 0x3e401883490776 0x28841338170808b) (w 0x6c40c88117006a 0x28a402040358006 0x10243a781ef02b2 0x7c0c881eb008a)) (q (w 0x6c40db833309de 0xc41a483bb0006 0x5fc122403181f2 0xd40188ce10226) (w 0x6c40db833309de 0x11c007800b0006 0x9c40f2842e8007 0xe005800f0006))))))))) (q (q (q (q (q (q (q (q (w 0x6444878cbf0365 0xe001800b001e 0x21e43e988c91105 0x3e19c80028017) (w 0x191a018c95f0c81 0x144c4a081ed0b82 0xc0ad8381147a 0x10c410784f8806b)) (q (w 0x169c568404596fa 0x16e0b280479162 0x183c302822d008d 0x8b402d834f0c82) (w 0x281c11d40478006 0x1b34424889714ba 0xd1c09d405b8ebe 0x16c023806f029e))) (q (q (w 0x11e31780710412 0x28f428985a30c89 0xc0ad838118e6 0x252c378804680bb) (w 0x172023c0030442 0x252c02384ef006a 0xa8c1908c88806b 0xd743f289970476)) (q (w 0x158c2d681571676 0xc10486cd0b4e 0x21ec36383d6808f 0x17546088a950546) (w 0x22e4068801d008e 0x1cf42bf8909159e 0x192450e88e70412 0x2fdc62a40478ab2)))) (q (q (q (w 0x81c3d0814b13e6 0x1fec0a1815d0c36 0xc50281df1102 0x16c34688f9008e) (w 0x13bc31780710412 0xd43788003177e 0x173c45540359296 0x28c4f189a0808f)) (q (w 0x1d7c42788a71152 0x209c022405b8412 0x2b3c2b188530ffa 0x22c42e785bb015e) (w 0x23e410487190ab2 0x192450e88e70d1a 0xbdc05a40438086 0xc6c2ac89090066))) (q (q (w 0x239c42987fd1106 0x3542e7800f0c92 0x7040ad851308ea 0x11c365874d0086) (w 0x22c2019c00300b6 0x2a7c1a440458bfa 0x114019806181f2 0x8b4378805b008e)) (q (w 0x2be2019c64911ce 0x2264021803f00a6 0xdc41ba88530ffa 0xb340e08219013a) (w 0xd5459d815b055a 0x1b3410d835d06b2 0x24c434688f90412 0xcc365874d0c92))))) (q (q (q (q (w 0x184001800f00b6 0x10e02d864911ce 0x22ac0ad86090381 0x77c0718881112e) (w 0x1bc400180330086 0x1d52019c94b006a 0x11d43998bad09e6 0xfcc28a850f0286)) (q (w 0x14c2ac848b015e 0x209c44188d716fa 0x23e4104871910a6 0x1d3432489310d1a) (w 0xd6a01ac5cf0d96 0x10e0018bb905c2 0x2252030c5cf0ff9 0xb0c0014045808a))) (q (q (w 0x1ae1bd800280c7 0xa03ac3790005 0x57c001407d81fe 0x2260ae8002810b) (w 0xa047c15b0005 0xd34001409586a2 0x2861aa8002813b 0xa051c3590005)) (q (w 0xe0400140ad86ae 0x2f61ad80028163 0xa060c00f0481 0x49400140c38442) (w 0x3461638002819f 0xa069c34b0005 0xdf400140d586fe 0x36e1a7800281b3)))) (q (q (q (w 0xa070c9ab0005 0x2cb400140e795be 0x3b6590800281d3 0xa078cb290005) (w 0x51c00140f3979e 0x41e007823c81ff 0x2d3a087c3530005 0x305c0014113801e)) (q (w 0x4b65df8002824b 0xa093c1270005 0x3c57c412f825e 0x4d65f280028267) (w 0xdda09ec00f19a1 0x5dc001413f801e 0x5260bc8002828f 0xa0a6c1530005))) (q (q (w 0x604001414f834e 0x55e639800282a7 0xa0acc18d0005 0x654001415b9676) (w 0x37606e800282bb 0xa0afc5c10005 0x63c00141638a2e 0x5d651e800282e3)) (q (w 0xa0bbca350005 0x8ac00140ab8156 0x5ee5ae800282f3 0xa0c0ca050005) (w 0x9ac001418583ba 0x860108002831b 0xa0c7c1d10005 0x2ee4001419583be)))))) (q (q (q (q (q (w 0x6660ff8002832f 0xa0cec00f0b31 0x79c00141a18552 0x69e6c48002834b) (w 0xa0d4c27f0005 0x91c00141b3863a 0x6ee4bd80028373 0xa0dfc3c50005)) (q (w 0x5bc00141c99256 0x14600780508007 0x329a007c00f0115 0x3d45fa81c5022a) (w 0x5040ba8137006e 0x26c06180f113e6 0x58c0e98aad08fa 0xedc2474037819e))) (q (q (w 0x11dc3ee809702ae 0x1e7c01b88a90cf6 0x114c44584c308aa 0xfc1c288d716fa) (w 0x207c3fc887f1136 0x1c64366884f112a 0x1c2c32489310412 0xcc306894b0da6)) (q (w 0x36c32140378de2 0x2bc2d383f30a2a 0xdc11685591162 0x25e1f981568117) (w 0x22c022803500c1 0xcc306894b006e 0x20b201bc6f1045a 0xdc20484ef012e)))) (q (q (q (w 0x92a01bc94b045a 0x122c2908103088a 0x114c09880530e66 0x21fc0a188d716fa) (w 0x226c3ee86f10086 0x213c44a881f0ff2 0x1a3447c82090e32 0x11609686491262)) (q (w 0x3ba01ec80d0079 0xf4218874f05ee 0x13c092815b06ba 0x156445880af0b4e) (w 0x62c00a86cb0e9a 0x1ccc081868d11f2 0x20a01ec0430286 0x2b6c40284bf0792))) (q (q (w 0x1b2c3a6803d02a2 0x3dc0448085025a 0xf602181430e66 0x132426283f71089) (w 0x82438c813b0e06 0x239c498868d11f2 0x13e369870b0c92 0x14e12c825b0fc9)) (q (w 0x3240658adb0bd1 0x14c083408b8206 0x1bc01e8053809a 0x62c00a8045009e) (w 0x1ccc045868d11f2 0x13bc37880430286 0xf6365874d025a 0x1bc27884b90105))))) (q (q (q (q (w 0x266c49d80fd0e06 0x1d3434688f91092 0x50c01e80458d96 0x1bc40218089010a) (w 0x2a4201ec12d09de 0x56c004835d0296 0x22401e86e101e2 0x6042778043010a)) (q (w 0x182443f4009825a 0xd201ec8a90fba 0x1834022803d00a6 0x224042808f0012) (w 0x1a3447c818b002a 0x10c0a187330116 0x1fca01ac6cb0e9a 0x10c04780350846))) (q (q (w 0xcc01b80090de2 0x156439040359296 0x10242778193011e 0xcc01b8009006a) (w 0x264a58649143a 0x17a2005c8d70015 0x58423a82ad0ab2 0x1c0678acb0a26)) (q (w 0xce365874d00ce 0x2ca01ac2e9060d 0x3dc08b87331842 0x25406d8161006a) (w 0x18bc03880330286 0xd6033810b0186 0x11d403889b7114d 0x2b2c289803302c2)))) (q (q (q (w 0x1d340338007019e 0x35dc02340338d96 0x704005803d02e6 0xcc04a808f02c2) (w 0x8b4104876f006a 0x25405a403380ce 0x7bc442811d055a 0x8b44cd80b7153e)) (q (w 0x19244738895019e 0xcc44b88791186 0xce004894b0de2 0x52c610850b0e8d) (w 0xd6033816112fa 0x5ca01bc0d5037d 0x704005803d00b2 0x5840478035006e))) (q (q (w 0x8243b780a1017a 0x90c187403580ce 0x28c565835d0122 0x9cc05c403d832a) (w 0x26c0c587d0808b 0x13e34688f900f6 0x13c05c82910731 0x14e10486cd009f)) (q (w 0x2c08f866502e5 0x11418782910382 0x14c18980270172 0xf40a1808f013a) (w 0x1c085803500c6 0x4aa002c067000a 0x3dc08884bf064e 0x62c32e80c7035e))))))) (q (q (q (q (q (q (w 0x7444283b300f2 0x242454f8acf03de 0x21e444a88c31336 0x143f98897102a) (w 0x192447c88e7143a 0xcc37882ef0d1a 0x2aa002c94b0012 0x301a005c33101f6)) (q (w 0x50419682c505d6 0x6a40cc8089029a 0x1400ec00b0186 0x27ac5a640278012) (w 0x142c52b40338dc2 0x5840aa80370402 0x2c01981b30216 0x2f40b8808906ba))) (q (q (w 0x1bc4005815d0142 0xce0048005004e 0xc4c01ac7790155 0x28c0dd835d132e) (w 0x13a01bc00b024e 0x69c0ac810b0626 0x1b3401b8143010a 0xcc0bc80270412)) (q (w 0x802019c009000a 0x1e6c0d980378216 0x50c04487071276 0x226201ec0bd02e2) (w 0x1e6a022c1bb0e42 0x21438381a7006e 0xf409380450286 0x22544cd8649143a)))) (q (q (q (w 0x252c01987f310f2 0x1401386f10016 0x1bc41a440058012 0x239c20480e3153e) (w 0x252c00280f90c92 0x3840248198804f 0x9c005833302ba 0x2400281b709de)) (q (w 0x214c5d385e2800b 0x17b4624400995b6 0x173c429402792c2 0x3cc01880a08067) (w 0xde0da88dc8063 0x50201ec0071595 0x1160ae807501b2 0x662015ca4f0055))) (q (q (w 0x166021804f93be 0x1c65668ac715a1 0x2402d823b008d 0x2b4261835d00e2) (w 0x1b34385874d132a 0x1b2c23a80e508fe 0x66428982090da6 0x164037822d00fa)) (q (w 0x2602180050de2 0x2d2021c3a10a29 0xd7405682ad0ab2 0x1b3402d80470436) (w 0x2b2c23e80430412 0x5ec116807d0a26 0x3fc3788009000e 0x14540c3854a800f))))) (q (q (q (q (w 0x18f420e85148013 0x18603087f880b3 0x2582019c033109d 0x13ac2f181c303b6) (w 0x2b1c23a84c30046 0x17ac0af828d172e 0x1b2c3a686410c86 0xcdc2e7879e8047)) (q (w 0x1ccc572879503ca 0x184369896b0316 0x8c01bc033006e 0x8b40a180050047) (w 0x1f4378800701b6 0xd7419f800480e3 0x1c404489f30142 0x8ec3a44075800e))) (q (q (w 0x62c3ca81e506ba 0x2144201884e80f3 0x1e61ae807900fb 0x5a40b3876b01d5) (w 0x19cc12d825d00fa 0x72c0268473020e 0x1e40ad82cd0046 0x62c399808b002a)) (q (w 0x19f43668143000a 0x1d34369896b0412 0x1c44a586f10d96 0x1c04780750382) (w 0x1c01587fa800f 0x1e104875f00ea 0x2a8439981e5005d 0x8e0378143002b)))) (q (q (q (w 0x2a1a00ac01500dd 0x3e403080470342 0x68c10e85528057 0x2654261801f0322) (w 0x2b2c289847508fe 0x3e400f800501fe 0x1bc4369870b000e 0x23c014402f9296)) (q (w 0x1c002802f00e3 0x13a44ca806e800f 0x144c23a80090986 0x252c369870b0de2) (w 0xbe07f8005000e 0x57c2d18801158d 0x1bc321803680df 0x252c0a1822d01b6))) (q (q (w 0x14003802f0de2 0xe5c2ac84fe806f 0x8c55f80770246 0xd74039868d0dae) (w 0xbc378894b0062 0x8e01b8005000e 0x2f7c548814b0dc1 0xc41ae806b0046)) (q (w 0xbc0428089031e 0x285a011c037000a 0x12f423e8abf152e 0x5439984e901ee) (w 0x15409940158286 0x19944fb83150542 0x1f144cc803f14fe 0x1fa43fc80610ffa)))))) (q (q (q (q (q (w 0x1b5c01180150fea 0x252c367868d144a 0x23c00380050de2 0x140038101005e) (w 0x17a40138692800f 0x144c0b08475055a 0x1d340b2804f0086 0x2cfa00ac0070d96)) (q (w 0xf3407d83e5008a 0x46c2758b9f061e 0xc4c193840f0092 0x654051835d132e) (w 0x14dc00f8165002a 0x2d0200ac007000a 0x1428a80090b46 0x2a1c3cf4023819e))) (q (q (w 0x4a40f289930f46 0x262838008804f 0x9c00483a51599 0xc1c07d8141059a) (w 0xc4c10982a1054a 0xbbc00289970fca 0x7540d380c3002a 0x33c289819908fe)) (q (w 0x8c003814d06ba 0x6440c680288013 0x1bc400280090047 0x54067803d1296) (w 0x162004c94b0de2 0x1efa00ac51303da 0xa9401387c3150e 0xc9419383210542)))) (q (q (q (w 0x5401189970fca 0x65405180bd06ba 0x252c17780050012 0x740034009800e) (w 0x59447989d0802b 0xc0c05c401d89d2 0x7428a8acb00be 0x5e4093818504de)) (q (w 0x2c05180bd01a2 0x1c0028009002a 0xa32004c94b0de2 0x190c0cc85c302c2) (w 0x30c4a580070112 0x5600480db012a 0x1c439980f70621 0x1404481990216))) (q (q (w 0x18400480950286 0x252c003822d002a 0x761488b7a802b 0xe5418980251699) (w 0x1b5c00a80a106ba 0x21404480070d1a 0x27430740258012 0x644012402780c6)) (q (w 0x140c280270306 0x9e003894b0012 0x2400280710049 0xbe66d8732804b) (w 0xba018c9db0fa9 0xde08580530626 0x1b5c017801d0171 0x25ac0c5807b0d1a))))) (q (q (q (q (w 0x2140d3401d8da6 0x2400a8143006e 0x9c01282ad0062 0x1403880071296) (w 0x743e840278012 0x21408081a70402 0xc4c00480150286 0x49c0c280350602)) (q (w 0x1c00280270016 0x7240144005804a 0x321c45f855a800f 0x233455880990512) (w 0x312c6a040098c92 0x13ba005c8531152 0x21640024007800e 0xd7406980b1000e))) (q (q (w 0x560cf8004800f 0x19fc09a8a330831 0x1e00380ad0592 0xfa4321826d0c1d) (w 0x62468d84ee803b 0x1c00e81910306 0x15c4874007800a 0x23342ad88bf005a)) (q (w 0xa7432480091072 0x1e1168007000a 0x6c4004c29d11f5 0x17143248015119a) (w 0xca00ac22d000a 0x7602d80470d4e 0x16c019802b0015 0x1b2c499864911ce)))) (q (q (q (w 0x8b400a8005003a 0x1440c54007800e 0x19fc05e400b8cba 0x12003c0070a26) (w 0x31426840098012 0x8b41408015821e 0xd74366803f0012 0x23442c89cd05aa)) (q (w 0x233400c868d0036 0x1cf414e84690c92 0x7600280098412 0x9614e82dd0d82) (w 0x232c09e4027800a 0xae47d803f04b6 0x164401387e903f2 0x192446680190d9a))) (q (q (w 0x11a442c89cd05aa 0x14104873d053a 0x233411688fa804f 0x2d2016c29d0c92) (w 0x43c399822d019a 0x213c00780c50116 0x183400d801d15b6 0x2774346862f000e)) (q (w 0x192446680190d9e 0x21644e682d506ba 0x82439e829d08d2 0x52007c027000a) (w 0x20f401f822d0336 0x1fa43fc81f911f6 0xb542348027001e 0x273414e801906ba)))))))) (q (q (q (q (w 0x1b3439e88cd10b2 0x3e00282090c92 0x5612f88cb0339 0x6e08c85c5186d) (w 0x13400ec6950181 0xa1c1b9836f0ca6 0xa7442c803f1b5a 0x1fd43f487fd03f2)) (q (w 0x1b3446680250fc6 0x962c882090c92 0x1d3c03d80a5186d 0x46450c89f70502) (w 0x214c56d8033109e 0x289400488031096 0x26104873d0d9e 0xfcc013cd3b0fdd))) (q (q (w 0xecc224842b050e 0x1d3c50c829d13ee 0x1fe43fe81f91332 0x1cf446680090fd2) (w 0x1b3c1048649144a 0xc5417c4009804a 0x3c00440258562 0x2c40204009800a)) (q (w 0x6440db801f09de 0x8b405e400f8202 0xbe0fc8004803f 0xbfc6d682ad003d) (w 0x6c407c810d005e 0x1b2c4998649119a 0x2a143f9401f800a 0x18ec053853d0f16)))) (q (q (w 0x1343d380150bfe 0xa1c18c838d062e 0x8a414e80251b5a 0x1f8c3fa87fd03f2) (w 0x25a40d88591003e 0x82439e86cd0d9e 0x1b2c4998649119a 0x1fc2044015800a)) (q (w 0xc5c15e808d0866 0x946d682ff050e 0xa74234802f1956 0x6c407c8005021a) (w 0x192446682090e7a 0xfc6cb1266 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1695883),(1,139100503212171),(2,46),(3,136351657132186),(4,100067638984736),(5,708133741034810840899811270670),(6,1121515059840147488),(7,139104932282401),(8,130869909538296972857040910),(9,276878198151845932704339443063459993365985138363875334),(10,1135036310928703521),(11,824256599484129312),(12,20267261987),(13,581886828278513229792631062559),(14,1751958532116537354),(15,1121524962289786911),(16,117661637206151),(17,1843233),(18,170427993727014),(19,7674755370644788199439),(20,15100772385),(21,3568530310478439532465388604681030668625657888),(22,11476066351),(25,1135035761172070442),(26,1135044007644553395),(28,62264992840859478223347742),(29,1008920128266493985),(37,71031106760422514839773210),(46,1139547058992406685),(50,193140409412957761349448032266),(51,136351723864161),(52,1139547060938899656),(54,17780452820771225753503271505069596694),(64,1288112508703596558),(68,1269907),(69,13651644556915511582739),(71,1286299),(79,1139539913442271447),(80,12617924778),(81,12617859226),(84,91280651690958680584699936),(85,136901547188390),(87,58830449360938),(88,16980091037),(93,911161350079037438208059580450),(94,11946770586),(95,136903090692231),(96,1342130966025822218),(107,1121530462735098056),(110,12617703571),(111,136903762043084),(112,101167351931027),(115,1925259),(116,139103993348301),(118,16980467885),(124,704545),(137,168229104672791),(140,3689560502618242146318),(144,98968060395688),(145,123709286916241),(150,16979935389),(151,828762948294205575),(156,92370185011247),(159,307039355139001662269479469084),(163,118209782112303),(164,100615381475375),(167,129206375235757),(169,1053940179675463727),(174,100616723824797),(181,1117015858259288097),(182,972895731106586830),(187,136901479964807),(190,97317987336239),(191,11208302639),(194,139103321907373),(197,1288047087694594062),(198,15100805277),(203,12148097178),(205,7180771335),(210,136901480063111),(211,100617327558790),(213,130872971697813208642543630),(214,360331405596942367),(216,12214255649),(217,136901479989383),(219,15033630753),(220,8670798477591716356242),(227,80273610948643),(230,968389382498607239),(233,94018043199622),(234,1237139),(235,227),(236,14905419600110310195234),(241,139104932520117),(244,1360166255457517582),(260,413),(271,15638003879),(273,8265073670418691309601),(282,16617094427677771867898303765843034118),(297,9187446939189165613191),(312,136904298438801),(315,7932924198948072251536),(330,7181500454),(341,66524144861216),(377,58827026546726),(418,47834058014734),(420,123159127375905),(437,15705161775),(479,9150553435095270105118),(483,4464580488030868209689),(517,30224916589484681816432654),(537,264949393471234821048244518918),(542,14942407690241203429452),(543,1787947744971800582),(564,24696889392),(580,112443752373287389384572978),(616,411077715827796721407849408258558233034758),(630,14942074387581001416719),(631,15033663521),(648,8265069139324829958175),(662,113256207884318),(664,972895730502393991),(665,1135020366264647741),(692,3689704624953277808671),(706,8302003220349417021455),(708,355810211233259546),(764,3758489632),(768,139104932561077),(773,1135041810701648007),(785,1135043459364593742),(804,424),(809,14315123789751604543522),(814,17594266599438),(818,68722698223645),(838,432),(841,7785300018),(853,3547439),(861,3547447),(869,420),(871,416),(873,428),(875,3547457),(879,80273610948709),(880,80273610948638),(916,3449191),(921,17594266632214),(930,3570100278510990838546422664577054),(934,3449203),(935,7181221926),(978,9335174015815440072873),(996,936862535503691847),(1011,1121523865061089449),(1031,927821796849270862),(1052,26391433527334),(1054,30239791374350),(1068,4026916896),(1126,3481903),(1130,206716307144792),(1131,53332220174368),(1132,8120827952),(1139,3481959),(1145,128107534418070),(1148,3547423),(1153,175925618925600),(1156,196820702421030),(1159,15033565217),(1165,118211527385238),(1166,130872972157180921396854798),(1177,3449143),(1181,1008886590141939808),(1200,136355146301539),(1205,3514655),(1212,936862535234707471),(1219,1261643),(1220,1135035759427665981),(1228,15704285214),(1230,118207567044679),(1254,3758481440),(1261,138555109056542),(1275,1630371791766306890),(1292,1657393389530382383),(1294,3481963),(1298,3416427),(1320,1135044007644438695),(1338,136349642858526),(1346,123705326968862),(1368,113259361722383),(1377,196819158507561),(1383,196820702347334),(1389,128655075074102),(1451,355810211233259542),(1493,139104932790485),(1497,1441220608355901472),(1515,202317388120111),(1539,136905573728423),(1545,202318260568111),(1563,927841582420713487),(1598,1139547059328090291),(1607,968375087236694151),(1608,113255536713758),(1611,927841584031326247),(1623,175925887361056),(1646,936862535235256395),(1658,166029410222094),(1696,1612347497450496047),(1750,166029410254886),(1752,932356183070220359)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2501412 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0xecc648844912f1 0x286414e89f7050e 0x1ff44cc81f90e9e 0x3c00a801f0ff2) (w 0x1924512873d119a 0x3e400286cf0412 0x1e00380090362 0xa5c14a85610865)) (q (w 0x20f4005808b0212 0x1d34369896b0cba 0x72c3658933004a 0xa0413d80108013) (w 0x3e11681968017 0x14003802d032d 0x5600e86528023 0x7614e802b10b1))) (q (q (w 0x200c425801b0fd1 0x1b2008c0050022 0x72c2c1856900ca 0x35041ea85610472) (w 0x7e43a7864911ce 0x6c04380148037 0x36b4004846904b6 0x21644818019062e)) (q (w 0x82439e86cd053a 0x260fc8649119a 0x32c2f44015859a 0x66c21982bd05fe) (w 0x160c14e8dad107a 0x1fe44cc81f91a82 0x233416680150fea 0x1d34499864911ce)))) (q (q (q (w 0x337405740158d96 0x236414083b30892 0x19244738909159e 0x1f243a7401b80f6) (w 0x27dc005844907e6 0x180442980331432 0x1ec61b801b10a2 0x216408c829d06ba)) (q (w 0x212c3f48adb109e 0x287400880151006 0x824324868d0e7a 0x20e2005c007000a) (w 0x2c0d8800f03f2 0x1414e8005000e 0x32bc12d80c0800f 0x2034276869d1b5a))) (q (q (w 0x62c04385c5192e 0x25ac36688cd0206 0x1b4c10486490e66 0x1c0a180050b12) (w 0x9400e400b8b22 0x1b344668933001f 0x164410486490d96 0x2c0fc87f50fc6)) (q (w 0x50c025400b800a 0x2c00380050fd2 0x1d3c2c080648017 0x9400440119a82) (w 0x2c365893303f2 0x11240134009800a 0x286441e83f30862 0x1d3c1d9829d13ee))))) (q (q (q (q (w 0x1fe44cc87fd03f2 0x2874104873d0012 0x26002800b0c92 0x3a008c1f90021) (w 0x7e400c80111136 0x1ccc2c4818b010e 0x1aac10486cd0286 0x1ca434686bb11f2)) (q (w 0x4a007c0050d96 0x9f415585f9042e 0x1ca46a0874d0336 0x9417982310d96) (w 0x33d434686bb03f2 0x26640fc868d0d56 0x3c3f187f50ff2 0x1400380090c5e))) (q (q (w 0x6c24440098016 0x216414e811305aa 0x1d3410486cd1206 0x21144278adb0d96) (w 0x13b43ac86af0b12 0x1b2c3a687330116 0x23e400381430316 0x200c00580050d1a)) (q (w 0x3e31780090fd2 0x17641f98db10af5 0x16a44fb828104fa 0x1ca4104873d0066) (w 0x2b6c3678a250d96 0x3c429807b109e 0x1fa42c4818b108a 0x50c34688f90012)))) (q (q (q (w 0x2600280070016 0x2672005c05d0259 0x2d5c46b81ad01ee 0x6ac5ab400f88a6) (w 0x203a008c0930d1a 0x1e92007c93b001e 0x94c00780030662 0x75c07480df1756)) (q (w 0xe0048005028e 0x189406f83ff029d 0x6cc08f860b11e6 0x39c0078177034a) (w 0x240018005028e 0x3e05d88808007 0x4400c801388d2 0x216414e86ab0e7a))) (q (q (w 0x143468209139a 0x18bc00180090b22 0x6e4102815c802b 0x440338c8f0a66) (w 0x216414e85110626 0x540028147139a 0x87a001c0090006 0xcc43f380ab0b1a)) (q (w 0x4e40908016802b 0x540f181850366 0x35a00ac00509d2 0x13a40d285310c16) (w 0x1b7c0e38568802f 0x540738017101e 0x246a00ac005028e 0x11f4034812304ee)))))) (q (q (q (q (q (w 0x27c2a5854f02da 0x44009400b8016 0x1b5c6578903053a 0x4e104873d0d1a) (w 0x11a420585850fa5 0xa7400983750022 0x1a3436b8005195e 0x642c882090e7a)) (q (w 0xc00a868d0d56 0x1cca001c0050012 0x1a6c0a1843f020a 0x8b412d80c10146) (w 0x7bc043808d1072 0x11a405588770232 0xa74189835d0022 0x1cf42c889cd10b2))) (q (q (w 0x4bc18740118412 0x11a42b4800e8027 0x1cf44e68859053a 0x64008400f8412) (w 0x14004868d0d56 0x6400740118006 0x14317868d0d56 0x15a2007c0110b22)) (q (w 0x82439e829d08d2 0xc9421e81d8802b 0x17e446a85b10b66 0x21dc3118c131766) (w 0x21ec441829d1102 0x1cf43af8019002a 0x1a3410486d70d56 0x140018011001e)))) (q (q (q (w 0x1b840ea81488007 0x39c00280ed0366 0x130c00687fa801f 0xa743f788d711b2) (w 0x36001852d000a 0x32443d38a850071 0x2c2bf87f1078e 0x2414e800f0ff6)) (q (w 0xc00687f3000a 0x7bc55881e88017 0x3e00280ab04e2 0x6f422484c30aa9) (w 0x276c53a88d911aa 0x1d7c189800f0ff6 0x8244e687c50d56 0x2c3fe86650d1a))) (q (q (w 0xc14e800d0fe6 0x2472001c0050012 0xdaa005c8f90102 0x1a4a001c0050006) (w 0xa006c0c90196 0xa74005400f8b8a 0x34399400b8d1a 0x96c268813f028a)) (q (w 0x4e46d685eb041a 0xb5405581ef180e 0x273442c829d0626 0x3634686ab0032) (w 0x342b0856317ad 0x14317800b011a 0xc104873d017e 0x294409c400b8012))))) (q (q (q (q (w 0x144e683130156 0x24001800b017e 0x40d381528017 0x374054400d800a) (w 0xd74050822d03a6 0x40d3800510b2 0x24001868d0d56 0x31f42c989888023)) (q (w 0x2584308815d17ae 0xa0c2f485e7045a 0xc2c0f081ef055a 0xc4c1ae8013191e) (w 0x1aac4e68859053a 0x1b2c3a6873d0d1a 0x840e68475023e 0x142e280110412))) (q (q (w 0x2e00580090006 0x400680890dc1 0x8c40cd82348003 0x15ec6d682870b02) (w 0xc3a008c29d0aee 0x440f780ab077e 0xc4c3fa87e3093a 0x8400040119586)) (q (w 0x273442c82d50022 0x1a3435589990852 0x3c3fc86cb0e52 0x2400180050016) (w 0xe19980aa8003 0x23c04989870689 0x2607c84ef0692 0x63400280010052)))) (q (q (q (w 0x1400081910012 0x171401d800c8013 0x4277808f000e 0x401480098012) (w 0x240008191031a 0x2f405880348013 0x1d3c3fc81b90146 0xccc00180e103de)) (q (w 0x23c0b580070012 0x1fcc07c852d1922 0x2400081b709de 0x23c003400b800a) (w 0x1d12003c00109de 0x3840bf817d0446 0x243c0c883330006 0x19c01d81b709de))) (q (w 0x1400580070076 0xe00487f30002 0x180230001 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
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
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h51 h55 h56 h57 h59 h61 h79 h95 h96 h97 h109 h110 h111 h119 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u115 := (R u51 Z2594 51)
  have u120 := (R u56 Z2859 56)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u119 Z3257 119) 127)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2501412 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3982,(R u1 Z14 1),(R u1 Z14 1)⟩,Z948,(R u109 Z1887 109),Z3004⟩,⟨⟨Z308,Z4112,Z308,Z308⟩,Z1141,(R u109 Z2103 109),Z3463⟩,⟨Z522,Z1369,Z2270,Z3703⟩,⟨Z735,Z1536,(R u56 (R u51 Z2653 51) 56),Z3884⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4008,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1007 82),(R u98 Z1943 98),Z3112⟩,⟨⟨Z342,Z4150,Z342,Z342⟩,(R u56 (R u32 Z1197 32) 56),Z2172,Z3536⟩,⟨(R Z560 u79 79),(R u32 Z1407 32),Z2344,Z3763⟩,⟨(R u32 Z785 32),(R u34 (R u1 Z1669 1) 34),(R u119 Z2729 119),Z3916⟩⟩,⟨⟨⟨Z185,Z4034,Z185,Z185⟩,Z1048,(R u119 Z1994 119),(R (R (R Z3226 u110 110) u125 125) u128 128)⟩,⟨Z404,Z1256,(R (R Z2222 u111 111) u123 123),Z3591⟩,⟨Z617,Z1464,(R Z2456 u64 64),Z3828⟩,⟨Z821,(R u51 Z1766 51),(R Z2800 u120 120),Z3938⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4060,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1087 18),Z2039,Z3337⟩,⟨(R u65 Z449 65),(R u82 Z1322 82),Z2250,Z3639⟩,⟨(R Z665 u79 79),(R u32 Z1502 32),(R u34 (R u18 Z2557 18) 34),Z3859⟩,⟨(R u82 Z906 82),(R u98 Z1827 98),(R u57 Z2922 57),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3986,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z965 u115 115),(R Z1901 u97 97),(R Z3015 u121 121)⟩,⟨⟨Z315,Z4117,Z315,Z315⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2125 34),Z3488⟩,⟨Z529,(R (R Z1389 u95 95) u123 123),Z2274,Z3719⟩,⟨(R Z747 u31 31),(R Z1552 u96 96),(R u56 Z2664 56),Z3896⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4016,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1011 82),Z1958,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z373,Z4161,Z373,Z373⟩,Z1214,Z2185,Z3542⟩,⟨Z565,Z1418,(R u63 Z2388 63),Z3787⟩,⟨(R u32 Z789 32),(R u98 Z1737 98),(R u56 Z2755 56),Z3920⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4041,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1063,Z2011,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨(R u1 Z420 1),(R Z1285 u121 121),Z2228,Z3602⟩,⟨Z621,(R (R Z1473 u31 31) u61 61),(R Z2461 u64 64),Z3833⟩,⟨(R u18 (R u1 Z833 1) 18),Z1781,(R u127 (R u119 Z2852 119) 127),Z3942⟩⟩,⟨⟨⟨Z247,Z4081,Z247,Z247⟩,(R u82 Z1107 82),Z2046,Z3385⟩,⟨Z472,(R u82 Z1329 82),Z2255,Z3651⟩,⟨Z695,Z1509,(R u98 (R u82 Z2583 82) 98),Z3864⟩,⟨(R u82 Z912 82),(R u98 Z1837 98),(R (R (R u57 Z2938 57) u59 59) u61 61),(R Z3964 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3995,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z972 18),(R u34 Z1911 34),Z3086⟩,⟨⟨Z319,Z4133,Z319,Z319⟩,Z1182,(R u34 Z2135 34),Z3495⟩,⟨Z536,(R (R Z1393 u95 95) u123 123),(R (R (R u109 Z2324 109) u110 110) u111 111),Z3745⟩,⟨Z777,(R u32 Z1623 32),Z2700,Z3901⟩⟩,⟨⟨⟨Z139,Z4022,Z139,Z139⟩,Z1027,Z1971,Z3194⟩,⟨Z383,(R u57 Z1239 57),(R Z2196 u59 59),Z3564⟩,⟨Z597,Z1429,(R u63 Z2401 63),Z3805⟩,⟨(R u32 Z793 32),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u56 Z2767 56),Z3924⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4048,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1071,(R u56 Z2017 56),Z3321⟩,⟨(R u1 Z426 1),(R u18 Z1293 18),Z2233,Z3616⟩,⟨(R Z643 u45 45),Z1490,(R (R (R Z2485 u110 110) u111 111) u128 128),Z3840⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1800 34),(R u56 Z2875 56),Z3947⟩⟩,⟨⟨⟨Z281,Z4093,Z281,Z281⟩,(R u82 Z1114 82),(R Z2060 u120 120),Z3408⟩,⟨Z498,Z1343,Z2259,Z3665⟩,⟨Z718,(R u32 Z1514 32),(R u51 Z2598 51),Z3874⟩,⟨Z922,Z1850,(R u57 Z2969 57),(R Z3970 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4002,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z997 82),(R u34 Z1923 34),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z330,Z4140,Z330,Z330⟩,(R u56 Z1189 56),(R u98 Z2157 98),Z3517⟩,⟨Z547,(R u32 Z1400 32),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3758⟩,⟨Z781,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z2721 u55 55) u61 61),Z3907⟩⟩,⟨⟨⟨Z174,Z4027,Z174,Z174⟩,Z1039,(R Z1984 u55 55),(R (R Z3200 u61 61) u64 64)⟩,⟨Z400,Z1247,(R (R Z2217 u111 111) u123 123),Z3577⟩,⟨Z613,Z1447,Z2446,Z3817⟩,⟨(R u32 Z797 32),(R u51 Z1754 51),Z2787,Z3931⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4054,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1077 18),(R u56 Z2025 56),Z3328⟩,⟨(R u65 Z441 65),(R u18 Z1306 18),Z2240,Z3620⟩,⟨(R u109 Z653 109),(R (R Z1497 u95 95) u125 125),(R u57 (R u51 Z2499 51) 57),Z3848⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1811 34),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3953⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4105,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1129,(R u57 Z2080 57),Z3446⟩,⟨Z513,(R (R Z1363 u31 31) u59 59),Z2266,Z3686⟩,⟨(R Z722 u110 110),Z1532,(R (R (R u51 Z2619 51) u55 55) u59 59),Z3880⟩,⟨(R u51 Z935 51),(R Z1874 u45 45),Z2978,(R Z3976 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3983,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z949,(R u109 Z1892 109),Z3007⟩,⟨⟨Z309,Z4113,Z309,Z309⟩,(R (R Z1151 u31 31) u55 55),(R (R Z2114 u97 97) u121 121),Z3464⟩,⟨Z524,Z1370,Z2271,Z3704⟩,⟨Z737,Z1545,(R u56 (R u51 Z2654 51) 56),Z3885⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4013,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1008 82),(R u98 Z1944 98),Z3113⟩,⟨⟨Z345,Z4151,Z345,Z345⟩,(R u56 (R u32 Z1200 32) 56),Z2175,Z3538⟩,⟨(R Z561 u79 79),(R u32 Z1411 32),Z2345,Z3764⟩,⟨Z786,(R u34 (R Z1729 u2 2) 34),Z2736,Z3917⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4036,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1051,(R u119 Z1996 119),(R (R (R Z3227 u110 110) u125 125) u128 128)⟩,⟨Z405,Z1262,Z2223,Z3593⟩,⟨Z618,(R (R Z1469 u31 31) u61 61),(R Z2458 u64 64),Z3829⟩,⟨(R (R Z824 u79 79) u96 96),Z1768,(R Z2802 u120 120),Z3939⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4063,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1089 18),Z2041,Z3339⟩,⟨(R u65 Z450 65),(R u82 Z1323 82),Z2252,Z3641⟩,⟨Z671,(R u32 Z1503 32),(R u34 (R u18 Z2560 18) 34),Z3860⟩,⟨(R u82 Z907 82),(R u98 Z1828 98),(R (R (R u57 Z2933 57) u59 59) u61 61),(R Z3961 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3991,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z966 u115 115),Z1905,(R Z3016 u121 121)⟩,⟨⟨Z316,Z4119,Z316,Z316⟩,(R u119 Z1159 119),(R u34 Z2128 34),Z3489⟩,⟨Z530,(R (R Z1390 u95 95) u123 123),Z2275,Z3722⟩,⟨(R Z748 u31 31),(R u32 Z1617 32),(R u56 Z2665 56),(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4017,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1021,Z1959,(R Z3121 u123 123)⟩,⟨⟨Z377,Z4167,Z377,Z377⟩,(R (R Z1230 u96 96) u120 120),(R Z2191 u59 59),Z3543⟩,⟨Z585,Z1423,(R u63 Z2390 63),Z3789⟩,⟨Z790,(R u98 Z1739 98),(R u56 Z2756 56),Z3921⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4042,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1064,Z2013,Z3317⟩,⟨(R u1 Z421 1),(R Z1286 u121 121),Z2229,Z3613⟩,⟨Z630,Z1478,(R (R (R Z2482 u110 110) u111 111) u128 128),Z3835⟩,⟨(R u18 (R u1 Z836 1) 18),Z1790,(R (R u119 (R Z2855 u115 115) 119) u120 120),Z3943⟩⟩,⟨⟨⟨Z275,Z4085,Z275,Z275⟩,(R u82 Z1108 82),Z2052,Z3395⟩,⟨(R Z483 u2 2),(R u82 Z1332 82),Z2256,Z3654⟩,⟨Z699,Z1510,(R u98 (R u82 Z2586 82) 98),Z3866⟩,⟨(R u82 Z914 82),(R u98 Z1838 98),Z2965,(R Z3965 u79 79)⟩⟩⟩,⟨⟨⟨⟨Z88,Z3996,Z88,Z88⟩,(R u18 Z981 18),(R u34 Z1916 34),Z3087⟩,⟨⟨Z320,Z4134,Z320,Z320⟩,(R u32 Z1184 32),(R u98 Z2145 98),Z3496⟩,⟨Z541,Z1394,(R (R (R (R u109 Z2325 109) u110 110) u111 111) u125 125),Z3749⟩,⟨Z778,(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2707,Z3902⟩⟩,⟨⟨⟨(R Z162 u2 2),Z4023,(R Z162 u2 2),(R Z162 u2 2)⟩,Z1032,(R Z1979 u55 55),Z3197⟩,⟨Z389,Z1241,Z2198,Z3572⟩,⟨Z598,Z1430,(R u63 Z2402 63),Z3806⟩,⟨(R u32 Z794 32),Z1746,(R u56 Z2768 56),Z3926⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4049,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1072,(R u56 Z2019 56),Z3323⟩,⟨Z429,(R u18 Z1297 18),Z2235,Z3617⟩,⟨Z650,(R Z1494 u95 95),(R (R Z2486 u111 111) u128 128),Z3841⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1801 34),(R u56 Z2878 56),Z3949⟩⟩,⟨⟨⟨Z287,Z4099,Z287,Z287⟩,(R u82 Z1115 82),(R Z2063 u120 120),Z3412⟩,⟨(R Z509 u66 66),Z1344,Z2261,Z3670⟩,⟨(R Z719 u110 110),(R u32 Z1515 32),(R u51 Z2610 51),Z3875⟩,⟨(R u51 Z924 51),Z1852,(R u57 Z2971 57),(R Z3972 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4003,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z998 82),(R u98 Z1932 98),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z332,Z4143,Z332,Z332⟩,(R u32 Z1190 32),(R u98 Z2163 98),Z3521⟩,⟨Z548,(R u32 Z1401 32),Z2341,Z3759⟩,⟨Z782,(R u34 (R u1 Z1663 1) 34),(R (R Z2722 u55 55) u61 61),Z3909⟩⟩,⟨⟨⟨Z175,Z4029,Z175,Z175⟩,Z1043,Z1985,(R (R Z3201 u61 61) u64 64)⟩,⟨Z401,(R u57 Z1248 57),(R Z2218 u111 111),Z3579⟩,⟨Z614,Z1452,Z2448,Z3823⟩,⟨Z814,(R u51 Z1763 51),Z2788,Z3932⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4056,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1081 18),(R u56 Z2028 56),Z3331⟩,⟨(R u65 Z443 65),Z1311,Z2241,Z3632⟩,⟨(R u109 Z654 109),(R (R Z1499 u95 95) u125 125),(R (R (R Z2538 u97 97) u115 115) u121 121),Z3849⟩,⟨(R u82 Z901 82),(R u34 Z1813 34),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3954⟩⟩,⟨⟨⟨Z300,Z4106,Z300,Z300⟩,Z1130,(R Z2086 u45 45),Z3447⟩,⟨Z517,(R (R Z1364 u31 31) u59 59),Z2267,Z3688⟩,⟨(R Z723 u110 110),Z1533,(R (R (R u51 Z2620 51) u55 55) u59 59),Z3881⟩,⟨(R u51 Z936 51),(R Z1877 u45 45),Z2981,(R Z3979 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3984,(R u65 Z24 65),(R u65 Z24 65)⟩,Z951,(R u109 Z1893 109),Z3010⟩,⟨⟨Z310,Z4115,Z310,Z310⟩,(R (R Z1153 u31 31) u55 55),Z2117,Z3465⟩,⟨Z525,Z1381,Z2272,Z3706⟩,⟨Z739,Z1546,(R u51 Z2655 51),Z3886⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4014,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1009 82),(R u98 Z1950 98),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R Z347 u79 79),Z4152,(R Z347 u79 79),(R Z347 u79 79)⟩,(R u56 (R u32 Z1202 32) 56),Z2179,Z3539⟩,⟨(R Z563 u79 79),(R u32 Z1412 32),(R Z2351 u45 45),Z3784⟩,⟨(R u32 Z787 32),(R u98 Z1735 98),(R Z2751 u125 125),Z3918⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4038,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1057,(R u119 Z2000 119),(R (R Z3228 u110 110) u125 125)⟩,⟨Z406,Z1264,Z2224,Z3594⟩,⟨Z619,(R (R Z1470 u31 31) u61 61),(R Z2459 u64 64),Z3830⟩,⟨(R (R Z826 u79 79) u96 96),Z1777,(R u127 (R u119 Z2846 119) 127),(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4064,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1094 18),Z2042,Z3341⟩,⟨(R u65 Z452 65),(R u82 Z1325 82),Z2253,Z3642⟩,⟨Z679,(R u32 Z1504 32),(R u34 (R u18 Z2561 18) 34),Z3861⟩,⟨(R u82 Z909 82),(R u98 Z1829 98),(R (R (R u57 Z2934 57) u59 59) u61 61),(R Z3962 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3993,(R u65 Z29 65),(R u65 Z29 65)⟩,Z970,(R u34 Z1906 34),Z3071⟩,⟨⟨Z317,Z4122,Z317,Z317⟩,(R u119 Z1162 119),(R u34 Z2131 34),Z3491⟩,⟨Z531,(R Z1391 u123 123),(R u109 Z2320 109),Z3724⟩,⟨(R Z749 u31 31),(R u32 Z1618 32),Z2693,Z3899⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4018,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1023,Z1965,(R (R Z3122 u123 123) u128 128)⟩,⟨Z379,Z1235,(R Z2193 u59 59),Z3559⟩,⟨Z594,Z1424,(R u63 Z2392 63),Z3801⟩,⟨(R u32 Z791 32),(R u98 Z1740 98),(R u56 Z2757 56),Z3922⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4043,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1069,(R u56 Z2014 56),Z3318⟩,⟨(R u1 Z423 1),Z1288,Z2230,Z3614⟩,⟨Z632,Z1479,(R (R Z2483 u110 110) u111 111),Z3837⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1795 u97 97) u115 115),(R u56 Z2871 56),Z3944⟩⟩,⟨⟨⟨Z276,Z4087,Z276,Z276⟩,(R u82 Z1109 82),Z2055,Z3397⟩,⟨Z486,(R u82 Z1334 82),Z2257,Z3661⟩,⟨Z700,(R u32 Z1512 32),(R u98 (R u82 Z2587 82) 98),Z3868⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1839 98),(R u57 Z2966 57),(R Z3967 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3999,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z983 18),(R u34 Z1917 34),Z3091⟩,⟨⟨Z323,Z4136,Z323,Z323⟩,(R u56 Z1186 56),(R u98 Z2151 98),Z3498⟩,⟨Z542,(R u32 Z1395 32),(R (R (R (R u109 Z2326 109) u110 110) u111 111) u125 125),Z3753⟩,⟨Z779,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2710,Z3904⟩⟩,⟨⟨⟨Z172,Z4025,Z172,Z172⟩,Z1037,(R Z1982 u55 55),(R (R Z3198 u61 61) u64 64)⟩,⟨Z395,(R u57 Z1242 57),Z2200,Z3574⟩,⟨Z611,Z1440,(R Z2404 u45 45),Z3810⟩,⟨Z795,Z1751,(R u56 Z2769 56),Z3928⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4051,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1074,Z2020,Z3325⟩,⟨(R u65 Z437 65),(R u18 Z1299 18),Z2236,Z3618⟩,⟨(R u109 Z651 109),(R (R Z1495 u95 95) u125 125),(R (R Z2487 u110 110) u128 128),Z3842⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1802 34),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3950⟩⟩,⟨⟨⟨Z288,Z4101,Z288,Z288⟩,(R u82 Z1119 82),Z2064,Z3424⟩,⟨(R Z510 u66 66),Z1349,Z2262,Z3680⟩,⟨(R Z720 u110 110),(R u32 Z1516 32),(R (R (R u51 Z2615 51) u55 55) u59 59),Z3876⟩,⟨(R u51 Z926 51),Z1855,(R u57 Z2972 57),(R Z3973 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4004,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z999 82),(R u98 Z1937 98),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z333,Z4144,Z333,Z333⟩,(R u56 (R u32 Z1191 32) 56),Z2170,Z3524⟩,⟨Z554,Z1404,Z2342,Z3760⟩,⟨(R u32 Z783 32),(R u34 (R u1 Z1666 1) 34),(R (R Z2724 u55 55) u61 61),Z3911⟩⟩,⟨⟨⟨Z176,Z4032,Z176,Z176⟩,Z1044,(R u119 Z1987 119),(R (R (R Z3224 u110 110) u125 125) u128 128)⟩,⟨Z402,(R u57 Z1251 57),(R (R Z2219 u111 111) u123 123),Z3582⟩,⟨Z615,Z1453,Z2450,Z3826⟩,⟨Z816,Z1764,Z2789,Z3933⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4057,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1082 18),(R u56 Z2031 56),Z3333⟩,⟨(R u65 Z446 65),(R u82 Z1316 82),Z2242,Z3633⟩,⟨(R u109 Z663 109),Z1500,Z2541,Z3854⟩,⟨(R u82 Z902 82),Z1824,(R u57 Z2920 57),Z3956⟩⟩,⟨⟨⟨Z302,Z4107,Z302,Z302⟩,Z1132,(R u109 Z2091 109),Z3451⟩,⟨Z518,(R (R Z1366 u31 31) u59 59),Z2268,Z3696⟩,⟨Z725,Z1534,Z2647,Z3882⟩,⟨(R u51 Z937 51),(R u109 Z1880 109),Z2991,(R Z3980 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3985,(R u65 Z25 65),(R u65 Z25 65)⟩,Z960,(R u109 Z1898 109),(R Z3012 u121 121)⟩,⟨⟨Z314,Z4116,Z314,Z314⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2122 34),Z3467⟩,⟨Z528,(R Z1388 u95 95),Z2273,Z3716⟩,⟨(R Z745 u31 31),(R Z1548 u96 96),(R u51 Z2656 51),Z3895⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4015,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1010 82),(R Z1955 u110 110),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z362,Z4160,Z362,Z362⟩,Z1211,Z2181,Z3540⟩,⟨(R Z564 u79 79),(R u32 Z1413 32),(R Z2354 u45 45),Z3786⟩,⟨Z788,(R u98 Z1736 98),Z2753,(R Z3919 u79 79)⟩⟩,⟨⟨⟨Z194,Z4039,Z194,Z194⟩,Z1058,(R Z2006 u111 111),(R (R Z3229 u110 110) u128 128)⟩,⟨(R u1 Z417 1),Z1273,Z2226,Z3596⟩,⟨Z620,(R (R Z1471 u31 31) u61 61),(R Z2460 u64 64),Z3832⟩,⟨Z830,Z1779,(R u127 (R u119 Z2847 119) 127),Z3941⟩⟩,⟨⟨⟨Z244,Z4079,Z244,Z244⟩,(R u82 Z1103 82),Z2044,Z3351⟩,⟨Z469,(R u82 Z1328 82),Z2254,Z3644⟩,⟨Z692,Z1506,(R u98 (R u82 Z2577 82) 98),Z3862⟩,⟨(R u82 Z910 82),(R u98 Z1836 98),(R (R (R u57 Z2935 57) u59 59) u61 61),(R Z3963 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3994,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z971 18),(R u34 Z1910 34),Z3085⟩,⟨⟨Z318,Z4123,Z318,Z318⟩,(R Z1176 u95 95),(R u34 Z2134 34),Z3493⟩,⟨Z532,(R (R Z1392 u95 95) u123 123),(R (R (R (R u109 Z2323 109) u110 110) u111 111) u125 125),Z3726⟩,⟨(R Z750 u31 31),(R u32 Z1620 32),(R (R Z2696 u115 115) u120 120),Z3900⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4020,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1025,Z1969,Z3177⟩,⟨Z382,Z1236,(R Z2195 u59 59),Z3560⟩,⟨Z595,Z1428,(R u63 Z2399 63),Z3803⟩,⟨Z792,(R u98 Z1742 98),Z2762,Z3923⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4045,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1070,Z2016,Z3319⟩,⟨(R u1 Z424 1),(R u18 Z1290 18),Z2231,Z3615⟩,⟨(R Z640 u45 45),Z1481,(R (R (R Z2484 u110 110) u111 111) u128 128),Z3839⟩,⟨(R u18 (R u1 Z840 1) 18),Z1799,(R u56 Z2872 56),Z3945⟩⟩,⟨⟨⟨Z277,Z4088,Z277,Z277⟩,(R u82 Z1113 82),(R Z2058 u120 120),Z3399⟩,⟨Z497,Z1341,Z2258,Z3663⟩,⟨Z702,(R u32 Z1513 32),(R u51 Z2597 51),Z3873⟩,⟨Z917,(R u98 Z1840 98),(R u57 Z2968 57),(R Z3969 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4000,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z985 18),(R u34 Z1922 34),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z329,Z4139,Z329,Z329⟩,(R u32 Z1187 32),(R u98 Z2152 98),Z3500⟩,⟨Z546,(R u32 Z1399 32),(R (R (R u109 Z2327 109) u110 110) u125 125),Z3756⟩,⟨(R u32 Z780 32),(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2719,Z3906⟩⟩,⟨⟨⟨Z173,Z4026,Z173,Z173⟩,Z1038,(R Z1983 u55 55),(R (R Z3199 u61 61) u64 64)⟩,⟨Z399,(R u57 Z1245 57),Z2211,Z3575⟩,⟨Z612,(R Z1446 u96 96),Z2435,Z3813⟩,⟨(R u32 Z796 32),(R u51 Z1752 51),Z2778,Z3929⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4053,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1076,(R u56 Z2021 56),Z3327⟩,⟨(R u65 Z440 65),(R u18 Z1303 18),Z2239,Z3619⟩,⟨Z652,(R (R Z1496 u95 95) u125 125),Z2488,Z3847⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1810 34),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3952⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4103,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1120 82),(R u57 Z2067 57),Z3445⟩,⟨Z512,Z1355,Z2265,Z3684⟩,⟨(R Z721 u110 110),Z1525,(R (R (R u51 Z2616 51) u55 55) u59 59),Z3877⟩,⟨Z934,Z1868,Z2977,(R Z3974 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4007,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1000 82),(R u98 Z1938 98),Z3111⟩,⟨⟨Z336,Z4149,Z336,Z336⟩,(R u56 Z1192 56),Z2171,Z3525⟩,⟨Z558,(R u32 Z1406 32),Z2343,Z3762⟩,⟨Z784,(R u34 (R u1 Z1668 1) 34),(R (R Z2726 u55 55) u61 61),Z3913⟩⟩,⟨⟨⟨Z184,Z4033,Z184,Z184⟩,Z1046,(R u119 Z1990 119),(R (R Z3225 u125 125) u128 128)⟩,⟨Z403,(R u57 Z1254 57),(R (R Z2221 u111 111) u123 123),Z3589⟩,⟨Z616,Z1455,Z2453,Z3827⟩,⟨Z818,(R u51 Z1765 51),Z2799,Z3935⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4058,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1083 18),Z2033,Z3335⟩,⟨(R u65 Z447 65),(R u82 Z1319 82),Z2247,Z3635⟩,⟨(R u109 Z664 109),(R u32 Z1501 32),(R u34 (R u18 Z2551 18) 34),Z3858⟩,⟨(R u82 Z903 82),(R u98 Z1826 98),(R u57 Z2921 57),Z3959⟩⟩,⟨⟨⟨Z305,Z4109,Z305,Z305⟩,Z1135,(R u109 Z2097 109),Z3460⟩,⟨Z519,(R (R Z1367 u31 31) u59 59),Z2269,Z3697⟩,⟨Z729,Z1535,(R u56 (R u51 Z2652 51) 56),Z3883⟩,⟨Z938,(R u109 Z1886 109),Z3003,Z3981⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
