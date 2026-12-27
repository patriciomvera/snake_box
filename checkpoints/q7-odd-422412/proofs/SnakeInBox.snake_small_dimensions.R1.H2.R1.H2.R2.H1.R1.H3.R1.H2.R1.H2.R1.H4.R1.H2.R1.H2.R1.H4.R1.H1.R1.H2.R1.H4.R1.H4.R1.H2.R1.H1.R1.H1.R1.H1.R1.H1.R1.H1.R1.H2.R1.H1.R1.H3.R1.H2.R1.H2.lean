import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s1640158 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 1630361895557480490) (lf 141841429446674) (lf 141841429446674)) (node (lf 1450151) (lf 139104597278908) (lf 1450151) (lf 1450151)) (node (lf 102816283967642) (lf 10470162460) (lf 102816283967642) (lf 102816283967642)) (node (lf 16443416725) (lf 131953878499386) (lf 16443416725) (lf 16443416725))) (node (node (lf 7674638256168252833928) (lf 16040943847) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 130853696299178) (lf 3408159) (lf 130853696299178) (lf 130853696299178)) (node (lf 680003) (lf 102264782405656) (lf 680003) (lf 680003)) (node (lf 1558296054712647754) (lf 16241279062) (lf 1558296054712647754) (lf 1558296054712647754))) (node (node (lf 5838921751) (lf 1666395641519685682) (lf 5838921751) (lf 5838921751)) (node (lf 133603213631667) (lf 3440975) (lf 133603213631667) (lf 133603213631667)) (node (lf 6107537483) (lf 131951865233436) (lf 6107537483) (lf 6107537483)) (node (lf 14967054497) (lf 133057014022256) (lf 14967054497) (lf 14967054497))) (node (node (lf 1318945) (lf 2039929) (lf 1318945) (lf 1318945)) (node (lf 66524279136281) (lf 3457383) (lf 66524279136281) (lf 66524279136281)) (node (lf 16174948553) (lf 16107552880) (lf 16174948553) (lf 16174948553)) (lf 1612345848116297766))) (node (node (node (lf 13356032135) (lf 1071986469458690218) (lf 13356032135) (lf 13356032135)) (node (lf 1450121) (lf 1024121) (lf 1450121) (lf 1450121)) (node (lf 106115557187741) (lf 12886081600) (lf 106115557187741) (lf 106115557187741)) (node (lf 1540279456911376406) (lf 12885606464) (lf 1540279456911376406) (lf 1540279456911376406))) (node (node (lf 10403111059) (lf 7584194641) (lf 10403111059) (lf 10403111059)) (node (lf 11879702673) (lf 3309867) (lf 11879702673) (lf 11879702673)) (node (lf 1745101) (lf 128653061865496) (lf 1745101) (lf 1745101)) (node (lf 1810525) (lf 16241279066) (lf 1810525) (lf 1810525))) (node (node (lf 7969822190145161560200) (lf 134156727894226) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1396146674501828630) (lf 3473751) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 14027432139) (lf 1425443) (lf 14027432139) (lf 14027432139)) (node (lf 122060556402896) (lf 138554706460786) (lf 122060556402896) (lf 122060556402896))) (node (node (lf 10805813401) (lf 136905641238745) (lf 10805813401) (lf 10805813401)) (node (lf 16711622839) (lf 3457387) (lf 16711622839) (lf 16711622839)) (node (lf 1728595) (lf 102266795671606) (lf 1728595) (lf 1728595)) (lf 1071984270166769830))) (node (node (node (lf 11476770955) (lf 132507057873101) (lf 11476770955) (lf 11476770955)) (node (lf 1400875) (lf 991297) (lf 1400875) (lf 1400875)) (node (lf 138551150198940) (lf 15704653930) (lf 138551150198940) (lf 138551150198940)) (node (lf 16711885013) (lf 128655746220096) (lf 16711885013) (lf 16711885013))) (node (node (lf 14161240211) (lf 132506789224625) (lf 14161240211) (lf 14161240211)) (node (lf 132503030849681) (lf 3506487) (lf 132503030849681) (lf 132503030849681)) (node (lf 6912925767) (lf 138548666662936) (lf 6912925767) (lf 6912925767)) (node (lf 16980353229) (lf 16241279077) (lf 16980353229) (lf 16980353229))) (node (node (lf 50031738724379) (lf 2007157) (lf 50031738724379) (lf 50031738724379)) (node (lf 101717107957911) (lf 3440987) (lf 101717107957911) (lf 101717107957911)) (node (lf 15906611405) (lf 12215238710) (lf 15906611405) (lf 15906611405)) (lf 120960776274080)) (node (node (lf 10805780625) (lf 136904768684216) (lf 10805780625) (lf 10805780625)) (node (lf 136902151184537) (lf 3424627) (lf 136902151184537) (lf 136902151184537)) (node (lf 14228807826) (lf 131953610063926) (lf 14228807826) (lf 14228807826)) (lf 16712016103))) (node (node (node (lf 112160656171146) (lf 138554371817676) (lf 112160656171146) (lf 112160656171146)) (node (lf 128655344099466) (lf 3449251) (lf 128655344099466) (lf 128655344099466)) (node (lf 106115490054320) (lf 16912613500) (lf 106115490054320) (lf 106115490054320)) (node (lf 14564270233) (lf 138551351017536) (lf 14564270233) (lf 14564270233))) (node (node (lf 1237015) (lf 1085498367650955440) (lf 1237015) (lf 1237015)) (node (lf 132504104607889) (lf 3522875) (lf 132504104607889) (lf 132504104607889)) (node (lf 15638077641) (lf 105563585773596) (lf 15638077641) (lf 15638077641)) (node (lf 14967087321) (lf 138553901154406) (lf 14967087321) (lf 14967087321))) (node (node (lf 8117414157133615939732) (lf 139104933028053) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 101167352037526) (lf 3318163) (lf 101167352037526) (lf 101167352037526)) (node (lf 1712209) (lf 1425498) (lf 1712209) (lf 1712209)) (lf 15705358563)) (node (node (lf 1368103) (lf 139104664527069) (lf 1368103) (lf 1368103)) (node (lf 1414163272303001626) (lf 3187075) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 14832836821) (lf 105565599039546) (lf 14832836821) (lf 14832836821)) (lf 16712016073)))) (node (node (node (node (lf 1138823) (lf 130307900334251) (lf 1138823) (lf 1138823)) (node (lf 1515687) (lf 139104060407996) (lf 1515687) (lf 1515687)) (node (lf 1548349) (lf 1425552) (lf 1548349) (lf 1548349)) (node (lf 9003002018649834406036) (lf 133053390143546) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 3422773267) (lf 16040943791) (lf 3422773267) (lf 3422773267)) (node (lf 130853696299174) (lf 3440927) (lf 130853696299174) (lf 130853696299174)) (node (lf 11953940565911115726914) (lf 105563317338136) (lf 11953940565911115726914) (lf 11953940565911115726914)) (node (lf 1558296054712647706) (lf 16643981398) (lf 1558296054712647706) (lf 1558296054712647706))) (node (node (lf 83573018345606) (lf 1666395090623021106) (lf 83573018345606) (lf 83573018345606)) (node (lf 133603213598867) (lf 3457359) (lf 133603213598867) (lf 133603213598867)) (node (lf 7181393995) (lf 133051376877596) (lf 7181393995) (lf 7181393995)) (node (lf 14832836817) (lf 136355548954736) (lf 14832836817) (lf 14832836817))) (node (node (lf 2214830105) (lf 8121131113) (lf 2214830105) (lf 2214830105)) (node (lf 12953526455) (lf 3506535) (lf 12953526455) (lf 12953526455)) (node (lf 14027399313) (lf 16241770610) (lf 14027399313) (lf 14027399313)) (lf 1071984270166999238))) (node (node (node (lf 110511187435657) (lf 1071985919098699946) (lf 110511187435657) (lf 110511187435657)) (node (lf 1908913) (lf 1024113) (lf 1908913) (lf 1908913)) (node (lf 139101174472891) (lf 1179734) (lf 139101174472891) (lf 139101174472891)) (node (lf 1540278906820018198) (lf 12885639232) (lf 1540278906820018198) (lf 1540278906820018198))) (node (node (lf 12013723795) (lf 132507192107217) (lf 12013723795) (lf 12013723795)) (node (lf 16174686383) (lf 3359031) (lf 16174686383) (lf 16174686383)) (node (lf 14228750536) (lf 131951596797976) (lf 14228750536) (lf 14228750536)) (node (lf 68725718605853) (lf 16643981402) (lf 68725718605853) (lf 68725718605853))) (node (node (lf 1269787) (lf 134156727894194) (lf 1269787) (lf 1269787)) (node (lf 1396146674501730326) (lf 3490135) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 15906480331) (lf 12885426211) (lf 15906480331) (lf 15906480331)) (node (lf 122060556402848) (lf 138555109113976) (lf 122060556402848) (lf 122060556402848))) (node (node (lf 10805813393) (lf 136905574121688) (lf 10805813393) (lf 10805813393)) (node (lf 136901614297241) (lf 3539307) (lf 136901614297241) (lf 136901614297241)) (node (lf 50033618231379) (lf 105565330604086) (lf 50033618231379) (lf 50033618231379)) (lf 1908841))) (node (node (node (lf 13624500363) (lf 139104127639757) (lf 13624500363) (lf 13624500363)) (node (lf 1342104577746755618) (lf 925761) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 1581121) (lf 16107307120) (lf 1581121) (lf 1581121)) (node (lf 14564368537) (lf 131954281152576) (lf 14564368537) (lf 14564368537))) (node (node (lf 14161436819) (lf 1085498367919587536) (lf 14161436819) (lf 14161436819)) (node (lf 12953460881) (lf 3522871) (lf 12953460881) (lf 12953460881)) (node (lf 13423403142) (lf 11678220316) (lf 13423403142) (lf 13423403142)) (node (lf 14832738461) (lf 131956831289446) (lf 14832738461) (lf 14832738461))) (node (node (lf 6107389979) (lf 139104933028083) (lf 6107389979) (lf 6107389979)) (node (lf 100617327796375) (lf 3473755) (lf 100617327796375) (lf 100617327796375)) (node (lf 15906480269) (lf 12483674170) (lf 15906480269) (lf 15906480269)) (lf 1859683)) (node (node (lf 12953329817) (lf 1121530463204868280) (lf 12953329817) (lf 12953329817)) (node (lf 16711622809) (lf 3506547) (lf 16711622809) (lf 16711622809)) (node (lf 14564368595) (lf 133053121708086) (lf 14564368595) (lf 14564368595)) (lf 136905372803273))) (node (node (node (lf 936845489248239752) (lf 16175194347) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 7315234859) (lf 3482023) (lf 7315234859) (lf 7315234859)) (node (lf 106115490054304) (lf 85772107743256) (lf 106115490054304) (lf 106115490054304)) (node (lf 16711884953) (lf 16107044931) (lf 16711884953) (lf 16711884953))) (node (node (lf 3691192343) (lf 1085497268139327664) (lf 3691192343) (lf 3691192343)) (node (lf 1466419) (lf 3375425) (lf 1466419) (lf 1466419)) (node (lf 15638143177) (lf 10469687324) (lf 15638143177) (lf 15638143177)) (node (lf 14967087313) (lf 131957099724906) (lf 14967087313) (lf 14967087313))) (node (node (lf 8117414155484147122316) (lf 136355885498580) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 100617260679318) (lf 3514795) (lf 100617260679318) (lf 100617260679318)) (node (lf 16174948557) (lf 1425509) (lf 16174948557) (lf 16174948557)) (lf 16242229475)) (node (node (lf 12282355879) (lf 139104664527037) (lf 12282355879) (lf 12282355879)) (node (lf 1414163272302936090) (lf 3416479) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 16443449557) (lf 12482953274) (lf 16443449557) (lf 16443449557)) (lf 1925227)))) (node (node (node (node (lf 1204363) (lf 131407411962027) (lf 1204363) (lf 1204363)) (node (lf 1908903) (lf 1958111) (lf 1908903) (lf 1908903)) (node (lf 35738222026781) (lf 12214992950) (lf 35738222026781) (lf 35738222026781)) (node (lf 1540279456911474758) (lf 136351925076026) (lf 1540279456911474758) (lf 1540279456911474758))) (node (node (lf 10134659219) (lf 16040911023) (lf 10134659219) (lf 10134659219)) (node (lf 1450033) (lf 3490079) (lf 1450033) (lf 1450033)) (node (lf 1679561) (lf 10201251864) (lf 1679561) (lf 1679561)) (node (lf 1558296054712582170) (lf 16912449622) (lf 1558296054712582170) (lf 1558296054712582170))) (node (node (lf 7969822190145161576596) (lf 134706483716275) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 102266796662930) (lf 3408215) (lf 102266796662930) (lf 102266796662930)) (node (lf 13691871370) (lf 136349911810076) (lf 13691871370) (lf 13691871370)) (node (lf 14832836769) (lf 138554572243056) (lf 14832836769) (lf 14832836769))) (node (node (lf 4362346525) (lf 66528305946681) (lf 4362346525) (lf 4362346525)) (node (lf 136902151184567) (lf 3391851) (lf 136902151184567) (lf 136902151184567)) (node (lf 16174948497) (lf 16644423800) (lf 16174948497) (lf 16174948497)) (lf 1071984270166999206))) (node (node (node (lf 13490069641) (lf 1941613) (lf 13490069641) (lf 13490069641)) (node (lf 1515657) (lf 1024065) (lf 1515657) (lf 1515657)) (node (lf 139100906021021) (lf 1179738) (lf 139100906021021) (lf 139100906021021)) (node (lf 1777753) (lf 12885729344) (lf 1777753) (lf 1777753))) (node (node (lf 14161207443) (lf 132507192074449) (lf 14161207443) (lf 14161207443)) (node (lf 106114751783057) (lf 3408183) (lf 106114751783057) (lf 106114751783057)) (node (lf 1630279) (lf 133051108442136) (lf 1630279) (lf 1630279)) (node (lf 16980353237) (lf 16912449626) (lf 16980353237) (lf 16980353237))) (node (node (lf 3959660571) (lf 134156727763122) (lf 3959660571) (lf 3959660571)) (node (lf 1396146124410372118) (lf 3539287) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 14832771277) (lf 16107044899) (lf 14832771277) (lf 14832771277)) (lf 122060556337312)) (node (node (lf 12953329821) (lf 136905574121656) (lf 12953329821) (lf 12953329821)) (node (lf 12953526425) (lf 3482023) (lf 12953526425) (lf 12953526425)) (node (lf 63228026216531) (lf 12214517814) (lf 63228026216531) (lf 63228026216531)) (lf 136905372803303))) (node (node (node (lf 112710479126669) (lf 139104396091597) (lf 112710479126669) (lf 112710479126669)) (node (lf 129205167055019) (lf 3162371) (lf 129205167055019) (lf 129205167055019)) (node (lf 11806208974138999439392) (lf 16241524850) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 136903762026649) (lf 133053792796736) (lf 136903762026649) (lf 136903762026649))) (node (node (lf 117108525703317) (lf 1085498367919587504) (lf 117108525703317) (lf 117108525703317)) (node (lf 16174817457) (lf 3391803) (lf 16174817457) (lf 16174817457)) (node (lf 1646665) (lf 100066027552796) (lf 1646665) (lf 1646665)) (node (lf 16980353181) (lf 133056342933606) (lf 16980353181) (lf 16980353181))) (node (node (lf 1286173) (lf 136905641320661) (lf 1286173) (lf 1286173)) (node (lf 101167352135846) (lf 3490139) (lf 101167352135846) (lf 101167352135846)) (node (lf 614471) (lf 12886327360) (lf 614471) (lf 614471)) (lf 63229100089443)) (node (node (lf 12953329809) (lf 8389566573) (lf 12953329809) (lf 12953329809)) (node (lf 32439015923739) (lf 3539315) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832804051) (lf 136351656640566) (lf 14832804051) (lf 14832804051)) (lf 16712081641))) (node (node (node (lf 936845490254913676) (lf 16175194343) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 96768768688294) (lf 3514795) (lf 96768768688294) (lf 96768768688294)) (node (lf 106115489988768) (lf 11678187544) (lf 106115489988768) (lf 106115489988768)) (node (lf 136903761928345) (lf 737366) (lf 136903761928345) (lf 136903761928345))) (node (node (lf 5838675991) (lf 1990771) (lf 5838675991) (lf 5838675991)) (node (lf 63225878470707) (lf 3547567) (lf 63225878470707) (lf 63225878470707)) (node (lf 15638012041) (lf 10469720092) (lf 15638012041) (lf 15638012041)) (node (lf 14967087265) (lf 136355146301546) (lf 14967087265) (lf 14967087265))) (node (node (lf 221207) (lf 138554908754132) (lf 221207) (lf 221207)) (node (lf 1515577) (lf 3408231) (lf 1515577) (lf 1515577)) (node (lf 14027432081) (lf 15436464230) (lf 14027432081) (lf 14027432081)) (lf 16242262243)) (node (node (lf 15503581351) (lf 139104664395965) (lf 15503581351) (lf 15503581351)) (node (lf 103916399648939) (lf 3383707) (lf 103916399648939) (lf 103916399648939)) (node (lf 16443482325) (lf 12482986042) (lf 16443482325) (lf 16443482325)) (lf 1630362445917470794)))) (node (node (node (node (lf 11208417415) (lf 1071986469458690250) (lf 11208417415) (lf 11208417415)) (node (lf 1515697) (lf 1949918) (lf 1515697) (lf 1515697)) (node (lf 68723570860061) (lf 12483428410) (lf 68723570860061) (lf 68723570860061)) (node (lf 1540279456911474710) (lf 138550948364346) (lf 1540279456911474710) (lf 1540279456911474710))) (node (node (lf 12013707411) (lf 1080995317913796782) (lf 12013707411) (lf 12013707411)) (node (lf 12953460911) (lf 3522847) (lf 12953460911) (lf 12953460911)) (node (lf 1745097) (lf 10201284632) (lf 1745097) (lf 1745097)) (node (lf 1558295504352788506) (lf 16107044954) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 7969822190145161576584) (lf 134706483585203) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 133053390676114) (lf 3424599) (lf 133053390676114) (lf 133053390676114)) (node (lf 1679437) (lf 138548935098396) (lf 1679437) (lf 1679437)) (node (lf 14564335777) (lf 136355683172466) (lf 14564335777) (lf 14564335777))) (node (node (lf 4362346521) (lf 8121032793) (lf 4362346521) (lf 4362346521)) (node (lf 12416639129) (lf 3441003) (lf 12416639129) (lf 12416639129)) (node (lf 1080978823225868432) (lf 16912859260) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 1044962122311188646))) (node (node (node (lf 13490135177) (lf 139104396091627) (lf 13490135177) (lf 13490135177)) (node (lf 1908921) (lf 991345) (lf 1908921) (lf 1908921)) (node (lf 139101174472861) (lf 15436218470) (lf 139101174472861) (lf 139101174472861)) (node (lf 66526426882073) (lf 126456722931776) (lf 66526426882073) (lf 66526426882073))) (node (node (lf 12013756563) (lf 132507057856689) (lf 12013756563) (lf 12013756563)) (node (lf 132504104607919) (lf 3424567) (lf 132504104607919) (lf 132504104607919)) (node (lf 5839069255) (lf 136349643374616) (lf 5839069255) (lf 5839069255)) (node (lf 14832803997) (lf 16107044965) (lf 14832803997) (lf 14832803997))) (node (node (lf 6107144219) (lf 133605831098546) (lf 6107144219) (lf 6107144219)) (node (lf 101717107957927) (lf 3391835) (lf 101717107957927) (lf 101717107957927)) (node (lf 15906513101) (lf 16241279011) (lf 15906513101) (lf 15906513101)) (lf 122060287901856)) (node (node (lf 106113677861009) (lf 136905573990584) (lf 106113677861009) (lf 106113677861009)) (node (lf 16711688377) (lf 3391859) (lf 16711688377) (lf 16711688377)) (node (lf 50033618214931) (lf 12214550582) (lf 50033618214931) (lf 50033618214931)) (lf 16175145191))) (node (node (node (lf 112159850864778) (lf 131957302051020) (lf 112159850864778) (lf 112159850864778)) (node (lf 128654538793098) (lf 3293443) (lf 128654538793098) (lf 128654538793098)) (node (lf 106115557171361) (lf 16644178040) (lf 106115557171361) (lf 106115557171361)) (node (lf 16711885001) (lf 136352327729216) (lf 16711885001) (lf 16711885001))) (node (node (lf 116558702747794) (lf 1085498367919390896) (lf 116558702747794) (lf 116558702747794)) (node (lf 16174686353) (lf 3506491) (lf 16174686353) (lf 16174686353)) (node (lf 14564270279) (lf 102265050841116) (lf 14564270279) (lf 14564270279)) (node (lf 1135028616360984732) (lf 136354877866086) (lf 1135028616360984732) (lf 1135028616360984732))) (node (node (lf 121508719730837) (lf 139104664576213) (lf 121508719730837) (lf 121508719730837)) (node (lf 101167352135830) (lf 3539291) (lf 101167352135830) (lf 101167352135830)) (node (lf 183623811153990) (lf 1425494) (lf 183623811153990) (lf 183623811153990)) (lf 133606435250403)) (node (node (lf 352291) (lf 8389501021) (lf 352291) (lf 352291)) (node (lf 1414163272303001642) (lf 3449251) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 16443416787) (lf 138550679928886) (lf 16443416787) (lf 16443416787)) (lf 16175145161))) (node (node (node (lf 936845490254913672) (lf 16175194287) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 1071953480082866342) (lf 3547567) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 106115221553312) (lf 100065759117336) (lf 106115221553312) (lf 106115221553312)) (node (lf 1117012018828214424) (lf 16107044950) (lf 1117012018828214424) (lf 1117012018828214424))) (node (node (lf 47832447000599) (lf 1666395641519816786) (lf 47832447000599) (lf 47832447000599)) (node (lf 102816619585683) (lf 3178821) (lf 102816619585683) (lf 102816619585683)) (node (lf 1663051) (lf 126454307012636) (lf 1663051) (lf 1663051)) (node (lf 14967054545) (lf 138554169589866) (lf 14967054545) (lf 14967054545))) (node (node (lf 157232310468630) (lf 138555110105300) (lf 157232310468630) (lf 157232310468630)) (node (lf 35737953558553) (lf 3424615) (lf 35737953558553) (lf 35737953558553)) (node (lf 132505178579089) (lf 15704899690) (lf 132505178579089) (lf 132505178579089)) (lf 1612345848116297798)) (node (node (lf 15503646887) (lf 139104597410012) (lf 15503646887) (lf 15503646887)) (node (lf 103366643826842) (lf 10201727000) (lf 103366643826842) (lf 103366643826842)) (node (lf 14832803989) (lf 126456320278586) (lf 14832803989) (lf 14832803989)) (lf 1630362445917274154)))))
set_option maxRecDepth 65536 in
private def p1640158 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb821e6c05300bd 0x20c06b429b8536 0xa9a1e7c0db05c3 0x83c11942a7853e) (w 0xe64084838687a3 0x43c086837887a7 0x7cc135437987a6 0xb0e17682c287a7)) (q (w 0xada14cc299055d 0xbec15a42af853a 0xabe15782d4856b 0x4aa1eac1110235) (w 0xaaa1ebc1b1035a 0xac2155c2bb05fa 0xbdc16342bb853a 0x62417ec2a3058f))) (q (q (w 0xf6e14c82a287b3 0xa921eec2c70581 0x94c137429d853a 0xf7e0428270854b) (w 0x3e4156c2b50559 0x94c12543e1819a 0xf9617d82ce87c7 0xa241cb43e7858a)) (q (w 0xa4c1cb43e9851a 0xa6c16443eb851e 0xfb604582708537 0x940bf8057006d) (w 0x5fe042823880af 0xfbe03d80a70145 0x8621f8c2f705e1 0xfce11c8235029e)))) (q (q (q (w 0xbba14ac2f90529 0xbec16e42f985f6 0xab406642dd85de 0x44408c40cd81ee) (w 0xa7c15c40f7816a 0xae6107827e853f 0xba2155c2ab0191 0x2f407c42e985da)) (q (w 0xb9617d82e485db 0x7f417882f705cd 0x42c14042ef847e 0xb7e17b82de85e3) (w 0xbde119808b046d 0x9aa1fac1970255 0x23c13743f784ba 0xa5415f43f984d6))) (q (q (w 0x762091c1230002 0x6da14ac2250446 0x46a084c10b0212 0xfee08e82bf810e) (w 0x92a1fec1610255 0x30406d43ff83a6 0x73c0a681ca81b7 0x10060bd827e829b)) (q (w 0x100e0ad822b0256 0x4aa202c29f01f1 0x5f4124400d801a 0x102601e805e880f) (w 0xa82205c0c1049d 0x5740e642fb85f6 0x75c124440d80ea 0x8660a88218881f))))) (q (q (q (q (w 0x3d610080f50485 0x48a167c2fb059d 0x4aa091c16f02d6 0xfd20b5c1990326) (w 0x56c1fe416f8322 0x50c02781a48327 0xbee04382708333 0x17a10cc2190465)) (q (w 0xb6c17943f5809a 0xb2a1fec2d5047e 0xf6c06442bb8576 0xd9a208c05f07b7) (w 0xa3c1448361041e 0xf661ec805e8827 0x5bc1fc44158082 0x4a420cc255082f))) (q (q (w 0x10760b283028837 0x10641b2441f83a2 0xcca209c1290826 0xb6c1654419821a) (w 0x10860d583328597 0xaca211c071039d 0x23c08f42b3857a 0xaf6039811a811f)) (q (w 0x9c2212c0b50231 0xa2c1b0442781d2 0x4ac108821306ce 0x5dc1fc44138826) (w 0x10ae020805e8853 0x10a6095816f0851 0x9c2216c2c7030d 0x10be0f881e50106)))) (q (q (q (w 0x78c0f280090265 0x4ce02980fa8013 0x22218c1ed04d5 0x94c13f443383de) (w 0xa2c1b383d7086b 0x10e62098361086f 0x92221dc15d0605 0xa3c1b2425f84be)) (q (w 0x10e621c8361087b 0x56c21fc1f50465 0x13c20c83528883 0x57c181441980a6) (w 0x86c095841305ee 0xb6c16a415f8872 0xb6e20d815e85ab 0x51221cc0410191))) (q (q (w 0x4e10482070026 0x95c0a2c1ad04fd 0x111614483670887 0xb6c209815f06ca) (w 0xb6e081811882bf 0x55a209c3d704fd 0x7c400444478262 0x112e0f682328893)) (q (w 0xd54226c0750605 0x10de21b843c889f 0x394137443d86c2 0x114e013803688a3) (w 0x100a049c0770125 0x48409141c38386 0xb6414b80008243 0x48e0b081c28003)))))) (q (q (q (q (q (w 0x62a0e1c29b03bd 0x5c202ec1a700ba 0x50c22342978066 0xd9c14483648537) (w 0x92416cc25704aa 0xd82201c15f03b2 0x8ae222828f0456 0x724115842906c9)) (q (w 0x4ac201817502e6 0x57c0ec82488457 0x8ae11582868807 0x14c214c143034d) (w 0xa5e14b824a888b 0x8ac094815f03b2 0xb41e744038806 0xc404b8100879f))) (q (q (w 0x10341814447800a 0xd9c1aa81b108ab 0x8ac1b282890522 0x664167840888af) (w 0x184039831d009e 0x6cc19981a9029a 0x66605a823a829b 0x56c0a8814d04d2)) (q (w 0x57c1af835708aa 0xa341b083550456 0x115c12983670516 0x10f20a6c3590806) (w 0x10aa0a7c14f02b6 0x85417b422b809e 0x101a21ec3610807 0x5dc127440782ea)))) (q (q (q (w 0xabc07c41778496 0x42c20c8353034e 0xd9c1aa82810206 0xd92157c2890522) (w 0x9240b482af082e 0x101c0bb80bb05b2 0xd640a181d90256 0xc0a0bbc15f06be)) (q (w 0x8dc1aa82af8172 0x10dc1b38361051a 0x534142815107ae 0x97a203c177029e) (w 0x4a4130828f087a 0x986157823884bf 0xd5422681d104d2 0xd9c145828d06c2))) (q (q (w 0x92412f836504a6 0x5340af828503b2 0x5362038177029e 0x14c0c583e7034d) (w 0x111c1a883530082 0x5a40b88033079e 0x4c40bb8129029a 0xd741ab83590286)) (q (w 0xa1a0a6c15f06be 0x5120bbc361043a 0x9542184145842e 0xabe03581d084bf) (w 0x6cc0ae806b0399 0x624097812086a3 0x7c413643cf830e 0x10221f3c253022e))))) (q (q (q (q (w 0xc741998407809e 0x105e030807300da 0x3e40fe80bb07fd 0x102415082b505ca) (w 0x43c1a9833300c6 0x8621a9c1030216 0x63c216421983da 0x37416d43ff8546)) (q (w 0xd8412f836485b7 0x6b41b3828b0512 0x64412f442d82f2 0xa241b0836504bf) (w 0x1cc20f443d8516 0x10641a9831d02d6 0x8341af83570286 0xd9414883550826))) (q (q (w 0xa040af814504be 0x10f41b382d9085a 0x97e1ac814d0256 0xa2410e821906c9) (w 0xf5c21b836706c2 0x53c0a6815f02a2 0xa3c0bb421984be 0x94c1f3828085b3)) (q (w 0xa2c149836706aa 0x5340e682d906ca 0x5dc12f814f0432 0x7bc1194177829a) (w 0xa3c1b38361042a 0x97c0a7814d0512 0x74216cc177050a 0xd4c18e819b00e6)))) (q (q (q (w 0xd5412982810832 0x10dc1498367041a 0x86412f814f0516 0xd7c1ac814306ae) (w 0xd4e16c836502be 0x66c18e803d079d 0xb1c20b81d1031a 0xbac1738355054e)) (q (w 0x74c1b381fd051a 0x8cc004820d042a 0xd941a9836103da 0xd5c1ac814305b2) (w 0xd241ad8177050a 0x51c0a6815f06be 0x51e10c825f029e 0x53e11f83f10581))) (q (q (w 0xb8a0afc16d06ad 0x4c40ef81a105aa 0xb3c0d141778286 0x1cc18e804f0812) (w 0x2f4208421980c2 0xb0601e83fe84bf 0x61a16cc2f9047d 0xba416442eb807a)) (q (w 0x4c40ea818503fa 0x7321a4c16d0286 0x9641fc4353889a 0xf3e072827086b7) (w 0x6ae02781ab0345 0x9fa0d0c3fd0341 0x5e420043e784b6 0x2e408f417987ce))))))) (q (q (q (q (q (q (w 0xf4610d83d08173 0x68c090c1410241 0x4c40c24141834a 0x11c02b804887cf) (w 0x30406a40578236 0x124012803687fb 0x39408c4025808e 0x1260f9812a806f)) (q (w 0x4de0f181370011 0x6760ce81950255 0xfda1ffc0f1023d 0x7cc1fb440182fa) (w 0x84411943f7824e 0x7d417d82348823 0xf4220bc20f0436 0x5b41f344198326))) (q (q (w 0x10460c9841087cf 0x8e2216c03b00bd 0xa5c1244437810e 0x10f612c812a852f) (w 0xbca08dc0e50235 0x3cc13844478596 0x5b40c3445583e2 0x11660b6818488af)) (q (w 0x86222dc44d039d 0xd241af421982da 0x6340b7821106ae 0xa241b2828b06c2) (w 0xa4c227445d841a 0x7340cb83d688bf 0x22c08f4461839e 0x119622f81ca88c7)))) (q (q (q (w 0x75413a82770341 0xd5c1b1816d0692 0xd940c68197028e 0xd7c22d81430512) (w 0xd5410e821b06ba 0x9d6145828d06c2 0x75412882d90589 0xd741af827f07ce)) (q (w 0xd8410e821b042a 0x5b422683550526 0x7140a3835706c6 0xd9c230819702de) (w 0xd520e2c18d04ea 0x9de1b2829106a6 0x5b40bb82630341 0x662131c14303aa))) (q (q (w 0x98c1b1829704f2 0x6b41eb813b06ae 0xd7c0ec82770352 0xd8410e821b06ba) (w 0xd94148828f06aa 0xa1c13a8367038a 0x117c0e7419986b2 0x57c0d041c58332)) (q (w 0x944129836303aa 0xd741af826b0286 0xd8410e821b03e6 0x7241eb81a9038a) (w 0xa1c13a83670332 0xa44227415f86b2 0x73c0af81a186ca 0x10741b0415f8332))))) (q (q (q (q (w 0x5ba0e2c28b0333 0xd8414783650876 0x48e0e283670246 0x48c20e846506c1) (w 0x9c20e7c28702be 0xf5c09c826381de 0xd841498355039e 0x48c0e28367083a)) (q (w 0x662091c28702be 0x57c0918365051e 0x1b410c83328247 0x8cc134827e8273) (w 0x2f4202415f842a 0x2cc181419985ea 0xa4c1aa80ef023e 0x77409b835c838b))) (q (q (w 0x7d4119841108ba 0xd840c8816f037e 0x65c0a38363038a 0x73e09182850382) (w 0xd840e7815f06cd 0x7040dc816f038a 0x7160918285037e 0x51c0bc822f011d)) (q (w 0x2d411c413b8276 0xd9c1aa83610276 0xd941448291051e 0x6e40e081bf038a) (w 0x4ee1ac8123050a 0xd5422f80ef08c5 0xd5409d82630526 0x108409c41798526)))) (q (q (q (w 0x5341b1841f00da 0xd8409d81ed03e6 0xd5c146835502f2 0x5f412e413986b2) (w 0x4e40a680ef04de 0xd5413181ed03e6 0xd8409d8367051a 0xb5402e413982f2)) (q (w 0x7540ef82e30596 0x105c0b6835f0286 0xd740a6813106c6 0xd5c0f581ed03e6) (w 0x5e41b0813906b2 0x64c21b405d8276 0x536135827104b2 0x5e41b0813900ba))) (q (q (w 0x17609d8123050a 0x23e0e88231011d 0xf5a09cc05d0341 0x4ec09c808f03ee) (w 0xa441aa828906ce 0x1741b2828f06c2 0xd8409d841e811f 0x113402e8365051e)) (q (w 0x1741b2829106aa 0x4e40dd82608273 0xa3c1aa8361011e 0xa1402e83650522) (w 0x5ec12e405d8246 0x4aa091c26d011f 0x5ba09cc1b3035e 0x47a09dc1910822)))))) (q (q (q (q (q (w 0x3fa0bcc0b301da 0x1f404f40ff8186 0xb9c16f81e082fb 0x6be200826a8343) (w 0x6820d9c2dd047d 0x31412741a180f2 0x73e10f80a0838b 0x7861cf80af0141)) (q (w 0xa5a10cc0bd0481 0x52c105422f84a6 0x1040c3414b8412 0x82e043826c8413) (w 0xaa2127c2930789 0xe52000c0930002 0x282049c315015a 0x87c04f42618446))) (q (q (w 0x9d610f80a2813f 0x9de1c781310711 0x5c2018c0310499 0x20c051417182ea) (w 0x92a154c08702eb 0x64c11c42d5852a 0xb76107823485b3 0x7a216fc14302ad)) (q (w 0x8740ec42218442 0x3bc08f42e38436 0xc601880fe85cf 0x3fe0ae81630255) (w 0xf7a17ac08504d9 0x5ee17a825d02f6 0x9760c283dd02ad 0x3bc17ac10b0231)))) (q (q (q (w 0xd4e0c981c88667 0xd4e1a9828505b1 0x9b20afc15f02dd 0x6cc0ef435981de) (w 0x77e0f881e48367 0xc820f2c0e501a9 0x47a1aec385031e 0xcc063435f81c6)) (q (w 0x4a40b34247848e 0x8941434361824e 0x35401580c686cb 0xb5414340c781b2) (w 0x88e111828685ab 0x90a00bc153002d 0x90e0b68457088e 0x22c1b3c0850145))) (q (q (w 0xf7e0fa83f287bb 0xaf2200c0630859 0x1f40ec42bd81e2 0x104610e844a880b) (w 0x5f2037c06f02f1 0x86c16e4179844a 0xb76031840682fb 0x209dc21b0275)) (q (w 0x30c018400180ee 0x1de0b784508063 0xee2061c21f050d 0x7b413644078262) (w 0x10760a18200882f 0x8ea0a9c1530031 0x29c08c423b838e 0xd940ec441f81de))))) (q (q (q (q (w 0x98604a826086cb 0x115a014c0290201 0x66c0214421831e 0x5de0b68176885b) (w 0xf3a07ec0fd0231 0x22402b443b8246 0x15e039811f0396 0x1ce0768073023d)) (q (w 0xcf2044c0bd0191 0x94c13640c9809a 0x32602980c88897 0x9b4138827b0475) (w 0x109405a81f505ce 0xec192423b81de 0x13c19b403b8082 0xc7c01e836c84db))) (q (q (w 0x2f41e344258076 0x113e02080ca889b 0x98a228c04d0801 0x5b410c445b83e2) (w 0xa4c14883c28433 0xa54102809688bb 0xdb4212825e812f 0x97e0198248840b)) (q (w 0x77a22fc19b04dd 0xa341c441df80fa 0x11960fa827088c7 0x1b41cf80af0239) (w 0x87c145839e88cf 0x2b40394469850e 0x11ae1e684250616 0x3ec048828b03c1)))) (q (q (q (w 0x14c23582a1056a 0x119a0f0c469050a 0x40c083833b0516 0xc2a083c39d03c2) (w 0x41c23141e1815a 0x1b4173410786f6 0x24403c80cc88cf 0xe8a066c0a10146)) (q (w 0xffe1ff84698512 0x18c19d846708d1 0x18405383ff064a 0x5f2083c463020e) (w 0x2a4185417d83de 0x3cc1b3844a8153 0x118e149839e87ff 0xe22234c18d03a1))) (q (q (w 0xffc1d1446b88c6 0xe941c4821f0522 0xe240548463020e 0xe761e6839c87ff) (w 0xae4236c4050145 0xe7c12983e3043e 0x2a414882930746 0x11be08383a5036a)) (q (w 0xd9e10f836705b1 0xe22238c2910745 0x1e404f446f88de 0x3ec065839f0122) (w 0xa8c15a82990526 0x13420080df0542 0x2a4237833b020a 0xdec1ff8325084a)))))))) (q (q (q (q (q (q (q (w 0xe7a054c38906da 0xffe1c482930156 0x66c07981f504e5 0xa4414983a3073e) (w 0xe7c12c836688df 0x11bc14882930746 0x41c1d2838907fe 0x11be0b281d086cf)) (q (w 0x2ec05e80a90741 0x452239c36d06f6 0x37c21280a50556 0x332052c36d064a) (w 0x294149839f043e 0x5a052c36d084a 0x9c02c805b00d6 0x91c0e28005005e))) (q (q (w 0x2a41408283048a 0x41419d8103074a 0x11cc1b38389014a 0xe7200bc37b020e) (w 0xe8404482b1053a 0xc9421280df002e 0xe241b6837b06ce 0xbe0f982d8802f)) (q (w 0xe7c1eb81ad043e 0xffc14882930746 0x41c1d280170712 0xe7c0cd846e802f) (w 0x6d414882930746 0x194192830b0676 0xe9400b806100ce 0xb5200bc389020e)))) (q (q (q (w 0xa14236405984a6 0x296129828080b7 0xaa2054c1e1002d 0xa3c1cf40cd843e) (w 0x32c03c827501bf 0x13420082a30532 0x43c19d842506f6 0xe94039832501c2)) (q (w 0xe8c00b80a9020e 0x33406f40cb86da 0x2a406583a30232 0x1d418540a9802e) (w 0xa5412f40cb823a 0x94c02c8287018a 0xdb41bd82ed0742 0x41c1d281030152))) (q (q (w 0xadc14e845080b3 0xcec026836d00b2 0x29c039832508ce 0x16600b837b0152) (w 0xa841d082b505d9 0x1640e08451054a 0x1cc17380ef064a 0xcec026836d0206)) (q (w 0xe9405480a708ce 0x1661bd8017020e 0x18406e82050741 0x47408c80a5057a) (w 0x119c19d804d00b2 0x41c1d280a9014e 0x9ca02cc01706f6 0x65c13e80ef03f2))))) (q (q (q (q (w 0x41c1d2841f07ae 0xd5c02c80a9002e 0x1660f88358802f 0x8da019c0330189) (w 0x594054c20f0436 0x3c6078845e81bf 0x41611081dd03cd 0x112a083c07b018d)) (q (w 0xa341d241158116 0x7dc09541c58712 0x79e238838883c3 0x9bc13882590091) (w 0x12610a816f01d2 0x9fc1eb81b907a5 0x64c0558236840b 0xe7c024820504b2))) (q (q (w 0x7141c480170526 0x1261ab81e7050e 0xf5a0f3c21f08c5 0x79c1ab420582c6) (w 0x10aa024c0490712 0x7a20f3c04107b6 0xbf422b422183e2 0xf0c10783bc848b)) (q (w 0x6060c08452848f 0x97e1a0804f074d 0x39c05b817f01b1 0x1fc06340b7850a) (w 0x39e079846480ff 0xd60ca80350089 0x5fe12480330495 0x10ea0cac3790671)))) (q (q (q (w 0x38c040808b07fa 0x3e602980f88497 0x9ce1fa83cd0679 0xba02bc0ed00ad) (w 0x39421d402f824e 0x51612b814484eb 0xfd214ac03d07e9 0x18c180429d80c6)) (q (w 0x29c02e42a585fe 0xac610f83ee8557 0xc4a15bc2ab06bd 0x38c03f42bd80ea) (w 0xcb4031834280ff 0x41e083805c81c7 0x36a16ac075060d 0x7a06dc0c105c2))) (q (q (w 0x5b41c542e1811a 0xe44214838a85fb 0x62409883b48617 0x100c095432588ae) (w 0xd7e04380a28677 0xd9e09282130825 0xfe21b6c1d50365 0xab4176437b84a6)) (q (w 0xa241e242ad8112 0xa2c1e1439d851e 0x14c0d143a18512 0x1721dac3cd059e) (w 0x18c19143bd815e 0x19c18d43c38672 0x2d605a82e68637 0xe4a1e9c1f5084d)))))) (q (q (q (q (q (w 0xb9a1edc28b051a 0xc621f6c0ef07da 0xe741e543ef80ea 0xc6e032831a873b) (w 0xe2a0b1c1630845 0xe4a1fac3ab0522 0xcea1c9c3eb08ba 0xa3c1d343eb8436)) (q (w 0xa3c1d943fd8756 0x1640ec43ff876e 0xf2c148839880b3 0xc6c1e143cb87d2) (w 0xe761d0839c8637 0xe861d6828d0715 0x88200ec0b10039 0x77a03ec22500fa))) (q (q (w 0x93c1cc41df844a 0x21c08a422187b6 0xbc0f982fa822b 0x4aa112c197005f) (w 0x57c21f821506b6 0xc52112c22507ae 0xa341ca824f80ea 0xe521ccc2250792)) (q (w 0x8941e4828d016a 0xd7c02e40b58732 0xd7e050805c844b 0xc52131c1f504c5) (w 0xd8a05ac0b502ca 0x98a05ac0b5043e 0x8ec0fa80ef0246 0x10d410a812a8247)))) (q (q (q (w 0x7b421b841684c7 0x10fc171821103b2 0x9240c9816f05c6 0x65c0578146862b) (w 0x6160e181848733 0xe3a0e1c4070772 0x70c1468277030a 0x7ac11b8399038a)) (q (w 0x6340ec813b0422 0x5bc0c982e303a6 0x7f40a183a0830b 0xfc0c382c905d2) (w 0xc8c1c8836b0387 0xcc40e183768733 0x7141cc828d077e 0x75c106835901d2))) (q (q (w 0x61420881ed082e 0x66c0c681d30326 0xc540b4819704c6 0xddc146836a830b) (w 0xc8c14683308387 0xee4146838e84c7 0x6160c28296862b 0x65c16c80ab028d)) (q (w 0xd6410f814686b3 0x51e0c28269032e 0x51c0fa82fb06a5 0x70c0758262828f) (w 0xfe20c2c041007a 0x106c0a341c384aa 0x70c0db4147816a 0x6dc0a8843e836f))))) (q (q (q (q (w 0x6e40178139050a 0x51c05a82850376 0x87c02e4151850e 0xefa0a8c151036f) (w 0x4c40c541c3851a 0xf5c0b7802e84ab 0x6b40d8829705c6 0x2d40a3815104a6)) (q (w 0x2d60e0826e805f 0x9b2091c23d0245 0xcfa0a3c05f079a 0x5b420381310356) (w 0xba136c18b0357 0xccc1d241238246 0x1d4145831885c7 0x48c03a83130666))) (q (q (w 0xc6414583128667 0xcce0538332867f 0xf021a9c2590861 0x2fc0144359851e) (w 0x4c0d882828053 0xa1411240bf850a 0x7d41058238844b 0x1340f3420b850a)) (q (w 0x9da05ec0bd03cf 0x78e142812d03c6 0x5320cec19d01cd 0x6fc0af414d83ea) (w 0x536142814d0372 0x23e0df808f0415 0x8e40afc1650611 0x5340478271010e)))) (q (q (q (w 0xa1401781f5047a 0x74c2178276811f 0xbe4163823f0316 0x94414282a10546) (w 0xe2c1c4816d07f2 0xc2407f82ae86d7 0xdac16e8339036a 0xfe412c8253072a)) (q (w 0x8841c4803d0716 0x7f41c842af811e 0x103c090820d03a6 0x4bc21a8253052e) (w 0x6240b4839504ee 0xb94163818708ae 0xd2c1c682a10546 0xd521a5c38b0712))) (q (q (w 0x7640f8844b0552 0x10d412982970426 0xde4029830a852f 0xe2c13f82810426) (w 0x40c09983788617 0x84c0a580bf0122 0x4dc1c781d50722 0x944134823f03a6)) (q (w 0xa7c1f282f90616 0x5b422b82cd058a 0xb7419c8297072a 0x6e40b781910696) (w 0x8841ed82af031a 0xe24142803d011e 0x1c4184408f8716 0x84c103814903a2))))))) (q (q (q (q (q (q (w 0x5b40d981d50722 0xe540ed83d70256 0x94412981eb03f2 0x8841c7827706b6) (w 0x39c22a83f904e2 0x23c191819b01e6 0x23e1c58389050a 0x494094815b07d5)) (q (w 0x39e0f08418817f 0x5f4079c0ab00b9 0x4c073844303b6 0xf2c142820f017e) (w 0x1162009c08f0726 0x6cc17982670596 0x78c1c781d5047e 0xe240b682850012))) (q (q (w 0x9dc1b640098716 0x240f581ef071e 0x95c1ca81dd02da 0xe5c1c58389024e) (w 0xe4404783930796 0xb62004c2510026 0xa14009c1f701e6 0xcec04783930012)) (q (w 0xf2c14280090326 0x8e2004c08f0726 0xe4c14280bf81e6 0x13c0ca40e7811e) (w 0x5640ab40f380a6 0x74c16180e703c6 0x9fc10682e903fa 0x2415c83910286)))) (q (q (q (w 0xe2c04783cb0726 0x21404f805c8267 0x7fc04881330116 0x50c13f820d05d2) (w 0xe4c00482b90722 0x2161c5808f0796 0x7640f7815f01cd 0x5a40b683950492)) (q (w 0x3cc04282d3034e 0xae414083910286 0xf2c1c583890012 0x26047839307d2) (w 0xf5c0dd81f7017d 0xf2c1428009010b 0xeda004c08f0726 0xbbc09381d50866))) (q (q (w 0x8f40b681dd04b6 0x23e0a183a304a2 0xf1c12b80130255 0x53412383ab011e) (w 0xa441428215041e 0xa04141820d0526 0x75422483b28027 0x774092814305de)) (q (w 0x5b410682170776 0x62a047c39f0782 0x74c096823f088e 0x20c142842f03d2) (w 0x20c112409f84e2 0x5bc09581f904e2 0x29412c808f0426 0x9440098393074e))))) (q (q (q (q (w 0xa4c14282830502 0x862041c1b50012 0x3a408340a58332 0x94c1e080a506e2) (w 0xe9c1c0805304a2 0x17403e83b2817f 0xf41ec812d0262 0x6340cd832b00ce)) (q (w 0xe0402980bf07f2 0x241498393074e 0x6fc1fc407d8092 0x11341f040bf8416) (w 0x10141ba817f0082 0x2ac051807900f6 0xa1402980bf00ba 0x39e0a683848157))) (q (q (w 0x39c055814d07e9 0xa4403e80490572 0x6fc17d40ab8012 0xa140fa8233046a) (w 0x59418b40e784f6 0xa44045823701e7 0x31c0528374820f 0x2040438257078e)) (q (w 0x41c11982350326 0x39c1d5838500a6 0x1f4055825104f6 0x20c081810d0092) (w 0x6d40048291050a 0x74c12483c680fb 0x69c0fe816902da 0x4a041c3e505ca)))) (q (q (q (w 0xbda009c285010a 0x2da042c28501e6 0xc5c01c837502ca 0xb7402f822b065e) (w 0x9ec0a180830542 0x4c042820d048e 0xe8c1d58065009e 0x4e1498291068a)) (q (w 0x4a041c2cf034d 0x4e03e8009029a 0x5a40e982490781 0xb1c0d381fd08ae) (w 0xa8c0a183e505ca 0xf416e83bb0542 0x66c0b7832b0426 0xe7c1d383f9031a))) (q (q (w 0x84c0474085841a 0xecc1638254810f 0x104215809f0546 0x5bc0fc842706e2) (w 0xf040b680870256 0x214128825904a6 0x2161cf83a7050a 0x1c400580eb008d)) (q (w 0xe419583710626 0x2e02f82dd0456 0x4ac038815d03a1 0x2c195831307ae) (w 0x81c1dd400b85ba 0x8fc09f814303a6 0x11e1f282f9034e 0xb74005819b0655)))))) (q (q (q (q (q (w 0xf040b680470542 0x11e128825904a6 0x11c13f81b907f1 0xe9c1cf8065010a) (w 0x4c12f83410726 0x24149828500fa 0x7b409d84308027 0x6340c2826e808f)) (q (w 0xee40d583e70316 0xf140a8816d008e 0xeb41d283cb0526 0x11e004828d0026) (w 0xf4c217842504d9 0x81c108816f033a 0x11c128823f03a6 0x69c09f8143077e))) (q (q (w 0xa8c1f282f9058e 0x5440b682850542 0xe941e58293078a 0x241468013075a) (w 0x35c0c08044808f 0xc640cd845f00e2 0xe40c2833106ee 0x11c02f82dd0456)) (q (w 0xeb41d2834700ca 0x4c1e58009051a 0xd40c981d0808b 0x61401e833100d2) (w 0xfdc09c83a50072 0xf141e58151047a 0x4c004828d0526 0xf41228408806b)))) (q (q (q (w 0x6340cd833100ce 0xc64035846e8073 0x11401c83f70272 0xa4c1e28151047a) (w 0x4c1d683a50796 0xf1201cc009051a 0x25402e4045817e 0x2ec0ea8101077e)) (q (w 0xb1417c8241047e 0xa341dc84070316 0x11c0f6809e808f 0x5b401a804504a2) (w 0xf2c14983c502a2 0x13c1a3804b074a 0xeb401c8053070e 0xd60098009051a))) (q (q (w 0xc6402e80150039 0xd40e081bf02de 0xf2c01c804f068e 0xa4c00983c5075a) (w 0x4da004c009051a 0x5ba009c13b03ba 0x5611083cb0882 0x8441df83490741)) (q (w 0x5441dc8015041a 0xf2c0b781c5031a 0x7b400940158442 0x8840a8823d002a) (w 0x4e11081b70796 0xce400ac3510611 0x115c16682a705ba 0x6340a88009007a))))) (q (q (q (q (w 0x5bc0cd8263038a 0x4c14682210796 0x2414340138742 0xd60e18390803b) (w 0x5640b6814f05bd 0x9ac0e482510742 0x4c11e8009035e 0xc540ea81c50262)) (q (w 0x7410d8035043a 0xe61e5822102a2 0x7240d481770741 0x75401c81eb045a) (w 0x87410d8315006a 0x54400481c5003a 0x4e00983cb0442 0x761e082930729))) (q (q (w 0xe9a01ac2fd0711 0xd4149839f02da 0x13c041822a806b 0x1160cb83928073) (w 0x11e1a082930671 0x12e1c58293074d 0x19e19582930645 0x68c01a837b0039)) (q (w 0x11ac20482a107ca 0x12c1c981a90026 0x684051403580ce 0x73a034c1d5083a) (w 0x1a610f80690122 0x1c600480c300b9 0x6440048365045d 0x7ec00980710726)))) (q (q (q (w 0x1c40ef839280fb 0x9dc14983b28107 0x11ac0c6825d0536 0x2042c14300e2) (w 0x80407a809b0046 0xecc0ea83490486 0xbe416482e90736 0x61c16283e5034e)) (q (w 0xe3a000c14302da 0x414982290692 0xb241618083010a 0x7ec0ee818d030e) (w 0x11ac03e801d02da 0x19c235803d00e2 0x17403883930336 0x172000c0710096))) (q (q (w 0x2414983bb0446 0x11a011c0710002 0xb3415382dd002a 0x741c5803d08ae) (w 0x8c1c88213086a 0x19c09581b10002 0x1140cd819108d6 0x240c680710726)) (q (w 0x1ac0e540018026 0xc6c01a4015836a 0x11c02783d702c6 0x240098001002a) (w 0x8e1ad80fe803b 0x4c004801d0392 0xe2c18483930002 0x741498312803b))))))))) (q (q (q (q (q (q (q (w 0xe4c0118012806b 0xd400480010392 0xa841f281408047 0x11ac12f80650016) (w 0xebc1a683930002 0xf5c09a81ad0352 0x11c025801d0526 0x2e0098023036a)) (q (w 0xc2200ec1930465 0x282011c3170522 0x4f400d81530022 0x72411c823707ae) (w 0x87c0b280150162 0x4c004805d0046 0xae2008c00b0002 0x5840b28311087a))) (q (q (w 0x7200ac1c902b6 0x7cc1358279036e 0x1a200dc1ad07ae 0x9ac18781eb0462) (w 0xc340c9825906a6 0x72400a816500ba 0x4c004802f0036 0x6008800b0002)) (q (w 0x26139814706f9 0x47a005c175023d 0x63c175401180ea 0x5607780008027) (w 0xd7a008c0b30021 0xccc15f401b850a 0xe941d1810b05c6 0x5c1ab828b051e)))) (q (q (q (w 0x42c065401d8002 0x741cf8001015e 0xa241d24023802e 0x2541ef402f8046) (w 0x2bc05080af043e 0x5c01783a30002 0x8c00e839f043e 0xc40b8401786ae)) (q (w 0xf7200ec2f1049a 0x99410c4023843e 0xacc02082090112 0xb441f882c705ae) (w 0x10541b9402f82da 0x394125811e8063 0x62415d8088806b 0x201ec18f007e))) (q (q (w 0x22c1e8403f8226 0x117c02140458152 0x29c07e809c8087 0x406980d100ba) (w 0x11c07480d8808f 0x12c067817a8097 0x454063404b8182 0x2b408f40658102)) (q (w 0x42c01a406780ea 0x1ec02e40358236 0x11e02380d880d3 0x102a035c0e503ca) (w 0x14014802d012e 0x11c06a402981b6 0x11e1298248805b 0xa52038c1290289))))) (q (q (q (q (w 0x38401e407b80c6 0x5600a839c807b 0x7203ec1f103b1 0x4940cf401d8216) (w 0xc5c14783128107 0x1d418182b1010b 0xa3c1a04087856e 0xa3c1c2408b868a)) (q (w 0x394032408f8702 0x112c03f4065810e 0x1fe04380e503e2 0x89a04ac065023d) (w 0xa1c1b38099013a 0x10c05a80770006 0x364063802b04a6 0x21c03f80e503ca))) (q (q (w 0xfbc001c06500d2 0x21c07280948057 0xac032c3d50087 0xae145808701ca) (w 0xd41f7808105e9 0x394145802b005a 0xae15e8055010e 0x154015803500c9)) (q (w 0xd02015c08701ca 0x47a016c3470516 0xd604380e50102 0xac03a806d0601) (w 0xc0214035806a 0xe043803500d6 0xc016806d056d 0x1d405c40038056)))) (q (q (q (w 0xb61de80028057 0x21c001823b0095 0xdc11d806d0222 0x21c00182b7005a) (w 0x4440148238806b 0xf3c13a81c7085a 0xadc03680030476 0x354003802d006e)) (q (w 0x21c072803501ae 0xe043800303ea 0x16a003c28505ed 0x3c0124029814e) (w 0x1240018016801f 0x19c07f82e0804b 0xf5a016c1ad015a 0x6d4076816b001e))) (q (q (w 0xdba01ac1b1035a 0x5d402e4037817a 0x13c02983368087 0x12e064837d0093) (w 0xd600081bd0069 0x4c152802d0639 0xb4415382c700be 0x5c0d481a305ae)) (q (w 0x6f401a8003084a 0x4bc0904013836a 0xa8420a83e5034a 0xdcc196842b031e) (w 0x5b407183b1069e 0xc00b81a90026 0xed2009c1b5006a 0xd14197838500c6)))))) (q (q (q (q (q (w 0x5a41608008805b 0xc00b824d003a 0x79c1d480bb003b 0x424070837d006e) (w 0x18c1fd83ab04fa 0xcf41b7832707da 0xde0018425002e 0x3e41b480e10871)) (q (w 0xa8c05d82b50532 0x5c004801d0542 0x3400f401d8006 0x7417f400d8166) (w 0xc5c1528003084a 0x40c13e8109001a 0x6ec01b83ed07f6 0x6c40de81b9006a))) (q (q (w 0xb200ec1b5035a 0x12400983c702da 0x6a41f683fb0212 0xdc0018425002e) (w 0x6c40de81b9006a 0x400e81b5035a 0x110c0c980448027 0x64c0034017841e)) (q (w 0x760218118800f 0x7e1558001050a 0x11a41ec402d8002 0x214098807501fe) (w 0x3201ac04b07fe 0xa9407f81d10106 0x5e402e403780c2 0xad404780fb0122)))) (q (q (q (w 0xdc00480350542 0x1c1558073084a 0x95c016810304f6 0xc025802504a6) (w 0x172003c0130002 0x5fc0eb80298052 0x5bc1bd402d8006 0xf6409883fe8087)) (q (w 0x12c0c6816b084a 0x60c01a4045804a 0x5a412680c5004e 0xb1c1ff81310316) (w 0x9e00180090546 0x1094020806f0609 0x84c0218045004e 0x9401681d9002e))) (q (q (w 0x1c13f800302fe 0x59a013c0130002 0x1bc0768361001e 0xa94059801a801f) (w 0x3e03081d1001e 0x31401080050031 0x2cc008824d011a 0x5ac01b82a502e6)) (q (w 0x84c101800f037e 0xc0bf827f002e 0x1840098001000e 0xc0bf8029004e) (w 0xa92002c001000e 0x1407882e70166 0x4003802700c2 0x22416d82ec800b))))) (q (q (q (q (w 0xa8c14c82a1056a 0xdbc2108374800f 0xa8c1638003000e 0x7bc03c8104801f) (w 0xc4192844f025a 0xdcc1e3818f01c2 0xa64163800f0752 0xc031829d0546)) (q (w 0xf40aa81a68023 0xd1419a816d005e 0xc008833d0686 0xca406f82a48023) (w 0x1c01784450012 0xc7c197832d02da 0x12c0128011064e 0x1cc0018425000a))) (q (q (w 0xe2008c0010476 0x5b4031841502aa 0xe0c19b835d06d2 0x8ec008832106fa) (w 0x140258003004a 0xdfa008c00100e6 0x62c0c6813108b6 0xa8c163808f08ae)) (q (w 0xe0c19b82dd02da 0x94002832106fa 0x40398003084a 0x1c18240138022) (w 0xb9c03080750012 0xc03984250096 0x3c03d808a8013 0x109402580250012)))) (q (q (q (w 0xb9a007c00300e6 0xf0414783c7049e 0xcac147832e802f 0x4c00b8009001e) (w 0x1400080730022 0xfea002c0010556 0x14000810f00da 0x140858000800b)) (q (w 0x5ba002c001003e 0x15a004c1cb081a 0x14111400f8336 0xd8c01f80928023) (w 0x3341ac83c68027 0x93c1b1811f05ce 0xfca009c0010026 0x30a00bc21f015e))) (q (q (w 0xa3c1ba4019800a 0x6e000800306e2 0x3fc0e681b10019 0x1f4023400d8002) (w 0x48c000401f8896 0x1e003805e8043 0x22012c05107f9 0x1403a8461040a)) (q (w 0xf8c12980588013 0x9406e82ac804f 0x9600d8001023e 0x47403a821f0109) (w 0x2014c00100ba 0x17200ec029003a 0x29c00e40198032 0x17200ec00100ba))))))) (q (q (q (q (w 0x7600e8001083e 0x2008c01100b9 0x1c00040298556 0x4c06480610052) (w 0xb9c212801d021e 0x1400780030052 0xcc013400f8002 0xc077800f003e)) (q (w 0x44000801d0216 0x3c0618084801f 0x402e8067000a 0x1c40068084803f) (w 0x7400f8117019a 0x1402e800f0022 0x13400340058002 0x18400c808b0076))) (q (q (w 0x3c039801d021e 0x1400980290002 0x22c01d8024800f 0x40c003811f019a) (w 0x3c039801d021e 0x4c014800100ba 0x241824005800a 0xc00280190036)) (q (w 0xb5417340038002 0x42c001805d014e 0xc1a002c001003a 0x1404780cd0056) (w 0x17400e810b0006 0xaa407b40038002 0x1741ce821f00da 0x2a002c0030002)))) (q (w 0x1741ce80af043e 0x1600280030002 0xe740578261002d 0xc000800500ba) (w 0x14011839c800b 0xcfa002c00300ba 0x402e801500ce 0x280210006)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1640158 : (runProg 5 (evenMask 217) (s1640158,get4 s1640158 0) p1640158).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h15 h31 h39 h55 h59 h61 h64 h79 h84 h95 h97 h103 h107 h109 h112 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u8 := (R u39 (R u15 (R u7 Z309 7) 15) 39)
  have u5 := (R u39 (R u15 (R u7 Z315 7) 15) 39)
  have u3 := (R u39 (R u15 (R u7 Z318 7) 15) 39)
  have u23 := (R u39 (R u15 (R u7 Z320 7) 15) 39)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u64 (R u63 Z3235 63) 64)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1640158 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z2726 u55 55) u61 61),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R u84 (R u82 Z997 82) 84),(R (R Z3226 u125 125) u128 128),(R u84 (R u82 Z997 82) 84),(R u84 (R u82 Z997 82) 84)⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z3896 u8 8),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u98 Z2163 98),Z4061,(R u98 Z2163 98),(R u98 Z2163 98)⟩⟩,⟨⟨Z405,(R u127 Z2843 127),Z405,Z405⟩,⟨(R (R Z1179 u71 71) u95 95),Z3462,(R (R Z1179 u71 71) u95 95),(R (R Z1179 u71 71) u95 95)⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3924,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩,⟨(R (R Z2297 u47 47) u61 61),(R Z4121 u107 107),(R (R Z2297 u47 47) u61 61),(R (R Z2297 u47 47) u61 61)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z2935 u59 59) u61 61),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1274,Z3683,Z1274,Z1274⟩,⟨(R u39 Z1854 39),Z3957,(R u39 Z1854 39),(R u39 Z1854 39)⟩,⟨(R u112 Z2468 112),Z4162,(R u112 Z2468 112),(R u112 Z2468 112)⟩⟩,⟨⟨Z777,Z3071,Z777,Z777⟩,⟨Z1404,Z3789,Z1404,Z1404⟩,⟨(R u112 Z2054 112),(R Z4030 u23 23),(R u112 Z2054 112),(R u112 Z2054 112)⟩,(R (R Z2616 u55 55) u59 59)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z2748 u125 125),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 (R u82 Z1008 82) 84),(R u64 (R u63 Z3265 63) 64),(R u84 (R u82 Z1008 82) 84),(R u84 (R u82 Z1008 82) 84)⟩,⟨Z1529,(R Z3903 u8 8),Z1529,Z1529⟩,⟨(R (R Z2195 u47 47) u59 59),(R Z4068 u107 107),(R (R Z2195 u47 47) u59 59),(R (R Z2195 u47 47) u59 59)⟩⟩,⟨⟨(R u65 Z443 65),(R u64 Z2873 64),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u84 Z1214 84),Z3524,(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨(R u98 Z1739 98),Z3935,(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨Z2329,(R Z4130 u109 109),Z2329,Z2329⟩⟩,⟨⟨Z617,(R (R Z2959 u123 123) u125 125),Z617,Z617⟩,⟨(R (R Z1364 u31 31) u59 59),Z3721,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,⟨(R u98 Z1932 98),(R Z3981 u23 23),(R u98 Z1932 98),(R u98 Z1932 98)⟩,⟨(R (R u112 Z2482 112) u128 128),Z4166,(R (R u112 Z2482 112) u128 128),(R (R u112 Z2482 112) u128 128)⟩⟩,⟨⟨(R u112 Z816 112),Z3111,(R u112 Z816 112),(R u112 Z816 112)⟩,⟨(R u84 Z1429 84),Z3806,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2064,Z4034,Z2064,Z2064⟩,(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z2782,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1023,(R u64 (R u63 Z3271 63) 64),Z1023,Z1023⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z3913 u8 8),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u112 Z2261 112),Z4074,(R u112 Z2261 112),(R u112 Z2261 112)⟩⟩,⟨⟨(R u65 Z450 65),Z2904,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1218,Z3578,Z1218,Z1218⟩,⟨(R u39 Z1763 39),Z3939,(R u39 Z1763 39),(R u39 Z1763 39)⟩,⟨(R u112 Z2369 112),Z4147,(R u112 Z2369 112),(R u112 Z2369 112)⟩⟩,⟨⟨Z628,Z2965,Z628,Z628⟩,⟨Z1370,Z3737,Z1370,Z1370⟩,⟨(R u98 Z1948 98),(R Z4017 u23 23),(R u98 Z1948 98),(R u98 Z1948 98)⟩,(R (R u112 Z2487 112) u128 128)⟩,⟨⟨(R u112 Z821 112),(R (R Z3122 u123 123) u128 128),(R u112 Z821 112),(R u112 Z821 112)⟩,⟨Z1439,Z3837,Z1439,Z1439⟩,⟨(R (R (R Z2112 u97 97) u107 107) u109 109),Z4046,(R (R (R Z2112 u97 97) u107 107) u109 109),(R (R (R Z2112 u97 97) u107 107) u109 109)⟩,(R u84 Z2682 84)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u86 86),(R (R Z2804 u86 86) u114 114),(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,⟨(R (R Z1074 u81 81) u86 86),Z3333,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R (R Z1654 u95 95) u128 128),(R Z3917 u8 8),(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,⟨(R u112 Z2267 112),Z4078,(R u112 Z2267 112),(R u112 Z2267 112)⟩⟩,⟨⟨Z512,(R Z2910 u128 128),Z512,Z512⟩,⟨Z1228,Z3596,Z1228,Z1228⟩,⟨(R u98 Z1837 98),Z3946,(R u98 Z1837 98),(R u98 Z1837 98)⟩,⟨(R u112 Z2462 112),Z4157,(R u112 Z2462 112),(R u112 Z2462 112)⟩⟩,⟨⟨Z720,Z3003,Z720,Z720⟩,⟨(R (R Z1392 u95 95) u123 123),Z3756,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨Z2011,(R (R Z4024 u23 23) u109 109),Z2011,Z2011⟩,(R (R (R Z2537 u81 81) u97 97) u114 114)⟩,⟨⟨Z917,Z3220,Z917,Z917⟩,⟨(R (R Z1470 u31 31) u61 61),Z3866,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u98 Z2154 98),Z4050,(R u98 Z2154 98),(R u98 Z2154 98)⟩,(R u84 Z2693 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2733,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 (R u82 Z998 82) 84),(R (R Z3227 u125 125) u128 128),(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨Z1500,(R (R Z3900 u8 8) u23 23),Z1500,Z1500⟩,⟨Z2166,Z4062,Z2166,Z2166⟩⟩,⟨⟨(R u1 Z423 1),(R u127 Z2847 127),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R Z1180 u71 71) u95 95),Z3463,(R (R Z1180 u71 71) u95 95),(R (R Z1180 u71 71) u95 95)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3925,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩,⟨(R (R Z2299 u47 47) u61 61),(R Z4122 u107 107),(R (R Z2299 u47 47) u61 61),(R (R Z2299 u47 47) u61 61)⟩⟩,⟨⟨(R (R Z560 u79 79) u107 107),(R (R Z2938 u59 59) u61 61),(R (R Z560 u79 79) u107 107),(R (R Z560 u79 79) u107 107)⟩,⟨Z1280,Z3684,Z1280,Z1280⟩,⟨(R u39 Z1866 39),Z3958,(R u39 Z1866 39),(R u39 Z1866 39)⟩,⟨(R u112 Z2472 112),Z4163,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R u15 Z778 15),(R u64 Z3082 64),(R u15 Z778 15),(R u15 Z778 15)⟩,⟨(R u84 Z1425 84),Z3791,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u112 Z2055 112),(R Z4031 u23 23),(R u112 Z2055 112),(R u112 Z2055 112)⟩,(R Z2641 u123 123)⟩⟩,⟨⟨⟨Z185,(R Z2752 u125 125),Z185,Z185⟩,⟨(R u84 (R u82 Z1009 82) 84),(R u64 (R u63 Z3266 63) 64),(R u84 (R u82 Z1009 82) 84),(R u84 (R u82 Z1009 82) 84)⟩,⟨Z1530,(R (R Z3907 u8 8) u107 107),Z1530,Z1530⟩,⟨(R (R Z2196 u47 47) u59 59),(R Z4069 u109 109),(R (R Z2196 u47 47) u59 59),(R (R Z2196 u47 47) u59 59)⟩⟩,⟨⟨(R u65 Z446 65),Z2888,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u84 Z1215 84),Z3572,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3936,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩,⟨Z2339,(R Z4131 u109 109),Z2339,Z2339⟩⟩,⟨⟨Z618,(R (R Z2960 u123 123) u125 125),Z618,Z618⟩,⟨(R (R Z1366 u31 31) u59 59),Z3722,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩,⟨(R u98 Z1937 98),Z3987,(R u98 Z1937 98),(R u98 Z1937 98)⟩,⟨(R (R u112 Z2484 112) u128 128),Z4167,(R (R u112 Z2484 112) u128 128),(R (R u112 Z2484 112) u128 128)⟩⟩,⟨⟨(R u112 Z818 112),(R (R Z3118 u123 123) u128 128),(R u112 Z818 112),(R u112 Z818 112)⟩,⟨Z1430,Z3809,Z1430,Z1430⟩,⟨Z2065,Z4035,Z2065,Z2065⟩,Z2647⟩⟩,⟨⟨⟨(R u65 Z239 65),Z2787,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1044 u5 5) u23 23),(R u64 (R u63 Z3273 63) 64),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨Z1606,(R Z3914 u8 8),Z1606,Z1606⟩,⟨(R u112 Z2262 112),Z4075,(R u112 Z2262 112),(R u112 Z2262 112)⟩⟩,⟨⟨(R u65 Z452 65),(R Z2906 u128 128),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u84 Z1225 84),Z3579,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R Z1794 u97 97) u103 103) u107 107),(R Z3943 u23 23),(R (R (R Z1794 u97 97) u103 103) u107 107),(R (R (R Z1794 u97 97) u103 103) u107 107)⟩,⟨(R u112 Z2370 112),Z4154,(R u112 Z2370 112),(R u112 Z2370 112)⟩⟩,⟨⟨(R u15 Z634 15),Z2992,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1381,Z3738,Z1381,Z1381⟩,⟨(R u98 Z1950 98),(R Z4018 u23 23),(R u98 Z1950 98),(R u98 Z1950 98)⟩,Z2488⟩,⟨⟨(R u112 Z822 112),(R Z3123 u128 128),(R u112 Z822 112),(R u112 Z822 112)⟩,⟨(R u84 Z1440 84),Z3840,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u98 Z2145 98),Z4047,(R u98 Z2145 98),(R u98 Z2145 98)⟩,Z2690⟩⟩,⟨⟨⟨(R Z402 u71 71),(R u127 Z2834 127),(R Z402 u71 71),(R Z402 u71 71)⟩,⟨(R u18 Z1083 18),Z3335,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R (R Z1655 u95 95) u128 128),Z3918,(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩,⟨(R u112 Z2268 112),Z4095,(R u112 Z2268 112),(R u112 Z2268 112)⟩⟩,⟨⟨(R u15 Z518 15),(R Z2911 u128 128),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1235,Z3614,Z1235,Z1235⟩,⟨(R u98 Z1839 98),(R Z3950 u107 107),(R u98 Z1839 98),(R u98 Z1839 98)⟩,⟨(R u112 Z2463 112),Z4158,(R u112 Z2463 112),(R u112 Z2463 112)⟩⟩,⟨⟨Z722,(R (R Z3015 u90 90) u114 114),Z722,Z722⟩,⟨(R (R Z1393 u95 95) u123 123),Z3763,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u112 Z2051 112),(R Z4026 u23 23),(R u112 Z2051 112),(R u112 Z2051 112)⟩,(R (R (R Z2538 u81 81) u97 97) u114 114)⟩,⟨⟨(R u84 Z948 84),Z3221,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1471 u31 31) u61 61),Z3875,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u98 Z2157 98),(R Z4054 u107 107),(R u98 Z2157 98),(R u98 Z2157 98)⟩,Z2700⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z2739,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 (R u82 Z1000 82) 84),(R u127 Z3260 127),(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨Z1503,(R Z3901 u8 8),Z1503,Z1503⟩,⟨(R (R Z2191 u47 47) u59 59),Z4063,(R (R Z2191 u47 47) u59 59),(R (R Z2191 u47 47) u59 59)⟩⟩,⟨⟨(R u65 Z434 65),(R u127 Z2850 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1182,Z3465,Z1182,Z1182⟩,⟨(R u98 Z1735 98),(R Z3929 u107 107),(R u98 Z1735 98),(R u98 Z1735 98)⟩,⟨(R (R Z2300 u47 47) u61 61),(R Z4123 u107 107),(R (R Z2300 u47 47) u61 61),(R (R Z2300 u47 47) u61 61)⟩⟩,⟨⟨Z614,Z2947,Z614,Z614⟩,⟨(R (R Z1282 u81 81) u90 90),Z3718,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R (R (R Z1900 u97 97) u103 103) u109 109),Z3959,(R (R (R Z1900 u97 97) u103 103) u109 109),(R (R (R Z1900 u97 97) u103 103) u109 109)⟩,⟨(R u112 Z2474 112),Z4164,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R u15 Z780 15),Z3087,(R u15 Z780 15),(R u15 Z780 15)⟩,⟨Z1427,Z3803,Z1427,Z1427⟩,⟨(R u112 Z2057 112),(R Z4032 u23 23),(R u112 Z2057 112),(R u112 Z2057 112)⟩,(R Z2642 u123 123)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z2753,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 (R u82 Z1010 82) 84),(R u64 (R u63 Z3268 63) 64),(R u84 (R u82 Z1010 82) 84),(R u84 (R u82 Z1010 82) 84)⟩,⟨Z1536,(R (R Z3908 u8 8) u109 109),Z1536,Z1536⟩,⟨Z2223,Z4071,Z2223,Z2223⟩⟩,⟨⟨(R u65 Z447 65),Z2891,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1216,Z3574,Z1216,Z1216⟩,⟨Z1746,Z3937,Z1746,Z1746⟩,⟨(R u112 Z2367 112),(R Z4132 u109 109),(R u112 Z2367 112),(R u112 Z2367 112)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z2961 u123 123) u125 125),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1367 u31 31) u59 59),Z3724,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,⟨(R u98 Z1942 98),Z4009,(R u98 Z1942 98),(R u98 Z1942 98)⟩,(R (R u112 Z2485 112) u128 128)⟩,⟨⟨(R u112 Z819 112),(R (R Z3119 u123 123) u128 128),(R u112 Z819 112),(R u112 Z819 112)⟩,⟨(R u84 Z1437 84),Z3830,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2076,(R Z4039 u107 107),Z2076,Z2076⟩,Z2678⟩⟩,⟨⟨⟨Z288,Z2793,Z288,Z288⟩,⟨Z1064,Z3317,Z1064,Z1064⟩,⟨(R Z1627 u31 31),(R Z3915 u8 8),(R Z1627 u31 31),(R Z1627 u31 31)⟩,⟨Z2265,Z4076,Z2265,Z2265⟩⟩,⟨⟨Z498,(R Z2907 u128 128),Z498,Z498⟩,⟨(R u84 Z1226 84),Z3591,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z1799,Z3944,Z1799,Z1799⟩,⟨(R u112 Z2371 112),Z4155,(R u112 Z2371 112),(R u112 Z2371 112)⟩⟩,⟨⟨Z671,Z2994,Z671,Z671⟩,⟨(R (R Z1389 u95 95) u123 123),Z3739,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u39 (R u7 Z1971 7) 39),(R Z4019 u23 23),(R u39 (R u7 Z1971 7) 39),(R u39 (R u7 Z1971 7) 39)⟩,Z2499⟩,⟨⟨(R u112 Z823 112),(R u64 Z3188 64),(R u112 Z823 112),(R u112 Z823 112)⟩,⟨Z1464,Z3841,Z1464,Z1464⟩,⟨(R u98 Z2148 98),Z4048,(R u98 Z2148 98),(R u98 Z2148 98)⟩,(R u84 Z2691 84)⟩⟩,⟨⟨⟨(R Z403 u71 71),(R u127 Z2837 127),(R Z403 u71 71),(R Z403 u71 71)⟩,⟨(R (R Z1176 u71 71) u95 95),Z3337,(R (R Z1176 u71 71) u95 95),(R (R Z1176 u71 71) u95 95)⟩,⟨(R (R Z1656 u95 95) u128 128),(R Z3922 u23 23),(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩,⟨Z2269,(R (R Z4114 u107 107) u109 109),Z2269,Z2269⟩⟩,⟨⟨(R u15 Z519 15),Z2912,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1248,Z3620,Z1248,Z1248⟩,⟨(R u98 Z1841 98),(R Z3951 u109 109),(R u98 Z1841 98),(R u98 Z1841 98)⟩,⟨(R u112 Z2465 112),Z4160,(R u112 Z2465 112),(R u112 Z2465 112)⟩⟩,⟨⟨(R u15 (R u7 Z735 7) 15),(R (R Z3016 u90 90) u114 114),(R u15 (R u7 Z735 7) 15),(R u15 (R u7 Z735 7) 15)⟩,⟨Z1394,Z3786,Z1394,Z1394⟩,⟨(R u112 Z2052 112),(R Z4028 u23 23),(R u112 Z2052 112),(R u112 Z2052 112)⟩,(R (R (R Z2539 u81 81) u97 97) u114 114)⟩,⟨⟨(R u84 Z950 84),Z3222,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1478,Z3881,Z1478,Z1478⟩,⟨(R u98 Z2160 98),(R Z4055 u109 109),(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R (R Z2721 u55 55) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),(R Z2747 u125 125),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 (R u82 Z1007 82) 84),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u84 (R u82 Z1007 82) 84),(R u84 (R u82 Z1007 82) 84)⟩,⟨Z1510,(R Z3902 u8 8),Z1510,Z1510⟩,⟨(R (R Z2193 u47 47) u59 59),Z4064,(R (R Z2193 u47 47) u59 59),(R (R Z2193 u47 47) u59 59)⟩⟩,⟨⟨(R u65 Z440 65),(R Z2855 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u84 Z1213 84),Z3467,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u98 Z1736 98),(R Z3930 u109 109),(R u98 Z1736 98),(R u98 Z1736 98)⟩,⟨(R (R Z2302 u47 47) u61 61),(R Z4129 u109 109),(R (R Z2302 u47 47) u61 61),(R (R Z2302 u47 47) u61 61)⟩⟩,⟨⟨Z616,Z2948,Z616,Z616⟩,⟨(R (R Z1286 u81 81) u90 90),Z3719,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z1905,Z3960,Z1905,Z1905⟩,⟨(R u112 Z2479 112),Z4165,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R u15 Z783 15),(R u64 Z3088 64),(R u15 Z783 15),(R u15 Z783 15)⟩,⟨(R u84 Z1428 84),Z3805,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2060 u103 103),(R Z4033 u23 23),(R Z2060 u103 103),(R Z2060 u103 103)⟩,(R Z2644 u123 123)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z2781,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 (R u82 Z1011 82) 84),(R u64 (R u63 Z3269 63) 64),(R u84 (R u82 Z1011 82) 84),(R u84 (R u82 Z1011 82) 84)⟩,⟨Z1542,(R Z3912 u8 8),Z1542,Z1542⟩,⟨Z2233,Z4073,Z2233,Z2233⟩⟩,⟨⟨(R u65 Z449 65),Z2898,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1217,Z3575,Z1217,Z1217⟩,⟨(R u39 Z1751 39),Z3938,(R u39 Z1751 39),(R u39 Z1751 39)⟩,⟨(R u112 Z2368 112),Z4145,(R u112 Z2368 112),(R u112 Z2368 112)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z2964 u123 123) u125 125),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1369,Z3735,Z1369,Z1369⟩,⟨(R u98 Z1943 98),Z4011,(R u98 Z1943 98),(R u98 Z1943 98)⟩,(R (R u112 Z2486 112) u128 128)⟩,⟨⟨Z820,(R (R Z3120 u123 123) u128 128),Z820,Z820⟩,⟨(R u84 Z1438 84),Z3835,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2077,(R Z4040 u109 109),Z2077,Z2077⟩,(R u84 Z2680 84)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u86 86),(R (R Z2802 u86 86) u114 114),(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,⟨(R (R Z1072 u81 81) u86 86),Z3325,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z1644,(R Z3916 u8 8),Z1644,Z1644⟩,⟨(R u112 Z2266 112),Z4077,(R u112 Z2266 112),(R u112 Z2266 112)⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R Z2909 u128 128),(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,⟨(R u84 Z1227 84),Z3595,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u98 Z1827 98),Z3945,(R u98 Z1827 98),(R u98 Z1827 98)⟩,⟨(R Z2380 u109 109),Z4156,(R Z2380 u109 109),(R Z2380 u109 109)⟩⟩,⟨⟨Z716,Z2997,Z716,Z716⟩,⟨(R (R Z1390 u95 95) u123 123),Z3741,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R Z4023 u23 23) u107 107),(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R (R u39 Z1979 39) u47 47) u55 55)⟩,Z2525⟩,⟨⟨(R u18 (R u1 Z836 1) 18),(R u64 Z3191 64),(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1469 u31 31) u61 61),Z3861,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u98 Z2151 98),Z4049,(R u98 Z2151 98),(R u98 Z2151 98)⟩,(R u84 Z2692 84)⟩⟩,⟨⟨⟨(R Z404 u71 71),(R u127 Z2841 127),(R Z404 u71 71),(R Z404 u71 71)⟩,⟨(R Z1177 u95 95),Z3339,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R (R Z1657 u95 95) u128 128),Z3923,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩,⟨(R Z2273 u107 107),(R Z4120 u107 107),(R Z2273 u107 107),(R Z2273 u107 107)⟩⟩,⟨⟨Z522,(R (R Z2933 u59 59) u61 61),Z522,Z522⟩,⟨Z1273,Z3632,Z1273,Z1273⟩,⟨Z1852,Z3955,Z1852,Z1852⟩,⟨(R u112 Z2466 112),Z4161,(R u112 Z2466 112),(R u112 Z2466 112)⟩⟩,⟨⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R (R Z3017 u90 90) u114 114),(R (R (R u15 Z747 15) u31 31) u47 47),(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨Z1400,Z3787,Z1400,Z1400⟩,⟨Z2053,(R Z4029 u23 23),Z2053,Z2053⟩,(R (R Z2615 u55 55) u59 59)⟩,⟨⟨(R u84 Z952 84),(R (R Z3224 u125 125) u128 128),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z3895 u8 8),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R u98 Z2161 98),Z4059,(R u98 Z2161 98),(R u98 Z2161 98)⟩,(R (R Z2724 u55 55) u61 61)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1640158 ok1640158)
