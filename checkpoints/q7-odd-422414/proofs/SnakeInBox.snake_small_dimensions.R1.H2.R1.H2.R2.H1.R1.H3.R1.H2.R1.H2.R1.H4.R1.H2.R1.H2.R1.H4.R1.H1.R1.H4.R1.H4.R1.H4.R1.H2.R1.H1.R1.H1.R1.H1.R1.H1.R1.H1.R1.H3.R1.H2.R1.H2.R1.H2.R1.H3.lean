import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s2082629 : Store4 := (node (node (node (node (node (lf 286731) (lf 1466419) (lf 1612345848116297766) (lf 12214992950)) (node (lf 88520417992841) (lf 12550824091) (lf 2007157) (lf 11677491246)) (node (lf 1946378259) (lf 14832738445) (lf 3326235) (lf 14362124374)) (node (lf 15503515783) (lf 5973385241) (lf 3342675) (lf 15503515783))) (node (node (lf 11208302727) (lf 133053122240658) (lf 136904835915977) (lf 95667712540696)) (node (lf 12013707411) (lf 106115221553312) (lf 66528306077753) (lf 119858981978166)) (node (lf 120407060603019) (lf 102157552558725185994768402) (lf 3326247) (lf 1966181)) (node (lf 1400875) (lf 51133398212635) (lf 3440993) (lf 1400875))) (node (node (lf 1138699) (lf 101167352135830) (lf 129758144512170) (lf 95667980976156)) (node (lf 3691192343) (lf 1745101) (lf 1711438235534524524) (lf 16107651130)) (node (lf 157231907782670) (lf 5973385237) (lf 3359031) (lf 136355683172466)) (node (lf 128654538793098) (lf 8389369885) (lf 3457387) (lf 128654538793098))) (node (node (lf 112710479093899) (lf 136902151184567) (lf 132506990739632) (lf 12214255651)) (node (lf 819738705199775878) (lf 14564270217) (lf 3162371) (lf 14362894422)) (node (lf 434221) (lf 1540279456911376406) (lf 3506497) (lf 434221)) (node (lf 96768768655502) (lf 193522637176920) (lf 3187075) (lf 96768768655502)))) (node (node (node (lf 1204359) (lf 63225878470707) (lf 128108608643239) (lf 1597584)) (node (lf 792721505079378060) (lf 16980123835) (lf 68727597867093) (lf 11677769774)) (node (lf 50029725442067) (lf 614415) (lf 3359007) (lf 133055269191766)) (node (lf 127005875298439) (lf 119311441764505) (lf 3490135) (lf 127005875298439))) (node (node (lf 13355835527) (lf 7852204085) (lf 16175145161) (lf 10201096216)) (node (lf 12013756563) (lf 680003) (lf 13872528070710125068344) (lf 16107618358)) (node (lf 981870491076804746) (lf 133605361361107) (lf 3359023) (lf 128658296356966)) (node (lf 32438747488267) (lf 1558296054712582170) (lf 3309923) (lf 32438747488267))) (node (node (lf 5033287691) (lf 35737953558581) (lf 1941613) (lf 10469531676)) (node (lf 5838659603) (lf 5839052807) (lf 139104664527069) (lf 12885450816)) (node (lf 157231907782670) (lf 14832804051) (lf 3506487) (lf 157231907782670)) (node (lf 3288702989) (lf 139103053766813) (lf 3244397) (lf 3288702989))) (node (node (lf 3154239499) (lf 12953526425) (lf 1990771) (lf 14362001443)) (node (lf 10330573028832560988168) (lf 6107521035) (lf 3260675) (lf 15435874371)) (node (lf 1368103) (lf 14564384967) (lf 3195205) (lf 1368103)) (node (lf 167129056133164) (lf 106994141352965631956762658) (lf 3416479) (lf 167129056133164)))) (node (node (node (lf 1597587) (lf 92487031301390908245950482) (lf 127558852591782) (lf 15436218470)) (node (lf 1543675923) (lf 16913006778) (lf 136905641320661) (lf 133052584837166)) (node (lf 3959644171) (lf 1728595) (lf 3490079) (lf 126458467762266)) (node (lf 1908903) (lf 136903762026649) (lf 3391835) (lf 1908903))) (node (node (lf 7305658333200028598407) (lf 1396146674501828646) (lf 1630362445917470794) (lf 10201374744)) (node (lf 15944596496403) (lf 1728707) (lf 136905574121688) (lf 105565599039546)) (node (lf 10805813403) (lf 8043744303020015894674) (lf 3506479) (lf 138553901154406)) (node (lf 90067113590792198824411146) (lf 990912328639266970) (lf 3506535) (lf 90067113590792198824411146))) (node (node (lf 10403045515) (lf 66524816023607) (lf 132507057873101) (lf 10469810204)) (node (lf 84023517546404981246148614) (lf 118210990497927) (lf 139104597410012) (lf 12885729344)) (node (lf 106113677861009) (lf 14564368533) (lf 3391803) (lf 106113677861009)) (node (lf 26941189316623) (lf 995415378645057692) (lf 3424627) (lf 26941189316623))) (node (node (lf 385039) (lf 1116998273120780440) (lf 1666395090623021106) (lf 15704342563)) (node (lf 119307817394327) (lf 120410282221707) (lf 3449251) (lf 1966147)) (node (lf 56628540137479) (lf 14430036119) (lf 3342661) (lf 56628540137479)) (node (lf 16174686383) (lf 133056343859394) (lf 3441023) (lf 16174686383)))) (node (node (node (lf 4764852231) (lf 133602945163411) (lf 197920146923620) (lf 16644178040)) (node (lf 3422773267) (lf 175930450911288) (lf 138554908754132) (lf 105565330604086)) (node (lf 85232590957988797898440714) (lf 63228026216531) (lf 3227941) (lf 136354072559706)) (node (lf 1515657) (lf 1117012018828214424) (lf 3244381) (lf 1515657))) (node (node (lf 13490004103) (lf 101717107957927) (lf 130307900334283) (lf 133051108442136)) (node (lf 116558702747794) (lf 1679555) (lf 1121530463204868280) (lf 119859250413626)) (node (lf 14832378013) (lf 5973385299) (lf 3162419) (lf 138554169589866)) (node (lf 129205167055019) (lf 6241869853) (lf 3309929) (lf 129205167055019))) (node (node (lf 13624369291) (lf 66524816023577) (lf 138554371817676) (lf 133051376877596)) (node (lf 118207768879239) (lf 14564270279) (lf 8658067521) (lf 133053792796736)) (node (lf 319523) (lf 1761367) (lf 3350935) (lf 319523)) (node (lf 1360112928808026126) (lf 1786070) (lf 3375481) (lf 1360112928808026126))) (node (node (lf 95667176464522) (lf 172627285393434) (lf 134156727894226) (lf 16912449571)) (node (lf 7969822186296669536392) (lf 1053962173196812426) (lf 3383707) (lf 16643981379)) (node (lf 11745419399) (lf 8120901719) (lf 3457359) (lf 11745419399)) (node (lf 12953460881) (lf 893029) (lf 10201727000) (lf 12953460881))))) (node (node (node (node (lf 286739) (lf 32439284441139) (lf 1612345848116068390) (lf 12483428410)) (node (lf 6493974569610265067656) (lf 12550758555) (lf 68727597867123) (lf 13087653934)) (node (lf 1946378251) (lf 15906480269) (lf 3375389) (lf 126458199326806)) (node (lf 100617059360903) (lf 8120901657) (lf 3359063) (lf 100617059360903))) (node (node (lf 13355786375) (lf 133053390676114) (lf 16712016103) (lf 100065759117336)) (node (lf 10403111059) (lf 1597507) (lf 66528305946681) (lf 12214640694)) (node (lf 120409073885339) (lf 102158438002440724053245970) (lf 3162411) (lf 16241279077)) (node (lf 32438747504683) (lf 50033349713947) (lf 3490145) (lf 32438747504683))) (node (node (lf 1006739467) (lf 101167352037526) (lf 129758144315562) (lf 100066027552796)) (node (lf 5838675991) (lf 116561924391106) (lf 1711438235534524508) (lf 133053390143546)) (node (lf 19193348118) (lf 7852499029) (lf 3408183) (lf 138554706460786)) (node (lf 128655344099466) (lf 12839492372788973043740) (lf 3506539) (lf 128655344099466))) (node (node (lf 112710479126669) (lf 12416639129) (lf 16175169712) (lf 12482723875)) (node (lf 963853893275631750) (lf 1044953874296258696) (lf 3187075) (lf 14630469699)) (node (lf 827437) (lf 1540278906820018198) (lf 3522881) (lf 827437)) (node (lf 96218677297294) (lf 1859683) (lf 3219847) (lf 96218677297294)))) (node (node (node (lf 1597575) (lf 63225610002451) (lf 127008828350631) (lf 14362476630)) (node (lf 792721505079378056) (lf 16980074653) (lf 68727597867061) (lf 126455514972206)) (node (lf 50031738724379) (lf 581647) (lf 3408159) (lf 136353804124246)) (node (lf 1450151) (lf 136903762043081) (lf 3539287) (lf 1450151))) (node (node (lf 11208417415) (lf 1499191) (lf 16712016073) (lf 13087473688)) (node (lf 14161436819) (lf 811075) (lf 13872528070709319761976) (lf 133053121708086)) (node (lf 1286173) (lf 133605361377491) (lf 3408175) (lf 16108011622)) (node (lf 58827831894059) (lf 1558295504352788506) (lf 3342691) (lf 58827831894059))) (node (node (lf 2885902347) (lf 31339772813337) (lf 68726792478765) (lf 13087506460)) (node (lf 3691175943) (lf 6912794631) (lf 16980549869) (lf 13087801408)) (node (lf 88521223381137) (lf 16443416787) (lf 3522871) (lf 88521223381137)) (node (lf 7315267629) (lf 139103053717661) (lf 3285391) (lf 7315267629))) (node (node (lf 122891) (lf 16711688377) (lf 64329148555347) (lf 14630469667)) (node (lf 101715094462613) (lf 7181262859) (lf 3293443) (lf 15436636262)) (node (lf 30239724199943) (lf 14564384919) (lf 3227973) (lf 30239724199943)) (node (lf 167130062790700) (lf 106994141370980030466244642) (lf 3359103) (lf 167130062790700)))) (node (node (node (lf 106662426919046) (lf 92487031319405306755432466) (lf 127008761233574) (lf 15704653930)) (node (lf 1812127763) (lf 16912957596) (lf 139104664576213) (lf 136351119769646)) (node (lf 6107127819) (lf 50033618231379) (lf 3522847) (lf 128657491050586)) (node (lf 1515697) (lf 136903761928345) (lf 3473755) (lf 1515697))) (node (node (lf 1122313) (lf 1396146674501828630) (lf 1630362445917470762) (lf 126454038577176)) (node (lf 46731190542357) (lf 1859779) (lf 136905574121656) (lf 12482797626)) (node (lf 10537361549) (lf 8929188018558074372242) (lf 3522863) (lf 16108044394)) (node (lf 90068884478223274941366282) (lf 1810525) (lf 3539303) (lf 90068884478223274941366282))) (node (node (lf 11476787339) (lf 66524279136281) (lf 139104127639757) (lf 126454307012636)) (node (lf 100615582834835) (lf 127008023044231) (lf 3129472) (lf 126456722931776)) (node (lf 88521156264080) (lf 16443482325) (lf 3440955) (lf 88521156264080)) (node (lf 1360113478899417126) (lf 1135028616763703452) (lf 3178869) (lf 1360113478899417126))) (node (node (lf 96216999387275) (lf 1531963) (lf 134706483716307) (lf 1966115)) (node (lf 6789122479188201341064) (lf 129206375243915) (lf 3482023) (lf 1966275)) (node (lf 10846928735012479320070) (lf 972895731106496662) (lf 3342663) (lf 10846928735012479320070)) (node (lf 106114751783057) (lf 133056612294850) (lf 3473791) (lf 106114751783057)))) (node (node (node (lf 2617434119) (lf 133603213598867) (lf 136905372803303) (lf 16912613500)) (node (lf 5570256915) (lf 175930450911280) (lf 138555110105300) (lf 12214362166)) (node (lf 102814874558611) (lf 50033618214931) (lf 3309861) (lf 138553095848026)) (node (lf 1908921) (lf 1794139) (lf 3318163) (lf 1908921))) (node (node (lf 10268844169) (lf 101717107957911) (lf 130307900334251) (lf 136349643374616)) (node (lf 1237015) (lf 1745091) (lf 2072701) (lf 12483076154)) (node (lf 14832345237) (lf 6241820755) (lf 3277107) (lf 16242311282)) (node (lf 129204361715851) (lf 68725718605853) (lf 3342697) (lf 129204361715851))) (node (node (lf 13624500363) (lf 11511308765289750364184) (lf 138554573168844) (lf 136349911810076)) (node (lf 118209782161559) (lf 15638012103) (lf 1056889) (lf 136352327729216)) (node (lf 352291) (lf 47834326425623) (lf 3375425) (lf 352291)) (node (lf 792729753094504590) (lf 761945) (lf 3424633) (lf 792729753094504590))) (node (node (lf 95667176464518) (lf 172627285327898) (lf 134156727894194) (lf 100067235512366)) (node (lf 7969822190145161576584) (lf 14832738507) (lf 3211543) (lf 16644595832)) (node (lf 15503581351) (lf 5973401625) (lf 3490127) (lf 15503581351)) (node (lf 16174817457) (lf 958565) (lf 10470162460) (lf 16174817457))))) (node (node (node (node (lf 9518817198302440800262) (lf 63225610018867) (lf 1612345298024710182) (lf 12886081600)) (node (lf 720655664502898824) (lf 102816283967642) (lf 68727329415253) (lf 117659421818926)) (node (lf 3959660571) (lf 1062970472097464460) (lf 3391773) (lf 128657222615126)) (node (lf 127005875364007) (lf 12691900403601495457816) (lf 3424599) (lf 127005875364007))) (node (node (lf 10134610055) (lf 3825639475) (lf 136905372803273) (lf 102264782405656)) (node (lf 12013723795) (lf 581699) (lf 13872528070710125199448) (lf 126456051843126)) (node (lf 120409073868947) (lf 102158438020455122562727954) (lf 3244331) (lf 16643981413)) (node (lf 58827026571307) (lf 1558296054712647754) (lf 3514795) (lf 58827026571307))) (node (node (lf 1812062219) (lf 100617260679318) (lf 1062978719843958954) (lf 102265050841116)) (node (lf 47832447000599) (lf 1630279) (lf 1711438235534458972) (lf 136351925076026)) (node (lf 19193348110) (lf 7852433429) (lf 3424567) (lf 138555109113976)) (node (lf 3288703019) (lf 139103053766869) (lf 3539307) (lf 3288703019))) (node (node (lf 112160656171146) (lf 16711622839) (lf 16175136944) (lf 12885426211)) (node (lf 1253401) (lf 1663051) (lf 3195139) (lf 14631329882)) (node (lf 827445) (lf 14564384979) (lf 3547567) (lf 827445)) (node (lf 1450033) (lf 63229100089443) (lf 3375485) (lf 1450033)))) (node (node (node (lf 1204363) (lf 63225878437907) (lf 127558852821190) (lf 14630912090)) (node (lf 792721505079361672) (lf 16980123805) (lf 112434528969722038816768052) (lf 128654538260526)) (node (lf 3959644179) (lf 5033746447) (lf 3440927) (lf 138552827412566)) (node (lf 1515687) (lf 119311441666201) (lf 3211609) (lf 1515687))) (node (node (lf 13355901063) (lf 31339772796951) (lf 1925227) (lf 117657945423896)) (node (lf 7748434236364146507923) (lf 1630403) (lf 136905641238745) (lf 136351656640566)) (node (lf 1279072873654468628) (lf 133605092909203) (lf 3440943) (lf 133056342933606)) (node (lf 58827026554891) (lf 14698569931) (lf 3424615) (lf 58827026554891))) (node (node (lf 5033385995) (lf 66524279136309) (lf 1639378441399468076) (lf 117658213859356)) (node (lf 5838659591) (lf 12027736550504384708614) (lf 16980549853) (lf 117660629778496)) (node (lf 106113677893785) (lf 14832836821) (lf 3211577) (lf 106113677893785)) (node (lf 7315234829) (lf 139103053652125) (lf 3482023) (lf 7315234829))) (node (node (lf 3154239495) (lf 136902151184537) (lf 1666395641519816786) (lf 827427)) (node (lf 119307280507029) (lf 12175328519691862294538) (lf 3326211) (lf 15704342595)) (node (lf 56628540203047) (lf 14430134471) (lf 3260741) (lf 56628540203047)) (node (lf 12953460911) (lf 133606435250403) (lf 3383707) (lf 12953460911)))) (node (node (node (lf 1543626759) (lf 102816619585683) (lf 1908841) (lf 1966224)) (node (lf 3422740499) (lf 16913006748) (lf 139104933028053) (lf 138550143057966)) (node (lf 6107389979) (lf 63227757764691) (lf 3178789) (lf 16107913306)) (node (lf 1450121) (lf 1117012018962530504) (lf 3490139) (lf 1450121))) (node (node (lf 84122371432583) (lf 1396146674501730326) (lf 1630362445917274154) (lf 128653061865496)) (node (lf 86321931657363) (lf 178127595274306) (lf 136905573990584) (lf 13087752250)) (node (lf 14832345243) (lf 8929206032956583854226) (lf 3178801) (lf 133056611369066)) (node (lf 90068884532266470469812234) (lf 6241869909) (lf 3178857) (lf 90068884532266470469812234))) (node (node (lf 13624270987) (lf 35737953542169) (lf 139104396091597) (lf 128653330300956)) (node (lf 118207768879251) (lf 963880284776317062) (lf 8658067577) (lf 128655746220096)) (node (lf 105563922071704) (lf 16443416725) (lf 3506491) (lf 105563922071704)) (node (lf 1360113478899417102) (lf 1135028616763637916) (lf 3309941) (lf 1360113478899417102))) (node (node (lf 96216999387271) (lf 32439015923739) (lf 134706483716275) (lf 16241279011)) (node (lf 7969714099905612644488) (lf 129207314768011) (lf 3514795) (lf 16241279043)) (node (lf 10847144912192639614982) (lf 1777753) (lf 3162443) (lf 10847144912192639614982)) (node (lf 132504104607919) (lf 827491) (lf 3506559) (lf 132504104607919)))) (node (node (node (lf 4764917767) (lf 102266796662930) (lf 132506789404873) (lf 85772107743256)) (node (lf 5570453523) (lf 1441222253865271344) (lf 2039929) (lf 13087719478)) (node (lf 120407060603027) (lf 63227757748243) (lf 3326245) (lf 15435874405)) (node (lf 1908873) (lf 51133398278219) (lf 3375457) (lf 1908873))) (node (node (lf 110511187435657) (lf 100617327796375) (lf 129207851638955) (lf 138548666662936)) (node (lf 1677910035) (lf 1679561) (lf 68727329366109) (lf 126456320278586)) (node (lf 8117288054694580748428) (lf 7852433491) (lf 3309875) (lf 16644964472)) (node (lf 129205167022219) (lf 8389369941) (lf 3359083) (lf 129205167022219))) (node (node (lf 7453250302387237781643) (lf 12953526455) (lf 132507057856689) (lf 138548935098396)) (node (lf 118209782145171) (lf 13490512009) (lf 8658034753) (lf 138551351017536)) (node (lf 417827) (lf 1540279456911474758) (lf 3408193) (lf 417827)) (node (lf 96768768688294) (lf 1056861) (lf 3449251) (lf 96768768688294))) (node (node (lf 95667109314694) (lf 1414162721943142426) (lf 134156727763122) (lf 102266258800686)) (node (lf 7969822190145161560200) (lf 15906480331) (lf 3490073) (lf 16913031292)) (node (lf 12282290311) (lf 66526426882073) (lf 3162451) (lf 12282290311)) (node (lf 16174686353) (lf 1892455) (lf 1179683) (lf 16174686353))))) (node (node (node (node (lf 1138823) (lf 32439284424723) (lf 128108608643271) (lf 1179715)) (node (lf 792713258540826760) (lf 12953542813) (lf 68727329415221) (lf 119858445107246)) (node (lf 6107144219) (lf 614471) (lf 3490077) (lf 16107880534)) (node (lf 127005338427527) (lf 136903762043093) (lf 3473751) (lf 127005338427527))) (node (node (lf 11208351879) (lf 3825639445) (lf 16712081641) (lf 105563317338136)) (node (lf 14161207443) (lf 614467) (lf 13872528070710125199416) (lf 128655075131446)) (node (lf 120409073868939) (lf 133605092925651) (lf 3309867) (lf 16912449637)) (node (lf 58827831877675) (lf 1558296054712647706) (lf 3539297) (lf 58827831877675))) (node (node (lf 2885804043) (lf 1515577) (lf 129207784521898) (lf 105563585773596)) (node (lf 3691175955) (lf 6912925767) (lf 14020102025498824900700) (lf 138550948364346)) (node (lf 19193315342) (lf 14564368595) (lf 3473719) (lf 19193315342)) (node (lf 7315234859) (lf 139103053766861) (lf 3178861) (lf 7315234859))) (node (node (lf 1171471) (lf 136901614297241) (lf 132506990739632) (lf 1597475)) (node (lf 48932092846103) (lf 7181393995) (lf 3227907) (lf 1597541)) (node (lf 1315106070263595042) (lf 119311441748119) (lf 3178821) (lf 1315106070263595042)) (node (lf 35737416622125) (lf 106993846205060452603936802) (lf 3391869) (lf 35737416622125)))) (node (node (node (lf 1597579) (lf 92484965266054652776169490) (lf 127558852821158) (lf 1179749)) (node (lf 1204243) (lf 12886425756) (lf 139104933028083) (lf 16107552814)) (node (lf 6107127827) (lf 183623408467982) (lf 3473695) (lf 14630559834)) (node (lf 1368201) (lf 136903762043033) (lf 3359067) (lf 1368201))) (node (node (lf 13356032135) (lf 31339772698647) (lf 58830516477995) (lf 119856968712216)) (node (lf 1220629) (lf 1663171) (lf 136905641238713) (lf 138550679928886)) (node (lf 1279072873654468620) (lf 133605361344659) (lf 3457327) (lf 136354877866086)) (node (lf 58827831861259) (lf 14698504347) (lf 3457383) (lf 58827831861259))) (node (node (lf 11476770955) (lf 35737953558553) (lf 139104396091627) (lf 119857237147676)) (node (lf 5838921751) (lf 127008023060679) (lf 16980484317) (lf 119859653066816)) (node (lf 106113677893777) (lf 16443449557) (lf 3359035) (lf 106113677893777)) (node (lf 1433647) (lf 1135028616763703500) (lf 3391859) (lf 1433647))) (node (node (lf 122887) (lf 16711622809) (lf 1666395641519816754) (lf 15435874339)) (node (lf 101715631349911) (lf 129207314784459) (lf 3350935) (lf 15705071722)) (node (lf 56628003266567) (lf 14430134423) (lf 3293509) (lf 56628003266567)) (node (lf 11879702673) (lf 128658297348290) (lf 3408255) (lf 11879702673)))) (node (node (node (lf 2617368583) (lf 133603213631667) (lf 197919140266084) (lf 16241524850)) (node (lf 5570224147) (lf 1581121) (lf 136355885498580) (lf 102266795671606)) (node (lf 50031738707987) (lf 63228026200147) (lf 3195173) (lf 133055537627226)) (node (lf 1908913) (lf 977398781112287384) (lf 3539291) (lf 1908913))) (node (node (lf 10268778631) (lf 1396146124410372118) (lf 1630361895557480490) (lf 16107372568)) (node (lf 117108525703317) (lf 1646787) (lf 136904768684216) (lf 117660227125306)) (node (lf 10805813397) (lf 1744981) (lf 3244337) (lf 136355146301546)) (node (lf 102816082649227) (lf 8389369947) (lf 3211625) (lf 102816082649227))) (node (node (lf 11476885643) (lf 66524816023605) (lf 138554573168874) (lf 16107405340)) (node (lf 100615582834823) (lf 1035937878814244998) (lf 1056893) (lf 16107700288)) (node (lf 105563922071696) (lf 9003002018649834406036) (lf 3522875) (lf 105563922071696)) (node (lf 1360113478899384334) (lf 1794263) (lf 3252619) (lf 1360113478899384334))) (node (node (lf 79174434898054) (lf 172627285393450) (lf 134706483585203) (lf 16643981347)) (node (lf 7969822190145161576596) (lf 981896882577490058) (lf 3547567) (lf 16241942642)) (node (lf 12282355879) (lf 5973401685) (lf 3342667) (lf 12282355879)) (node (lf 132503030849681) (lf 860261) (lf 3539327) (lf 132503030849681)))) (node (node (node (lf 10134560903) (lf 133053390700723) (lf 16175145191) (lf 10200834072)) (node (lf 10134659219) (lf 12953460897) (lf 66528306077785) (lf 117659958689846)) (node (lf 102814874558603) (lf 63228026183699) (lf 3309863) (lf 15704342629)) (node (lf 1044936280432230536) (lf 51133398278171) (lf 3408225) (lf 1044936280432230536))) (node (node (lf 13490069641) (lf 101167352135846) (lf 129758144512202) (lf 10469269532)) (node (lf 1677910023) (lf 1745097) (lf 14020102025498824900700) (lf 128655343566906)) (node (lf 1812127759) (lf 7852466261) (lf 3326259) (lf 16913399932)) (node (lf 102266259726474) (lf 6241820701) (lf 3391851) (lf 102266259726474))) (node (node (lf 86321394720907) (lf 106115288719513) (lf 16175169768) (lf 11677319203)) (node (lf 118209782145159) (lf 15638143177) (lf 1056833) (lf 14362001475)) (node (lf 811043) (lf 1540279456911474710) (lf 3440961) (lf 811043)) (node (lf 96768768688270) (lf 1056857) (lf 3539321) (lf 96768768688270))) (node (node (lf 79724190736521) (lf 12550824107) (lf 133605831098546) (lf 105564793733166)) (node (lf 1269787) (lf 15906611405) (lf 3244315) (lf 119861129461846)) (node (lf 15503646887) (lf 8120901717) (lf 3277139) (lf 15503646887)) (node (lf 132504104607889) (lf 1612345848116297798) (lf 11678122030) (lf 132504104607889))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x156c3a3c5ed0a11 0x1d2e2ee852c8e93 0x156a3a6c3830c65 0xe0c31b474f8bda) (w 0x4540a147518e7a 0x158e27b85628ea7 0x176a3a6c74d0e5d 0x1d5e2af87558bba)) (q (w 0xb0a3acc3ed0819 0x17b4294475b871a 0x1d7e2ee85a08ebb 0x1d1c2ce45db8bb6) (w 0x134a3b1c1470ec3 0x176227cc4f90bd6 0x17b42f547658bda 0x1da6269859d0ecf))) (q (q (w 0x146a2a7c5ed0a9d 0xad40b3856f0b36 0x16be27985ae8ed7 0x634120476d880a) (w 0x17623b8c2450edf 0x1dce26987678ece 0x1502294c74f0a51 0xacc21f47658eca)) (q (w 0x13dc2894775855e 0x1dde0dc81e28a27 0x1de606b81830485 0x1dee38a83b90cad) (w 0x13d43bec5f509a5 0x5a4122477f8a22 0x4540a24781880a 0x1e160d581d48f07)))) (q (q (q (w 0x14e23c3c21b0025 0x59c10885150bc2 0x1e2612882308a73 0x156a3c5c0c1028d) (w 0xa6413b878d8a9e 0x113c22f478f89ae 0x1e4e0c2840e8f23 0x11f23cac38f096d)) (q (w 0x113c21f4797891e 0xa6c3a481468f33 0x1b7414386c68e93 0xa3414586b08f37) (w 0x1094258479b8f36 0x1e7e37080128f3b 0x15842d1c5a50b45 0x1e8e2e685788f43))) (q (q (w 0x15ea3d2c1fb0541 0x13c42a2457b8b4a 0x179c2f4855c8f4f 0x47409080128f53) (w 0x4862f6858e823b 0x15423d5c4f50aa9 0x1ebe28587ad8bd2 0x1ac23d5c7ab0b29)) (q (w 0x1b9400947b189be 0x1ece37e80128dcb 0x4a3dac6cb0025 0x17c426947b78d6a) (w 0x1d6e1c4875a8f73 0x15023ddc4f30a5d 0x1d5c25447bd8bda 0x1efe10082788eaf))))) (q (q (q (q (w 0x14343e0c5dd0b09 0x160a3e2c3610f87 0x1e9c28647c78bda 0x1f2e34e80128f93) (w 0x134c29785cd0be5 0x14ca3e7c1d70f9b 0x944385453389ee 0x9123e8c6cd0d3e)) (q (w 0xf1c16147d3830a 0x1a7c1bc86ac8fab 0x1f662f485e68faf 0x12d227ac4f50a21) (w 0x178c28b47db871e 0x90228bc1670a9a 0x159c15a454d84ce 0x59c277851c8fbb))) (q (q (w 0x147624784b489df 0xa6a3efc191096d 0x6e40ee47a18f42 0x1f8e22a845e8fc3) (w 0xd823f2c1b90885 0x123c23d47e78f82 0x1fae1f684408fd3 0x11fa3f6c5e90b21)) (q (w 0x135436d47ef87da 0x106c39f47f189b2 0x16b420147f38e62 0x1fde24784b08feb) (w 0x1fd23fcc7a30a1d 0x106c38144f189e2 0x115423147f58e0e 0x137c26d86da8ff7)))) (q (q (q (w 0x1ffe26d86ac8ffb 0x51a2a2c74b0a89 0x13ce29784f30a1e 0x1042297c7c5028d) (w 0x6140f1474b830a 0xa6c3a785ea9003 0xacc209480389a6 0x145c12d4805855a)) (q (w 0x1a0c009425b8e4a 0x201e26d872e8a2f 0x75a404c1b703bd 0x644232480b89e6) (w 0x203e0f681e0901b 0x16942fa481182ee 0x51a288c5110beb 0x136c39e48138efe))) (q (q (w 0x34c10a8240902b 0x206616f8464902f 0x206e34283790d25 0x119240ec5ed0b79) (w 0x2086255881f882a 0x1742411c1ab04f5 0x11bc2a985d18bba 0x13c0298082904b)) (q (w 0x209e2248462809f 0x1192414c44908c1 0x1d3c2de482b8336 0x1ea414c45bd8532) (w 0x118c39d474f8986 0x20be2ad8298905b 0x7623c6c78d04f1 0x178427045458a8a)))))) (q (q (q (q (q (w 0x59c00285151063 0x20d60d281ad1067 0x173a41bc3830951 0x79423145cf8bd2) (w 0x20ee0d581d89073 0xa6a41ec44908bd 0x12294c1d50a52 0x1302270c4e309c2)) (q (w 0x1d9425544e38902 0x17a42954765846a 0x18ea2a8c5510a57 0x1a4a41fc24f04a2) (w 0x19fa420c6c50356 0x762421c67b04a2 0x13dc2ab484582da 0x155e22484c489ef))) (q (q (w 0x20da423c4830985 0x5b4202483784a6 0x212e1e084be9093 0x16602b8059088d) (w 0x1302426c4490881 0x154223484f8892 0x113c220485180a6 0x215622784d090a7)) (q (w 0x215e36582510df5 0x1f5242cc20908e1 0x17342e047d5878a 0x2176104827890b7) (w 0x16fa42fc1ab0869 0xb840cf48618bd2 0x218e27b827685c3 0x8c2295c52b0b7d)))) (q (q (q (w 0x79423245bf82da 0x15f62f0857c90cb 0x120425448678ace 0x21ae20a83fe90d3) (w 0x67a2bac5e10ae9 0x1b5a436c2dd05b6 0x94c36d486f88ca 0x16b62ee85ac90e3)) (q (w 0x21ce36983e50809 0x120424184b10db5 0x117c0cb846290eb 0x21e624c84b090ef) (w 0x12d243dc2010509 0x10d243ec4b10336 0x18ac009487f90b6 0x1441885669103))) (q (q (w 0x81c4194567856a 0x133424d48318406 0x221610b82449107 0x119a443c2170509) (w 0xd3c268488983ca 0xfe01f82c29117 0x223626b84df0db9 0xf523d0c7a107c1)) (q (w 0x1dc21e9c3d30582 0xd4c23c43d5842e 0x10ac1c584b0911f 0x37406f80129123) (w 0xd140e6876a9127 0x4bc26184c504ae 0x140c2f28299025a 0x1d841f041cd8ab6))))) (q (q (q (q (w 0x30c0a147618286 0x225e10b847e912b 0x51244cc5e90a15 0x1d9c254489b8f5e) (w 0x1da41f0476789a6 0x227e3f685ee913b 0xedc450c4d3074a 0xba42b348a389ae)) (q (w 0x137408381cc914b 0x229e1f68478839b 0x41444a87af04f5 0x8cc3e481469153) (w 0x22b626c82989157 0x1d5e26e87570531 0x11c2457c2ff08b1 0x1182458c43704ea))) (q (q (w 0x106c23248b383f6 0x226644c8590916b 0x22de08a83a90ea6 0x22e618d83130acd) (w 0xa7425581e5103d 0x41c1d4481f84b2 0x22bc22f48bb85ce 0x17042e68592917b)) (q (w 0x170608281428b27 0x2254061837b0f89 0x23061db83a8917f 0x512461c2470951) (w 0x1c4288c4d30a22 0x231e229843e918b 0x116a464c21708f5 0x11e40c584650996)))) (q (q (q (w 0xafc16d8331081e 0x232e1f6844105aa 0x233620681910825 0x210c14c48cf87da) (w 0x19041ea82870cfe 0x230408a81070cfa 0x17a42f6855d0b1e 0xedc25f85e70bca)) (q (w 0x124c349869509b6 0x11e416184810922 0x232c1b682cf06e2 0xbcc2248687119e) (w 0x111c22082e505ea 0xbce00683ed0d06 0xbcc23f81bd0439 0x1882179c00d07da))) (q (q (w 0x2ec06083730712 0x8042a482328abb 0xd3c27e847d0b4a 0xe0c129837301d2) (w 0x19ec2ae862101c2 0x13f6100847c81d3 0x34074803b0bfd 0x1a0c17982d70066)) (q (w 0xee4320403387b2 0x17fc2ce805f07c2 0x150403385ed00ba 0x10ec10082331156) (w 0xdd41a7847908fa 0x13f2074c0c106e6 0x152425482330902 0x16242f685a50bb2))))))) (q (q (q (q (q (q (w 0xb1c1be83610b06 0x38406080e90d0a 0x94c179868b001a 0x4b2074c67b0c42) (w 0x50c28485ed0a06 0x2dc32081070772 0x1dfc0a140af815e 0x1426320810709fb)) (q (w 0x2be05780fd0296 0x19c23e82011155 0x17c09e808506a6 0x91c07580ef0a12) (w 0xcc2ff867b015e 0x19ec1c483730aba 0xbcc16b868701d2 0x119434740338d06))) (q (q (w 0x3a63e48232815f 0xf62075c44f0d29 0x7fc33f40338066 0x12cc123823281df) (w 0x15242d883ff082a 0x14261b085890b4a 0x18822a0c2010cf6 0xb1c2a08391018a)) (q (w 0x21f41ba83870d0a 0x124423c847d07c6 0x1a3a2a0c68b0cf6 0x163e26a80eb81d6) (w 0xd842c2875f07c1 0xecc163881b019e 0xcc1eb83b10d0a 0x1a2c2a086930b1e)))) (q (q (q (w 0x3aa019c67b05e6 0xe1c43e454189ae 0x157427e475f8922 0x188406285088f93) (w 0x80443e83750722 0x19ec345849108fa 0x1f163e281428a13 0x206c07f88cb819e)) (q (w 0x1a1416385090d0a 0xf8c07f867b0f92 0xb5c0198057088e 0x1f26179868b0d06) (w 0x1d7c34282c70a11 0xf8c3e4858f0d26 0x1a2c0198057088e 0x17c02e403385e6))) (q (q (w 0xee42ff80670c82 0x1dfc21d889d028a 0xd3c33e8479022a 0xf5c343837307aa) (w 0x14260de888685e7 0x2ec1b9837505e5 0x1dfc33e81150286 0xb5c1eb86870a12)) (q (w 0x103a179c0330d06 0x221e0bf87c9883e 0xfb423c849308b6 0x15c415a48cf8582) (w 0x2fc05e85668ae3 0x2ec1b983890c42 0xcdc344865f0d02 0xb5c17980ff09fa))))) (q (q (q (q (w 0xcc46780410d06 0x22741db80ea85e7 0xd341d883d881d7 0xe26179849110fa) (w 0x2272468c39b07b1 0x1a1c1d888d38766 0xe2440d88d111ab 0x22fc310438985e6)) (q (w 0x3fc248887d0722 0x235e467868b058e 0x16942d881730809 0x1604192835d0b12) (w 0x13b42cd85590a3e 0x334064800509d6 0xe6c3e2865f0d02 0xb1c07f804107b2))) (q (q (w 0xcdc234881b0d0a 0x15c22383e30456 0xe2446b88cf0d16 0x150401982f30d0a) (w 0x1062f784d28067 0x130402bc5e70bd2 0x124c34986950b1e 0x10e423c84810922)) (q (w 0x204a019c4490066 0x17d42c442f380ce 0x17d61b0838989a6 0x188406288cf858e) (w 0x21f434583750722 0x1d7c23c868507da 0x10ec14248d78922 0x19f407f878708fe)))) (q (q (q (w 0x15743bf87530286 0xcc1eb82d70d0e 0x1dfc3a9455d8d06 0x235607588d491b3) (w 0x167c1f048db9036 0x227246ec5e70bd2 0x47432088df8782 0x1a0c40d88d10d0e)) (q (w 0x2a423e84930d2a 0xcc009855d11b6 0x6fa054c8d70d06 0x235e23f84470f0e) (w 0x224e44982d706e5 0x16941be858906c1 0x2ec069877d0c42 0x1a0c0098219015a))) (q (q (w 0x236c051877091b7 0x1a4c4498685058e 0x11f41a7849106aa 0x1504054867b0432) (w 0x4c46b83ed0d16 0x1f9a054c6830066 0x134c2f8881b019e 0x1a2c2ae8685058e)) (q (w 0x163c00982190cf6 0x11e423f84910d26 0xcc05486830872 0xf5c16a88cc8abb) (w 0x2a421c82f70aba 0xce16086830066 0x1a54054c28b0c81 0x22fa2aec3b70772)))))) (q (q (q (q (q (w 0x234434383b101fe 0xd343108685058e 0x12443af887d0722 0x2ec07b47e78d16) (w 0x15c25f48938c42 0x90a46bc3b711a3 0x23860be88db84c6 0x179e2f385e90bdd)) (q (w 0x21c045814b00c9 0xa434785ff03fa 0x188406c83730046 0x1a1c07583750706) (w 0xcc00382c107ae 0x238e07b862081d7 0x91c05d817d0485 0x17642c284a906c2))) (q (q (w 0x17ac2f885ed0bba 0x23822f5c48109a6 0x22fc31088e181ae 0xb1c33d88d501fe) (w 0x33c2fa48d58d0a 0xb1c40d88d511cb 0x1f9c34980eb0d0a 0xbda075c68b0066)) (q (w 0x1a4a3f3c2c10d06 0x17ae23c84910bd6 0x210c1e082870c81 0x17642f284a9098e) (w 0x33c1b085830bda 0x206c2f5867b043a 0x1f9c1eb8685058e 0x124424986930d2a)))) (q (q (q (w 0x10e423c847f0902 0x1c224868b01d6 0x1f22075c0330012 0x103a263c45b0302) (w 0x124c2634583805e 0x131e16083ed08f2 0xcc263854101d5 0x3ae1f184468067)) (q (w 0x1312263c0db0c41 0x16942c445418f52 0x134c2f384c48b13 0x17ae27b85f68bcf) (w 0x22b22f6c4d304fa 0x152a3d4c5a70ac6 0x8cc2fb854b8aca 0x207c33f456589a6))) (q (q (w 0x1f9e12382a08f93 0xcc16184510d1d 0x17cc26940338d06 0x239e133862091ab) (w 0x12aa474c0cf0285 0x64c12148eb8ee6 0x23be1c4835c91db 0x2294187813f0755)) (q (w 0x15e41b180cd0192 0x17742e685910b0a 0x17bc2f885f30bd2 0x197c34082c709a6) (w 0x1a1c19b83110d12 0xb0c19386850652 0xcc341868f08a2 0x21f434945798d16))))) (q (q (q (q (w 0xd1c1a585790b1e 0x1a0c34784510586 0x29c12045798066 0x103c0c684b68b0b) (w 0x5fc207458f8846 0x19ea2e6c4230b23 0x15ac15a45dd91ce 0x17be06782328ad7)) (q (w 0x1034207802f05a9 0x17ce20d84b08be3 0xc9c1f6841f0be1 0x1a0c34784510586) (w 0x1342019c5790066 0x45413e4579891e 0x23c6162837291cf 0xea2479c4810985))) (q (q (w 0x15bc15a48f5822a 0x23de24d84788adf 0x117a47cc41907fd 0x135c44e48fb884e) (w 0x2a433e48fd876e 0x21da054c115020e 0x240634788ff8066 0x19fa433c8670569)) (q (w 0x105422f49038536 0x1652483c3ff120b 0x17ac26945958b4a 0x24261ba889c8bd7) (w 0x1342485c34d10f9 0x1ea41f043c5878a 0x10fc02d82f68f53 0x17ac13c490d8882)))) (q (q (q (w 0x210c12c84c6921f 0x134434a44c78cfe 0x244e1d983b71223 0x9da48ac0bb06e5) (w 0x227c1d349178402 0x9fc0df489f89a6 0x246e20d845e9233 0x2476120802b047d)) (q (w 0x12d248fc27b0cf9 0xacc1f8492184c2 0x248e05080b887e3 0xb52198c2b10661) (w 0xac419a42d5855a 0xbde15782f6866b 0xb5a199c2b10665 0xabc17c42d7855a))) (q (q (w 0x220e1a9888285f3 0x105a0d9c15b0365 0xa94166441787ee 0xbb615382ec859b) (w 0x10620dac15b0369 0xfec246441987ee 0x84e0ae8212891b 0x83a108c15d0421)) (q (w 0x5640b9420f82ba 0x11361fc844c82e7 0xc82192c2a90649 0xaa419143218552) (w 0x6c60ad81b08647 0xfa20bac15902e9 0x57c1f343e982be 0xfae0af83ea87cf)))))))) (q (q (q (q (q (q (q (w 0x14e241bc4db106d 0x19dc12d453982ba 0x20d60ad883484b7 0x1e82452c2a71149) (w 0xaa445c47a189be 0x249626c88029173 0x12275c4eb0009 0x139400244ed89da)) (q (w 0x139e273800489cb 0x59a002c4e90009 0x14640b344e98a2a 0x59e28d81668a2b) (w 0xad228cc5690569 0x17dc26942b58ada 0x14162f4850489a7 0x148a283c5a50a0d))) (q (q (w 0x178c272451b8bc2 0x14662f1851889cb 0x1452273c5d709cd 0x175c2b545158bae) (w 0x162e580048a47 0x13aa15ac5cb0569 0x166c2b744eb8b36 0x14062ac85008ad3)) (q (w 0x14fa290c5590a41 0x1564276453f8ab2 0xfa615583e889db 0xfaa1f3c2ab07cd) (w 0xfd41f443eb8556 0xf9e1fa83e687d3 0xfba1f5c3f507d5 0xacc00945598566)))) (q (q (q (w 0x15b633380128ad7 0x4a2b7c2a30025 0x1bac009459b8dce 0x172e37b80128b4b) (w 0x4a2ebc6f30025 0x1bec00945e18c96 0x17a637780128bc7 0xc3a2fbc6090025)) (q (w 0x1e8c1d58363027e 0x1ee446a87ed0f82 0x116443b464b8082 0x1b9e22488768ccf) (w 0xb5a375c3ef08f1 0xb9c1d549278052 0x1fb40204929822a 0x228617388a09257))) (q (q (w 0x11ea496c2ff08c5 0x130a497c3310156 0x704142493180ae 0x24d627c855a9267) (w 0x14f249bc8990289 0xb1c1ae453d89d6 0x24ee22a88769273 0x11fa447c349111d)) (q (w 0x13b249ec47b0696 0x24fe0a380cd0192 0x22ea4a0c2c90acd 0xeec45d492b9256) (w 0x25161f184309287 0xcc22a0c5410535 0x24d414e4331814e 0x226e44d827a928f))))) (q (q (q (q (w 0x11f24a4c4ed0b01 0x2536100894b8622 0x22f24a7c2530ecd 0x7942a048bd8836) (w 0x106c22f84650892 0x254622f868e8a83 0xea44a9c31f1149 0x112425f4955874e)) (q (w 0x25662b1829892af 0x131249ac9350531 0x1f0c0a0495b904e 0x131c12c88e292bb) (w 0x4a471c67f048e 0x15a42dc495f804e 0x258e27685ba92c3 0x1d1c3aa855b103d))) (q (q (w 0x23a42ee49658a1a 0x259e24084b48bbb 0x244624084831221 0x21224bc49709a1) (w 0xbe402a8089032a 0x19042ff8063060a 0x115434383b30772 0x95c3b54085913a)) (q (w 0xa3421a867f034e 0x157432084490cfa 0x1a0434483b91226 0xff420b476b8cbe) (w 0x146423c85b707de 0x124c3b583a50622 0x129404282c3066e 0x1d9c3aa87ed10c2)))) (q (q (q (w 0x1a3417387b90082 0x1a1c34086890d06 0x1a4434989010d22 0xd7408b8940810b) (w 0x11e4100831104f2 0xb0c0d783e3127a 0x115433e84350862 0xd0c489855d0892)) (q (w 0x197c34086890d06 0x113208bc2e70902 0x10dc20bc431038e 0x148c1f185c9089b) (w 0xe94188831308f2 0x1f043f68861022e 0x134c3dc804109ee 0x1a54340868905ce))) (q (q (w 0x23fc34641178902 0x1a1c3428085022e 0x2512042c6910d2a 0xc9c48984790892) (w 0x1a0c3f182c30926 0xf8c2498478822f 0x112422a84310586 0x45c1d2831108be)) (q (w 0x1fb443084a5082a 0x1a0c3dc80410eaa 0x107c22f411785ce 0x25623b5c4550b6f) (w 0x19fc31085c504b2 0xa341f180b70862 0x244c23c83570892 0x1dac1618493064e)))))) (q (q (q (q (q (w 0x1a0c1d983b90c82 0xd5e4338322816f 0x25061d488ff8136 0x10c42e18595074a) (w 0x45c34845c38892 0x45c480868c822f 0x1baa08bc6910d26 0xb0c1738327016e)) (q (w 0x244c42a84550d1a 0x16da375c6830766 0xf8c1f782e70b86 0xc9c48084790d1a) (w 0x1bac49d82c3066e 0x2141ac81170902 0x1a0434486830d1e 0x1a4434a86870d26))) (q (q (w 0x12c04984ec822f 0x170e17384350756 0xd741af82c90ae2 0x1043e087ed10c2) (w 0xb0c34683370f72 0x1a0c2248455089e 0x1bae32f86810d12 0x91c12c889306bd)) (q (w 0x19fc3dc87670f82 0x24443208355051a 0xecc1dc8913092e 0x1a4c18c86eb08d2) (w 0xd7418383a48dd7 0x1ee402087c10fda 0x1a1418c868f0dd6 0x1d9c14688e2874b)))) (q (q (q (w 0x244c24b891106aa 0x215603785668dd7 0x1034162830f008e 0xc7c23584a5082a) (w 0xf9434580a90756 0x1a242248431086a 0xfcc173865f0d02 0x11ae3418469085a)) (q (w 0xecc34984690dd5 0x1a32375c3b90c82 0x1bac235c44f08d6 0x1d543f688610af6) (w 0x1a4c3dc80410efa 0x22741d2868f076a 0xf9421843a58d2a 0x1124227868d05ce))) (q (q (w 0x1a1c1d281168dd7 0xe9614c867e822f 0xf2e1e583cd0585 0x1a3417380a90751) (w 0x7fc48140a9889e 0x118c2ff889383ca 0x244618888a091c7 0x158c34780a911c5)) (q (w 0xf6c02087ed09a6 0x2a608b86950d0e 0x2a208bc34d1115 0x2184235488b9212) (w 0x1042bd85950eaa 0x125a235c77d0f72 0x1a4c234846b022e 0x16f4218446b86ea))))) (q (q (q (q (w 0x11e431083e304b2 0x19fc04286830eb6 0xb9c2498347051a 0xcc22a868d0586) (w 0x1a1c34986830892 0x21634a869106ea 0x59c12081a7122d 0x210c12b84c70ad2)) (q (w 0x134c3b384f7048e 0xa34480867f0d1a 0x45c33e8481072a 0x1a44042855d1226) (w 0xed41dc864108d6 0xdd4347888b0766 0x197c34086890152 0x21634a86870d26))) (q (q (w 0x238a054c8b10755 0x211c34a4395889e 0x134c2b1868f072a 0x1a3434980410fb2) (w 0x51400a8954872b 0x52c320810709fa 0x11ae32f86890bfe 0xb3c2dec41d0819)) (q (w 0x1a2c1f2844c9117 0x218434780851116 0x11a421683f30082 0x1bc276444d8d06) (w 0xe6c423844c9163 0x1a4c17380410fb2 0x11ac1ca85230b92 0x206c1bf83830c42)))) (q (q (q (w 0x165427a86810d12 0x20f21cac6930efa 0xe5444e444d882a 0x11ae1f3846e872b) (w 0x18822e4c3db0729 0x17fc0a5814f0f92 0xfcc345888b010a 0xe6c341844f0dd6)) (q (w 0x1bae349869508d2 0x21424bc2bf092d 0x1f2634a85ff0296 0x3be231881f01dd) (w 0x1bac3e486210bfe 0x1bae34984690736 0x112422785c30d19 0x18822e1c65f0d02))) (q (q (w 0x2142ff814b01de 0xb242b885c3092e 0x1a1418c835f06ba 0x158c3aa88610dd6) (w 0x1ee402085890b2a 0x1a04344877d09a6 0xecc34984690736 0x1a541dc8641076a)) (q (w 0x17243478395076e 0x1043f68940810b 0x1a0434482e71142 0xe561f6888a81df) (w 0x228c460809b0645 0x16a41f583ff060e 0x127c15a85690afe 0x16b43f687d9097e))))))) (q (q (q (q (q (q (w 0x1a0434487b90082 0x1a2c22786950892 0x3bc3468033072a 0x3be348837906fe) (w 0x238a191c2db08bd 0x1a3c07784d30ac6 0x3be34980851036 0x19fa1cac3950065)) (q (w 0x125e0f281ff053a 0xc3a077c0ef1139 0x127e1648361002a 0x3ba2e1c3ed087d) (w 0xc9c23c45c987b6 0x2dc161834f0dd7 0xb9c21883e31116 0x1a0c22483950d1a))) (q (q (w 0x2de1db86950ed6 0xb3c1cac17f0821 0x1d9c161841f1086 0x244c14684810926) (w 0x1a0c0208861016e 0x1a543b583b90c82 0x2143488693076e 0x2de077868f0b92)) (q (w 0xe92375c4930dd5 0x134c2b18695051a 0x52c01e80fa8f93 0x131c12c8621071a) (w 0x1f2414682470cfe 0xfbc37582c30bfe 0x1a44341844f08aa 0xedc34a83b90c82)))) (q (q (q (w 0x1054444829a871b 0xa34240867f094a 0x158c3aa838d1226 0x1a3c05b84d30f72) (w 0x1a541dc86410d26 0x172404280ef076e 0xfa42b485a8816f 0x113c34682e70862)) (q (w 0xed434086890892 0x3bc34783b70d2a 0xe360208861010a 0x107c42183230729) (w 0x120424987670586 0x1a0c1c68913051a 0x1a443b583b90c82 0x1a3c34583b70d2a))) (q (q (w 0x1a4c04280ef0b92 0x11c2ae891e810b 0xe7c24f830f1172 0x1f042bd835d073a) (w 0x134c3dc877d09ee 0x2dc3428085058e 0x1724077865f0d12 0x2de0bf8242810b)) (q (w 0x13b4175806b061d 0x113c34680cd0ae2 0x3be32f86810d12 0xe3634086890569) (w 0x15fc19284830981 0x11240778695071a 0x1df42bd80410fb2 0xd741b080970676))))) (q (q (q (q (w 0x3be16387b90f82 0x12041cac9050949 0xe521cec69309a2 0xc941ce86950906) (w 0x25c077838d0afe 0x1d541ae83610676 0x1a4c16387b90f82 0x206c34283b3010a)) (q (w 0xe3620f846481df 0x158c34585ff1126 0x25c192439589a6 0xe521cec35d06c2) (w 0x10743ac40ef81de 0x10c434640338066 0xe7416283070066 0x1f742d4857d07d2))) (q (q (w 0x1a2c34086890ad2 0xe72019c6910892 0x16641e1439590ce 0xc4423c43c38a46) (w 0x3be077868e898f 0x11bc236809d0641 0x1144177843e813b 0x148e0ff82a08643)) (q (w 0xf5c3434599829e 0x227407780850b93 0x190620e879081df 0x211a3e4c8dd0985) (w 0x206a41ec0410fb2 0x3bc042868707ae 0x104c16d840e810b 0x206e185836081df)))) (q (q (q (w 0x159a421c3c107c1 0xbec486486780d6 0xa122e1c3ed0b86 0x1e4434748898442) (w 0x22e616f87909127 0x130a46ec31106b9 0xeec0e648e38946 0xeee4ab845e839b)) (q (w 0x1d9a482c45b087d 0x85c11f49178902 0x3f404f80b8923f 0x794414409f81f6) (w 0x145429281b281fb 0x1496227891a8367 0x10c2414c0850d1e 0x7fc2314941897a))) (q (q (w 0x25561118244928b 0x255e04288bd0d1d 0x91c4b4c3750969 0x119a4b5c299113a) (w 0x12dc2648247092e 0x1a3c2ff84250962 0x2141d9889d06ea 0xd8a24bc4d30ac6)) (q (w 0x219a4b6c31d0192 0x25b41ae830f062a 0xb0a24fc2c7093e 0x17c21c3c38b070e) (w 0xb0a433c40d05b2 0x240a4b7c3930722 0x134c0f281ff0ac6 0x1a3c04288b50bfe)))))) (q (q (q (q (q (w 0x25c613682a09207 0xc3c1bb806b10a9 0x127e163896d093e 0x13449f857705d9) (w 0x1a2424f8309028a 0x1a14216865f0d02 0x1e8c27a868707ae 0x1ee446a877d0f82)) (q (w 0x15de34889030d16 0x215615f842510f1 0x12da43cc4530585 0xf5c2f8490384da) (w 0x1a0c347841b10aa 0xf5c43345f1810a 0xfcc2f880850836 0x117a2f8c68f0d06))) (q (q (w 0x1a542588481109e 0x25ce1eb8684909f 0x213c20a83ff058e 0x13e42f283e5010a) (w 0x17c434587b90b5a 0x272427c68d0d22 0x23e416383071282 0x15a43ee85b90afa)) (q (w 0x16b41f2889d077a 0x10443087b90ba2 0x1a2c347884f06ea 0x1a0434486950be2) (w 0x1a1c3488085093a 0x127a04ec5770d1a 0x177224fc5890af6 0xb941d880ff112a)))) (q (q (q (w 0x12042368311093e 0xffc20a84b70962 0x197c3408689058e 0x1df4042897309ea) (w 0xf943dc85d10b5a 0x1a44042858f0d16 0x15dc346868307e6 0x1f8c1c345dd8d0e)) (q (w 0x1a0c347841b10ce 0x13ac28f45f1810a 0xd84175801b02e6 0x127c202896d11ca) (w 0x197c3408689058e 0x1a3a0b9c58907ca 0x5cc4b9449f88aa 0x1a2c3be87b90b5a))) (q (q (w 0x2742ee83750be2 0x1a0c1f986870d22 0x23e204ec5770d1a 0x5cc1bb85690b72) (w 0xf943408689058e 0x1df43dc85ad12e6 0x21424e89570d16 0x1f520b9c68d0d22)) (q (w 0x15dc04e8173092e 0x231a04ec6870d06 0x1744236417385de 0x64c232446d8f72) (w 0x17cc24083ba892f 0xedc02b86950836 0x1a3c042809d0d2a 0xb042ab890c80af))))) (q (q (q (q (w 0x13e42f2839b0d06 0x259c26143bb813a 0x19fc14e851f848e 0x114423181e503fe) (w 0xedc34183bb0586 0x1a3c27c85e50ab6 0x215404e80850bfe 0x21402b83f10d1e)) (q (w 0x99425b40578d2a 0x12da2abc4230777 0x113c21384610326 0x21402b868f0aef) (w 0xb2c025856680af 0x177620d868e8b73 0x120425f844912a1 0x2122f8c4b1097f))) (q (q (w 0xc7c27645dd8bba 0x15c433e80a9035e 0x1a0434483b50aba 0x6c2054c4370cbe) (w 0x12c2758527022a 0x2a445083a9063e 0x10dc21882cb038e 0x177434583e507fe)) (q (w 0x16542d685d110c2 0x1a043be87b90082 0x1a3417386910cbe 0x6be20a809d00ae) (w 0x82433d82610749 0x12dc240824708de 0xf942ae867d0962 0x156c2e8858f0d16)))) (q (q (q (w 0xfcc34884f90f72 0x27402b868d0d06 0x163a0d8c1af010a 0x21402b868307e6) (w 0x9d4142867c838f 0x12c4240846f0402 0xea421b80ff0342 0x1042ca85d110c2)) (q (w 0x1a2c1f2877d0f72 0x2140d781b1038e 0x15c34682e70d22 0xc5c4a94057813a) (w 0x6c61ba88fc835f 0x1a520e3c09d00ae 0x1a522aec1c71052 0x62c05747e39126))) (q (q (w 0x1a0c2ae83f3081e 0xda420640af8bba 0x114c48983e08abb 0x16741ba8683070e) (w 0x1a54256809d09f2 0x20a60428057038e 0xf82427c3191271 0xf941ff82cb0152)) (q (w 0x1054414868d05ce 0x16b42ca84f90b3a 0x10443087b90ba2 0x1df42c4884f0d0a) (w 0x2741ba80af0d16 0x1f8a414c0570d22 0x15a0e3c829038e 0xb2c05440579212))))))))) (q (q (q (q (q (q (q (q (w 0x2a23f1c3e505ce 0x1f8c1878405002e 0x1a3417383e500ae 0x16b42e88861038e) (w 0x1ee4020857b0b2a 0x274057868b0efa 0xe2442740578d22 0x2a6197847e813b)) (q (w 0x244a057c7d50af1 0x1dac34741c7893e 0x127e06081428713 0x11e20d8c1b10b91) (w 0x1a2c1f782c711ba 0x1624347841b0ed7 0xb7c25689010efa 0x15c1ba80850d06))) (q (q (w 0x17fa0d8c1b10d0a 0x6c4347846503fa 0xb7c48041b18d2a 0x1f8e02b81b11126) (w 0x22821c4c3890361 0xfbc23c8311038e 0x123c34183870712 0x1a3402b81b1010a)) (q (w 0x9ac1d241c78fc6 0x123c2ee84b3048e 0x156c02b81b1010a 0x1a143b5838989f2) (w 0x1a0c3be8589038e 0x6c4042848f06ea 0x23ba0e3c7e300ae 0xfbc16384790622)))) (q (q (q (w 0xf5c34283890d16 0x123c3f181c70d0e 0x15c34183750362 0xce447f41b1810a) (w 0x131c45041c79182 0xb9c0e388a08713 0x1a3c21289010d1a 0x15c23486810d12)) (q (w 0x1df42ca83b7010a 0x119a0e3c69511fa 0x71c2f844c78326 0x6c404284f90bca) (w 0x159a0e3c695076e 0xc4c18d8045002e 0xb9c45088c1061e 0x1df42ca857b076e))) (q (q (w 0x10944804313858e 0xc4c346876b8d1e 0x1a2c2d682c70806 0x1a2420a85dd0f72) (w 0x21402b865f0d02 0x6c425880848627 0x13e42f28313097e 0x71e34a81c7076e)) (q (w 0x1dac04243138b92 0x9b41d244bf80ae 0xc441ae837b0c42 0x21425a8479048e) (w 0x23cc16380570362 0x1a3c20d868b07de 0x1a540428683097e 0x162427c85e50ab6))))) (q (q (q (q (w 0x17c418986850efa 0x6c404284f90bca 0xf6c1ca43138d2a 0x1a3c20d868b058e) (w 0x162423486810d12 0x1a1434a83bd0efa 0x1a1c042831307ae 0x117a1cac057038e)) (q (w 0x15fc1ce82c70066 0xe5434783db056a 0x21841de83d70d0a 0x1df402083130b12) (w 0x1a5423486810d12 0xce02b81c70d0e 0x1f5416184550af1 0x123c43e41c78652))) (q (q (w 0x15c0d88033056b 0x24bc23c4033810a 0x21624084b280af 0x21f20d8c0ff0289) (w 0x40c49f4313892a 0x176c1f04395828a 0xfbe15f83d0874b 0x14e225fc0cf028d)) (q (w 0xb141ff4539844a 0x15a42ea848c8aff 0x175624884788b93 0xca423c45db864e) (w 0x22e408b82c28bbb 0xbf422c4117889e 0x107c45945f190ee 0x197e10d82848c43)))) (q (q (q (w 0xcd2107c53b041d 0x9bc25b4683868e 0xd7a345c4230d13 0x1134218468d8632) (w 0x120c3ab444d87fe 0x1f8e3d5827a8ed7 0x12ca414c201047d 0x7ec233826b0996)) (q (w 0x1a3c34a884f884e 0x136c26b867f0d26 0x304455469389be 0x41c49b88ba8d2b) (w 0xce349803290ab 0x115422f84ad09a1 0x224e13584b68d27 0x12cc44ac34f0931))) (q (q (w 0x231e08583a69157 0x1ab23d4c3c10f51 0x6e414248dd84b2 0x23fe1c188fc91df) (w 0x77a480c3ed088d 0xe0c356490d8342 0x43408884ec9227 0x24de12b8298925f)) (q (w 0x250614c82290985 0x13aa4a8c1e709d1 0x59a4a9c10f0226 0xd1c23c495783ce) (w 0x1d40f04967869e 0x25d61f6896692e7 0x78a4bbc15701e5 0x30c29749798386)))))) (q (q (q (q (q (w 0x25ee0bd840e8a5f 0xbda198c3470661 0xd1e223844105fa 0x7e44bec2690541) (w 0x260626f877c92ff 0xb0a4c1c19d0119 0xfb44ba886705be 0x1f2c3c380a892eb)) (q (w 0x5ec0ee49858d3a 0x262617f8876930f 0x20d24c5c1070289 0x5a40eb498d8132) (w 0x26462d68400931f 0x10ca4c9c20908dd 0x14cc4c749958892 0x10540b48764932f))) (q (q (w 0x4a4ccc40d0826 0x87423f499b814a 0x267e0db8888933b 0x9ea4d0c1850485) (w 0x6fc22345518aa2 0x26960b685a49347 0x21ea4d3c16f1065 0x8c243dc2370342)) (q (w 0xa420949a98412 0x5a441449ab804e 0x26b620d840e9053 0x12c24d7c20304ed) (w 0x2c409644b190d6 0x9fc10e40b18212 0x134417d84450213 0x9fc223444588a6)))) (q (q (q (w 0xe1c02b821d075a 0x11e405584450562 0x21f44b3848f08f6 0xbf42234445891e) (w 0x13cc0ec42fd8882 0x21ae060881289e7 0x4223e6c7cd03b1 0x42623d84790156)) (q (w 0x1f3a4d8c0711025 0x23f436747cf82da 0xb7c17e82c29367 0x26d623c82b112ce) (w 0x26d24dbc0cf06bd 0x9bc1cb41098212 0xeb448249b5857a 0x259c222832b136a))) (q (q (w 0x42623c81090966 0x11e4084836500ad 0x41432b410992ce 0x64c259432b8d82) (w 0xc84161842b1032 0x259c084836500ae 0x42643e84790562 0x11021d6c5130289)) (q (w 0x134a4dac2fd08b6 0x1444af486390c6 0x9124afc1df03ba 0x126a4dcc18301ae) (w 0x12a24ddc47b127a 0x3bc16a43a5874a 0x26f61f684128953 0x26fe36982c70d99))))) (q (q (q (q (w 0x7724e0c3ed081d 0x19724e1c193031a 0x18724e2c3b70772 0x18ba4e3c65b0706) (w 0x19124e4c7190706 0x113c23049cb8772 0x273e0c18244939b 0x271432783c10e35)) (q (w 0x274e0dc834693a3 0x252a4eac1b9088d 0xb7c170494b8902 0x275e0dc89c285c3) (w 0x25ca4ecc26b0541 0x1d40ed49db82f2 0x7820edc1ef02f2 0x27764cd80250056))) (q (q (w 0x12ca4efc243047e 0xd3c3ef49e18322 0x70a1a7c9e10932 0x270c4f1c1e100a6) (w 0xfc24f2c193031a 0x106c23049e788ea 0x27ae26f889c93d3 0xea24f6c42708c9)) (q (w 0x6ac21949ef85ce 0x27ce211840e93e3 0x27d6207819703c1 0xb0a4fbc19b0485) (w 0x1d124fcc451083a 0x8fa4fdc4d709b6 0x1db446a49fd84c2 0x98425b476d87ca)))) (q (q (q (w 0xde41bd863a93ff 0x1c2c1c1862c9403 0xdec31c4a019402 0x281602981dc9407) (w 0x90c11f80a50445 0x281650281e0940f 0x28260cb819103c1 0x282e1ba84b71401)) (q (w 0x262a506c17b0ab1 0x1a42764a0f8efe 0xacc1f94a118ae2 0xcc61b3833087e7) (w 0xf121b3c15112fd 0x135442343c58926 0x273e06f89ce92ff 0xa6249bc4d5126d))) (q (q (w 0xaa41ab4a1389be 0x17261fd85c886af 0x27da0e3c2b1038d 0x13643a749f78322) (w 0x250626c89408e9f 0x25924d3c159134d 0x137440f496589ba 0x1e4003807a903f)) (q (w 0x110402d82f680f3 0x344cf407b887e 0x285626c8862933f 0x126a2a0c4df0a81) (w 0x231433e4a178512 0x28660c189548cfb 0xb5250dc1f708c9 0x160e3ac83ed0b06))))))) (q (q (q (q (q (q (w 0x77250ec3e50801 0xb1c2014a1f93c6 0x19c0b481e09443 0x289616387309447) (w 0x6fa513c0250485 0x16e220843f00b6 0x1c32254c4a90825 0x10da514c7090906)) (q (w 0x28c0944a2b85ce 0x28be1818064945b 0x10da518c0db0481 0x10a423245938b26) (w 0x28d60c5891e9467 0xacc15782b91209 0x40c08084ec920b 0x28e605f84ec946f))) (q (q (w 0x77a51dc58906c5 0x1d40f14a3d83ee 0x9040518284947f 0x247c01582409483) (w 0xb4c2084a43842e 0x9c5134a458ab2 0x291e10b8498944f 0x2902524c18303c5)) (q (w 0x2142374a41842a 0x293606e82409497 0x20f2527c185047d 0x252c261483d89aa) (w 0x22ac4ff494b874e 0xe32529c42714a3 0x7b44c34a5583f6 0x2966092895e94af)))) (q (q (q (w 0x296e2598895096d 0x295a52ec26b0846 0x3143b24a578372 0x12ca062c25306fa) (w 0x824119476584d6 0x12dc0c6841094bf 0x298620d836b06e2 0xc3a16ac3d705a9)) (q (w 0x90a531c77d0af6 0x299e1318a6582ee 0x29a60fd817903b9 0x1e0c535c1050c9d) (w 0x41432a4a6d828a 0x1eb413b82790356 0x119a537ca6d0a16 0x7ec21384b30996))) (q (q (w 0x29ce24784b294e3 0x22da535c11514d5 0xcf44b048b785ce 0x1004238846f0832) (w 0x173c2a385af07ca 0x5b410482310a86 0x33c060862c8a87 0x136c1c1889c92c3)) (q (w 0x18e253bc62514eb 0x70c0ef4a7594ea 0x1912013c007004e 0x30c34f4a79820e) (w 0x18ca4b0c9610c46 0x26a253dc16d0182 0x5b43974a7d82da 0x1c41874a7f8d5a))))) (q (q (q (q (w 0x8d2541c2c71503 0x41424f4a85819e 0x2a260c581e2950f 0x12fa545c1a103a5) (w 0x81c11b4a8d8a26 0xc0c22d4a8f8126 0xfec11481668607 0x35406c80128453)) (q (w 0x2a4e21188929523 0x51a405c0711015 0x1c40a24a9580e2 0xf842408968952f) (w 0x168c2f289698986 0x2a663be84f90782 0x1e14353816d0e51 0x9444a34a9b83ae))) (q (q (w 0xac415d88f6953b 0x85c23e4a9f8566 0x1f8e3f183a89543 0x284a253c773094d) (w 0xef42b447738ac6 0x2a9612c8a129547 0x111a553c3bd0ae1 0x35c1214aa985ea)) (q (w 0x11a450341898312 0x2ab612684ee9557 0xb0a557c2f50f3d 0xca41614ab181de) (w 0x1c2451489929567 0x2ad60dd81de9327 0x10ca404c0731011 0x26ac2544ab790b6)))) (q (q (q (w 0x2ae61e0864c9357 0x13e42f288e31139 0xa642778aa711c7 0x238c4174abb926e) (w 0x156c55d48e389f2 0x17ac13d4abb89f2 0x2afe08884e0957b 0x24d2560c1e51249)) (q (w 0x2b163668ac38fa2 0x24d2563c4bb0521 0x5ec4f94ac989b2 0x2b2e05d881293e7) (w 0x12da566c1050c99 0x20340ee4acf884e 0x243c11684fc95a3 0x2b4e0f9860a845b))) (q (q (w 0x252e3ec87ed1295 0x51413d80671219 0x2b560a6897c921b 0xa8256bc06703c1) (w 0x784305814f031a 0x278c4c34ad980ce 0x258456c881293c7 0x4143268ad315aa)) (q (w 0x2b6626b8ac70d6e 0x17ae3bf85eb1219 0x2b1c26b8ad915a6 0x7b456a4ac78d6e) (w 0x1ebe3d7814895b3 0x24bc2b84adb84f6 0x107620e846495bb 0x159a56fc0cb09c1)))))) (q (q (q (q (q (w 0x10c1a28091002a 0x4b40a281430986 0x141c27a85e5025e 0xf0413c85550a9e) (w 0x182a048c4d7020a 0x283423d434583de 0x118c265844f143e 0xd143838ac70e1a)) (q (w 0x2b861bf8570868b 0x200a54ec4dd1539 0x226445d4ae389be 0x2b9e0f28ae295cb) (w 0x137c49a4ae98d9a 0x24d2576c6cd15d7 0x28cc1614aef849e 0x2bc622985589467))) (q (q (w 0x13840b880cb046d 0x7144c384e90e06 0x43408882770342 0x243c3d6854b0492) (w 0x1042698803126a 0x82433487010dbe 0x1b3457484df0e12 0x77a574c6b70d3e)) (q (w 0x25bc25b4af380ce 0x2bd61378455084e 0x2bc257bc34515d1 0x29cc4b784790846) (w 0x874137887d0156 0x2ba4562848f0af2 0x2b1c57b870d0dc2 0x1c22562c6cd09be)))) (q (q (q (w 0x1adc1008209068a 0x137c2b243458d3e 0x2b143168961049e 0x2b161a286cd0d3e) (w 0x32c02483390acd 0x23d41d383e1018e 0x16542d187530f06 0x137c13c855509ea)) (q (w 0x1b7c1e486ff022a 0x1261d986690e02 0x13823c6c1050f19 0x51406380cb0086) (w 0x72427481050b82 0x155428384f5025e 0xa6c14c824904f2 0x1a7c33487010dbe))) (q (q (w 0x137c08283b30d9a 0x1a7c024864d0f1a 0x1adc1a28ac50d9a 0x200a021cac70e1a) (w 0x824487404983ca 0x7265698042825f 0xd160cd89cd13c9 0x10c563828d0e19)) (q (w 0x136c2f586b68a0f 0x193435b81050e16 0x1c1a0e4c1c90a0e 0x10c0e48507909e) (w 0x51a021cac70e1a 0x444270806d0196 0x8b44a884f5021a 0x72649a88031302))))) (q (q (q (q (w 0x8b638387f508c9 0x7242f5c2491269 0x19a438086df0393 0x1b3426c86850d3e) (w 0x1124271478d8e1a 0x1ada3fac7eb0212 0x25aa3c6c0430f1a 0x10024b5c4d30ac6)) (q (w 0x2a3c4874ac58832 0x81e269854b040e 0x118c40c82ff0585 0x1fd61f687f49033) (w 0x59c1f3848708dd 0x24c27684eb0b56 0x8244d48a5f02d6 0x121e08a827887cf))) (q (q (w 0x5b438183ed1375 0x2a3e13b81d90402 0x9d40a480cb1065 0x9344194ac78406) (w 0x2b1c11b82310196 0x1df427a816d040e 0x68c0d484d30a96 0xc3c16288cc958f)) (q (w 0xfb448082e515a7 0x2a3c0d08ac70e06 0x19a438086df00e2 0x15ec38586850d3e) (w 0x134c27b85330efa 0x2b52547c70d09ae 0x10c5474ac783ca 0x53c3f34a8f8d6e)))) (q (q (q (w 0x79409f860b046a 0x1c0c0b681d303b2 0xfa40e589f083a7 0x24bc27085ab09d2) (w 0x1c43c281d902d6 0x44432681d307fa 0x1b7c13d810d020a 0x26bc23486690e02)) (q (w 0x1a7c54787050356 0x14cc3c680430d0a 0x218426984f70a96 0x1adc38684d70082) (w 0x1f9e09f823683a7 0x13e42f2884d0981 0x82443181a107c6 0x21340d58704909b))) (q (q (w 0x28a44c9820910c6 0x1ee42e881d30e12 0x10c342869f0e16 0x74e38684d70d6e) (w 0x7640f2816d0459 0x10c342807103aa 0x1a7c26b84d30a66 0x43455f422d8e1a)) (q (w 0x1ebe3d7827c909b 0x2b124c9c2750289 0x13ac2da85a907d6 0x264c11b80cb09c2) (w 0x6ac24e86690dbe 0x152c3be84f50352 0x81c3dc85ad09a6 0x1c0c03884d702da)))))))) (q (q (q (q (q (q (q (w 0x684234869f0fea 0x13e42f281ab0e0a 0x1adc116870d09ae 0x75a116c0430d0a) (w 0x4143268533158e 0x16a626984f710ba 0x13ac2d5822908d5 0x5b40b583e7125e)) (q (w 0x1c43c5862d0b52 0x1df427a885d021a 0x174426984f70a96 0x6ac0d181a90f72) (w 0x19a426b820910c6 0x8b438486df0e02 0x10c342869f03a6 0x5ae3c686b70e1a))) (q (q (w 0x130a0e9c0c715bd 0x6ac4314229876e 0x72626f81c8845b 0x7221f3c44f08c5) (w 0x1b3433487010dbe 0x273438341c98d3e 0x25bc22980ae88d7 0x72435b45a98726)) (q (w 0x11120e4c0430d0a 0xa34566478d87da 0x11aa4c9c27b0feb 0x75c20181e5082a) (w 0x2732235c015003a 0x6438381d703ca 0xfac2008405082a 0x11ac11a8aad0b56)))) (q (q (q (w 0x264c0d481a31062 0x19a438086df0e0a 0x6ac4c9401982da 0x934235883287d7) (w 0x8c411b81a90346 0x19a438086df04ee 0x82400c41a382da 0x16b41f587050346)) (q (w 0x81c3d685330a96 0x5b402084d30f72 0x6041978aae8033 0xb0c1d580ef0dfe) (w 0x9d448082fd05ca 0x24f418889930342 0x1654370820108fe 0xfac38283ed0efa))) (q (q (w 0x6438180410f5a 0x1fd4487401989b6 0x217200cc4db0032 0x1eb400c87090fea) (w 0x1a1434f86b70082 0x136c0e4816b0086 0x54404540198e16 0x3be21187648087)) (q (w 0x640b585070391 0x68e055821c8033 0x7261f684931561 0x2062103c07103b1) (w 0x4544a54275869a 0xfb4254432f876e 0x43429f821087d7 0x7144868a15154e))))) (q (q (q (q (w 0x2aec28984f703ca 0x137c47184d3124a 0x8ac33487010dbe 0x11a438582570d6e) (w 0x79c55d410d8032 0x1c0436f84df124a 0x1c2c08686850cd2 0x2a9a086c70d15d6)) (q (w 0x179426081cb09de 0x137c41e84f9124a 0x1c2c33487010dbe 0x95c0868a290e12) (w 0x436386870b15d6 0x84608a87bf065d 0x27b2197c2e711e9 0x16341c2446b83ca))) (q (q (w 0x249438643858a32 0x436086846b0a0f 0x2ec3ae898f0485 0x146614d87490ab6) (w 0x9da086c10d0e0d 0x26429c453f8356 0x25aa29cc27b04ee 0x1bfe26f858d91e6)) (q (w 0x137c3dfc2471269 0x8fc50289dc8feb 0x1b3240cc1851342 0x179437f410d821a) (w 0x7941a248f389f2 0x91c27c855b053a 0x28144ef434589be 0x7c4486c1771203)))) (q (q (q (w 0x281a4a5c6e1124b 0xd144a5496b82ee 0x43436687070032 0x252e069879e868b) (w 0x29ca1a2c3450d09 0x66c2c8498f832e 0x4340cb87908b23 0x100a086c10d07ce)) (q (w 0x114c0e4440382d2 0x43608687068393 0x2b8c0f385390531 0x6ac00c822b0e02) (w 0x134c27b84f90ab6 0x14e623486b709be 0x27c422488391005 0x1c0c29c870907ca))) (q (q (w 0x137c35b804110c2 0xe3229cc7050e0e 0x1c1c29c8ae303ca 0x4361a286cd021a) (w 0xd160208861086d 0x514409801b1099 0x1df427a807103b2 0x231229cc8d50f76)) (q (w 0x1c43c14839822a 0x277621482c29327 0x1e1242fc2e710bd 0x19722a8c1ab0aa2) (w 0xa623c2c6590906 0x1b7435789df84a2 0x26ce4d986dc93e3 0x1c6229ec53d0425)))))) (q (q (q (q (q (w 0x20ba50ac745076e 0xd641ec4a8f8e8e 0x2ab62b1829a954f 0x2abe00581831201) (w 0x1d22558c1771409 0x78c05d8abf80ce 0x2b160db818b14ce 0x20ba563cacb0485)) (q (w 0x122c109482f8f7a 0x1429d876b0eae 0x8cc02280170132 0x33c25f88e9150a) (w 0x18041288a8f105e 0x17f4303888d04e6 0x5e1bc86050c36 0x84e5578ab10bed))) (q (q (w 0x18542328191158d 0x84e10985ff00e2 0x205c3bc8ac50bed 0x62c563448b83ca) (w 0x84c24585ff00e2 0x186400b88170c0a 0x5c30c448b911a 0x13aa00bc48b04c6)) (q (w 0x51406680c90206 0x13fc08c448b828e 0x1c425f44e789ce 0x14ee2b4895689ff) (w 0x5c2ffc14b0529 0x2ec0d084f2802f 0x8fc120828502d2 0xb1c3b687368eaf)))) (q (q (q (w 0x20be03887568ed7 0x1602562c4270d51 0x26c19281190a02 0x26dc2c489808b03) (w 0x12fc47480450b02 0xc08c49b78c02 0x15c40b385010007 0x16241b182a51546)) (q (w 0x23a402285810efa 0x18040678249097e 0x120426083f90396 0xedc4db8375096a) (w 0x179414d858d077a 0x25a208cc4f90ab6 0x1d1c2ce850b0fb2 0x140400080028b03))) (q (q (w 0xef4551857102ce 0xaa41b14001876e 0x13d44c04003854a 0x239208cc1190a03) (w 0x163630084bf0616 0x415582a908d9 0xfe40e5824911d2 0x179414d84c10c02)) (q (w 0x12d424084f90ab6 0x464479858d06ea 0xca000c9350a02 0x5a40e8811983c2) (w 0x14f21fcc1e500ce 0x204cc15d0132 0xec2000c12b04e6 0x52c00043338666))))) (q (q (q (q (w 0x204a000c88d002e 0x26c4019453d819e 0x33c07488e88b1b 0x22343df800081d3) (w 0x40a5861a8003 0x25a60c882428003 0x12d44dbc4b301e2 0x1852563c2671547)) (q (w 0x225425b8acd884e 0x99c0a58217158e 0x8fc07887de912b 0x5c13388950482) (w 0x2b1423240018002 0x3c60f280178d52 0x27b23efc2c71091 0x924274484983fa))) (q (q (w 0x1ac03784e689d3 0x28fe0dc8a3e912b 0x23ca000c0010529 0x2b1e3218ac58782) (w 0x2b56161842b096d 0x2b7e0b4804b03b1 0x62ff80010c09 0x18022ffc0cf1361)) (q (w 0x1c44098ae9819e 0x12fa57bc03315e3 0x135c30d4af980ce 0xf841bc861895f7) (w 0x17ec1e0861a95fb 0x2bf63b48afd15ff 0x19c50489091205 0x5443bf8601097e)))) (q (q (q (w 0x5440a68af715fe 0x2bfe0fd89ec95ef 0x2bde0a88afb15ed 0x2bdc57ec9fb15f9) (w 0x17ea57bc151029a 0x109c4814b018782 0x2c0e1f0861506ea 0x130c24089b71241)) (q (w 0x2c0c2cf87d904be 0x53458084d702a2 0x2bdc0a8861b02a2 0x41c3b049b78002) (w 0x5344db8afc8ec3 0x3aa000c00102a2 0x76420282e50342 0x3ae0b682c71506))) (q (q (w 0xca4dbc4230821 0xb7c1cb4af780e2 0x2c0625a84b3069a 0x81a498c3b71261) (w 0x151e11b85470f76 0x188a581c07103a9 0x189a46ec83f11ba 0x76241fc83f10e2)) (q (w 0x1340258a8302ea 0x5142b884e70a42 0x13d42bd8533077a 0x3243be84d3113a) (w 0x5d64d88071019a 0x13d4290c0c31529 0x5dc0f048718efa 0x23b40f04b0583de))))))) (q (q (q (q (q (q (w 0xcec1e14b0782ee 0xec13780f88787 0x2c2e0e987dc9613 0xe9c4c5833900d2) (w 0x134c44e87ed0a26 0x41c1dc84fd0082 0xce40368a1080d3 0x144c1d3898b063e)) (q (w 0x104269889d0fda 0x13ea036c1070772 0x1cda508c0d109ca 0x1b2586c73d089e) (w 0x195438f86ed0ce2 0x1a432d4b0f8e6a 0x2c4e13182409623 0x55a3b0c3b90ec1))) (q (q (w 0xb1c3b64b158516 0x1aa258cc16d162f 0x109c2594b1b8bfe 0xcc2658b1b0f7e) (w 0x118258ec0010f7f 0x2c6c58fc42703fa 0xcc58a8b1d1643 0x17fc34c4b1d8002)) (q (w 0x2c760198b1d1647 0x2c7a592c45312dd 0x1b2c36b8b2795ea 0x2c7458a8b2989be) (w 0x9443004b1d8002 0x1d1c27f4b2b8c32 0x2cb612882990ab6 0x2cbe01985ff0d59)))) (q (q (q (w 0x144c1df83950ae1 0x2aca598c4d3113a 0x107c2ac84790562 0x1c45984ab38852) (w 0x1a8c330869b0c86 0xcc5978379165a 0xcc5918b2d8516 0x2c760008b1d0ffa)) (q (w 0x1c4591c5010289 0x132c5514b2f81fe 0xbd42214aa384ce 0xa0448e85d69667) (w 0x16ec47c4b35824e 0x16b416383e5072a 0x134c3dc872b0a26 0x127439983f30b9a))) (q (q (w 0x1cec37887210ce6 0x23842eb8b330b77 0x2cd43ab821704fe 0x99c40b865700e2) (w 0xa2c5518b1f0b9b 0x2c7414581570066 0x2ca4000835907b2 0x1d5e000828b02ae)) (q (w 0x26c2551caf508c1 0xa041208b358176 0x2cde10b882e8503 0x172c2d28b170bd1) (w 0x1cbc58b8b0c9673 0x2cc432b4b178e82 0x2cee33987210de2 0x1c458b837908ca))))) (q (q (q (q (w 0x1d043b5872e962f 0x1dac1bc8b3a8ed7 0x1dae0388b1708c2 0xbd615782f50025) (w 0x6441f8876b088e 0x5a4470818b02fe 0x2cd413f88170486 0x2cdc41780010ed7)) (q (w 0x414580330502 0x2c7455387570ffa 0x1b5a140cb1d04c6 0xedc30647578e92) (w 0x160439f4aa78c36 0x1c5432b80711316 0x2c761aa8922962f 0x1b3c32380690d31))) (q (q (w 0x2cee36886650d92 0x2cf632b81070e29 0xf641378acd0f29 0x2b341eb860a959b) (w 0xb5c1b94acd8502 0x1e542138b16967f 0x22341ec89d104de 0x9bc54c870c962f)) (q (w 0x223458b83d70c9a 0xa04566814b1533 0x94449a4b178066 0x181430086191683) (w 0x32c2b34b43911a 0x5140a381010206 0x1ea42ad837f0e8e 0x19340388101915a)))) (q (q (q (w 0x1a7c386870b0fa2 0x1b7c38086690d9a 0x193c12881008f53 0x1c64387866b0dc6) (w 0x1c9433b8b108203 0x1c408088e30df2 0x40447186ac8203 0x1d1c2ad89f08203)) (q (w 0x1d1438d865d1316 0x274459d80710202 0x52c44687a907ae 0xcc1408b171686) (w 0x2c9a3d4cb150203 0x2b924f8c7070dc2 0x1ccc03881450772 0x2b9632b8b3d0e2a))) (q (q (w 0x1cea588c3b910a9 0x1c54339872100da 0x1e5421386570de2 0xf5c1c782b504de) (w 0x2c56594814b13e2 0x5141f08a3715c1 0x156c2b087470b46 0xefe1df8570962f)) (q (w 0x28dc1df8ae107c1 0x168c0a381450196 0xa642ad85610e8e 0x1c2c3e8864d00e2) (w 0x1c0433486cd0d3e 0x2b863fe80330dbe 0xaa437188a10dd9 0x89c1a0853a9653)))))) (q (q (q (q (q (w 0x4b414c829b07c2 0x1d1c282855b0b3a 0xee4083898b0a16 0x19dc32d8719044f) (w 0xd0603886f90e4a 0x1a6c35082270c85 0xd045a086a30cc2 0xf5c3fe8b3b00e2)) (q (w 0x2c5457082278066 0xcc08087a90296 0x36c4b441018502 0x141613383418f2a) (w 0x1c323d4c4df0d99 0x19343668ac5958a 0xa043d489f10296 0x4041338341159a))) (q (q (w 0x1ea64cb82428683 0x75a4cbc2810c15 0x156c58b875d0036 0x2b36038829b0e92) (w 0x24d41bf82570a75 0x19a438086df113a 0x2cd4121453b8066 0x2c5e2328191162b)) (q (w 0x14ec5664b3b84c6 0x193433487010dbe 0xefa29dc0330296 0x24c081801b09da) (w 0x1d1c3ae814503ae 0x1c414d87490ab6 0x79459d8706967b 0x52c326853b167a)))) (q (q (q (w 0x19a4366870b132e 0xcc08086df0e02 0xa061a087fd0502 0x76229dc8e30c35) (w 0x2a9c29d499782d2 0x1ff4145861907ae 0x181414081570682 0x2cee289898a8a77)) (q (w 0x1cf458681fd08c5 0x262c28587ed1176 0x1c438c865b0772 0x20341214b438066) (w 0x79438a8263168b 0x1b8c3278acd168f 0x195a5a4c70f0cd6 0x6440c58a0f08ca))) (q (q (w 0x1c45a482630486 0x193c5a38b3c9693 0x2d24387866b0dc6 0x298a5a3c3d701b6) (w 0xe842b884ed003a 0x144c0a280930226 0x194431f84d31026 0x2d1c1dc83b50c92)) (q (w 0xf5c03880db1692 0xcc1eb8b430127 0x98c0fe8b448743 0x1ff41d082949687) (w 0x52c08082810682 0x85c5894b478a76 0x191c367806d0db2 0x2d1c36886650d92))))) (w 0xf5c06d853b0296 0xcc1a087fd0502 0x6d8202 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1135009921240342615),(1,188022327369750),(2,14794586003383372562438),(11,136901412913206),(12,117660227911766),(19,8633913992795529732231),(25,1425454),(31,954875284208885897),(32,3408000),(33,7121235930108675604616),(36,11879317569),(39,6494024117452704669832),(43,9003105606939157643476),(44,129207784136843),(45,1062978719843827886),(52,316942876560152405333812461597),(54,864793944470593689),(60,11678122127),(61,1062978719844090060),(66,136904768422005),(72,37782621509041917975085085),(73,532369531005034159608598896687),(76,282270278373146871828672757766),(78,4722884453457749278807),(79,65289816507427531120648328),(84,1094498968963268755),(87,76473745663678469178458306),(88,10478165015062468829203),(91,127005942538390),(98,38690090808156164995727385),(116,391843957598208026),(117,7261929673336110460334488821293070),(119,136905574113473),(120,136901411913777),(126,132506721296433),(132,9187577560622870315190),(134,117660630597718),(139,9335137998014409965762),(140,96768164479022),(142,986394981559394438),(144,3383643),(151,576523978181894170),(179,1819509228529090594),(181,1135024766325276758),(185,1139539913509396685),(186,1427417850506595932369538204423957291420893212),(196,1040432681274515591),(209,116010960470195),(215,34760307072608531539836934),(216,19194404878),(217,262473513392659557448776171530),(218,10994736881380184383498),(227,76473745663681217957617864),(228,626471715551038917278556504230),(230,8356662278288005361756121092866077),(233,14351864157160289263626),(237,96218677125255),(259,166029410254886),(263,14757656497436332810258),(264,126042102344548467646095419),(265,6789226074623746113664),(275,9150553440045153763484),(276,1711438235534524507),(278,576519580135342127),(301,74957828291419568188260376),(314,1085489020795371696),(346,139104933011672),(358,1468229559387742214),(362,120409946644614),(363,126457260597382),(368,977391632407462054),(374,1486246157188947978),(377,9597616150),(378,1058466322579603590),(379,119860459298954),(380,128657491845258),(382,129207784546474),(385,138554573168781),(393,139104932790485),(400,1085496717980950733),(401,132506990485703),(402,12470512453668838203410),(405,131953878859803),(407,1558304301117038651),(408,119861331779735),(409,599229478014840648822615654546),(410,1089990970819895442),(418,576519582752784426),(419,1058470171877130378),(423,1135044011536875687),(427,4206308056053152636946),(435,12953264273),(450,36271464338121268625162264),(451,1121515618656944322),(452,73753441131996094210474075),(454,16175128752),(458,123623216985055448724119566),(462,846853145309220565352855535686),(464,42041865936649201763978508006216171585),(466,4722911482202406191160),(470,29058351118),(477,136904768684215),(479,1837523629790216221),(481,37480390175752495265497116),(482,1139544312226996437),(485,1139532215182966941),(489,138553297944732),(490,133603213631638),(499,139104396075184),(500,194621209362531),(501,8966176092743229816966),(503,995415378108162204),(504,16242229475),(505,16242262243),(508,3288653839),(513,1612380482799722566),(523,110025605586145804856934443),(524,24160174185),(526,132506654941360),(546,9335174031210683580598),(550,896376796195283413657660768326),(565,16712081457),(566,576524531696156754),(579,172629432950834),(581,122414291165440819549413390),(582,13724918087124272185396),(587,16175136953),(591,157233853972505),(595,576527280542384184),(596,1040455773099180166),(600,108208048433055081740124230),(607,157236001693710),(611,132506990739641),(617,3539072),(624,14351864145614343323654),(625,1711502557166149740),(626,14499438098204019736582),(627,1825580289944514897476308764278790),(628,117269494144199087408644130),(629,14942159955973048975366),(630,15089733908562725388294),(631,1842027226665943074),(632,1896072624640409638),(633,211692274780913678),(634,3514655),(635,3547451),(636,3383424),(638,8590147606),(639,157236001693743),(640,2351169),(642,136903627563161),(643,1135024759613431856),(644,8966176068551893532811),(648,8590147598),(649,3547423),(650,1787984031137497122),(651,783706608773414958),(652,55617339787100409385312270),(653,3186987),(654,1139547611231617208),(655,114857140314786375599358009),(656,157236001628185),(657,1085473625417711761),(658,1139547611097555175),(660,4722659243236857823246),(661,2973999),(663,396364600662237198),(665,3547439),(668,117572758621275571039322146),(670,70374583099406),(671,1414189110826254383),(672,9187564043219535364161),(673,19940752678828459972228400124432670767),(674,1400645325454360590),(675,2029367053930761338902),(677,3547447),(678,1121496924475826326),(679,3383611),(680,3947868970543292301326),(683,136904701575351),(684,15705358563),(686,1044962122311344343),(689,3547457),(690,576491542320398358),(691,30226244840626380884492294),(692,222657816199234),(693,124804368777350),(694,80273610948643),(695,80273610948675),(696,224307083640898),(698,3187019),(699,1139547611097555160),(700,1139547611231781084),(701,3514703),(702,3187027),(703,1612398074985767010),(704,10589552595780158595164),(705,8966176093294126874824),(706,950360688727310483),(708,3514711),(710,11677990934),(711,136904701657304),(712,127008761127095),(713,1562807901146923050),(714,3514715),(716,1085473625417687185),(717,80273610948709),(721,3514721),(722,1035908187906162790),(724,626472924476849515911443923097),(726,3449191),(727,3481959),(731,16175169767),(732,2089335802574041076548443320836114),(733,5050919226832463136949269690556430),(734,1085494518957547718),(735,11437445227251558137903),(736,157234122432534),(737,73450951463264434129682626),(740,4427745561524495204404),(741,1089951383434608754),(742,338961119080319197808743717786361382232111),(743,3416435),(744,3449203),(746,1121529913046376658),(747,131951194357894),(749,1121529913046393045),(750,1099011914909573333),(752,702641815480746012),(753,1116972981198831736),(755,70377133670492),(756,1053922586415644778),(757,70373106704437),(758,576493191252230170),(759,1396163716999209010),(760,138554640253131),(761,1121530463808970968),(762,576509136654090262),(763,80274013634694),(767,70374583099439),(784,132506990731457),(800,1139543212648358089),(805,4722776358269995270214),(815,1094477525197996179),(819,138554640253132),(830,837765196792938522),(833,1089990971155439762),(836,136904768684185),(837,136904701575321),(838,12618090910408166268950),(841,9335174030110165246157),(842,252231819058159630),(882,981864992377716826),(883,1974381),(885,1139544311555875029),(895,1711504755987808321),(931,3383583),(932,576496489652731918),(933,1044962120432017583),(934,1117019161626460249),(935,563013731270271032),(936,136355549216857),(937,157236270161942),(938,3449209),(939,8855301916881005494286),(940,1094503917638443206),(941,977399330331181209),(942,3383599),(943,136905506873557),(944,576510785988304918),(945,23689609230),(946,136905574121665),(947,576527280542253112),(948,2891904),(949,23112760262129242780484574683239668969997708484655),(950,4722884455657577693222),(951,100617260687510),(952,12282380438),(953,29058670648),(954,15839617219),(955,1058448728514674830),(956,828762948495417479),(957,131956026343517),(958,3506304),(959,2351232),(960,108205613165563492789141574),(961,157236270161934),(962,9298248970029465772060),(963,8965991420966902775942),(964,11437526296992653131814),(965,157233853964302),(966,9335174031210683621558),(967,4611978784842518511658),(968,139104396075240),(969,1044962122311065775),(970,1121523864993988761),(971,1139547611231568050),(972,1139543212648317130),(973,86319984803898),(974,1121530463808848073),(975,963850593868234838),(976,50583440990256),(977,3481935),(978,132504104665248),(979,3449143),(980,130873009199343931679432718),(981,2842939),(982,3416379),(983,2176941003770584809486),(984,105565599572026),(985,1134987379708313724),(986,864771402066083904),(987,837749804301860922),(988,3440768),(989,3481903),(990,3383607),(991,626472924255249871501693476929),(992,3449175),(993,2810143),(994,396364600662245398),(995,3383639),(996,576529479565541464),(997,819735405792378934),(998,576486593645559822),(999,4722830383871055749134),(1000,9150548936445525671993),(1001,1040432131183337622),(1002,1139532216458084546),(1003,1117010367546597430),(1004,3416445),(1005,1121530462063755417),(1006,213311967363138),(1007,13208332681419566800943),(1008,1058448728581857446),(1009,3394610777814538207258),(1010,1062978718233223343),(1011,11437229051169768431631),(1012,1139547611231699122),(1013,1094504467595583658),(1014,3416411),(1015,1094503917571162290),(1016,136352327803005),(1017,1135044010932404326),(1018,1515585),(1019,1139547611231748312),(1020,2744607),(1021,139104395829424),(1022,16644571265),(1023,136351656714294),(1024,1040432130981970062),(1025,8590467120),(1026,15503745190),(1027,136354877939814),(1028,842269899086766219),(1029,26391433494550),(1030,16174678183),(1031,106114617491598),(1032,106115154436238),(1033,8590114830),(1034,16644964481),(1035,842274297670213779),(1036,8523269561548874842287),(1037,1540279456910983183),(1038,3383659),(1039,113650834045416353091297305),(1040,113647919167122581708537912),(1041,1414189110826229786),(1042,1418697662014439474),(1043,16174678125),(1044,101167351095335),(1045,16174751920),(1046,133056746094706),(1047,6899911046516069056559),(1048,2028404386284037923462672724082694),(1049,247607957051759257103510880262),(1050,264949393987766175309473398790),(1051,1693419988129865753),(1052,70374851567663),(1053,11142315338119445266446),(1054,68727597850716),(1055,1116998270905163831),(1056,9150422825756194070571),(1057,1585337445967921181),(1058,11142297321521912561678),(1059,14020102025499160502364),(1060,16712081553),(1061,14020102025498824900637),(1062,14351864159359312551942),(1063,139104932995265),(1064,129207784038539),(1065,1139543212648317098),(1066,481935743770664974),(1067,1116999922856960055),(1068,13651108582383788974135),(1069,3481963),(1070,1414193508872806426),(1071,13355929156955450859567),(1072,3416427),(1073,70372704010282),(1074,16175136817),(1075,8560329705974532849858),(1076,13873054995715153657912),(1077,70372435369998),(1078,905332938857906342),(1079,127556235165760),(1080,70374583033881),(1081,886434588447027815095504207910),(1082,70125667395848190443806784),(1083,1974508),(1084,9335119983615564906690),(1085,93698650796001910482845718),(1086,16712106200),(1087,1914089222441615402),(1088,684627416971264024),(1089,16645005533),(1090,1094477526070509718),(1091,132506655146167),(1092,8929066404872709161106),(1093,1085494518957662409),(1094,16913006721),(1095,133605831188693),(1096,136905573982409),(1097,136904768684225),(1098,222849156487367541195838472207),(1099,1094498968359362743),(1100,2842911),(1101,32438411804686),(1102,8590688344),(1103,576511335945879578),(1104,576519582350270546),(1105,68725584314442),(1106,30226503176130747173060614),(1107,1099011915513651410),(1108,391845605993062425),(1109,9298280542513307263160),(1110,175930249584696),(1111,138554371817693),(1112,15089733908562725429258),(1113,132506990739649),(1114,136905372786864),(1115,481935743770910742),(1116,1139543212648243401),(1117,1558304301117038621),(1118,9298280541963685781725),(1119,47833453641753),(1120,1558314196654440474),(1121,13872784779737511657560),(1122,8590319642),(1123,12765561280206010277917),(1124,1099011914909311159),(1125,396364600662482970),(1126,15503999174),(1127,576517383058546710),(1128,576529479565672540),(1129,14832107608),(1130,3473536),(1131,576529479565672539),(1132,70374851567638),(1133,100616455266454),(1134,1116992773347090489),(1135,70377133506589),(1136,12282175623),(1137,576529479901085761),(1138,576509136654090295),(1139,1414180314733232170),(1140,157236001693722),(1141,576527279736946744),(1142,100617193570454),(1143,1058448728716075162),(1144,972895731106103367),(1145,1121466684348792897),(1146,1558296054712582203),(1147,9298276039463033012434),(1148,108816532174561988607492166),(1149,16712081644),(1150,8389353560),(1151,68727597654041),(1152,7158165463547868733606),(1153,1121523865061171353),(1154,138554573152451),(1155,13208954254035520340038),(1156,14563672156),(1157,136905574031573),(1158,873799495061995695),(1159,70372704010266),(1160,950329897300754523),(1161,1116992769119141913),(1162,972895731106496535),(1163,1103452285570842680),(1164,98417969029258),(1165,136905372827879),(1166,101167352135815),(1167,1094477526137757862),(1168,1121530462130938039),(1169,116560246309013),(1170,1085474175173714095),(1171,126457260597391),(1172,1558304301049856059),(1173,576519582350270493),(1174,132505983885488),(1175,15089733922307694616582),(1176,70377133736027),(1177,8633918497494601515146),(1178,8590467128),(1179,1441220608355999797),(1180,1540287703315832914),(1181,16980517069),(1182,133605831123122),(1183,123623216985055448723996682),(1184,14020966716625669070901),(1185,1558314197728321565),(1186,132506990420113),(1187,70373106712624),(1188,12507189738243388162054),(1189,64684283546847403920375894),(1190,134156726722611),(1191,4722911482202137485337),(1192,117269494144196338226946082),(1193,14942272563556993163270),(1194,8929061901822569136274),(1195,122105197422654854925770786),(1196,238052857880632),(1197,14020610960295069720668),(1198,188567989174286),(1199,7158129430352400441490),(1200,117659959230487),(1201,13318846477486608433158),(1202,10589516532345838510105),(1203,133605831155925),(1204,128105454166166),(1205,1089973376754573487),(1206,1540294300318351379),(1207,1121515617918664857),(1208,1121502421899804825),(1209,792729752825897095),(1210,73450914551754191149826242),(1211,475424591429361582716973351048),(1212,8633913992245169733770),(1213,127558852821167),(1214,106114684551321),(1215,1711436585998639196),(1216,3506241),(1217,1049435480939176076),(1218,601707171482019217629267410998),(1219,127005405601962),(1220,16175046861),(1221,157236269916174),(1222,2170465435547780526151805293518854),(1223,1139547611231355057),(1224,1896072624640639014),(1225,157236270161967),(1226,1630433364417462314),(1227,1360178899841269774),(1228,4685796227187843842207020426387478),(1229,873796744135131270),(1230,8966135548799832473746),(1231,8929066404873044705419),(1232,1040432681274695830),(1233,8670987639222433071242),(1234,69518621698681120282239015),(1235,2089335797133173826439968242941962),(1236,11437499272096421175334),(1237,1040455773099180175),(1238,1121528813870399654),(1239,1414162722278776874),(1240,8590319638),(1241,1135026965750415424),(1242,1135039063265132714),(1243,136904701427878),(1244,824256600088977543),(1245,1135043461848514738),(1246,1094503917571063974),(1247,1035945574924869696),(1248,1094503917638443174),(1249,12416573610),(1250,138548934844507),(1251,1116978479696125980),(1252,1117012564556595289),(1253,837755298839748666),(1254,1139543212648366256),(1255,968374537145409671),(1256,138553096110173),(1257,8670987648018593210506),(1258,1058470170803527855),(1259,129205167136943),(1260,136902151110816),(1261,96768768483463),(1262,1085495617529675970),(1263,1441222257623441463),(1264,136905573728423),(1265,8634116660276386717862),(1266,128655344214191),(1267,134705611301043),(1268,1121528814205984944),(1269,6174736449),(1270,16712081584),(1271,1558304301117038618),(1272,9335174015262261387350),(1273,136904701657263),(1274,1040455770481934478),(1275,15637864598),(1276,72846525446946367144100034),(1277,16913465473),(1278,1121502422369714342),(1279,1121523865061171383),(1280,136353804386393),(1281,1089954680358510679),(1282,96768768655499),(1283,1089973376754573478),(1284,15637799054),(1285,1044952773643403353),(1286,128658095595687),(1287,70374851321870),(1288,1744450650320982378149293051691014),(1289,21475369016),(1290,1135043460169924701),(1291,1117027411990945979),(1292,73146875099735434166681735),(1293,132506721837201),(1294,13208386729564038815782),(1295,1053944579198673062),(1296,1612345848116207654),(1297,96768767614991),(1298,1135033558256771143),(1299,101167351849095),(1300,9298249001915302977622),(1301,1630361895557619754),(1302,981870491076845706),(1303,130302598029450),(1304,968375087236792473),(1305,1085484072120631472),(1306,1094477526137757873),(1307,15089733908563463725062),(1308,123615100178949695544115210),(1309,1932092074401251350),(1310,1085463728873414798),(1311,8670811983992216232071),(1312,842274297670353043),(1313,1094477526137757831),(1314,8634121186418619629703),(1315,9298262511619103187123),(1316,824254950485901447),(1317,111834825837838182355058738),(1318,968375087236792467),(1319,1040432681274720431),(1320,76171514204269011489194167),(1321,76171514204273959291519159),(1322,16175128769),(1323,1058472918978617519),(1324,66195846802871445708161179),(1325,1135044011537268920),(1326,1135044011537260737),(1327,11437499272096421175318),(1328,1121528813870309527),(1329,70373710807054),(1330,101167352111254),(1331,100617059246230),(1332,1085473624813813895),(1333,119857236893723),(1334,1288149350664855566),(1335,70730203930465924903460878),(1336,1139547611097211064),(1337,1139547611231748280),(1338,1089954680828477532),(1339,837753101695549498),(1340,837755298705260571),(1341,8486186851289478258711),(1342,93695994235173915207327791),(1343,9150620988537844391975),(1344,183623408468015),(1345,1504258906229653551),(1346,1396163716999208998),(1347,1288061932712206361),(1348,97318524502158),(1349,1360181098931675174),(1350,238050106335246),(1351,157788509052984),(1352,968380582781444234),(1353,136904701575361),(1354,19193520150),(1355,19193520154),(1356,76171513979047245993656367),(1357,747786514375139103323181146126),(1358,66524816007216),(1359,138555110088899),(1360,1099011913835569335),(1361,76473745654669069222543513),(1362,175929981149209),(1363,138553096011869),(1364,1058470171944239243),(1365,837770698042949747),(1366,238052857880624),(1367,828762948562706567),(1368,100617126535307),(1369,73753441199608371194061004),(1370,1058442681200525451),(1371,1914089222441812010),(1372,963856090553622614),(1373,316950433453482769624580063266),(1374,70372703944730),(1375,644085119820627990),(1376,11879292993),(1377,74961296887361749123776577),(1378,76171514078111040136552477),(1379,75262347588485415405363254),(1380,8389140536),(1381,10134487054),(1382,21270102351736511404772380129607565341),(1383,136905372663992),(1384,132502963740842),(1385,1504329284301963278),(1386,9187451442788793073848),(1387,96768768655375),(1388,106114617417881),(1389,265735469504053262),(1390,30226244840640125853720582),(1391,11142585547498675355659),(1392,74961296887361752211357782),(1393,532528),(1394,1080992568060379183),(1395,1450049),(1396,100065222516759),(1397,532536),(1398,117660629778488),(1399,70373106704409),(1400,819734305609277487),(1401,96768768688143),(1402,9335174030111305908377),(1403,1425423),(1404,157239760052279),(1405,16912613505),(1406,1135043456009371735),(1407,16712081601),(1408,9187577548526832779416),(1409,166029477404714),(1410,100617059180686),(1411,100617059221646),(1412,9187451410349575798929),(1413,30226244840637926830432266),(1414,1139547061072363626),(1415,73148645865543478868140079),(1416,58829979230222),(1417,100617260572822),(1418,828762947891232815),(1419,8892159406476566200367),(1420,38689869460746877603864623),(1421,1080963974717693999),(1422,134702188167317),(1423,136905372827793),(1424,75264339953948312398913583),(1425,4362289166),(1426,76473745636656321524154521),(1427,9335174030108419891345),(1428,1053962168162811971),(1429,1116992772810219577),(1430,626472620179120560473444638785),(1431,10402406447),(1432,316942876449566522530171428878),(1433,1062978719373934731),(1434,10134487087),(1435,8965959894120512307247),(1436,4908922549540711499245012782866470),(1437,238050374557710),(1438,2596396045385231459338453174730781),(1439,69521204589670402100478086),(1440,70376864882743),(1441,1085468125779116177),(1442,1085468677548408982)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082629,get4 s2082629 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082629 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x434080c4df15e1 0x15c2140c06d0066 0xefc1f0834186ee 0xa640f3824909de) (w 0x1d1c2ad859d0e92 0x191403880cf097e 0x1a5c33186b30d76 0x1c40828b228a77)) (q (w 0xcc29d85ff0c86 0x43414084df0296 0x6a4418428180da 0x14ee14086048353) (w 0x1a645a3c0cf0b19 0x7640e281a89693 0x10440b4880b046e 0xb1416489bf0836))) (q (q (w 0x1b5c03883df1196 0x1e9c3dd8b490ffa 0x33c474850d0a1e 0x14ec0a58647020a) (w 0x199436486990d62 0x43401982810da2 0x2ec3d441a980da 0x180a140c81309a6)) (q (w 0xd0459842c980da 0x1df408184f5127e 0x1aec35986630cfa 0x281a29dc03300e2) (w 0x1ea625b851d0322 0x168c1ca83bf07c1 0x14ec322493f89ea 0x1b408682c90296)))) (q (q (q (w 0x2cc6100890e8593 0xef40668add0289 0x1df4479881309ea 0x17f4307861b11e7) (w 0x197256ec0710c0e 0x1924328863f11e6 0x1df427a8145020a 0xcc56e814b00e2)) (q (w 0x2b76038828091e7 0x2b740f289ed0c29 0x2d260d4803304ce 0x2c8a56ec26715b9) (w 0x20ec32a4b4b8656 0x90c1f3810502d2 0x13d429980bb028a 0x2d2c3be84d31026))) (q (q (w 0x79403882670066 0x23cc5a4814b15ba 0x6a4036810d0066 0x41428842c98592) (w 0x23ce0bf8a069077 0xf842d385130915 0x95c4ab84ef077e 0x158414d81e70532)) (q (w 0x180c0a58645127e 0x1acc35d837900e2 0xefe08686c50cc6 0x95c0a2884d12a1) (w 0x134c49a80cd0a26 0x183c30c848b9362 0x1c440186070bfa 0xcc16483bf021a))))) (q (q (q (q (w 0x89413c4add80da 0x1eb42ad829904b6 0x4140a2850b0e8e 0x18fc245425b8cb6) (w 0x51408286490ca2 0x12925a4c4d30a26 0x96a5a5c3fb07ee 0x200c0f380711692)) (q (w 0x3941df8add0296 0x8ac036810d0066 0x11820d4c2c90352 0x137c0d4425b8316) (w 0xb262d4851c8353 0x18140a5883b0c8d 0x6a4358803300e2 0x6a430243bf80da))) (q (q (w 0x1b5c44686cb164e 0x6a61df87fd0352 0xf5c30685011325 0x6a403680330c06) (w 0x16a626f829a877f 0x7941f386ff0d8d 0x156c28587d90b52 0xa6a37fc98b0e8e)) (q (w 0x73436383e703ca 0x1afc36086ff0d8a 0x1d1c3f6855b1176 0x1c44e5898b0a16) (w 0x1acc35d86b90c8a 0x29b20e6c4df0cc6 0x7341eb80710a02 0x6a41eb806d0066)))) (q (q (q (w 0x28c20e6c3bf0296 0x1ff21dfc2471662 0x1b5c3be888d164e 0x1b3c3c184f50c0a) (w 0x73436586b100e2 0x1b401981a907ae 0x6a620d84b680db 0x262a0e6c4df0a31)) (q (w 0x254c0a2450189ea 0x1bfe07f8b228a33 0x3ec07983511245 0x109c024846486a3) (w 0x2a3a41dc4df0c2a 0x137c30084bf04a2 0x20ec30580710c32 0x109c395483b8066))) (q (q (w 0x5a40b6819f0846 0x248c43d81d89247 0x1eec2ad829b03ca 0x143428787470f4e) (w 0x143e26f80cf097e 0x1d1c0a2804b09cd 0x33406484e78ab6 0x137c29487490536)) (q (w 0x198434d80f110f7 0x1c4139803b0a1e 0x3c6091812b0736 0x794091c9ed0e0d) (w 0x31c06584e6951f 0x2a3c29487490536 0x3c436f86690d3e 0xcc038827309be)))))) (q (q (q (q (q (w 0x3c6137812b0736 0x1a6c35787d702e9 0x17fa0bac6a30cc2 0x137c0ba84e789be) (w 0x4ac1cd803304e6 0x2b0c1ec80f10516 0xf6441d80f109be 0x1854235887a81e3)) (q (w 0x1c413986070bfa 0x182c019812b0736 0x73603881cc82eb 0x232235c9ed0bad) (w 0x794235852980be 0x99c4708817039a 0x5d601981750076 0xa0426f81e50425))) (q (q (w 0x1c426f8263102e 0x178a109c0f10066 0x166c55d446b8a52 0x14a426f856f0ada) (w 0x11ae0f381e508d6 0x79423585290f65 0x98c4708817039a 0x84c14580330076)) (q (w 0xf6403680f102ea 0x5d625f860081e3 0x2b1a109cb2f0065 0x11ae26f85ff09be) (w 0x14a626f853d0d5d 0x143c35487bf163d 0x84c23585290076 0x3c4019807109be)))) (q (q (q (w 0x2a62235c26f1076 0xcc41d846b13e2 0x2cb414a446b81e2 0x2b8423580f109be) (w 0xd42235c0f108d6 0x35c48e82430042 0x109c0078aa28043 0x7342fb81e50c2a)) (q (w 0x8440b8033052a 0x1b4078846b04ce 0x20c5178b1e86a3 0x16ea041c07d0bae) (w 0x173426584b5164a 0x20c0078b270cae 0xa540e6803b03ca 0xd4437f882f042e))) (q (q (w 0x1b413388170042 0xf64019807109be 0xa52041c46b01e2 0x137c3b541cd81e2) (w 0xd46019882f042e 0xd42287c93f0ac1 0x20c10981cd04c6 0x20e23580f107b2)) (q (w 0x1c1a0e6c4df1589 0x1b840e6860b164e 0x2cf456641cd8c9a 0x137c58b421389be) (w 0x1c2c109870703ca 0x1c04334864d039a 0x11ac04182630dbe 0xb0a041c03301e2))))) (q (q (q (q (w 0x12dc25a84950856 0x269459c40f192de 0x268c4ce88cd0f96 0xab40078011055e) (w 0xcc159800b0562 0x84e0418290839b 0x2c8422a84df1635 0x40413784df01e2)) (q (w 0x137c01981cd0426 0x3c2080c083021a 0x64453940f184ce 0x9041218223039b) (w 0x4c030813d01da 0xf3413387a911c2 0x90c0c780f280c3 0x99c03080b501a6))) (q (q (w 0x18607888e1023a 0xac415786ff0761 0xf6414883c900c2 0xcc036810100e2) (w 0x3b6041828f0106 0x40626f85ff0d2d 0x122a08ec4df1361 0x1ab4571807109be)) (q (w 0x139c35186610d36 0x40608680330202 0xa6a109c8410e6d 0x1c41bc887b0a1e) (w 0x198c35986bb09be 0x90c56f84ea8447 0x51c05d80cd0192 0xd462998513028a)))) (q (q (q (w 0x15a420a83430949 0x169c2ef83e108ca 0x91c12b895706a2 0x79426f807106f2) (w 0x157c3aa882086a3 0x79436083510532 0x1aec36283790446 0xe6c26f86630d66)) (q (w 0x26c405d8b428447 0xcc30c873d09be 0xa94153830e86a3 0x80413b815b0916) (w 0x176412382411696 0x24d405d857b09ee 0x26c44c084d309f2 0x2b8c038837909be))) (q (q (w 0x4041ec822306a2 0xcc041810d01da 0x3b621387948107 0x67407d410184de) (w 0x2ec49a82470f2a 0x1c41c784df1026 0x88e03680830066 0x260406584f50a31)) (q (w 0x17ac4ab411d823a 0x1be426f8ae3023a 0xf5c38c86770e4a 0x1ab4019808300e2) (w 0x6c508411d8446 0xd4606d8b428037 0x20c08e86190e7a 0x137c5a0411d8446))))))) (q (q (q (q (q (q (w 0x10ae1eb86a10447 0xb32235c083023a 0x149c2b981b5108a 0x43c089895309da) (w 0x43c00d42cd854a 0x1d740a281d70226 0xa6c3a4855b0e8e 0x137c1db88e28037)) (q (w 0x1abc14582268537 0x11ac111849d0536 0xe82113c083023a 0x183455d871b0516) (w 0x127426f8ae303ce 0xf5c371866b0e1e 0x20c08e82270066 0x1cfc5a1861a8743))) (q (q (w 0xa2c049446b81b6 0x89c14d84df08d6 0xe84041811d0066 0x9240e989508127) (w 0x1acc35d86970226 0x13d44c981450cc6 0x26044d88803126a 0xcc215807109be)) (q (w 0x74176830e844f 0x14e442681110356 0x15ec4a881450aea 0x2604401825709ea) (w 0x1c426f89351362 0x1ae4387866b0dc6 0xb9c0da411187ae 0x146c00e81d9061e)))) (q (q (q (w 0x90c4a884e102d2 0x15ec2998113021e 0x134c33e824704ae 0x137c49a89b11302) (w 0x1c435d86b30cc6 0x1c400d803303ce 0x137c07286630d66 0x44406d822b06b2)) (q (w 0x24d200dc033044e 0x6c08a84df077e 0x47411380330222 0x2da00dc0830126) (w 0x151411b408384c6 0x8b441481d88127 0x44626985330356 0x103a076c26701d9))) (q (q (w 0x1e0a08ec19b031a 0x219c2c741b589ea 0xea40d783a6844f 0xa6e1378ace835f) (w 0x12aa176c16d1441 0xe8626f825106f2 0x13aa1dfc2c70809 0x94439e442b808e)) (q (w 0x122e0d58a2a88d7 0x139e39c83b70e25 0x68e23c81a308f5 0x29ca113c41b044d) (w 0x9bc53944eb884e 0x146611386d68a1f 0x81a28dc5250dad 0x762293c16d0356))))) (q (q (q (q (w 0x1c454187df085e 0x14cc3be857b02da 0x10be46a85af09a6 0xf9436c86eb13b9) (w 0x119422484550862 0x1f3c0f286d708c6 0xf5c03886cf05ce 0x216c365842f0d9a)) (q (w 0x10bc36a452991aa 0xcf4498442f8cfe 0x6b404d84e10fba 0x76445188c10596) (w 0x1c436782e7061e 0x1b7421786cd07ae 0x15ec2ca85330a52 0x1994368877d09a6))) (q (q (w 0x1b5433f816d0d92 0xc4451d8548867b 0x123c1008479046e 0x156419e442f8fd2) (w 0x1c4075433d8da6 0x14cc3be857b01d7 0x1a6446a85af09a6 0x214c36b45298da6)) (q (w 0x10544e686d68a73 0x1b4c29c83e30802 0x23d416582cc8a7b 0xb361db88c1061e) (w 0x111c1f183070809 0x14f436e82cd05ca 0x7640f281a1038a 0xf5c03886cf0f9e)))) (q (q (q (w 0x14cc2d785290d9a 0x134c46a857b0b2a 0x1b4c0b686650efa 0x3aa166c42d0d32) (w 0x161c29987a30b5e 0xb3419e40eb8b16 0xb3600d86990cfe 0x16ca19ec10107b1)) (q (w 0x1b641f287df151a 0x1b344df80cf085e 0x5b4038833d07ae 0x1b5c3fe888d0da6) (w 0xcf634c85590daa 0xe6c1ec838f0aed 0x3ac1ef8360885f 0xf5c36689bf019e))) (q (q (w 0x1a64369842f0d9e 0xcf436b87fd111a 0x3ae00d867f059a 0x1b3c1eb8b470d99) (w 0xcf61c7858e859b 0x14621efc39b07b2 0x1b2c1ef86cf07ae 0x23921efc01b01d6)) (q (w 0xf5c3668379060e 0x15ec56982e70d9e 0x1a641ef86db0efa 0x6c33f807101d6) (w 0x1b5c22485b6860f 0xb9c46a885b0862 0x1a6418382cd07c6 0xb3600d86d501d6)))))) (q (q (q (q (q (w 0xe3c36c88751261 0xc1c20d86d6860f 0xe6c1ec851b0dba 0xb3407583df07da) (w 0x12fc36643078036 0xc1c1efc6cf07ae 0x19fc038877d09ea 0x1b3a183c01b0d32)) (q (w 0x120c1db86d90bba 0x1b7426084c50902 0x103c36b844f13f2 0x68422481d902d2) (w 0x2b4c1728447087e 0x1df42bd86cb0cfe 0x13e42f284d30a66 0x4be08a812e885f))) (q (q (w 0x4bc3cd80690c8d 0x1b6436486650da2 0x1df427a83df0976 0x24c2034c67f00e2) (w 0x1a436e83df0906 0x13d421783ed0db2 0x19fc03886990efa 0x3ac00d83070db6)) (q (w 0xcf41134069859a 0x89e20d850e825f 0x103c57a818b13d1 0x14941f942cd8836) (w 0x1ff436b8227059a 0x1b2c0758069111a 0x258c20c40698036 0x1db41ff82eb02de)))) (q (q (q (w 0xf941638a8312da 0x1f0446a85af0f46 0x141436640eb8f72 0x1274364866501d6) (w 0x89e00d867f00d2 0x27b2166c0710cfd 0x1b5c08886b1146a 0x1b64166867f0daa)) (q (w 0x1b4c0348267044e 0x159a113c01b0daa 0xbac0b78307862a 0x2a0c4b6876d06ba) (w 0x23543d182c706f2 0x18120b7c7b90f82 0xc5636686d706a2 0x1b2433286d102de))) (q (q (w 0x230c088433d8cfe 0x225c23c86b10902 0x17643e0835d0622 0xde416384f90f72) (w 0x156419e86d9059a 0x1b5411386db00d2 0xc5400d86d30cfe 0x1b5a113c01b00d2)) (q (w 0xb3600d86051092 0x181405d8b430dad 0xb1c3dc87c106c2 0xc5636d86d306f2) (w 0x1b74224848311ad 0x236a19ec5390882 0xcf40d081d902d2 0x1c436784d30a66))))) (q (q (q (q (w 0xc5436683d701b6 0x1b641f882cd0db6 0x6c113867f00d2 0x1a41668314867b) (w 0x122446843158036 0x25c22183570892 0xedc46083a705ca 0x6840a4853d0dba)) (q (w 0x75c0ec811503ca 0x90c10b81690d62 0x36c23486d11462 0x1eec36683d70d9e) (w 0x1043f688d50b5e 0x19fc131877d09ea 0xb3436d8071062a 0x6c034867f067a))) (q (q (w 0xed42b84149844e 0x9cc030828e844f 0x49c19940618d96 0x1ed416083c705e2) (w 0x205c145802101e2 0x1b41ec80610d62 0x1ff4133888d0d96 0x8600d814900d2)) (q (w 0xe4423c81c700ad 0x8428e848f0726 0x1a43fe8267111a 0x156400d81490dae) (w 0x52436b87fd0202 0x5cc07840218036 0xf6413382c907e2 0x3b444686cb0042)))) (q (q (q (w 0x5243fe801b0dae 0x6ac473401b80d2 0x15e1dc86468043 0x2dc030c0bb0b19) (w 0xb343fe801b00d2 0x22ea00dc06904c6 0x164c47a40698772 0x864009406d8356)) (q (w 0x3b62ca88c0816f 0x1852078c0db0105 0x54430a414983f2 0x71e0fd814882e7) (w 0x1cd2164c2090041 0x1b0c355872d0a4e 0x1afc0348644859b 0xbc6150814d1326))) (q (q (w 0x144c02087ed038e 0xcc00d828909a6 0xcce0b68a1c862b 0x1ae20e3c1c70541) (w 0x2bc400c83d714da 0x71c0a6815100e2 0x6c14484d30a26 0x820e3c3150066)) (q (w 0xb9c21b85c509ee 0x8240d5831587ca 0x151a1e3c6a9067b 0xf5c00c83df819e) (w 0x8241e387150833 0x1aa40b686c10356 0x1cec39587330512 0x82418a43c7909e)))))))) (q (q (q (q (q (q (q (w 0x106438c43158ffe 0x1b144208209062a 0x1d0414484db0ffe 0xf1c4038a7f0e6e) (w 0x71c019801b09b6 0xc561d988ba838f 0x1afc3538a7d0e51 0xb9c41a8436878f)) (q (w 0x82c10286bb003a 0x8c44d48235054a 0x1ee43d3816d0eda 0x8161f2804110c2) (w 0xf94102848b0d2d 0x1a92102c04110c2 0xf1c10286bd0592 0x1eb43dc87a7059a))) (q (q (w 0x81626985330082 0x106606783d70031 0x5b44d482350d72 0xf5c0b780188837) (w 0x1a8c330869b0d5a 0x297a0b7c41b0d42 0x1af435287110832 0x81416683c702de)) (q (w 0x1ee426987a70a66 0x1d042a186c482df 0x136c37c87250e6e 0xa240b787ff100e) (w 0x6c0e3824704da 0x1c43e741c78066 0x1043f682f103ca 0x5aa102c4d30a26)))) (q (q (q (w 0x8241eb8237019e 0x5aa178c6bf0e26 0x100420a87950fbe 0x5b410282f107ca) (w 0x8163dc85ad0f4e 0x1a841eb80eb02d5 0x6ac1f2843705ce 0x1a5c330869b0d4e)) (q (w 0x12740208861040a 0x3ae2698533059a 0x1cb4102c2090459 0x8b635e86a50e52) (w 0x1ce4241893105e1 0xbc63dc87a70e6e 0x10dc1d1c3a308e1 0x17440d582090bda))) (q (q (w 0xf1e02088610f72 0x6bc21b898d08dd 0xb9c12684a1076e 0x198c36286c70596) (w 0x21843f685d1078e 0xfdc3b682a50082 0x1ee42d683e50802 0x1f9c2f6424d82da)) (q (w 0x1e9c0d5820903b2 0xf1e26985330f72 0x1ae458c83d702d5 0x5b4178824d078e) (w 0x8344d38206849b 0x11bc22582eb044a 0xf942418433086e 0x1a9c35686af0356))))) (q (q (q (q (w 0x93434b86a30d36 0x10443087b90ba2 0x5bc16684d30a66 0x134c299822d01d6) (w 0xf5c2ff870481d7 0x8b6587816f8e26 0x240c25983910931 0x5b450e822c849b)) (q (w 0x1a82166c7b90b5a 0xb1c34f83d71286 0x1abc32183e507fe 0x1ee42d682cd0d4e) (w 0x1c0a166c0410fda 0x250c38883d70bfe 0x1a9439487310ca6 0xb3602087ed059a))) (q (q (w 0x1c241eb89430e2d 0x1042d687ed05da 0x1cd43a186590f72 0x105416686ab0e5a) (w 0xbae0198287049a 0x159a116c22d0d4d 0x26c18b815b035a 0xb9c45083a9086e)) (q (w 0x10443087ed0596 0xa1c4e282a507ca 0x1f3a0d6c16d0eda 0x1c4425870701fa) (w 0x1c2c3268a290e1a 0x274442340fd882a 0x3f41eb87190e36 0x6b427c85e51632)))) (q (q (q (w 0x130a07ec3f7050e 0x190c0d6c4830782 0xbac07e86ad0d5e 0x8b427c85e5059a) (w 0x6c0e380eb050e 0x6b432940fd8066 0x179407e872f0e62 0x3ac14382eb09f2)) (q (w 0x3f600d8033038e 0x1fb414389430cb1 0xb1c47241ad8082 0x1c5c1eb870906f2) (w 0x1cb439a8743035a 0xbac07e86ab0e82 0x71c019801b01d6 0x1b1a075c01b04d2))) (q (q (w 0x5aa07ec6af067a 0x3f438d83d707be 0x5b436381ab0412 0x13fc38640fd8d5e) (w 0x1654034871b07ae 0x10042d985b10a26 0xa1c126865d082a 0x1ce40b683e501fa)) (q (w 0x135c35787310e86 0x71c07589fb04da 0x1afa075c0330036 0x3f626985131326) (w 0x6b61eb85ff0031 0x71e35380fd0e26 0xa3403482c90c89 0x1fb43d680330036)))))) (q (q (q (q (q (w 0x8b601981c70082 0x8b414680690c85 0xcc0e380410fda 0x14ec00c422d8036) (w 0x93632286b907ae 0x6c0e3828d040a 0x5120e3c033045a 0xa34321822d820a)) (q (w 0x6c0e3869700e2 0x71e01984d30a26 0xcc173807115a5 0x3f4164c8d50f46) (w 0x3f607583f30066 0x1c4c1eb85ff02d5 0x81401942cd8d4e 0xf5c25f816a840b))) (q (q (w 0xcc10286b900e2 0x3f416684d30a26 0x18020b5c033038e 0x12a44d580230086) (w 0x7640f281690826 0x6ac03883d703aa 0xb340b586970d42 0xcc00d84d30a66)) (q (w 0x3f40e380eb07e6 0x10c144801a8087 0x20f452e873681fb 0x5bc39c83b70e72) (w 0x3ac07e82c90d4e 0x5ae00d803307e6 0x75c0b48197081d 0xcc038897d03ca)))) (q (q (q (w 0xf5c306416f8036 0x54400081c78c16 0x134c299801b02de 0xfcc02180fd02d6) (w 0x1a432c404381d6 0x1cd43f6801b051a 0x112c27740fd8082 0x16ac07e8743135e)) (q (w 0xb9c42f843707d2 0x19d439186ab07fa 0xcc39a86c30356 0x3f602088610f5a) (w 0x3ac07e81ad0e2d 0x3f601980430d56 0x5ae02087ed00d1 0x5be14386590e6a))) (q (q (w 0x1c5c1eb85ff0e11 0x3f4355803302de 0x262a021c01b0086 0x213c39b40fd80e2) (w 0x2b920b7c7390e66 0x13dc13e41ad909e 0x45403482090b2e 0x1ab4362865b1082)) (q (w 0x5bc019828d035a 0xe6c00d84db09ae 0x9b43ca41ad8086 0xf640d689fb0fe6) (w 0x135c07583fd0736 0x1eba0d6c01b0086 0x64067828d0656 0xf5c03881ab0412))))) (q (q (q (q (w 0x213c35487150d82 0x196c0828ada83ab 0xf5c00c80cf051a 0x1b1438c884100e2) (w 0x5bc01981d50d5a 0x10c0d684db09ae 0x4bc39f41ad8036 0x4be26b86fd13f6)) (q (w 0x6b439d884f0e81 0xfcc00d84db025e 0x4ba0d6c04301d6 0x3ac0d680430512) (w 0x68a021c01b07e6 0xde43b340eb891e 0x6b613487a4825f 0x184c0388b110bf5))) (q (q (w 0xa340d6815103ab 0x1954038822c83af 0x1c453642058d7e 0x29fc54286ac84fb) (w 0x4be3dc87a7025e 0xf5c13ec27d0d71 0x68c240812f0032 0x134c28987a5048e)) (q (w 0x1564075828d0ab2 0xf5c0ba8018825f 0x1c4269851304fa 0xa34097815102eb) (w 0x1a432b412f83ae 0x68a0ebc0410fda 0xa841bc824710d2 0x2a6c0ec81e514fe)))) (q (q (q (w 0xcc12681ab00e2 0x14cc27c85d90ab2 0xf5c00c817309a6 0xa3410281d704fa) (w 0x156407584d30a26 0x6c0198043025e 0xa34116865a825f 0x1c40ec853109ea)) (q (w 0x5b436287371082 0x4bc40384db0ffe 0xcc00d855901d6 0x7540ba40eb8086) (w 0x6b40a68151025f 0x29ca0eac0330036 0x4ba0ebc26d0846 0xa3413482a103f2))) (q (q (w 0xcc00d81d502e6 0x6b40eb8814825f 0x81626d8618835b 0x196c42081051135) (w 0x75c01980710d8a 0x136c0b781ad029a 0x10c00d80eb025e 0x10e00d82890976)) (q (w 0x6a075c1fb12e1 0x6c134812f8f4a 0x186c46f85fa835b 0x9364c5827c83af) (w 0x27ec07581510c35 0x10c00d81d509ae 0x75626b873e81d7 0x1cca0a4c14912f9))))))) (q (q (q (q (q (q (w 0x6a164c6c10356 0xbae07582cd8292 0xbaa178c7830d8d 0x3ae00d80eb02e6) (w 0x186c175c6e70989 0xf5c4e884f90bca 0x5344f689fb0c16 0xa7c19ec00102a2)) (q (w 0x3ac021801b035a 0x3ae00d81490087 0x3aa0d6c37506e5 0x10e00d804302e6) (w 0x1e92075c1050aa1 0x1ada0a4c14904be 0xcc08886450a76 0x5ce06d8b448223))) (q (q (w 0x184c0b982050221 0xa340a88071109e 0x6c12f80330292 0xa0401941118086) (w 0x1b14075865a82e7 0x4440f2817309b6 0x97c146884f0c26 0x10c0a4815100e2)) (q (w 0x54430a801b0066 0x3ae00d80430292 0xa4a088c1510a45 0x97c150814d01d6) (w 0x6c0fd801b0086 0x18541b3801a81d7 0x36c30540eb81d6 0x423281910486)))) (q (q (q (w 0x7ec12f81110542 0x3ac00d80430512 0x3ae1b386148087 0x17ea021c01b0086) (w 0x1c426981751676 0x4be09782cc8293 0x5220b9c29f07cd 0x4bc0198151029a)) (q (w 0x10c0b98afb0036 0x52600d812f02a2 0x5ce536824d0c89 0x4bc0a881490c29) (w 0x4be00d82690036 0x9a41f3833d0541 0x6c021812f03f6 0x1852097c01b01d6))) (q (q (w 0x534150814983f6 0x18520a6c36704be 0x534149836707ce 0x52400d8043025e) (w 0x26d20a4c01b06ce 0xfc4144827f08ca 0x20c10b818b0322 0x97c06d8a310486)) (q (w 0x142441e8708829b 0x2bfc1e081270e16 0x4326870d0f3e 0x205c47081fb0542) (w 0x5341ec825f050e 0xc0c02e40018512 0x4c09381bd1666 0xbd41448001120a))))) (q (q (q (q (w 0x97c40b814d07b2 0xd9c03c814911c2 0x600d8043025e 0x163a00dc1fb07cd) (w 0x29cc50340438aba 0x196a02ec17f0846 0x13f2097c7190ec2 0x431b80c30656)) (q (w 0x281a0a4c707039e 0xf9c26581911566 0x7ec144846308ca 0xf640a481fb0ff6) (w 0xf820a4c25d0512 0x5363a3859d0ef6 0x281c2ac836f08f1 0x132c0c8841f0486))) (q (q (w 0x7ec231846507ce 0x1d1c2ce83e10ef6 0x974144807102e6 0x18d20b9c14907ae) (w 0x118c1f38b0d0706 0x1c4588875103f6 0x40b989c71392 0x5ce0a483d7039e)) (q (w 0x132c4f3805b15c9 0xdac120824313c2 0x29c414487a900ba 0x5241eb817304c2) (w 0x264c38a4149839e 0xe0c36241738d82 0x18641c185f882eb 0xa340a4420587c2)))) (q (q (q (w 0x64c0cd886e8293 0x184121424d8292 0x18140fe886f0322 0x73c0a4824d0dae) (w 0x18f41c187448293 0x5d60ba8624849b 0x272212fc5210c79 0x1c32140ca0107ae)) (q (w 0xa7e4e883d71572 0x97c1e085210c39 0x1dfc12fc1cf0002 0xf841db861a859b) (w 0xedc10242f58ed2 0xbd617a824d0ed2 0x195a181c1cf0002 0x1c32195c73f0782))) (q (q (w 0xa7a19ec63d06f6 0xdec38342cd859a 0x53c4ec43c78c6e 0x2bfc30a43df83f2) (w 0xdac4b443e987be 0x106612e89210966 0x17c421c84e308f1 0x1f041af83110762)) (q (w 0x51c285850d0fb2 0x1c40e3861b0176 0x4c40a78243140e 0x119415084490322) (w 0xa1c12e81fb08c6 0xfa414083e10766 0xa82098c1cf0002 0x7e60fc81c7829e)))))) (q (q (q (q (q (w 0x9740fc81310c29 0x9740fc860d0ed2 0x9740fc83e90606 0x65c48f8a508263) (w 0xcaa181c25d0316 0xa7a195c3e115fe 0x1da4195425f84be 0x109c1e3429f8262)) (q (w 0x41eb829f1416 0x1c5214fc25d039e 0x1ce214fc29f15fe 0x16043f6865d00d2) (w 0x26d454a89c50a16 0x8fc05d827f13ce 0x27fc57f81910486 0x9741f083751526))) (q (q (w 0x106409889c50526 0xcae14f839b07b2 0x130c1f4c0fd0cb9 0x169c2cf85130fb2) (w 0xf6420c84810656 0x4c414f839b138a 0x4c416683e0853f 0x414f839b0502)) (q (w 0xa0444e42cd839e 0x169c289825f053e 0x41cd8131059a 0x256c126425f839e) (w 0x1d1c3ec859d07c2 0x2cdc38b42cd8a16 0x1c6c54b897f01fe 0x1d843c2432b8e32)))) (q (q (q (w 0x90c48f80bb025e 0x131422488b30322 0x167c3ec825d0986 0xcac1f489d107c2) (w 0x9741f0859f0fb2 0x27440fd82cd0526 0x414f813104be 0x3f44e3412f839e)) (q (w 0x7ec166812f0502 0x274414f81cf0002 0xf8207ec13104be 0xb363b4812f8ea2) (w 0x412f89d101fa 0x3f614f8131039e 0x189a098c25d0f49 0x40a480fd10e2))) (q (q (w 0x109c36b425f839e 0xdd41c186db0776 0x97c36683d71366 0x40a480fd0c4e) (w 0x23cc1f840fd839e 0x81655382048293 0x1c6a12fc2f10e35 0x22214fc6c7022a)) (q (w 0x37c2b5408980be 0x6ac39c40df81ba 0x97452942f18d8e 0xfa614b80fc8657) (w 0x1ae220cc28d07a1 0x1eb4411441b9396 0xde4383442f8a16 0x1d4c32744378e7a))))) (q (q (q (q (w 0xdd446944398b82 0x12260de80128897 0xcaa021c4230085 0x9943d4432b909e) (w 0x176132805c8917 0x24c224cc15d1061 0x135c11444e389ae 0x84626b82108453)) (q (w 0xe5a244c9050911 0x30c2e044ff892a 0x142615884788a0b 0x1ada287c0030dbd) (w 0x14107451986f2 0x6144028818800b 0x146e1bc870c841f 0xca291c185143d))) (q (q (w 0x2534463452587d2 0x149e2a7812104f2 0x10ba294c25d11e5 0x804010442f822a) (w 0x14c654a80328043 0x2932217c42f1325 0x1cc55a4539842a 0x1ed412c88808a77)) (q (w 0x150e3b788848a7b 0x2222a2caa50c6d 0x36c4a5408980e6 0x153e12c8aea8a8f) (w 0x3ce05a814b01e5 0x11f22a8c1bb1551 0x9643b3455d864e 0x6e410a82848abf)))) (q (q (q (w 0x15e02b86ce8acf 0x2a922b7c0671595 0x243a2b9c4f90ab6 0xec0794095812a) (w 0x59c00a842a8aeb 0x13d412b81c5028a 0x13f45718aeb157a 0x86405441678efa)) (q (w 0x95e14587428153 0x4a215c0731479 0x159c0dc8447055e 0x15de49d82c28acf) (w 0x15a425189570539 0x156c1db89370986 0x128e1bf84f90bca 0x7722b4c1f11561))) (q (q (w 0x16122c0c1f102ee 0xb7407c45858156 0xfc17142dd85b2 0xf0441e458f8852) (w 0xf0e15483c28b27 0xf3a2d5c3e51455 0x7dc04445b1911e 0xc1e18e83068113)) (q (w 0x782108c7ad0421 0x6dc142431d8326 0x1576249855c8b6f 0x8642ddc32d08fd) (w 0xb6e16d82d68b8b 0x10fa2e6c59111e5 0x1e222eec2fb05fe 0x17ae354872b02da))))))))) (q (q (q (q (q (q (q (q (w 0x17c6232819505c5 0xb0a2f5c5eb0d1d 0x444ce45ff8de6 0x1ea327c2b30562) (w 0x20fc34c4655889e 0x19f626a873e8cd3 0x1a3e39c89ef0e35 0xe9a35bc4d50e79)) (q (w 0x23fc31346e7822a 0x22f436246ff8db6 0xb9c08a87e28e03 0x1d2606088d88e5b) (w 0x1cb2197c32f0e29 0x226447a472d8356 0xf3a3aec2e70f06 0x1f323b5c2bd057e))) (q (q (w 0x1d405b476f82da 0x7dc41340b7848a 0xfb417f85b08f0b 0x25042e445b18b86) (w 0x23f42b187d9067e 0xcfe269804109c6 0x1e0c3d2c30911e9 0x134c02085130fda)) (q (w 0x22343d7c3b30f53 0x2bac3ec851e8f77 0x238c38c87bf8082 0x22341d987bb0d9e) (w 0x1f361ab86e68f77 0x4c23d7c4d70f5d 0x2cfa098c3d30272 0x8723efc009014a)))) (q (q (q (w 0x4c623e87df0262 0x7fc0a7898308cd 0x25120a7c30105fe 0x1f64262860d0892) (w 0x1eec3d784d70082 0x1e9412f47bb8766 0x134c02085130fda 0xeea12fc71b04e6)) (q (w 0x223412f47a5884e 0x8723f1c7bb0766 0x27ec12f47e78fbe 0x186a12fc7bb0766) (w 0x223c3fdc3cf029e 0x20661e988bd0ab2 0xd4c23e89210fcd 0x16c43fd88218692))) (q (q (w 0x1eec3f1825f1032 0x97e13983d30ed6 0x142a3ddc4d90dad 0x8423d42118422) (w 0x1b42cb83e309ee 0x8608a82e713de 0x1b612f87af0e29 0x1cfa33ec67d0e89)) (q (w 0x112a036c06d04be 0x1cca12fc06d09ae 0x244447b432f865e 0x1ebe39c85590897) (w 0xbfc12f88770e7d 0x1b6036834d079e 0x27aa12fc9c91139 0x29b23f1c6cf1392))))) (q (q (q (q (w 0x1fb427a83a90612 0x1fee08a80410efa 0x208e3fe88198766 0x299a414c1f703c1) (w 0x2362417c00101b6 0xb3c418c3730176 0x1fb437383110796 0x1ff4411806d0082)) (q (w 0x7dc20e48358766 0x13241918830883b 0xcbc18884790796 0x156402087ed0dce) (w 0x1ff403683b3106a 0x35407a48239046 0x25427e4831816a 0x1c3c3718a6b02ce))) (q (q (w 0x1b9204ac7190cd6 0x287c046802700be 0xf40fb814b1062 0x272438a860d0002) (w 0x2541e58273113a 0xecc3fe88230d9e 0x1bac1e8402780da 0xf62e183ed05fe)) (q (w 0x21da02fc2bd07dd 0x1ff43d44095889e 0x7dc1f341678766 0x4306871507df) (w 0x1b41d981670fc6 0x23430a4027804e 0x59e0388a6e811b 0x9a2e1c4df0dad)))) (q (q (q (w 0x1dfa013c06d056a 0x9cc38c827d09b6 0x840b7427d8ff6 0x8626d871909b6) (w 0x26c2335c0c109e5 0x136c109470f902a 0x1f8e26d87188f53 0x2941b9840b143d)) (q (w 0xf44447855d043a 0x1882205c1f5125a 0x8413e47fb8992 0xecc20580330ff6) (w 0x11fa13ec2730976 0x9f42ac899d0fbe 0x15da13ec05f04e6 0x1b4013827d0692))) (q (q (w 0x9f6036809500be 0x1c52205c8151031 0xa3413e88151032 0x156213ec02700da) (w 0x24b41e8888f0a46 0x132443b452383ea 0x132401083e88993 0x9cc1d985230066)) (q (w 0x1b404a806d0976 0x9c13e840b0043 0x9f401380210e2a 0xad40368027051a) (w 0x1ff4484402180da 0x9d2013c3b30042 0xe64013800103ea 0x9f6010834d00be)))))) (q (q (q (q (q (w 0xecc13e88151139 0x9a13ec02106ea 0x9e13e806d051a 0xe9a13ec5c307c1) (w 0x13dc08a8487129a 0xad62ce81210b4e 0xad42ac891b04f9 0xbfc1ba836508f2)) (q (w 0x9c247834d07a2 0xe9e1d9806d0042 0x1562085c10b0a4d 0xd9423c80ef81de) (w 0x9c036848f074e 0x79413a43a78042 0x841d983750f42 0xe9c13ac7150d9e))) (q (q (w 0x121e42787148817 0x1b401383a70816 0x9c1c5806d0796 0x109c3c843a78042) (w 0x102c15a827c8817 0x195a13ec48f06ea 0x1fb43e6410b8216 0x4b4058850b0166)) (q (w 0x1c8432b863702e6 0x11a40858503022a 0x140432b40b184e6 0x78413d80670aaa) (w 0x9ac0f681a1039a 0x2c40198443022a 0x123c1ac827d109e 0xbec13a80b1871e)))) (q (q (q (w 0xe9c1a683d105fe 0x8401383b300da 0xbfc17d80b1090e 0x1b41a683b307a2) (w 0x2c61d38021004e 0x2c41e681170bfd 0xd34013838b074e 0xf3a010c06d0042)) (q (w 0x1334013c2b90576 0x8415982b108f2 0x1b6060858c8043 0x1fc43a284dd0db9) (w 0x1b5449586468163 0x42e35b867c8167 0x45e32e88bb0e71 0x1b3a096c107093d))) (q (q (w 0x1dba0b9c71b09b2 0x248c335427580e2 0x27ba13ec6370d52 0xdfc2ca8357021e) (w 0xad647e89811142 0x11a41d983590e02 0x1ac436386bb111a 0xad21c5c0210d7e)) (q (w 0x181430986190c1e 0x11a41d982b586b2 0xe9e45e861b111a 0x25ca19fc8e3067d) (w 0xcb423e43cd830e 0x261c502827f0026 0x121e441840b82f6 0x7dc1e688af13d2))))) (q (q (q (q (w 0x121a1c5c38b074e 0x18340fb83cd0a82 0xe2c38d86b90d9e 0x186a1c5c0210766) (w 0x23c215ac88d056a 0xb9c450830f0622 0x121e1bf8356874f 0x19c438f84a30e6d)) (q (w 0xdd43d180bb074e 0x227446a89b11652 0x223401983a780e2 0x1bfa264c3b30716) (w 0x13261c584c90002 0x26c419c809706ad 0x1c9c39c88a1113a 0x11a41d983590992))) (q (q (w 0x22f41c58033111a 0x22f447187188717 0xe2c38d86cf02e6 0x26241e741738766) (w 0x5ce0b98559111e 0xd5a1c5c8a10d7d 0x7fc49683cf066e 0x1fb44f786030136)) (q (w 0xecc1ac88a30082 0xb9c0b986bb08d2 0x8436384d50d7e 0x5cc14380210d8a) (w 0x53c30144c987a6 0x1e2a26cc3cf029f 0xa1c26c45018ff2 0x132445e8559111e)))) (q (q (q (w 0x13260b983d30042 0x8426482870d71 0x15aa0b9c3d302e6 0xf34205411b8236) (w 0xecc44182b503de 0x1cfa15ac6c108d2 0xcc05886d7074e 0x5fc1b78884874f)) (q (w 0xecc1d3440b9542 0xad60108173056a 0xe9e1698187136d 0xdc40db80ad0ad5) (w 0x12dc20884751386 0x4ec0bd842310fa 0x21f209dc3a7026a 0x26da09dc13b08e6))) (q (q (w 0x4ec1b483a782f6 0x61c209413b8d82 0x4ec4f9418785a6 0xf4c15a81730042) (w 0x46e08f811a8277 0x24cc142804f0c29 0x12dc23a81930332 0x84360842310fa)) (q (w 0x28ac3e48738809f 0xa1423e81a10902 0x47e1f0859d103a 0x104423a818d0965) (w 0xdd41b28369023e 0x4e409a888d009e 0xf4c1f186c10846 0xad41d9802102e6))))))) (q (q (q (q (q (q (w 0x30454a404f8276 0xad40278042823f 0x1b02027c1730e2a 0xf4c010804f050e) (w 0xecc1c5404f82e6 0x2ca419f41358216 0x11a41d986d70f5e 0x156444781730216)) (q (w 0x8409a8287009e 0x23dc188817307a6 0x1c540278559111e 0x1eec39f404f82e6) (w 0x24243df86d68217 0x5cc027810b0e7e 0x8436082870766 0x1ac2027c17307a6))) (q (q (w 0x1b1426a83b311c6 0x4c2085c0210d8e 0x16c41a48353069a 0x7d449683cf0ed6) (w 0x84360804f0216 0x198c251889c8217 0x135435886b30d76 0x1b141d980330d8e)) (q (w 0x1892098c10b0042 0x1c400081358f16 0x1df427a86970066 0x42c019813107d2) (w 0x8436386c509aa 0xbfc17d87e48217 0x4e60f88ad08263 0x1cf436b89df0d51)))) (q (q (q (w 0xa1c05884f90ab6 0xd241a98aa10272 0xf4c0dc8131079e 0x8c2058c10b009e) (w 0x1ee43d3856514f6 0x188c48989ea8277 0x16fa09dc8dd0276 0x4ec36986990cd2)) (q (w 0x11f410087b90f4e 0x26241e7834906a6 0x2c41d980330002 0xa1c02785b113f6) (w 0xa6209dc10b07a6 0x13e42ad86d711ba 0x4ec058800113f6 0x2c61e9810b050e))) (q (q (w 0x4ee1a483531541 0x126c550836f0ee1 0x2c40b9c2170276 0x79454540b18216) (w 0xbec17f892d0886 0x1cac13a86a88217 0x1b1c19f86b08463 0x21f213ac88d0d66)) (q (w 0xf3c1c382b586a6 0x2c0a1c5c131067f 0x24b40f284d30a66 0xbfc17d84430342) (w 0x11ce44682b5079e 0x11cc251c989070d 0x2c413a838b0066 0xecc2348021009e))))) (q (q (q (q (w 0x68444682308717 0xbec09884430066 0x9d41c5833f05fe 0x2c401084690766) (w 0x208213ac04f0b62 0x1dac05883cf070e 0xe2e13a804f0b62 0x841c5814f0d81)) (q (w 0x9d4143827507a6 0x128c3d2414f87a6 0x84360814f0162 0x24b41328a3484eb) (w 0x290c29c84888717 0xbec1c5844304ca 0x9d409d83cf05fe 0x2c60a7804f0162))) (q (q (w 0x18ba0a7c1b90271 0x1a1c00080710d2a 0xd4c23e8201029e 0x1a844c483cf0692) (w 0x13c36782510e2a 0x1c6435080210d72 0x1ae41e982870162 0x26420a7c0b10042)) (q (w 0x117c29683e3082a 0xbec17f810b087e 0x4c4343816d0e2a 0x16c4388833f0d72) (w 0x2c43508021009e 0xe2c38a404f829e 0x13c09d83cf02e6 0x13e05880210d72)))) (q (q (q (w 0x27bc04d848707c1 0x13e43be859d0b2a 0xecc1ac86c51142 0x2c63d886bf0d76) (w 0x42e35f85590711 0x18942d3824f0ee5 0xecc1ba838f07c2 0x53c2f986c0829f)) (q (w 0x123c3d886b10d2e 0x1ec4058848f0216 0x1ae402784690766 0x5ac32240b18042) (w 0x1b1426d86bf0d72 0x13c058828d0042 0x5ce42786c08217 0x2c40858021009e))) (q (q (w 0x844c486c08163 0x15741a687e68217 0xf408583d10692 0x42e058804f00be) (w 0x180c13ac3ef0001 0x15842d183e102ea 0x136c1f381e5053a 0x1ac412886c10d8a)) (q (w 0x1a5c058804f0766 0x42a058c0210d8a 0x2c602780b1051a 0x1ac4247814f10f9) (w 0x2c40b986970f62 0x1b52058c04f0042 0x1cda085c64710aa 0x1d820a7c65b1256)))))) (q (q (q (q (q (w 0x31c276433f8182 0xd4e2b8806b00de 0x53a1c4c1e51539 0xf420a7c3b31682) (w 0x6dc49687870aba 0xe2e51e81f7079a 0xecc3fe814f0165 0x24b40fe860c8167)) (q (w 0xf3e5028786829f 0x183400082d303fa 0x5a405d89c906e6 0x168c3c4823307c2) (w 0x9442ad85610f7a 0xd3414c82010e32 0x53c1e883490aba 0x2cc38c86cf04a2))) (q (q (w 0x1ff4058804f0766 0x1fb445d86568167 0x1c543fe87330082 0x2ce1d980b3029f) (w 0x1c4300838b0cf5 0x1a843218b1100ce 0x13c05986a70d52 0x17c2bb40b38162)) (q (w 0x13c05985590dd6 0x13a059c3b3029e 0x254027403d807a 0x1ddc4938372829f) (w 0x1e2411981690176 0x94414c855b0f7a 0x15741a682010e7a 0x13c09883d10692)))) (q (q (q (w 0xcfc31b405f80be 0x438a86570ea2 0x53c35487fd00be 0xf6059803d0162) (w 0x2cc01e814f0dad 0xa2402780b10516 0xf4201ec04f0162 0x263a02fc6eb0bba)) (q (w 0xd3415a40b38326 0x109c2638a728263 0x64c0cc808c829f 0x15640aa842314e6) (w 0x53c43e836508f2 0x4c41e884cf0602 0xe3c43e408d891e 0x13c01e848f011a))) (q (q (w 0x21f41b28796811b 0x133c17d844304fe 0x234485848f07a2 0x13c01e848f0162) (w 0xa2c02780b10512 0x29da01ec04f0162 0x1b04362860306a2 0x23601e80210766)) (q (w 0x2c62ac88831191 0x13c05884cd0815 0xf52058c03d011a 0xbec22181bd01be) (w 0x4ec02f83d105fe 0x234145804f007a 0xdca02fc04f0162 0x22441e5408d8732))))) (q (q (q (q (w 0x13c02f828f091e 0x147419882408163 0x123c10b8aa104ca 0x4c40b980b08263) (w 0x84027803d00be 0x1d9c05d81ac807b 0x215c26e804f8aca 0x225c3e582ad0d96)) (q (w 0x804005800f0022 0xac423c848108fe 0x123c20c86fb0566 0xae435a802708f2) (w 0xf415982b10576 0x37400940218042 0x78a013c245139e 0x85411e8013004a))) (q (q (w 0x17e0128a48807b 0x135c39d884f0e85 0x37606187c48163 0xca098c31d0065) (w 0x109c449413b83be 0x213c213826b1156 0x5561598508829f 0x15e424784550586)) (q (w 0x24e0b68092835b 0x91616280670a5d 0x77215ac7c306c5 0xeb42c542fb8322) (w 0x50c3a98a7885ff 0xcc61c085708603 0x38a19fc19312d5 0xc121a4c007001a)))) (q (q (q (w 0x137449a41338266 0x136c0588740869b 0x8fc01e824286a3 0x1b3a01ec1b902ee) (w 0x994120438b8d1a 0x11841f28994875b 0x7044f981f10da6 0x68436c86d507e6)) (q (w 0x23ec2e141c1884e 0x1c409843cb8ffa 0x1c408c413180ce 0x3a208cc52f00ce) (w 0x26fa074c209020a 0x21ca1e8c2c5081a 0xcc50f89f302d2 0x170c22786d50ffa))) (q (q (w 0xf4e26f83cb111a 0x2c140ef899f0381 0x216c0fe83d30cfe 0x1c42c386050b5e) (w 0x14bc1b080ff00ce 0x1b641f983d1117e 0xf2c4468427089e 0x30c1bd87fd0b86)) (q (w 0x26fa0e0c4df0d9a 0x63408c82c50822 0x109c0e08a730326 0xdec3fe85c3111a) (w 0xa6a08cc4df0d9a 0x125c25b41c192de 0x189c08c83d1870e 0x115436584270382)))))))) (q (q (q (q (q (q (w 0x22341e585c309be 0x82436041198ffa 0x181454e86188797 0xfbe46e866887a7) (w 0x1a5a205c209046d 0x106654d86bd0f9e 0xc0621c83010d71 0x27d221cc2651219)) (q (w 0x4643be443f9356 0x5dc50280768887 0xc341b144739022 0x261a0a0c3ab0282) (w 0xd8e0dc830d83e2 0x22e03a80350115 0xf82243c87f11a9 0x46444e4489876e))) (q (q (w 0x128e0008396892f 0x1f92263c1cd03b9 0x214a177c45305de 0xa2400c44538372) (w 0x1f441a686cc8993 0x11821a6c49d0992 0x6842198449084e 0x18b44b784b8899b)) (q (w 0x118412784550996 0x133417d82991386 0x156c366869f0dc2 0x46446a885b09f2) (w 0xf940f88707109e 0x27cc38387050e06 0x1c24229834d0e16 0x129a1a6c7070032)))) (q (q (q (w 0x1932230c49d0fa2 0x1c3400c82870b26 0x119420a8460893b 0xe2438684d50e0e) (w 0x1c2434f849d0d9a 0x1240914389869a 0xe2438581190d9a 0x129e0fa89ec893b)) (q (w 0x1c1c1c4870b093a 0x127625387068713 0x1c3424181230e15 0x127408c86cd0092) (w 0x1c341c484830e16 0xfc2024c709069a 0x6402483f306c6 0x2b0423240498e0e))) (q (q (w 0xd3604a87068247 0x13020ffc1ff0c15 0x1c34213870b1452 0x7fc231844908ca) (w 0x11820ffc4f90bca 0x109c38543899452 0x48c38384150712 0x1c3438381ff0d9a)) (q (w 0x7f43054123869a 0xe3438141ff8e0e 0x7fc23284150666 0x1c1438487070d3e) (w 0x1a1409188d50b5e 0x136c38540498092 0x1c1c26b870d109e 0x121a024c0490232))))) (q (q (q (q (w 0x46449a412385ce 0xcce2648aec83ff 0xccc12384eb0fa1 0xcce26480490e0e) (w 0xd363668ac90e19 0xd3412780010c59 0x73c199869f0d9a 0x5445008842869b)) (q (w 0xa8427c859d0c16 0x7ec213819b0c9a 0x1c3426b834d050e 0xd3600c87070666) (w 0xe26383841f0e05 0x9fc2ac84271375 0xcc0f882fb0372 0x1c1c1998049069a))) (q (q (w 0x661c483fd0032 0x1260f283330a0d 0x1c1c02481fb0d99 0x6423287068093) (w 0x69c41940198092 0x51413d8047002a 0x1eb43be84f509fa 0x176440f40158082)) (q (w 0x213c35740478ab6 0x69e24188d08093 0x2402199c3ed068d 0x1bcc0bb81ed04ba) (w 0xe260ff86d6869b 0xd365328247069a 0x8fc12e82470711 0x4643ab446182ee)))) (q (q (q (w 0x77403381e503da 0x2ec230823d03c6 0x9fc230434d869a 0x464020434d869a) (w 0x1c5408a86c088c3 0x121e10485ec8907 0xc0e13083030541 0x9744088a2708e5)) (q (w 0x2abc2fb449d83da 0x2afc0f144a7940a 0x2ec3028119036e 0x85425381e50486) (w 0x186225cc177047e 0x173c12c846f010a 0x18441f28461128e 0xf42fc874b0c26))) (q (q (w 0x17dc0058779005a 0x129c0f281970972 0x90c10082150c2e 0x181408c823f123e) (w 0x7fc302403d82ee 0xf624e803d048e 0xa9c15584310dd9 0x13041a1848c810b)) (q (w 0xd0e27c85e50bce 0x9e201fc03f010d 0x514065806b0932 0x134c27b851309fa) (w 0x9e2065c2970232 0x21342744461827e 0x126423084fd0aca 0xa5c08c84d309ee)))))) (q (q (q (q (q (w 0x32c0b0801488c3 0x134c2898143018e 0x196200ac2970232 0x62c3bb40c7820a) (w 0x151a065c1b903be 0x20407b416181ae 0xad425f408181f2 0x75440942b5819e)) (q (w 0xcac03380bb0512 0x4642b7448d842e 0xdac251448d891a 0x46442786f28933) (w 0x126425a8a471362 0xadc11d80bb0a2e 0x126610a80130576 0x1ee40cb85d11495))) (q (q (w 0x7842f4811907ca 0x169424c89d5101e 0x8f411d8201100a 0xabc10b85cb0ad6) (w 0x8f624682150026 0xf2246c1191669 0x8ec11e8a27160a 0x8f62468032807b)) (q (w 0x26c2246c1191361 0x1234195828903aa 0xcc24cc2170176 0xa240ea403d807a) (w 0x128e0ea83e8893b 0xe2e36c838b0d99 0x8f2253c1b70b01 0x85c01e84a70656)))) (q (q (q (w 0xd2c19a403d869a 0xf601e80328657 0x12d219ac3710825 0xf2195c6830656) (w 0x1fe4540403d8932 0x6f44da434b952a 0xf41328242837b 0x126411c834e8933)) (q (w 0x46407e4239842e 0x1484000863681fb 0x27ec1f444998e0e 0x9fc2c080330512) (w 0x129c1a68524894f 0x1102253c28913f6 0x8e425344418372 0x19c27942398512))) (q (q (w 0x290403281a1007e 0xd240a982b7057a 0x1244143839701c6 0x296c1dd84b306d6) (w 0xc0c01981910316 0x90405d8169123a 0x8e44fe81770002 0x182181c28904c2)) (q (w 0xc0c0bb828913f6 0x97411c8241047e 0x861eb802080c3 0x70a11cc4db0749) (w 0x28140ee89010eea 0xc0e0f6817704ba 0x55448043a580c2 0x7b40bb825d12d6))))) (w 0xe9403084a78996 0x74b 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425561),(1,188022327369750),(2,1338782651207984607975840436797446),(10,264949393987824728702504419354),(11,136901412913206),(12,14362787926),(13,139104396075201),(16,16309264599),(19,64986920965243517535568010),(25,1425454),(30,1121499123834839191),(31,64080595584952514221555852),(32,3408000),(33,136904701657303),(35,15201202550773226414105),(36,9187564022332639903798),(39,4361238059448159983270460796624946),(43,981890282352779328),(44,129207784136843),(45,1062978719843827886),(46,1139547610426065079),(47,824254950485975175),(48,12953542839),(52,190222692999197),(54,95666102001689),(60,11678122127),(61,1062978719844090060),(64,65288783350142316842197135),(65,127005875183766),(66,199027308986435),(68,8892118861434261217419),(69,6494042131851751071879),(70,614083247070718255807155339414),(72,37782621509041917975085085),(73,31131869222130632009891854),(74,16980517099),(76,282270278373146871828672757766),(78,4722884453457749278807),(79,65289816507427531120648328),(84,1094498968963309715),(87,76473745663678469178458306),(88,1121529361075282034),(89,139104933011633),(91,4929105909737411996040937256116362),(98,38690090808156164995727385),(99,1089956879381520411),(101,129205167054990),(110,396364600662245401),(111,1022435325195247754),(116,4243142982560129671197),(117,16107708569),(118,1932112965726191642),(119,1121530463339176129),(120,127008022913177),(121,55616380669045303061651592),(126,105565397712943),(128,136905372655769),(132,9187577560622870315190),(133,70729244699792236700237838),(134,117660630597718),(136,1085473625417654417),(139,104581381609606656260014171),(140,1572993),(141,1022419930287661190),(142,15503999161),(143,157233854144537),(144,3383643),(145,576520133112717354),(150,1288079524898250777),(151,12987624852550709149788),(152,12416499727),(153,8707854107422428995739),(154,10552375363259330912270),(156,16174669994),(157,96768432914478),(160,856757880895007686586844528662),(164,1089995916877168823),(166,10589512082077089005656),(167,136905439977665),(170,16376553667),(176,824242854582894678),(179,8634058096980703723567),(181,70375925571613),(183,1053948423999258730),(185,1139547607875928122),(186,1116994972370542650),(195,1040455773166362759),(196,1040432681274515591),(209,1099011914909302966),(211,4722929499351238410332),(212,1121528813870317752),(214,76473745663681218024734920),(215,856689267492560266756656152582),(216,19194404878),(217,262473513392659557448776171530),(218,235851351547918),(222,9298240006267967332491),(224,1121528812058198169),(227,869295894964707473),(228,626471715551038917278556504230),(230,1139547611231355047),(233,14351864157160289263626),(234,16913399937),(235,1134992877669056600),(237,96218677125255),(252,106115221397649),(255,12885434424),(258,106394770402113081545195648),(259,166029410254886),(263,1040432681274704047),(264,1292666692107460667),(265,9150639005139001606187),(273,8120705079),(275,1837523629790421058),(276,208915598835803),(278,157234122432526),(280,8855473083359028437034),(284,544999332760977464),(286,12886327447),(290,896294946834407449),(294,1135043455740772441),(299,1089973924697964658),(301,132506990739623),(303,9150566928850178768986),(314,1139543212647719057),(318,41377089602727330020783684740928847886),(320,136349643128921),(333,136905372663961),(335,1135026965348057115),(346,391858252256043022),(356,1080992565912002603),(358,1117024659184812124),(362,120409946644614),(363,126457260597382),(365,128108541304966),(366,7416487435122425118868),(368,977391632407462054),(373,1711500358142894172),(374,13208337187767973240879),(375,9335110967619747274927),(376,9298212957725321977899),(377,9597616150),(378,9298275989429750333531),(379,119860459298954),(380,128657491845258),(381,128104917229738),(382,129207784546474),(383,23018553358),(384,1288149352678916118),(385,1062955627415265455),(387,284756435391235132836865458182),(390,132506654728362),(393,139104932790485),(394,1558366974286454813),(398,101716570980494),(400,1085496717980950733),(401,132506990485703),(402,12470512453668838203410),(405,9187568539678109270162),(407,12766227891575069573179),(408,1837523629521780761),(409,8966176092743498285194),(410,1040455773166289047),(414,1135024764043100249),(415,1089973376687415471),(416,1837523629521952834),(417,112434824153659314663161908),(418,576519582752784426),(419,1058470171877130378),(420,117657945956491),(421,40686628233238),(422,131953946189999),(423,1135044011536875687),(424,133053860028530),(425,30226244840637926830432271),(427,4206308056053152636946),(433,1085496718316232879),(435,12953264273),(450,36271464338121268625162264),(451,1121515618656944322),(452,16107700280),(453,846824134927031085112714854422),(454,16175128752),(458,123623216985055448724119566),(462,846853145309220565352855535686),(464,13872496536164938293303),(465,111829881506892948152139803),(466,139101174423727),(467,136904701427887),(470,136901480038550),(477,136904768684215),(479,1612345298024849446),(481,4575242941376037019676),(482,1139544312226996437),(483,131955757875289),(485,1080966172868272179),(486,1040428282691068039),(487,601697498894834647785387901062),(488,9187564043775331893442),(489,1116998270368276528),(490,133603213631638),(495,136902150955153),(499,139104396075184),(500,106115154051119),(501,8966176092743229816966),(503,1116998272919207993),(504,16242229475),(505,16242262243),(508,3288653839),(513,1612380482799722566),(517,11437499272096353927190),(523,110025605586145804856934443),(524,6125867125761287662362824324538382),(525,981886983817895994),(526,1085494517279613073),(533,1085463728873414795),(535,58829979476015),(539,136355549724761),(540,1121502972125511855),(543,1040455773099253926),(544,1062978719843836079),(545,3506368),(546,9335174031210683580598),(549,5111781311830288920194593298546779),(550,896376796195283413657660768326),(553,9335137998015013806255),(560,16616688747295328213824345473661616134),(565,1117024653345759287),(566,576524531696156754),(569,7121267467952464199814),(577,131956026589211),(579,4722884429266077171738),(580,1585337445967945816),(581,1139547609419432119),(582,12885286934),(587,12885655640),(588,1288161449186017327),(590,131954348875905),(591,157233853972505),(593,1135039060446208047),(595,9335119960524075753647),(596,1040455773099180166),(600,108208048433055081740124230),(607,157236001693710),(611,76473745663649878990250154),(617,3539072),(624,14351864145614343323654),(625,8389558363),(626,14499438098204019736582),(627,1135035763588415581),(630,15089733908562725388294),(631,1842027226665943074),(632,1896072624640409638),(633,211692274780913678),(634,3514655),(636,3383424),(638,8590147606),(639,76473745672675222737191064),(640,184171888844814),(642,1288077326143430681),(647,188030850195478),(648,8590147598),(649,3547423),(650,1787984031137497122),(652,963872582959571002),(653,1135024762164027481),(655,114857140314786375599358009),(660,1089998116370202807),(661,2973999),(663,396364600662237198),(664,19194560534),(665,3547439),(669,1058442681200550027),(670,58034047809302028981575737),(671,1414189110826254383),(673,1094477526070608022),(674,1441283832355430465),(677,3547447),(678,1121496924475826326),(679,8120705049),(680,1058470171944280203),(683,136904701575351),(684,15705358563),(687,4722911482202137567257),(689,3547457),(690,576491542320398358),(691,581900129672843494267743715462),(692,132503433502859),(693,124804368777350),(694,80273610948643),(696,224307083640898),(697,70376864882713),(698,6789108968389319221393),(699,1139543211104600258),(700,1139547611231781084),(701,3514703),(702,3187027),(703,1612398074985767010),(704,132503433502890),(705,8966176093294126874824),(706,116010826260627),(708,3514711),(711,596752388752150814567853211793),(712,127008761127095),(714,3514715),(716,1085473625417687185),(717,80273610948709),(721,3514721),(722,1035908187906162790),(724,21475369008),(725,13355960682153648021546),(726,3449191),(727,3481959),(731,842270998598467723),(732,2089335802574041076548443320836114),(733,1094498968694833299),(734,1085494518957547718),(736,157234122432534),(738,1094498968694874259),(740,4427745561524495204404),(741,1089951383434608754),(742,1089998118584795319),(743,3416435),(744,3449203),(746,1121529913046376658),(747,131951194357894),(749,1121529913046393045),(752,702641815480746012),(753,1116972981198831736),(756,1053922586415644778),(757,767595368392434672892146884658),(758,576493191252230170),(759,1396163716999209010),(760,1085495068042272966),(762,576509136654090262),(784,132506990731457),(800,1139543212648358089),(805,4722776358269995270214),(807,133603750527158),(810,9335137998015014060236),(815,1094477525197996179),(819,138554640253132),(821,2029353540382831616014),(836,136904768684185),(837,136904701575321),(839,104581381609640741120475162),(841,9335174030110165246157),(842,252231819058159630),(882,981864992377716826),(883,1558296054712647739),(885,1139544311555875029),(903,136355548356630),(918,481935743770910767),(931,3383583),(932,576510784042360857),(933,1044962120432017583),(934,1117019161626460249),(935,563013731270271032),(937,157236270161942),(938,3449209),(940,1094503917638443206),(941,977399330331181209),(942,481935743770910734),(943,136905506873557),(945,23689609230),(946,136905574121665),(947,576527280542253112),(948,2891904),(950,4722884455657577693222),(952,12282380438),(955,1058448728514674830),(956,828762948495417479),(957,131956026343517),(958,3506304),(959,2351232),(960,108205613165563492789141574),(961,157236270161934),(962,132502896386157),(963,8965991420966902775942),(965,157233853964302),(966,9335174031210683621558),(967,4611978784842518511658),(969,1044962122311065775),(970,1121523864993988761),(972,1139543212648317130),(973,86319984803898),(974,1121530463808848073),(975,963850593868234838),(977,3481935),(979,3449143),(980,9150639005139001679915),(981,2842939),(982,3416379),(985,1134987379708313724),(986,864771402066083904),(987,837749804301860922),(988,3440768),(990,3383607),(992,3449175),(993,2810143),(995,3383639),(997,819735405792378934),(999,4722830383871055749134),(1001,1040432131183337622),(1002,1139532216458084546),(1003,1117010367546597430),(1004,3416445),(1005,1121530462063755417),(1006,213311967363138),(1007,69521204589670402100715667),(1008,1058448728581857446),(1009,136354072633434),(1010,1062978718233223343),(1012,1139547611231699122),(1013,1094504467595583658),(1014,3416411),(1015,1094503917571162290),(1017,1135044010932404326),(1018,1515585),(1019,1139547611231748312),(1023,136351656714294),(1024,1040432130981970062),(1025,8590467120),(1026,15503745190),(1027,136354877939814),(1028,842269899086766219),(1029,26391433494550),(1030,16174678183),(1031,106114617491598),(1033,8590114830),(1034,16644964481),(1035,842274297670213779),(1037,1540279456910983183),(1042,1418697662014439474),(1043,16174678125),(1044,1085463728604979342),(1045,16174751920),(1046,133056746094706),(1047,14429905049),(1048,65289927079803932852248712),(1051,1693419988129865753),(1052,70374851567663),(1060,16712081553),(1062,14351864159359312551942),(1063,139104932995265),(1064,129207784038539),(1067,1116999922856960055),(1068,13651108582383788974135),(1069,3481963),(1070,1414193508872806426),(1072,3416427),(1073,70372704010282),(1074,16175136817),(1077,70372435369998),(1078,905332938857906342),(1080,70374583033881),(1083,1974508),(1084,9335119983615564906690),(1086,16712106200),(1088,684627416971264024),(1090,1094477526070509718),(1091,132506655146167),(1092,8929066404872709161106),(1093,1085494518957662409),(1096,136905573982409),(1098,222849156487367541195838472207),(1099,1094498968359362743),(1102,8590688344),(1103,576511335945879578),(1104,576519582350270546),(1105,68725584314442),(1106,30226503176130747173060614),(1107,1099011915513651410),(1108,391845605993062425),(1110,175930249584696),(1112,15089733908562725429258),(1113,132506990739649),(1114,136905372786864),(1115,481935743770910742),(1116,1139543212648243401),(1122,8590319642),(1124,1099011914909311159),(1125,396364600662482970),(1126,15503999174),(1127,576517383058546710),(1128,576529479565672540),(1129,14832107608),(1130,3473536),(1132,70374851567638),(1136,12282175623),(1137,576529479901085761),(1138,576509136654090295),(1140,157236001693722),(1141,576527279736946744),(1142,100617193570454),(1143,1058448728716075162),(1147,9298276039463033012434),(1148,108816532174561988607492166),(1150,8389353560),(1152,7158165463547868733606),(1153,1121523865061171353),(1154,138554573152451),(1155,13208954254035520340038),(1162,972895731106496535),(1163,1103452285570842680),(1164,98417969029258),(1165,136905372827879),(1167,1094477526137757862),(1170,1085474175173714095),(1172,1558304301049856059),(1175,15089733922307694616582),(1178,8590467128),(1180,1540287703315832914),(1182,133605831123122),(1187,70373106712624),(1188,12507189738243388162054),(1191,4722911482202137485337),(1194,8929061901822569136274),(1196,238052857880632),(1198,188567989174286),(1199,7158129430352400441490),(1200,117659959230487),(1202,10589516532345838510105),(1203,133605831155925),(1205,1089973376754573487),(1206,1540294300318351379),(1207,1121515617918664857),(1208,1121502421899804825),(1210,73450914551754191149826242),(1211,475424591429361582716973351048),(1212,8633913992245169733770),(1213,127558852821167),(1214,106114684551321),(1218,601707171482019217629267410998),(1219,127005405601962),(1221,157236269916174),(1225,157236270161967),(1227,1360178899841269774),(1228,4685796227187843842207020426387478),(1229,873796744135131270),(1230,8966135548799832473746),(1231,8929066404873044705419),(1232,1040432681274695830),(1237,1040455773099180175),(1238,1121528813870399654),(1240,8590319638),(1242,1135039063265132714),(1244,824256600088977543),(1245,1135043461848514738),(1246,1094503917571063974),(1248,1094503917638443174),(1249,12416573610),(1254,1139543212648366256),(1255,968374537145409671),(1256,138553096110173),(1257,8670987648018593210506),(1258,1058470170803527855),(1259,129205167136943),(1261,96768768483463),(1264,136905573728423),(1265,8634116660276386717862),(1266,128655344214191),(1270,16712081584),(1271,1558304301117038618),(1273,136904701657263),(1275,15637864598),(1277,16913465473),(1278,1121502422369714342),(1280,136353804386393),(1281,1089954680358510679),(1282,96768768655499),(1283,1089973376754573478),(1284,15637799054),(1286,128658095595687),(1287,70374851321870),(1289,21475369016),(1290,1135043460169924701),(1291,1117027411990945979),(1292,73146875099735434166681735),(1293,132506721837201),(1295,1053944579198673062),(1297,96768767614991),(1298,1135033558256771143),(1299,101167351849095),(1301,1630361895557619754),(1302,981870491076845706),(1303,130302598029450),(1305,1085484072120631472),(1307,15089733908563463725062),(1308,123615100178949695544115210),(1309,1932092074401251350),(1310,1085463728873414798),(1311,8670811983992216232071),(1314,8634121186418619629703),(1319,1040432681274720431),(1322,16175128769),(1323,1058472918978617519),(1324,66195846802871445708161179),(1328,1121528813870309527),(1329,70373710807054),(1331,100617059246230),(1332,1085473624813813895),(1333,119857236893723),(1335,70730203930465924903460878),(1337,1139547611231748280),(1338,1089954680828477532),(1344,183623408468015),(1346,1396163716999208998),(1347,1288061932712206361),(1348,97318524502158),(1352,968380582781444234),(1353,136904701575361),(1354,19193520150),(1358,66524816007216),(1359,138555110088899),(1360,1099011913835569335),(1363,138553096011869),(1365,837770698042949747),(1366,238052857880624),(1367,828762948562706567),(1371,1914089222441812010),(1374,70372703944730),(1381,10134487054),(1384,132502963740842),(1386,9187451442788793073848),(1387,96768768655375),(1388,106114617417881),(1393,532528),(1395,1450049),(1396,100065222516759),(1397,532536),(1399,70373106704409),(1401,96768768688143),(1403,1425423),(1404,157239760052279),(1405,16912613505),(1406,1135043456009371735),(1407,16712081601),(1408,9187577548526832779416),(1410,100617059180686),(1411,100617059221646),(1412,9187451410349575798929),(1413,30226244840637926830432266),(1417,100617260572822),(1418,828762947891232815),(1422,134702188167317),(1429,1116992772810219577),(1432,98414881103898),(1434,10134487087),(1445,1693423836756484184)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2082629 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9744b58a9f1201 0x9761d281ed02ee 0x11ca0dac1b50ef9 0x129c1498aaf07be) (w 0x97413081ed0606 0x2bfc251425d80c2 0x281a149c25d0066 0x21a059c18b0166)) (q (w 0x6745138579145e 0xd2407181531602 0x2941b5848f14e6 0x44fe8243140e) (w 0xa34150848b04ba 0xa4c13080610166 0x19403e803e810f 0xa34150834902a6))) (q (q (w 0xe5c15e82b704c2 0x97400080610916 0x9dc1f28824807f 0x1b0439582c90e66) (w 0xeb410083e90162 0x213c12e8033007e 0x1b0201fc06100ba 0xdac3b8820102ce)) (q (w 0x52402d803f07ae 0x73424084950996 0xa34043817d13c2 0xa4c427848b0166) (w 0x984030825d0066 0x2ec5988240807f 0xfc40a83e880b7 0x221a02ec25d0066)))) (q (q (q (w 0x84c397852907da 0x1c2c06e88a9058e 0x18ec1cd83d70502 0xa3432d81050002) (w 0x136c36289fb00ba 0x18412e803307d2 0x6c4fd4065807e 0xfc12e803307d2)) (q (w 0x1cb439b401b80ba 0x19438c83b90036 0x27ec362828d0cb6 0xcc01f83e909b6) (w 0x287a00dc25d00c2 0x16c27e403f82ee 0xf601e824280b7 0x4c2b582b1112d))) (q (q (w 0x1860f8838c80bb 0x8fa032c37907c1 0x5f4132803d807a 0x21e16882e280fb) (w 0x462058c3510231 0x123c23c40b38036 0x38e26b848881bb 0x1f7a0a4c15b0365)) (q (w 0xafc2c741538156 0x5f6154830682cf 0x238a044c14b0111 0x156c2d441b389be) (w 0x77a0e6c1470e8e 0x13540d342138372 0x8fe09385b6834f 0x1d72120c1e515ad))))) (q (q (q (q (w 0x17d212ec07107ba 0x120c0a242618616 0x15c08542938e8e 0x2144065410b8d9e) (w 0x8443c1430393a6 0xc1e0de89d28423 0xe321a8c45110ed 0x116c20f89c10316)) (q (w 0xb041eb807b0dd6 0x1ec375845a872f 0xdca03dc2c107ae 0xe9600382d7166a) (w 0xeb61eb89fb068e 0x27ec1d683a5037d 0xa41b943a5839e 0x78448080130476))) (q (q (w 0xcc0f881770ad2 0x1bac15d8217074a 0xe5c0a983270bb6 0x1ec4b382bf127a) (w 0x18bc06086a080f7 0x18f406086ae8477 0xb5c0708372874b 0x413f8347000e)) (q (w 0x54c03d899d0606 0x259c15f83d7072e 0x1aba03dc327127a 0xe5e3a2863d106e) (w 0x18bc38c88370d41 0xe5c46883ad876e 0xf7e4fd84f90bb2 0xa4017831d01f1)))) (q (q (q (w 0x8e06c83730046 0x1abc3cd82510ac9 0xfe454e43e98e8a 0x1a8440986cf046e) (w 0xa1c1f482290e32 0x152c27c85e504e6 0x1c6a114c9fb09a6 0x8a44e884c3022e)) (q (w 0x8c16b83730176 0x13e42f282010002 0x27ec1eb877d0b2a 0x17641d68396822f) (w 0x4ba114c9fb09f2 0x45c114812f8cce 0xb044ce84f90b3a 0xd5424085db13f6))) (q (q (w 0xf5c03d832708f2 0xafc49e81530dd6 0x157c367411792ce 0x1b720a9c62f0502) (w 0xedc31e824d0abe 0x16740978a1502a6 0x25e2097c9fb09f2 0xb5c014802f000e)) (q (w 0x4bc00080db06e6 0xafc08b801b042e 0x24f42ed89670582 0x1ec19384790902) (w 0x3c4003c6eb07ae 0x1dc0cd80808053 0x2940bd840f12f2 0x61c014899d001a)))))) (q (q (q (q (q (w 0xd5449e89670002 0x1c03d832708f2 0x7f441383de8053 0x8a412f82cd05ea) (w 0x11e424085db13f6 0xa437583d7064e 0x130c14f868e805f 0x16742cf81210fb2)) (q (w 0x12042ed89fb040a 0xf5c03d832708f2 0x2822078c0290dd6 0x61c009879300e6) (w 0x1c6c21786c6822f 0x264c14041218e72 0x134c44e851302ea 0xaec07881170066))) (q (q (w 0x1c37585db13f6 0x3c601785c50052 0x1ae412c81ab0f1d 0x3f409083b70c5e) (w 0x65c502411789ce 0x61c3c981850026 0x3c450a81170066 0xf5c014802f0b8a)) (q (w 0x8042ed86eb0576 0xa6003807b127a 0xbe4fd8a550599 0x11e424085db0452) (w 0x6c375800707ae 0x261a078c3270052 0x3c400081ed0386 0xa400d899d001a)))) (q (q (q (w 0xa6003807b064e 0x1a432e82230f35 0x138c39c87450d5e 0x9cc4fd877d0b2a) (w 0x18438a4069842e 0x11e424085db00d2 0x1c1eb807b064e 0x1a6375893d0052)) (q (w 0x18f431d81b30c4d 0x3c61c1823880f7 0x3c43a2874f0db5 0x8a401783ef00f6) (w 0xa40348001042e 0x176c23c8481000e 0xf5c19386eb127a 0xa61b688cc800f))) (q (q (w 0xf3a017c00711ee 0x5ec4bd8197100a 0x1ee40a82cc80d3 0x115420f825b081d) (w 0xb3c161807b01e3 0xbc00388cd055a 0xe0c4a786a880f7 0x304173834a822f)) (q (w 0x45c35687190e6e 0xee4145865a8243 0x120431b81170e32 0x2054466836d08f2) (w 0xb0a08bc21707ae 0x1c08b888b01e2 0x232017c07b005e 0xbc15b82b1055a))))) (q (q (q (q (w 0x86c10b80e1000e 0x1a4000402f8086 0x65c4c3402f805e 0x604209406992f6) (w 0x11fa017c02f05a6 0xbe01780298052 0x1c54399842f0d81 0x8740bf841280f7)) (q (w 0xbc014836d065a 0x5fc19a8242811b 0x48431b40f1823a 0x20540e180690066) (w 0x68443186c080d3 0x72420f88150fd6 0x107c0ce80f900d2 0x123c32784810402))) (q (q (w 0x66c20982c5081e 0xf5c207841306d2 0x267405280a1001a 0x11e4014802f01e2) (w 0x107c12d4029811a 0x45e44582c308aa 0x6fc162833300d1 0x6440bd840d0002)) (q (w 0xf5c2478029022e 0x193c23c8481000e 0x234078899d001a 0x10c47b4029805e) (w 0xa6003808d0052 0x6740cb807104f9 0x401989b50342 0x18da017c109095e)))) (q (q (q (w 0x1aa438a86c10e92 0x754034c3d70087 0x2e2046c3d7060e 0x1b02078cb1d0b76) (w 0x45e39f87150422 0x3ec078814b0c29 0x1c0468a9101f2 0xf5c183864f0212)) (q (w 0x65c0c8819d140a 0x42425684af005e 0x4263ca808c805f 0x236084826f0119) (w 0x26d40d081d50461 0xbc04680330052 0xc1c48c8346805f 0x26ec24d81a3037a))) (q (q (w 0xbe00383d7005e 0x4c03ec07d0935 0x2360de89051192 0x234084c01b0521) (w 0xbe003802f0b8a 0x1714464807d00b9 0xe1c01c808680fb 0x109c003800b0586)) (q (w 0x19aa043c02f06a2 0x1694440816d00e2 0x86c23f408d8f96 0x14cc4cb4121865a) (w 0x1e403885a70062 0xd941b78167040a 0x23dc4fd803905a2 0x23400580870586))))))) (q (q (q (q (q (q (w 0x6fc0d0807d0242 0xd440148007068e 0xbc019800107ae 0xd941b685f08073) (w 0x1c00782c30852 0x1e601c802f06a2 0x10a403c83d111ed 0x1c01c800f0586)) (q (w 0x126a01cc02f06a2 0x7c400381a313da 0xf5c01780390606 0xbc1818108805f) (w 0x23b2017c3d70072 0x27dc23240398316 0x1f6038811680f3 0x42444b836f07a9))) (q (q (w 0x15602a82f8810f 0x236004800d00ed 0x18340f889ed0895 0x184c30d84d7154e) (w 0xbc00381098c2a 0x245208bc00107ae 0xab454f8813071e 0x19c03a80130562)) (q (w 0xd9c0f08a050232 0x48408b800103de 0x1f2c26b886a822f 0x19c03a87b31102) (w 0x4be0f781e1140a 0xc4431b89ed11ed 0x18bc31a82e71146 0x13d43e781e50f16)))) (q (q (q (w 0x54e1eb84d70efa 0x54a0b3c2250131 0x2bfc4fd415380e2 0x26c40bac11903aa) (w 0x47a0c0c63d0182 0x54c3be863309ea 0x23da0a9c18109ae 0x228c18886a91092)) (q (w 0x1a8435386af05ce 0x4bc01983d702a6 0x21c08b8121000e 0xca097c029005e) (w 0x4bc30081530212 0xf5c0178029000e 0xd5a084c117010e 0x228c1d4809b0672))) (q (q (w 0x1c5417383b701c6 0x168c399873f0e42 0x754020877d0fda 0x11a40c8818b08ca) (w 0xbc1eb83590212 0x1df417380ec81c7 0x1ccc39f8715022a 0x3b60ea83d70d82)) (q (w 0x14cc01980710831 0x27b426981e503e2 0x68c24d80ed02ea 0x1c017808701c6) (w 0x88c358402f8052 0x1a5c362841b051a 0x22843f683ab022a 0x1862043c2e70082))))) (q (q (q (q (w 0x127c31d40e386ce 0x24a42cb851301c6 0x136c3ff86c5022a 0x22da043c0870232) (w 0x77a071c0c107ba 0x18ec0008367011a 0x1ffc0fd86c501c6 0x1b12071c11909b6)) (q (w 0x14fc3128697106e 0x1d5409c80010066 0x38c02087b90f5a 0x2674100800d0386) (w 0x21e043831108fe 0xed41748b0b11b1 0x1c7c37686e70756 0x38e26d81150ce2))) (q (q (w 0x267400681c30271 0x18d400080e30622 0x1ee43f68755106e 0x1afc39b84db0082) (w 0x2812006c0870d4e 0x2b440f881c3101a 0x38e00081f1010f 0x1ee43aa88370c5e)) (q (w 0x34350871909b6 0xbc0d1848f07ae 0x132c0aa8a32801b 0xbc003846308aa) (w 0x3c29e86fa81db 0x42600d8a330016 0x18ac37d83830ecd 0x118c22a81091466)))) (q (q (q (w 0xbc003803f0002 0x42600685c50166 0x7c4019880301f9 0x4240f280b30036) (w 0x22440d6400d801a 0x1c010800d091e 0xe4076400d805e 0x120423c81a306de)) (q (w 0x151439e400d801a 0x2cc07e84d30ac6 0x1b3a084c01b01db 0x200c27a86b10ea6) (w 0x79401c80bb0efa 0x2cc0848033007e 0x20bc00683d70036 0x4261b2848a8167))) (q (q (w 0x2ce01780b301ba 0x45e354846b0dad 0x1bc436b84830029 0x1b0435487210ce6) (w 0xf5c00680b30e66 0xcbc146877a802b 0x1043f680150d82 0x2cc0d1848f102a)) (q (w 0x361eb802f001a 0xf5c40a80eb0085 0x1d9c1bf8352802b 0x1bc439e81b511b2) (w 0x1aa439086730e2a 0x120408b88150d82 0x561eb80150346 0x2c1a059c3510ca9)))))) (q (q (q (q (q (w 0x236401980670176 0x1c543608839036a 0x541eb80b3102a 0xf5c017800d0166) (w 0x3740848444802b 0x36017800d002a 0x123c06e836510f9 0x1c434a4015805e)) (q (w 0x17aa084c6990c4e 0x42414c855b0f7a 0x401983ef0e7a 0x8041eb80b30606) (w 0xa400a88c908f6 0xbc00682890232 0x4265758108822f 0x1b5436780571141))) (q (q (w 0x4641eb83ef15d6 0x3dc01d815680af 0x15c00089c301f2 0xa2c13f80b9022e) (w 0x1c23d88c90512 0x540068121005e 0x257a02bc36f0622 0xa1409480511512)) (q (w 0x3d403a815680a3 0x4c0bc80370062 0xf5c0788051036e 0xac40068121000e) (w 0x15c23b836d06de 0x34017828b0002 0xc6006802f0512 0x1a6436d88370c4d)))) (q (q (q (w 0x13e43aa855b0532 0xa241f781190f72 0x12040068037805e 0x150c02b8031002a) (w 0x341b7805708ee 0x9c44e180008063 0xbc028c28904fe 0xc444b847f002a)) (q (w 0x55c04f4057801a 0xa2c14481ef032a 0x215a05cc001140a 0x1f2c26d804f142e) (w 0x48400387870bc6 0x8040068897002a 0x13e23c848108fe 0x77c04f807302ad))) (q (q (w 0x62c0c7828b0512 0x36402781b70172 0xc401780070002 0x27e1b88057001a) (w 0xfbc01982010211 0x11fc017828903c2 0x384012802b002a 0x4840188897013e)) (q (w 0x251c36b40b9801a 0xfbc171857701b3 0x79400a80070232 0x7ec38740f5805e) (w 0xdc405d801501ea 0x27c070801f0016 0x65c0068121112e 0x7e01880330172))))) (q (q (q (q (w 0x7c408c83ef01b1 0x2e40f2801f101e 0x27c070802b004a 0x3401888970242) (w 0x120401b401f802a 0x54006889708f2 0x8c16b40258062 0x414580f105ba)) (q (w 0x15c00f8373004a 0xa4003803108f2 0x25da00fc00d005e 0x7740ef818f00e6) (w 0x6540f789768047 0x8c0bc804e804b 0xda41b5802503ba 0x1c14580f10512))) (q (q (w 0x225c23c805104fe 0x5400f836508fe 0xe22011c02f001a 0xe641f782df08be) (w 0x940118000804b 0xbc00382890996 0x3444b8479002a 0x1a5a003c01f06ca)) (q (w 0x1df40da84f5026a 0xcc038806d0c5e 0x2c1406f80b6801b 0x5600382b302ee) (w 0xb5a00fc1ef13b5 0xb841cc402390da 0x8e138802306e6 0x20c405681330eb5)))) (q (q (q (w 0x8c01d814b016a 0x124c56581ef003e 0x15e4268828f08ea 0x6e421d843d00ce) (w 0x46401081dd03c2 0x4c196801507da 0x14ec00382b3003e 0x354079402383de)) (q (w 0xa608c8042804b 0xf5c0148025051d 0x63c159801f0026 0x8c0c8818d139a) (w 0x7bc29d8015000e 0xdd40a68144802b 0xbdc15e82d706e6 0x3fc51684cb0fca))) (q (q (w 0x19c145865f08fa 0x5410981b90f0e 0xf5c0118191139a 0x4c19683ed0232) (w 0x14ec00382b3003e 0x46c32f401583de 0x4c14a82910372 0x14ec00382b3003e)) (q (w 0x20c200ac01503de 0x10ec17d40238296 0x21e2014c46308ca 0x123c2bc875f1122) (w 0xae00382b30042 0xa200ac0150c29 0x56003801503e2 0x732017c7690409)))))))) (q (q (q (q (q (q (q (w 0x79401c80710176 0x6440cd8b148063 0x3f408c803108ca 0xdca018c0150066) (w 0xdd43a685ad0afe 0x8ec1d288fd0f72 0xb0c193848d0176 0xf5c20a84270852)) (q (w 0xfb408c83e30566 0x25400a80010066 0x21dc0188451000e 0xbe08c802e8063) (w 0x7f40178387096d 0x114401884650326 0xacc1eb809510ee 0xbe00a8001000e))) (q (q (w 0x46431b886b0d51 0x401980710063 0x3b201bc02f002a 0xcc01b802f0002) (w 0x8f2021c02b002a 0x13e01b8771002a 0x10c027821700f9 0x54019802f006e)) (q (w 0x1c4149401587ae 0xe3408c82990ab6 0xfc019824701fa 0xf5c01c88850486) (w 0x1c00a855902fe 0x247c03d8032805f 0x107c0cb819b140a 0xbc1b880df0822)))) (q (q (q (w 0x542ac83d702fe 0x10bc34b402f800e 0x12da01bc6a10d4e 0xfe21183a706d2) (w 0xdcc1ba877b092d 0x67c1968025080e 0xf5c1e6803b0026 0x5ec1598a051522)) (q (w 0x185400380150ab2 0x3e409b8156804b 0x10441b8836901f6 0x940cb819503de) (w 0x1c00a855902f6 0x1a640608626804b 0xfbc08c8aeb1026 0x13e575810a8087))) (q (q (w 0x7bc0f080670085 0x1c00a855902f6 0x9630a802f004a 0x15ac03b8023009d) (w 0x1044522806706d2 0x664138831d140a 0x9412381930336 0x15640bd802f07ae)) (q (w 0xa52011c007002a 0xe9c1b484230fee 0x1c01180150ab2 0x940318304804b) (w 0xacc16782c30042 0x115c1eb80550ebe 0x1dc1d383690fee 0xfc18e8193140a))))) (q (q (q (q (w 0x5ec0118423148a 0x8600380150ab2 0xbc01080010061 0x86010803300e2) (w 0x1564010806115ed 0x1da2011c015000e 0xda40d482050232 0x64c0c581fd0822)) (q (w 0x107c08c83d7071a 0x29cc1f78aea804b 0x4012841f0326 0x15640108061005e) (w 0x107c2328015000e 0x1c00a85590042 0x8c012828b0216 0x84030800107ae))) (q (q (w 0x8e00a80070ab2 0x8c01b81190019 0x8403080330002 0x540038559005e) (w 0xe342ac401587ae 0x8600a800703f6 0x7ec102882b03f1 0x2bfc1eb84f90b3a)) (q (w 0x932011c175002a 0x16742f283e105d6 0xf5c01189d109f2 0x2540ba801515fe) (w 0xa400040238042 0x1c0fd80210046 0x540758021802a 0x156450689e28047)))) (q (q (q (w 0x20540118068804b 0xac00a801b0042 0x52014c0150512 0x7b4012402b8512) (w 0x3640a800c804b 0x34211848f0ec9 0xac0128033006e 0x1c1eb80290ab2)) (q (w 0x8c01080150036 0x21f424084e2800f 0xedc16688fd06ea 0x1c0ba80230042) (w 0x841eb87150e7e 0x33c3524007800e 0x564b78902801b 0x86086801b0031))) (q (q (w 0x1702011c4150805 0xb1c0064025819e 0x522014c35f06ba 0x9e413b804b038a) (w 0x19c038813a8057 0xc657484fc805f 0x10fa01bc37d008d 0x1eb442e403f82f6)) (q (w 0x93c36740438a16 0x2824019404b8c5e 0x13d44098a9500ce 0x4c4409404f8efa) (w 0x184c091860c80a3 0x15e26b88d080ab 0x28aa031c78711dd 0xc3c18f83170b72)))))) (q (q (q (q (q (w 0xb9c45083e513de 0x165446a885b0f46 0x216c22640698efa 0x1ee1bc835c80db) (w 0x286203ec3b7034d 0x135c0b7409f8012 0x27a056c11909b6 0x3043a9409f81ae)) (q (w 0x57c5158670816f 0x2c40b540b982b6 0x95449a40d98e2e 0x26d206fc67509de) (w 0xd9c30b40e18372 0x6c43586aa81db 0x1c405880ed0c72 0x21c438440ed8d22))) (q (q (w 0x3b408c869107ae 0x3d60ff86d881e3 0x2272078c0f10c71 0x200a07cc331044e) (w 0x46436c869103ce 0x37c07c410981da 0x46408486f50e46 0x1b6431c80f10e2e)) (q (w 0x25c1d540df81da 0x1df42ca810f09fa 0x37e00080de812f 0x3b6163837906c1) (w 0x1cea078c99b11dd 0x42630b8067147a 0x2af2085c1f70e75 0x3240a0410d8162)))) (q (q (q (w 0x43436141178636 0x19641db8256821b 0xf5c38b80d913de 0x18e453386aa81b3) (w 0x36438480c3019e 0x10427e87ed0176 0x68408681b90e6a 0x51206cc0b101be)) (q (w 0x37c3be84f50212 0x4f206cc0d90162 0x20403f837511a6 0x3fc05880bb01e6) (w 0x172c05a814b01b2 0x1fe06f807500e6 0x37c0ef80671026 0x2c417941098162))) (q (q (w 0x1d0c1f381c2821b 0x72c39d83430112 0x1bc42684610ba6 0x1bd433a86c31006) (w 0x25f436c80df0e46 0x36402280b10296 0x46c145834e8237 0x8d412482510e82)) (q (w 0x204c06f81e102d2 0x42408687b90f4e 0x2c40a5897d0db2 0x46c58286aa8237) (w 0x37a086c0df021a 0x1124416411b960a 0x1b0c0dc87350246 0x1c241eb8717036a))))) (q (q (q (q (w 0x1fc08d86ab019e 0x4240d0810d027e 0x1fe06c80b101be 0x91c0a5897d01e9) (w 0x14203fc61700fe 0x98c355818d019e 0x1c5c1eb87090162 0x8da028c0d9020e)) (q (w 0x67c12481690132 0x13c3d3895900de 0x33c3dc84d31026 0xec2e588170d56) (w 0x40c05886f5003e 0xf5c38480df1012 0xd9c36c81070e2e 0x14406c81050d86))) (q (q (w 0xee30b807f0cb2 0x14606f810b0c2d 0xe042e4403b8076 0x1bd444e8a750986) (w 0x2c427c85e50c72 0x30c130881280ff 0x1c5c1eb87091406 0x18e4058807f076e)) (q (w 0x26606386c280ff 0x1aaa063c54f0c71 0x37c37b843915de 0x14401d86390162) (w 0x144063874080a3 0xa3404c40c78076 0x36406386d90512 0x80c12582328133)))) (q (q (q (w 0x1b0c3dc807f0f4e 0x30404c87430162 0x227203fc03b0c72 0x1c5c1eb87091406) (w 0xa1c32c81070782 0x1d0c06c80b100fe 0xec00d86ab0132 0x1442b9874080ff)) (q (w 0xec31c807f0db2 0x117417d403b8162 0x6e418686d680a3 0x4544ae407f8036) (w 0x200204cc6cf0716 0x2ec00d811905e6 0x1d8c03240b18fa6 0x10f436d83b10766))) (q (q (w 0x293c08c84a904ca 0x61401386cd0176 0x6ec3da80a3014e 0x6c3e980b10d96) (w 0xdf413286da8147 0x262063c01b0d9a 0x1ac405180c70fde 0x9c05d8a4f00fe)) (q (w 0x189c36580a7030a 0x2c40dd87b501a6 0x266033801b0fa6 0x28e30281f70dad) (w 0x6c0c2809903c2 0x1b6c1be88ea8133 0x189c366841504ca 0xb406b89cf0822))))))) (q (q (q (q (q (q (w 0x1f4c52782470132 0xb60c2801b0232 0x1ed402f81a110c5 0x1ac40c2811912aa) (w 0x6c03f802d0402 0x784122874a8133 0x29450380390336 0x2c6016807f030a)) (q (w 0x2c44aa83490131 0x6c366807f030a 0x155c36d409981ca 0x1b3404c837506fa) (w 0x28c33f40998036 0x98c10740b18036 0x19fc04c86270162 0x66c10740998036))) (q (q (w 0x31e0c289c1032e 0xe8a06cc07f067e 0x1042f68a630b9e 0x1d2c1eb82c50d9e) (w 0x19c2c8819b07c6 0x83c0ee81e10342 0x31c01d809901b2 0x1fc358802d0402)) (q (w 0x6c33f81850232 0xb41f985cc805b 0x1644527407f84fe 0x19fc01683f300fe) (w 0x28c0ee407f8036 0x6c33f818500fe 0x26600d860480ff 0x1b6c550837d122d)))) (q (q (q (w 0x1b34313826513ca 0x1f4c01380a701a6 0xf3412387b50432 0x264058820f140a) (w 0x19fc0c2802d00fe 0x9e00d86cb0232 0x25d2016c51f1159 0xea03fc3ed0642)) (q (w 0xed43ee4099937a 0x18ec42786368147 0x29e26b863d09b6 0x2c615982af13a9) (w 0xcc3d4884f0591 0x31c26b82f0818f 0x462063c1cf0232 0x1cc206cc0c7093a))) (q (q (w 0xa9c54040df89ae 0x135c39340f5854a 0x42614481188207 0x3640b68a5501bd) (w 0x7ac405410b8232 0x8dc11285150a6e 0x46414b810b046a 0x40c05681a502b6)) (q (w 0x40e3d380c70212 0x40e081850d1529 0x6c3ff84d70091 0x431e40498232) (w 0x304144810989ae 0x73c06c80490206 0x462024c0c70232 0x135c35740a7814e))))) (q (q (q (q (w 0x1b12063c1190036 0x12fc00c40d989b6 0x46400d8a6f07ae 0x12413b855509ea) (w 0x213c3ff80d90402 0x46400d8289051a 0x304084410380e2 0x46452a80df0126)) (q (w 0x31c1008049039e 0x372049c0710206 0x87c055848f01de 0x20540ea8289043a) (w 0x24c055c1190036 0x40e52a81188127 0x37c0b6807109e5 0x29c06080490206))) (q (q (w 0x44457d40c7818e 0x4644fd80c704da 0x37e23f803a818f 0x641eb825d0fc5) (w 0x1ffc29685ad05da 0x81c20a81190036 0x201c0b681fb08ce 0x36400d87ff0c42)) (q (w 0x213c02480ad0512 0x11ea081c119018e 0x31c08180930996 0x201a084c3fd0ab2) (w 0x464427810914aa 0xe344034109818e 0x76429584328217 0x1c4085816d07ca)))) (q (q (q (w 0x40c22481090076 0x1ffc056804903f6 0x46400d80c7109e 0x2da081c815018f) (w 0x1aa2021c1150086 0x2de08c801b018e 0x3be3f4848f01dd 0x29a084c0c70c29)) (q (w 0x155427a8a8706ce 0x3bc01d820904ee 0x24c02486c10cae 0x4641468289018e) (w 0x7540818109016e 0xb642084049818e 0x2de13581188127 0xea063caff0231))) (q (q (w 0x10c3604103800e 0x1aa40ea87150512 0x29c08c801b018e 0x73c00080070076) (w 0x144c012400787ae 0x100414685b30cae 0x1cac1f1841502da 0x1243c6844514e6)) (q (w 0x1b0400d80190d52 0x4640ea80070512 0x195a012c0c7016e 0xa2436085c1051a) (w 0x31c35480cf03aa 0x46400d80070032 0x33c11b854909ea 0x9401d82090032)))))) (q (q (q (q (q (w 0x75400382890d82 0x46400d80c70d52 0x1aa4395816d004b 0x10e08c80c70036) (w 0x12ca049c4210125 0x2a4c211809309fe 0x10c000802502d2 0x31c0ea8007016e)) (q (w 0x27ea003c1cf0232 0x1c40a8049012a 0x961f38814800f 0x19c1c78a091205) (w 0x23a40a280a70032 0x1c019801b150e 0x6c35484f50232 0x1b041468657020a))) (q (q (w 0x10e08c884f0512 0x9ec01d81a1098d 0x414021855510ba 0x9ac35486c10cae) (w 0xa3400d8025109e 0x1c01981190512 0x464003803303da 0x1c0f68032804b)) (q (w 0x21c40a40438232 0x9400380330086 0x29a024c1190512 0x23a454380190fb6) (w 0x11bc24081190036 0x15542a984f50ba2 0xa3432b80b710ba 0x27cc39583e50412)))) (q (q (q (w 0x2b4003803307e6 0x213c05580ef0076 0x41408c80250092 0xa34024884f0cae) (w 0x213c35440078232 0x1c08c801b0ffe 0x4641448173000f 0x464144800701b2)) (q (w 0x752012c9fb000f 0x27b40124007800e 0x1dfc003c043000e 0x10e186873c804b) (w 0x1260ee81f10e79 0x1240c588090c31 0x21e0f281dc8093 0x1b6c003880302f2))) (q (q (w 0x29a40ed86148127 0xa1402487870126 0x21c40140498df6 0x1c00d86db0306) (w 0x2600480490442 0x1cf403481f115e5 0x19dc39286f9097a 0x8043dc85d108de)) (q (w 0x216c1f282e70862 0x196a034c00711aa 0x1d1414584d1062a 0xb9c218844900d2) (w 0x235442d877d0b2a 0x1cbc1f2846f0902 0x1ee42e880490076 0x1da034c0070402))))) (q (q (q (q (w 0xdd414081e30102 0x1db42fa824702d2 0x1c2c16385ef019e 0x1cdc034871907ae) (w 0x804024803b0e5e 0x1ab405086fb1336 0x152c00485e3042a 0x1c2a004c00709a6)) (q (w 0x19c18782c707ae 0x27544e982e50196 0x1cbc3be857b0012 0x26003804907e2) (w 0x2439e842b0c31 0x6e40218009850a 0x3fc00385108087 0x2c4a021c0670086))) (q (q (w 0x30c356863b042a 0x1c2c40980bb019e 0x126003806707ae 0x1a603a80730bc5) (w 0x2272024c0490c32 0x28c3ee88a10672 0x51400e811309c2 0x204c3d184f5061e)) (q (w 0x1be403388d50efa 0x1c6417386770e4a 0x23c02187370092 0x76003861900d2) (w 0x12da021c0071025 0x2312024c26f1412 0x7dc45a4069800e 0x2060f9897080e7)))) (q (q (q (w 0xaa043c10f022d 0x2492015c2090492 0xfb401d409384c6 0x29e23483f28143) (w 0xea055c0070539 0x1c25540ad891e 0x31e00384a4816f 0x131206cc3290075)) (q (w 0x85c01d40ef800e 0x42e248803a8213 0x2272086c46907e1 0x23dc01d4117800e) (w 0x46e00385648233 0xea090c00711c9 0x1c32541298eb2 0x4c600384f8825f))) (q (q (w 0x1ee2099c00709a5 0x1c0204135800e 0x4de003877c8083 0x228209cc00711a9) (w 0x1c2f6413b800e 0x5061e2803a827b 0x2720a4c00709f9 0x11a44cf409d800e)) (q (w 0x54e4c2803a829b 0x1db20aac0071331 0x11a41a74157800e 0x5ae003846c82b7) (w 0x3120b7c5830075 0x2bc01d40c5800e 0x5ce0038a62815f 0x26c20bac0071695))))))))) (q (q (q (q (q (q (q (q (w 0x1c55e4179800e 0x62e453803a830f 0x25aa0c7c0070409 0x2a401d419388d2) (w 0x65600388d88153 0x53a0cbc007113d 0x1c556414f88d2 0x67e00389468333)) (q (w 0x121a06ec0dd0075 0x1c46741a3800e 0x6ae0038a0e834b 0x48a0d6c0070689) (w 0x1c0324123800e 0x6ce00385f480cb 0x16a0dec4690655 0x17401d405b800e))) (q (q (w 0x6fe1ea803a80bb 0x75a0e2c4691111 0x175401d41c9800e 0x15600380548397) (w 0x13a018c0070061 0x1c0da404f800e 0x3e600380f8836b 0xea04fc469013d)) (q (w 0x1c04b406380c6 0x7361f5803a812f 0xea003c0070059 0x2cac302402d80fe) (w 0x2c40e280628077 0xf9455b40638372 0x48c353407f8272 0x7563e081348247)))) (q (q (q (w 0x16f20ebc5af0271 0x6340d441d98646 0xbfc1ce41a9935a 0x24bc276857d00d6) (w 0x32406685710fba 0xb0c32086ae8193 0x1940648337077a 0x1a7434d86610d46)) (q (w 0xc8408180190736 0x76416141db8142 0x284190844f0282 0x105415f816e8283) (w 0x12040a080c70232 0x1d541ae83110316 0x76c2ce85a10f8e 0xb40d486ad0fae))) (q (q (w 0x40c00c869d0142 0x1a8c3eb80c8805b 0x641cd869b0cc2 0xf8c25840a18206) (w 0x2841c881cb0216 0x40c4b0833701b2 0x241a064c1350b5a 0x366190845107c6)) (q (w 0x284032833b1271 0x40c00c86ad0fae 0x19609b85a30b12 0x12dc34c82471159) (w 0x109434e896f002a 0x32406c82c300ca 0x4cc09a85630b5a 0x1a944b0869d0d5e))))) (q (q (q (q (w 0x1a5c08186a9005a 0x2b445c879c802b 0x54032844f015e 0x1a74354802d0d4a) (w 0x64409440158d2e 0xb1416386a50132 0x560818019002a 0xb635480730c01)) (q (w 0x1cfa032c5d10269 0x1ce30d87f31436 0x4c25481bb014d 0x3f40134099900a) (w 0x6e405389aa804f 0x284a050c1dd03c2 0x28ec09b40ad84a2 0x3263d18138815f))) (q (q (w 0x1d1202dc24700b5 0x1eac1d540d98a36 0xc9207ec11510ba 0x2bc19c809b1292) (w 0x11403782c7034a 0x3d204dc0430292 0xc3a057c1370af6 0x6b42bd81a115e6)) (q (w 0xaac15382a5026e 0x2a7448d86f881eb 0x10443080850892 0x79452a86c9085a) (w 0x15ec540408581ea 0xcc15382a50886 0x472042ca55010a 0x107c45989870876)))) (q (q (q (w 0x1bb40fa86070b32 0x3f435940f5810a 0xe6c1ec810306c6 0x21437682a9054e) (w 0x2b445a86f881fb 0x162c303856303ee 0xf5c36f80cf0006 0x3d436480fd0dc6)) (q (w 0x170410986b281eb 0x162c303851303ee 0x33c15a800300ce 0x65a001c2a9054a) (w 0xf5c37183b9020e 0x3d432480030dbe 0xe04286ed0552 0x1c454085010c51))) (q (q (w 0xa9400186810002 0xaac42c4003854e 0x181a042c0650552 0x16bc1ff84151436) (w 0xa94067850f0b0e 0xc37486df0556 0x21604280f58206 0x7940fa819f0d91)) (q (w 0x6e4220805108ca 0x3d408680850d66 0x75c20240858006 0x21407ac68102da) (w 0xc37482ab054a 0x10543ca850e810b 0x16b420283ff045e 0x93c37c8629026a)))))) (q (q (q (q (q (w 0x1ba415582a504a2 0xc3a07ec2470006 0x16b43d184051446 0xa9c15281350272) (w 0x3f436481f50556 0x21400186e903aa 0x1ba415582a501ea 0x16b403640858006)) (q (w 0xa9c15281350272 0x1bb400186e90556 0xa9403d4003810a 0x194238406d8552) (w 0xe00186f080cb 0x1a6c15181f10871 0x30c1a5407b8006 0xa9434080010c52))) (q (q (w 0x1b7c378807b054e 0x754036407b8206 0x1be2036c1030dbe 0x1a036c06d00f6) (w 0xaac032400786ea 0x1e02032c06d0552 0x19409a82010b5a 0x6c57186c880cb)) (q (w 0x1a02036c0030d36 0x1b40f281d103c2 0x16b4033840502d2 0xaac15281350086) (w 0x1ba403280bb0dd2 0xc34d82ab054a 0x2ac120814680cb 0x181a036c5630a26)))) (q (q (q (w 0xc3c03386f11052 0x61406482a7054a 0x2bc34080030d36 0x494009400380ca) (w 0x60c2a880b10ace 0x1ac089814480cb 0xc05e8a3880f7 0x10c08788b0810b)) (q (w 0x3e403d80850286 0x144c33286d10c4e 0xba057c0030266 0x40c1ec40c983de) (w 0x3f61a686c081eb 0x8dc542804502cd 0x144c2a588e9097e 0x90c4b040458006))) (q (q (w 0x206c021410b8176 0xca08cc1350f82 0xefc337411d82f2 0x122092c15902be) (w 0x144c024c4bf00ce 0xa6c35441298266 0x40c00080190252 0x20c300412986ea)) (q (w 0x840a480bb019e 0x16c575414187ae 0x180400d860500b7 0x50430882c71196) (w 0xde42fd8603020a 0x5061eb80210c32 0x23a405d854d0c01 0x24408285c10402))))) (q (q (q (q (w 0x186c30185fd0c1e 0xf5c01080030bf6 0x24609985130282 0xe4c4b787d50d25) (w 0x24430a829b0c12 0x9428240918282 0x2442fc86030bf6 0x22d2012c3d70042)) (q (w 0x544040414183fa 0x16e082805a8103 0x7940d0802f0459 0x4dc571818709ea) (w 0x74c0514105820a 0x45c27a814380f6 0x5320acc003026e 0x1f7202cc9d300b2))) (q (q (w 0x74c1ed813b0672 0x4dc0ac84f500f6 0x1c4408680590e52 0x641eb81030002) (w 0x1c7433786a5001a 0x64401e41038006 0x32a09dc2650776 0x6ca0b3c4bf00ce)) (q (w 0xf5c24c416d8616 0x5be0e7813709ea 0x5b444a8a370681 0x12fc06788e900de) (w 0xd3435483d70e0e 0x4dc27a816f0066 0xe6c3908673011e 0x28aa047c00304e6)))) (q (q (q (w 0x50a0b6c2e7082e 0xc27641438006 0x60e00187dc82df 0x13820c5c0030ae1) (w 0xc27241918006 0x6a600181d2832f 0xe120d9c0030729 0xc1a041bb8006)) (q (w 0x3e600180f88397 0x28a002c0030009 0xc04d40a38006 0x26e13980208007) (w 0x1972013c01b004d 0x74600d86dd020a 0x45c3e083c31271 0x146c0e8812b026a))) (q (q (w 0xf5c01087270736 0x212439f412b84e6 0x1f1c40d41d18c36 0x1d144b28037028e) (w 0x1cc08e40378186 0x1b7439f8037034a 0x18f4061833d0036 0x1cfa039c2730042)) (q (w 0x1c34000863d006e 0xdc07e411d81b2 0x1b74386863d00e6 0x36453380378036) (w 0x74400d86dd023a 0x2024009407387ae 0x1cc3bc86c701a6 0x105405b82470256))))))) (q (q (q (q (q (q (w 0x176430d81f708ca 0x47401b87450dfa 0x74406c801b0dba 0x4c41eb87310e7e) (w 0x28140fb861a80e7 0x3f606980d70f66 0x61407e87f51341 0x47401b873f00e6)) (q (w 0x74406c801b0dba 0x1b42ef403787ae 0x10540aa83a10812 0x10741e6846505aa) (w 0x33c06c861b03ee 0x1abc12883d70e1a 0x1ce0e88745006e 0x3f630d82690221))) (q (q (w 0x5a42898af91051 0x105405b80c50bbe 0x18f4129861b08ca 0x1cc36e81f501fa) (w 0x74406c87450e1a 0x1ce01b86af07ae 0x2de01980010301 0x1abc05b80730e7d)) (q (w 0x8c2324073806e 0xcc03381f71052 0x16bc39f8a95097e 0x162c2c3861b0a26) (w 0x1cc3988a2501da 0x1d1401b86af019e 0x8e1eb870d03a2 0x3ec05a80350bad)))) (q (q (q (w 0x64201ac14b01ee 0x233201bc0a300d6 0x1ce009856b055a 0x15ac158827f01bd) (w 0xdec29740a38026 0x44c04240b7858e 0x1b940bc806901f2 0x220405b879f07ae)) (q (w 0xcc2cd856d0002 0xcc03880730b4a 0x4bc1bb88a480d3 0xb1c04e8319010e) (w 0x4dc2ca858909ea 0x1c407c80d080e3 0x8340cb816f09f6 0x4540ca81a3027a))) (q (q (w 0x16ac37781b90f6e 0x15b40d0813910b6 0x169403480130b36 0x61a038c6e500e6) (w 0x68405187b7022a 0x1bc03580710dca 0xac414183b080e3 0x1e1421a4087855e)) (q (w 0x4e442d83090de6 0x182405885e90342 0x4f204ec01300d2 0x37c0018201027e) (w 0x23a4582869c8147 0x4dc27a80690026 0x4fc0e581a4816f 0x28c4b6816f016e))))) (q (q (q (q (w 0xac42b5859b0ada 0x1ac037839b00ce 0x68400980710c12 0x4dc2c4809d0f6e) (w 0x27603985a5058e 0x1c404e83d70f3d 0x1bcc3cc81c280e3 0x27600982af0ad6)) (q (w 0x28e09885e501dd 0x28c1d981b10761 0x18240fb84630892 0x13d415782b10de6) (w 0x1c404e87b3026e 0x182204ec01300d2 0x1164379846303ee 0x72a051c0b10572))) (q (q (w 0xdd41b9879f0366 0x178402181170176 0x28c04383b30792 0xab4158859b0ada) (w 0x27409b84f500e2 0x5ca043c01300d2 0xf9407a409d858e 0x169417381a1035a)) (q (w 0x4c05885e900e6 0x1a604386e500d2 0x4dc27a80710f05 0x21c37280690f6e) (w 0x1c61e586a880d3 0x1ce030810d0605 0x1a8c051c16f01f1 0x47c05f80bd0cc2)))) (q (q (q (w 0x4dc27a807b02f2 0x1bc087816e816f 0x3e404280430292 0x13d403d86610d46) (w 0x17f405140bd826e 0x7cc0e340c58c1e 0x1bc057810f018a 0x3043c5824f0292)) (q (w 0x1ec05b8033017a 0x91c09b84f501ca 0x12c0fc860c81a3 0x91c07280d10d42) (w 0xa240ad81e081a3 0x19c306871903e6 0xc04129804b0066 0x8ec35081790086))) (q (q (w 0x91c09b84f501ca 0x18fc08780a28097 0x4b40a4806f0ca2 0x1ec05e80c10f16) (w 0x4dc27a80d10096 0x3140f980ae8097 0x5a410581e100da 0x8d408d806700de)) (q (w 0x2f401980c10f16 0x13d4072807b016e 0x28e099854b026e 0x78403681f30d9d) (w 0xcc033860d02d2 0x1a840bc8043046a 0x39402580a30476 0x1832025c1330a96)))))) (q (q (q (q (q (w 0xcc0218067160a 0xf5c07a804b02f2 0x2de01e8aaa8147 0x6c36780e71425) (w 0x7f44f68718817b 0x2f438a860d008e 0x6c36781310ab6 0x28c1eb80f50096)) (q (w 0x1c4c03f8710808f 0x1bc087819080ff 0x1ec04280430292 0x21f2042c13709ea) (w 0x57c33b846f0902 0x3e40c1808502ba 0xe0c1ba81350ba2 0x1bc00240a38702))) (q (q (w 0x13d403d8043032a 0x264c0f440bd826e 0x64400280ab0a6a 0xc7c05e80bf01ce) (w 0x594336846f02d6 0x28c1fd83f502c6 0x4d42e881310ab6 0x4dc27a807b0456)) (q (w 0x51418583fe800b 0x1c940a0839f0e3a 0x5d4390860f02d6 0x17641fd83f707ea) (w 0x16b409b84f50262 0x25433940a3826a 0x60c04280b90cf2 0x45c1da80a301f2)))) (q (q (q (w 0x11c057800511fa 0x4e442d804b0036 0x1607283d701ea 0xe645a8a610071) (w 0x262c023c06f035d 0x11c0a2404b820e 0x3d40c280b6808f 0x216000826707ae)) (q (w 0x1404280390c6d 0xedc00388fc8073 0xc3a003c01b0c4e 0x171c0c8806f0596) (w 0xb9c1f2816d012e 0x187c31b80b30c6a 0x1ec09c885b0af6 0x18f4317813709ea))) (q (q (w 0x156c2f28007010b 0x43431786330262 0xdcc2c281bc800f 0x1de43ca838f05b6) (w 0x1c00080db04ce 0x141eb80f50072 0x18bc47e8084800f 0x63a01cc633021a)) (q (w 0x12ec1db81a70f0a 0x4dc2d18637010a 0x18cc086862f0c76 0x25e0fb838c812b) (w 0x3d404a86370bf2 0x14003882f07ae 0x2ec03c8636800f 0xcc0cc817903ca))))) (q (q (q (q (w 0x20bc3138133000e 0x15a003c0050036 0x2140dd83db090a 0x43431980390892) (w 0x18dc31888b508c6 0x189c1118ae70c76 0x41c312861d050e 0xce3178623022a)) (q (w 0xe60a48143008d 0x13d430f86310066 0x18bc31181370b2a 0x2b8c1fc82368067) (w 0x11e099854b0412 0x19c1378a090f29 0x68402840578002 0x1f435783e70246))) (q (q (w 0x119435080170d5a 0x40fb84630892 0xf5c07a80050066 0x1c354860106b2) (w 0xd9c05686d6802f 0x4c42ad873d0c2a 0x196c111864680f3 0xd9c00f806901e6)) (q (w 0x7c4232819d0336 0x154039860280fb 0x6840d581b500fa 0xbec03380530176) (w 0x7c42328a09009e 0x14e224800100f2 0x12a02ac37f022d 0x19cc39086570ef6)))) (q (q (q (w 0x5641bf81828097 0x14c01940738352 0x5c1ac8005000e 0x1ca029c3d701ea) (w 0x1ce09b84f500f6 0x5bc01b80550315 0x10c0a4806f021e 0x1cf4390867300e6)) (q (w 0xde09b84f500f6 0x7940fb81f507a5 0x4029803708c6 0xd6400280070066) (w 0xde1eb80f5002e 0x1400380330202 0x14e1ac83d701ea 0x175c06a80b51611))) (q (q (w 0x52c045838f1012 0x13d401c40558002 0xd201cc1370b2a 0x79405d819f048e) (w 0x53402b80550086 0x1b5c01c80ff0906 0x1c84339804b0102 0xdc1c780530c2a)) (q (w 0x1400380330002 0x4dc2ca84f506b2 0xd61eb80f5002e 0x14402c81a100fd) (w 0x11940308449021a 0x1c5430681f708c6 0x68c0d0802e806f 0xbe09b84f5028a)))))))) (q (q (q (q (q (q (w 0x1b3c05681010e31 0x1ae40178a6b15b2 0x1c5430681f7006e 0x5c098855b006a) (w 0x1400380330002 0x161eb80f506b2 0x2b52003c4f10269 0xf6200bc2ef13ae)) (q (w 0x21241e3402f800a 0xce0028a010bf2 0xdec00c813b0041 0xcc0028a0106ea) (w 0x1c2c2a786cc8067 0x46201ac01b000a 0xcc01a80378186 0xe64b08118806b))) (q (q (w 0x1401980350032 0x12e001872e806b 0x14c2028c0330231 0x144316405382ce) (w 0x2b8a028c035000a 0x1764063841510ca 0xb1c00340558262 0x154250817f0c66)) (q (w 0x91c08581690c6e 0x2584316863b0066 0x1445758035000a 0xe2003c0350c4e) (w 0xd4002862d0036 0x182a003c0070066 0x1c1c00280071092 0xce0198037000a)))) (q (q (q (w 0x60a01ac1770079 0x1f041de839d0afa 0x27201bc135022e 0x5f40358145009a) (w 0x33428987c11272 0xe60d28133026a 0x1c31b88490bf1 0x2b9c05040078066)) (q (w 0x6401086cd030a 0x34c04c4033800a 0x91c40081891342 0x140a3806d00ce) (w 0x20a01ec185000e 0x4013803d0176 0x18421b4027800e 0xf60038001000a))) (q (q (w 0x4dc27a80270265 0x33c03086a8804f 0x9c00380010232 0x1c0008033007a) (w 0x14c06486008067 0x1a01ec1b9028e 0x33c016404d8d16 0x1361ba804c805b)) (q (w 0x46400c40518066 0xb40288005004e 0x6401980070002 0x1852013c005004e) (w 0x584533403380c2 0x98c5554051800e 0x14400c4053800e 0x5dc0294051800a))))) (q (q (q (q (w 0x17c03b877680a7 0x14c0dc806514ce 0x71202ac551000e 0x27541d780cb011a) (w 0x15408686030372 0x34c5334055821a 0x111a009c0070026 0x4600882af010e)) (q (w 0x1544003809f0026 0x1f5c35180388027 0x10c25f800d00af 0x16b4092813709ea) (w 0xde408c4059826a 0x16409f861900bf 0x9cc00980318062 0xf642a8805100aa))) (q (q (w 0x4013810d000a 0x198c01c4013800e 0x1af436285190d76 0xf642a8805100ab) (w 0x1c000810d000a 0x2940c6857480db 0x194477829500c6 0x84c3f08a5900ea)) (q (w 0x1c0dc80b108a6 0x1a031c1f70aa2 0x1c04f80110126 0x33c20540738aa2) (w 0x1d402b86a480eb 0x16b4414812502d2 0x4cc09a80670a96 0x14003800100b2)))) (q (q (q (w 0x1b42a88051004e 0xf64009806300e6 0x4013810d000a 0x1540104057800e) (w 0xebc51f80f080ab 0x2c44ea806514ce 0x402a8551000e 0x141ec810d000e)) (q (w 0xebc04781c480ab 0x436081b913aa 0x1541ec810d000e 0x14013801300ae) (w 0x1cac39080388027 0x4d42d68125086e 0x9c02b80130136 0x7040034013800a))) (q (q (w 0x2e005801080ab 0x2c009832100a9 0xf6400380010aa2 0x46013810d000a) (w 0x15600382670325 0x1aa42f7802b15c5 0x73c36b872100e2 0x1eb401080070002)) (q (w 0x14099854b0082 0x4402a842d0d82 0xae00380010026 0xbf44b78313002d) (w 0x4401581b901c2 0xf642a880130016 0x4340038001000a 0x2243084011804e)))))) (w 0x1af42d2805b0ca6 0x2009c0070da6 0x14200bc00700a6 0xae00380010ad2))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1425561),(1,4206321569051258929174),(2,215),(3,152),(4,74961887160650264221007992),(5,1058470171944444042),(6,1035927976699158551),(8,15772156019),(9,4888630224933426201650310371393638),(10,71032472414033342697488407),(11,12483747955),(12,14362787926),(13,1581239),(14,1116995523670302840),(15,11745239175),(16,14362820694),(17,16913227900),(18,120409006768272),(19,15503720563),(20,12618608874393092939858),(21,16174735446),(22,9187518980288582180887),(23,218),(24,74961887282251300705558615),(25,15503581328),(26,1121499123901980847),(27,37783138171015414153928774),(28,4243215062696303714338),(29,1116998272919142457),(30,86446866914433827101925398),(31,127008761364655),(33,180238),(34,1072090531616993042837090254854),(35,4243043903368260141071),(36,86447383553868430396022839),(37,614087777147908495059185844246),(38,16711999577),(39,1908758),(46,6899906522572792053874),(47,8120885270),(48,16175128751),(52,94018043199622),(67,986382336437338246),(72,986390583445758096),(75,132506654728337),(83,15705333875),(84,1017933924591100018),(110,1139547610090717298),(113,132506856145049),(116,4243142982560129671197),(117,16107708569),(118,1540297599927115798),(129,8486344547102538645527),(130,4362559517),(132,102816619585650),(139,753752),(140,5906292758),(144,48384350666807),(146,196828017123363),(148,1121496373041971289),(153,432),(154,420),(155,428),(167,136905372475507),(169,559615093345517799776568885302),(171,517972787932479526),(200,1751918947952836614),(223,102816619348082),(228,138548935262296),(230,8671010163816297185394),(287,986391134678147211),(314,1139543212647719057),(333,136905372663961),(422,131953946189999),(435,12953264273),(481,4575242941376037019676),(540,1121502972125511855),(607,157236001693710),(634,3514655),(669,1058442681200550027),(684,15705358563),(692,132503433502859),(704,132503433502890),(708,3514711),(726,3449191),(753,1116972981198831736),(836,136904768684185),(956,828762948495417479),(993,2810143),(1003,1117010367546597430),(1028,842269899086766219),(1044,1085463728604979342),(1060,16712081553),(1136,12282175623),(1148,108816532174561988607492166),(1206,1540294300318351379),(1244,824256600088977543),(1295,1053944579198673062),(1323,1058472918978617519),(1331,100617059246230),(1388,106114617417881),(1396,100065222516759),(1397,532536),(1406,1135043456009371735)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2082629 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x178c0db81270011 0x2413380348013 0x35c08c83d906f2 0x453380bb01a6) (w 0x5c0158005000e 0x38c0034009804e 0x11c021402b8022 0x55c0b48828806b)) (q (w 0x7439b82c70062 0x6400380010e5e 0xdd41bc829b000a 0x760028019000e) (w 0x1a8c06786610071 0x4640818039819e 0x440138007003a 0x1401580090032))) (q (q (w 0x41a680168013 0xd200bc009000e 0x1b5c36086a9019e 0x5c00480050032) (w 0x1cbc0278688803b 0x16d2015c0070206 0x23e40b8806b0322 0x1aa41f28157097e)) (q (w 0xb1c4b687330e42 0x13d41ba83790056 0x49400e81370b12 0x4400481350b5a) (w 0x9c00280170032 0x46401c872a8023 0x6401380090022 0x1a004c005002e)))) (q (q (q (w 0x4609b84f50092 0x195c35480e90d81 0x7cc0a882a1048e 0x6c00c80070122) (w 0x1a00bc0050012 0x295c00b401d95b2 0x24030802f003a 0x29c002803e802f)) (q (w 0x5e0038001002e 0xba013c367000d 0xc2012c027004a 0x6c00c8027029e) (w 0x3ac0028009002e 0x1a2004c009000e 0x23842b4858101a6 0x287a00bc00714ce))) (q (q (w 0x5ec0f7801f039a 0x1c0008009000a 0xae00380010066 0x7bc29d808703b9) (w 0x185401780070002 0x238400b817701a6 0x5e003800114ce 0x1a00ac0cf0029)) (q (w 0x19dc025403184ea 0xe6c004803380be 0xbc0028021006b 0x8400480150073) (w 0xbc00b802b000a 0x18442fe8002802f 0x84017839b0012 0x10e201fc02b000a))))) (q (q (q (q (w 0x106003800103de 0x2e159800f0015 0x3e0038a670001 0x10400780bb007d) (w 0x2e017800b002e 0x1c007c1290231 0x840058015002e 0x2e004802f000a)) (q (w 0xe400ac0bb14cd 0x5e00380010056 0x45c01480370785 0x1a5c3eb82c7020a) (w 0x33c00686990d46 0x2409b80330b12 0x1401780210736 0x1caa006c0170056))) (q (q (w 0x2c2ac80a90026 0x1de401780090056 0x1c000800d04ce 0x4c00a80028027) (w 0x841cd8001024a 0x16b40048007000a 0xe015802f026a 0xd6c09086a3006d)) (q (w 0xc4406e80230232 0x2400381290052 0x16242ac80210736 0x2c0028003026e) (w 0xe006802b005e 0x6fa005c00900b9 0x8fc4dc800b01a6 0x1c00080090212)))) (q (q (q (w 0x20a439e400b805e 0xde430c804502d2 0x464033806f0fae 0x1c00080090086) (w 0x1400c813304e6 0xea006c0030016 0x1a643548aeb012e 0x1c000800d019e)) (q (w 0xc00580050032 0x640268118801b 0x3400180050016 0x640038001005a) (w 0x3400180050016 0x3b43e1803c801b 0x2c00c80070002 0xc40114013800a))) (q (q (w 0x24354803715d2 0x1a8c00c802f0736 0xb1c00980050fae 0x1400c86ad0d4a) (w 0x20240a940138016 0x4c2ac81ef003e 0x1c00080090c02 0x34001800b005e)) (q (w 0x3401a802e8027 0x2c00c8013019e 0x1aa2006c0050006 0xc00586011092) (w 0x33c0074013801a 0x6400480070026 0x34001800b000a 0xa004c0250007)))))) (q (q (w 0xa2457e800b804e 0x1c000801d0012 0xc00d80050032 0x1c56c8000801b) (w 0x1802004c0090006 0xa1c0e483750022 0x24144800b001a 0x6c00c80070002)) (q (w 0x50006 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h15 h16 h31 h39 h40 h48 h55 h59 h61 h79 h84 h94 h95 h103 h112 h119 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u38 := (R u48 (R u40 (R u39 Z2013 39) 40) 48)
  have u36 := (R u48 (R u40 (R u39 Z2016 39) 40) 48)
  have u56 := (R u48 (R u40 (R u39 Z2019 39) 40) 48)
  have u8 := (R u48 (R u40 (R u39 Z2020 39) 40) 48)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have good : Claims4 f s2082629 := ⟨⟨⟨⟨⟨(R u1 Z13 1),Z1235,(R (R Z2616 u55 55) u59 59),(R Z3901 u8 8)⟩,⟨Z384,(R u94 Z1479 94),Z2965,Z4020⟩,⟨(R u15 Z619 15),(R u98 Z1949 98),Z3449,Z4116⟩,⟨(R u84 Z953 84),(R u48 Z2236 48),Z3706,(R u84 Z953 84)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1285 u81 81) u90 90),Z2681,Z3922⟩,⟨(R u65 Z440 65),(R (R Z1657 u95 95) u128 128),Z3086,Z4040⟩,⟨Z653,Z2086,Z3506,(R Z4145 u56 56)⟩,⟨Z1023,Z2285,Z3760,Z1023⟩⟩,⟨⟨Z194,(R (R Z1390 u95 95) u123 123),(R (R Z2748 u119 119) u125 125),Z3943⟩,⟨(R u15 Z518 15),(R u98 Z1739 98),(R (R Z3199 u30 30) u61 61),(R Z4061 u56 56)⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),(R u34 Z2132 34),Z3572,Z4165⟩,⟨(R (R Z1072 u81 81) u86 86),(R u48 Z2345 48),Z3806,(R (R Z1072 u81 81) u86 86)⟩⟩,⟨⟨Z282,Z1427,(R (R Z2907 u119 119) u128 128),Z3983⟩,⟨(R Z559 u79 79),(R u98 Z1840 98),Z3317,Z4082⟩,⟨(R u18 Z894 18),(R (R Z2195 u47 47) u59 59),Z3618,(R u18 Z894 18)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u48 (R (R Z2458 u16 16) u47 47) 48),Z3866,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1248,Z2624,(R Z3905 u8 8)⟩,⟨(R Z403 u104 104),(R u94 Z1530 94),Z2977,Z4026⟩,⟨Z625,(R u40 (R u39 Z1962 39) 40),Z3460,Z4121⟩,⟨Z963,Z2253,Z3722,Z963⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1303 18),(R u84 Z2692 84),Z3926⟩,⟨(R u65 Z449 65),(R u34 (R u1 Z1668 1) 34),(R Z3094 u59 59),(R Z4046 u56 56)⟩,⟨(R Z666 u79 79),Z2096,Z3536,Z4153⟩,⟨Z1037,(R (R Z2300 u47 47) u61 61),Z3773,Z1037⟩⟩,⟨⟨(R u1 Z207 1),Z1395,Z2753,Z3947⟩,⟨(R u15 Z525 15),(R u39 Z1764 39),Z3220,Z4065⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u98 Z2148 98),Z3578,(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨(R u18 Z1088 18),Z2365,Z3813,(R u18 Z1088 18)⟩⟩,⟨⟨(R u15 Z314 15),(R u84 Z1437 84),Z2912,Z3995⟩,⟨(R Z590 u16 16),(R u39 Z1867 39),Z3323,Z4091⟩,⟨Z917,(R u111 Z2201 111),Z3633,Z917⟩,⟨(R (R (R Z1205 u8 8) u20 20) u56 56),Z2512,Z3875,(R (R (R Z1205 u8 8) u20 20) u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1259,(R (R Z2645 u119 119) u123 123),(R Z3912 u8 8)⟩,⟨(R u1 Z408 1),(R u94 (R (R Z1548 u86 86) u90 90) 94),Z2994,Z4031⟩,⟨(R u15 Z632 15),Z2064,Z3465,Z4127⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2265,Z3735,(R u84 (R u82 Z1000 82) 84)⟩⟩,⟨⟨Z139,(R (R Z1363 u31 31) u59 59),(R (R Z2721 u55 55) u61 61),Z3932⟩,⟨Z460,(R u98 (R u65 Z1694 65) 98),(R (R Z3118 u123 123) u128 128),Z4050⟩,⟨(R u94 Z700 94),Z2112,Z3542,Z4157⟩,⟨Z1044,(R Z2327 u125 125),Z3791,Z1044⟩⟩,⟨⟨(R u65 Z231 65),Z1401,Z2782,Z3953⟩,⟨Z536,Z1781,(R (R Z3224 u125 125) u128 128),Z4071⟩,⟨Z820,(R u98 Z2158 98),Z3591,Z820⟩,⟨Z1135,(R Z2377 u112 112),Z3837,Z1135⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R Z1443 u90 90),(R (R Z2938 u59 59) u61 61),Z4007⟩,⟨Z598,Z1887,Z3333,(R Z4095 u56 56)⟩,⟨Z937,(R u111 Z2214 111),Z3641,Z937⟩,⟨(R u84 Z1215 84),(R (R Z2538 u81 81) u114 114),Z3883,(R u84 Z1215 84)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1277,(R (R (R Z2673 u20 20) u36 36) u56 56),(R Z3916 u8 8)⟩,⟨(R u1 Z423 1),(R (R (R Z1629 u16 16) u30 30) u31 31),(R (R Z3016 u90 90) u114 114),Z4035⟩,⟨Z643,Z2076,Z3491,Z4131⟩,⟨(R u84 (R u82 Z1010 82) 84),(R Z2275 u112 112),Z3745,(R u84 (R u82 Z1010 82) 84)⟩⟩,⟨⟨(R u84 Z177 84),Z1369,Z2732,Z3937⟩,⟨(R (R Z510 u66 66) u90 90),(R u98 Z1731 98),(R Z3123 u128 128),Z4055⟩,⟨(R u94 Z713 94),(R u34 Z2119 34),Z3553,Z4161⟩,⟨Z1064,(R u48 Z2333 48),Z3799,Z1064⟩⟩,⟨⟨(R u65 Z238 65),Z1413,(R (R Z2804 u86 86) u114 114),Z3958⟩,⟨Z547,(R u98 Z1827 98),(R u63 Z3268 63),Z4076⟩,⟨(R u18 (R u1 Z833 1) 18),Z2170,Z3613,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R u111 (R (R Z2430 u79 79) u103 103) 111) u112 112),Z3858,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R Z2959 u123 123) u125 125),Z4015⟩,⟨Z615,(R Z1904 u103 103),Z3341,Z4099⟩,⟨(R u84 Z949 84),(R u48 Z2229 48),Z3684,(R u84 Z949 84)⟩,⟨(R u84 Z1225 84),(R u34 (R u18 Z2560 18) 34),(R Z3895 u8 8),(R u84 Z1225 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1236,(R (R Z2619 u55 55) u59 59),(R Z3902 u8 8)⟩,⟨Z400,(R u94 Z1481 94),Z2966,Z4021⟩,⟨(R u15 Z620 15),(R u98 Z1950 98),Z3451,Z4118⟩,⟨Z960,(R u48 Z2242 48),Z3716,Z960⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1286 u81 81) u90 90),(R u84 Z2682 84),Z3923⟩,⟨(R u65 Z443 65),Z1659,Z3087,Z4042⟩,⟨Z654,Z2088,Z3517,Z4147⟩,⟨Z1025,Z2294,Z3762,Z1025⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z1392 u95 95) u123 123),(R (R Z2750 u119 119) u125 125),Z3944⟩,⟨(R u15 Z519 15),(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R Z3200 u30 30) u61 61),Z4062⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u34 Z2134 34),Z3574,Z4166⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z2354 u38 38),Z3808,(R (R Z1074 u81 81) u86 86)⟩⟩,⟨⟨Z288,(R u84 Z1428 84),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3985⟩,⟨(R Z560 u79 79),(R Z1850 u104 104),Z3318,Z4083⟩,⟨(R u18 Z896 18),(R (R Z2196 u47 47) u59 59),Z3619,(R u18 Z896 18)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2488,Z3868,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1251,Z2636,(R Z3907 u8 8)⟩,⟨(R Z404 u104 104),(R u94 Z1536 94),Z2978,Z4028⟩,⟨Z628,(R u40 (R u39 Z1965 39) 40),Z3462,Z4122⟩,⟨(R u84 (R u82 Z997 82) 84),Z2257,Z3724,(R u84 (R u82 Z997 82) 84)⟩⟩,⟨⟨(R u65 Z128 65),Z1341,(R u84 Z2693 84),Z3927⟩,⟨(R u65 Z452 65),(R u34 (R u1 Z1669 1) 34),(R Z3096 u59 59),Z4047⟩,⟨Z671,Z2102,Z3538,(R Z4154 u56 56)⟩,⟨Z1038,(R (R Z2302 u47 47) u61 61),Z3774,Z1038⟩⟩,⟨⟨(R u1 Z211 1),Z1397,Z2762,Z3948⟩,⟨(R u15 Z529 15),(R u39 Z1765 39),(R u94 Z3221 94),Z4066⟩,⟨Z814,(R u98 Z2151 98),Z3579,Z814⟩,⟨(R u18 Z1089 18),Z2374,Z3823,(R u18 Z1089 18)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R u84 Z1438 84),Z2920,Z3997⟩,⟨Z594,(R u39 Z1868 39),Z3325,Z4092⟩,⟨Z934,(R u111 Z2203 111),Z3635,Z934⟩,⟨(R (R (R Z1208 u8 8) u20 20) u56 56),Z2513,Z3880,(R (R (R Z1208 u8 8) u20 20) u56 56)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1260,(R (R Z2646 u119 119) u123 123),(R Z3913 u8 8)⟩,⟨(R u1 Z417 1),(R u94 (R (R Z1551 u86 86) u90 90) 94),Z2997,Z4032⟩,⟨(R u15 Z633 15),Z2065,Z3467,Z4128⟩,⟨(R u84 (R u82 Z1007 82) 84),Z2269,Z3738,(R u84 (R u82 Z1007 82) 84)⟩⟩,⟨⟨Z141,(R (R Z1364 u31 31) u59 59),(R (R Z2722 u55 55) u61 61),Z3934⟩,⟨Z472,(R u98 (R u65 Z1695 65) 98),(R (R Z3119 u123 123) u128 128),Z4051⟩,⟨(R u94 Z705 94),Z2114,Z3543,(R Z4158 u56 56)⟩,⟨Z1046,Z2329,Z3792,Z1046⟩⟩,⟨⟨(R u65 Z232 65),Z1404,Z2787,Z3955⟩,⟨Z541,Z1792,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4073⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z2160 98),Z3593,(R (R Z825 u79 79) u112 112)⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2378 u112 112),Z3842,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z329,Z1447,Z2946,(R Z4009 u56 56)⟩,⟨Z612,Z1888,Z3335,(R Z4096 u56 56)⟩,⟨(R Z938 u20 20),(R Z2220 u123 123),Z3651,(R Z938 u20 20)⟩,⟨Z1216,(R (R Z2539 u81 81) u114 114),Z3884,Z1216⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1280,Z2678,(R Z3917 u8 8)⟩,⟨(R u1 Z424 1),(R (R (R Z1630 u16 16) u30 30) u31 31),(R (R Z3017 u90 90) u114 114),Z4036⟩,⟨Z650,Z2077,Z3495,Z4132⟩,⟨(R u84 (R u82 Z1011 82) 84),Z2276,Z3756,(R u84 (R u82 Z1011 82) 84)⟩⟩,⟨⟨(R u84 Z184 84),Z1370,Z2733,Z3938⟩,⟨Z512,(R u98 Z1732 98),Z3177,Z4057⟩,⟨(R u94 Z716 94),(R u34 Z2122 34),Z3559,(R Z4162 u56 56)⟩,⟨Z1065,Z2339,Z3800,Z1065⟩⟩,⟨⟨(R u65 Z239 65),(R Z1418 u20 20),(R (R Z2805 u86 86) u114 114),Z3959⟩,⟨Z548,(R u98 Z1828 98),(R u63 (R u48 Z3270 48) 63),Z4077⟩,⟨(R u18 (R u1 Z836 1) 18),Z2185,Z3614,(R u18 (R u1 Z836 1) 18)⟩,⟨(R Z1176 u95 95),(R u48 (R u40 Z2446 40) 48),Z3860,(R Z1176 u95 95)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R Z2960 u123 123) u125 125),Z4017⟩,⟨Z616,(R u98 Z1936 98),Z3424,Z4100⟩,⟨(R u84 Z950 84),(R u48 Z2230 48),Z3686,(R u84 Z950 84)⟩,⟨(R u84 Z1226 84),(R u34 (R u18 Z2561 18) 34),(R Z3896 u8 8),(R u84 Z1226 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1239,(R (R Z2620 u55 55) u59 59),(R Z3903 u8 8)⟩,⟨(R Z401 u104 104),(R (R Z1499 u95 95) u125 125),Z2971,Z4023⟩,⟨(R u15 Z621 15),(R Z1955 u104 104),Z3452,Z4119⟩,⟨Z961,(R Z2247 u36 36),Z3719,Z961⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z1290 18),Z2690,Z3924⟩,⟨(R u65 Z446 65),(R u34 (R u1 Z1663 1) 34),(R Z3092 u59 59),Z4044⟩,⟨Z663,Z2089,Z3521,Z4149⟩,⟨Z1027,(R (R Z2297 u47 47) u61 61),Z3763,Z1027⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1393 u95 95) u123 123),(R Z2751 u125 125),Z3945⟩,⟨Z522,Z1746,(R (R Z3201 u30 30) u61 61),Z4063⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u34 Z2137 34),Z3575,Z4167⟩,⟨(R u18 Z1077 18),Z2361,Z3809,(R u18 Z1077 18)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u84 Z1429 84),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3987⟩,⟨Z565,Z1852,Z3319,Z4084⟩,⟨(R u18 Z898 18),(R u111 Z2197 111),Z3620,(R u18 Z898 18)⟩,⟨Z1182,Z2499,Z3873,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1254,(R (R Z2641 u119 119) u123 123),(R Z3908 u8 8)⟩,⟨(R Z405 u104 104),(R u94 Z1542 94),Z2989,Z4029⟩,⟨(R u15 Z630 15),(R u39 Z1971 39),Z3463,Z4123⟩,⟨(R u84 (R u82 Z998 82) 84),Z2258,Z3726,(R u84 (R u82 Z998 82) 84)⟩⟩,⟨⟨(R u65 Z129 65),Z1344,Z2700,Z3929⟩,⟨Z455,(R u98 (R u65 Z1689 65) 98),Z3111,Z4048⟩,⟨(R (R Z694 u16 16) u30 30),Z2106,Z3539,Z4155⟩,⟨Z1039,(R u111 Z2313 111),Z3787,Z1039⟩⟩,⟨⟨(R u1 Z212 1),Z1398,(R (R Z2779 u38 38) u56 56),Z3950⟩,⟨(R u15 Z530 15),(R Z1770 u36 36),(R u94 Z3222 94),Z4068⟩,⟨Z815,(R u98 Z2154 98),Z3582,Z815⟩,⟨(R u18 Z1095 18),Z2375,Z3830,(R u18 Z1095 18)⟩⟩,⟨⟨(R u15 Z317 15),Z1439,(R (R Z2933 u59 59) u61 61),Z4001⟩,⟨Z595,(R Z1877 u38 38),Z3327,Z4093⟩,⟨Z935,(R u111 Z2207 111),Z3637,Z935⟩,⟨(R u84 Z1213 84),Z2525,Z3881,(R u84 Z1213 84)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1273,Z2647,(R (R Z3914 u8 8) u56 56)⟩,⟨(R u1 Z420 1),(R u94 (R (R Z1552 u86 86) u90 90) 94),Z3003,Z4033⟩,⟨(R u15 Z634 15),Z2067,Z3488,(R Z4129 u56 56)⟩,⟨(R u84 (R u82 Z1008 82) 84),(R Z2270 u112 112),Z3739,(R u84 (R u82 Z1008 82) 84)⟩⟩,⟨⟨Z172,(R (R Z1366 u31 31) u59 59),(R (R Z2724 u55 55) u61 61),Z3935⟩,⟨Z486,(R (R (R u34 (R Z1729 u2 2) 34) u36 36) u38 38),(R (R Z3120 u123 123) u128 128),Z4052⟩,⟨(R u94 Z707 94),Z2115,Z3545,Z4159⟩,⟨Z1048,(R u48 Z2330 48),Z3793,Z1048⟩⟩,⟨⟨(R u65 Z233 65),Z1406,Z2793,Z3956⟩,⟨Z542,(R Z1794 u103 103),(R u63 Z3265 63),Z4074⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z2163 98),Z3595,(R (R Z826 u79 79) u112 112)⟩,⟨(R (R Z1153 u31 31) u55 55),(R Z2379 u112 112),Z3848,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z332,Z1464,Z2947,Z4011⟩,⟨Z613,Z1898,Z3337,Z4097⟩,⟨(R Z941 u20 20),Z2223,Z3661,(R Z941 u20 20)⟩,⟨Z1217,(R u34 (R u18 Z2551 18) 34),Z3885,Z1217⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1282 u81 81) u90 90),Z2679,Z3918⟩,⟨(R u1 Z426 1),(R (R Z1631 u16 16) u31 31),Z3071,Z4037⟩,⟨Z651,Z2080,Z3496,Z4141⟩,⟨(R u84 (R u82 Z1012 82) 84),Z2281,Z3758,(R u84 (R u82 Z1012 82) 84)⟩⟩,⟨⟨Z185,Z1381,Z2745,Z3939⟩,⟨(R u15 Z513 15),(R u98 Z1735 98),Z3194,Z4059⟩,⟨Z719,(R u34 Z2125 34),Z3560,(R Z4163 u56 56)⟩,⟨Z1069,(R u48 Z2341 48),Z3801,Z1069⟩⟩,⟨⟨Z244,(R u84 Z1425 84),Z2898,Z3960⟩,⟨Z554,(R u98 Z1829 98),(R u63 Z3271 63),Z4078⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2191 u47 47) u59 59),Z3615,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u48 (R u40 Z2449 40) 48),Z3861,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z1473 u31 31) u61 61),(R (R Z2961 u123 123) u125 125),Z4018⟩,⟨Z617,(R u98 Z1937 98),Z3437,Z4102⟩,⟨(R u84 Z951 84),Z2233,Z3697,(R u84 Z951 84)⟩,⟨(R u84 Z1227 84),Z2594,(R Z3898 u8 8),(R u84 Z1227 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1247,Z2623,(R Z3904 u8 8)⟩,⟨(R Z402 u104 104),(R u94 Z1529 94),Z2972,Z4024⟩,⟨(R u15 Z622 15),(R u40 (R u39 Z1959 39) 40),Z3456,(R Z4120 u56 56)⟩,⟨Z962,Z2252,Z3721,Z962⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1302 18),(R u84 Z2691 84),Z3925⟩,⟨(R u65 Z447 65),(R u34 (R u1 Z1666 1) 34),(R Z3093 u59 59),Z4045⟩,⟨Z664,Z2093,Z3524,Z4151⟩,⟨Z1032,(R (R Z2299 u47 47) u61 61),Z3764,Z1032⟩⟩,⟨⟨(R u1 Z206 1),Z1394,(R (R Z2752 u119 119) u125 125),Z3946⟩,⟨(R u15 Z524 15),(R u39 Z1763 39),(R Z3203 u30 30),Z4064⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u98 Z2145 98),Z3577,(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47)⟩,⟨(R u18 Z1083 18),Z2363,Z3810,(R u18 Z1083 18)⟩⟩,⟨⟨Z300,Z1430,(R (R Z2911 u104 104) u128 128),Z3990⟩,⟨Z575,(R u39 Z1866 39),Z3321,Z4089⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),Z2200,Z3632,(R (R u18 (R Z900 u2 2) 18) u20 20)⟩,⟨Z1184,Z2511,Z3874,Z1184⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1256,(R (R Z2642 u119 119) u123 123),(R Z3910 u8 8)⟩,⟨Z406,(R u94 (R (R Z1547 u86 86) u90 90) 94),Z2992,(R Z4030 u56 56)⟩,⟨(R u15 Z631 15),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3464,Z4125⟩,⟨(R u84 (R u82 Z999 82) 84),Z2259,Z3733,(R u84 (R u82 Z999 82) 84)⟩⟩,⟨⟨(R u65 Z130 65),Z1349,Z2719,Z3930⟩,⟨Z459,(R u98 (R u65 Z1692 65) 98),Z3112,Z4049⟩,⟨(R (R Z695 u16 16) u30 30),Z2109,Z3540,Z4156⟩,⟨Z1043,(R u111 Z2317 111),Z3789,Z1043⟩⟩,⟨⟨(R u65 Z226 65),Z1400,Z2781,Z3951⟩,⟨(R u15 Z531 15),Z1780,(R u94 Z3223 94),Z4069⟩,⟨Z817,(R u98 Z2157 98),Z3589,Z817⟩,⟨Z1129,(R Z2376 u112 112),Z3835,Z1129⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R u84 Z1440 84),(R (R Z2934 u59 59) u61 61),Z4005⟩,⟨Z597,Z1886,Z3328,Z4094⟩,⟨Z936,(R u111 Z2209 111),Z3639,Z936⟩,⟨(R u84 Z1214 84),(R (R Z2537 u81 81) u114 114),Z3882,(R u84 Z1214 84)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1274,(R (R (R Z2670 u20 20) u36 36) u56 56),(R Z3915 u8 8)⟩,⟨(R u1 Z421 1),Z1606,(R (R Z3015 u90 90) u114 114),Z4034⟩,⟨Z637,Z2070,Z3489,Z4130⟩,⟨(R u84 (R u82 Z1009 82) 84),(R Z2271 u112 112),Z3741,(R u84 (R u82 Z1009 82) 84)⟩⟩,⟨⟨(R u84 Z175 84),(R (R Z1367 u31 31) u59 59),(R (R Z2726 u55 55) u61 61),(R Z3936 u56 56)⟩,⟨Z498,(R u98 Z1730 98),(R (R Z3122 u123 123) u128 128),Z4054⟩,⟨(R u94 Z709 94),Z2117,Z3547,Z4160⟩,⟨Z1063,(R u48 Z2332 48),Z3794,Z1063⟩⟩,⟨⟨(R u65 Z237 65),Z1407,(R (R Z2801 u86 86) u114 114),(R Z3957 u56 56)⟩,⟨Z546,(R Z1795 u103 103),(R u63 (R u48 Z3267 48) 63),(R Z4075 u56 56)⟩,⟨(R (R Z827 u79 79) u112 112),Z2166,Z3596,(R (R Z827 u79 79) u112 112)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u127 (R u111 Z2420 111) 127),Z3854,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R (R (R Z1469 u30 30) u31 31) u61 61),Z2948,Z4013⟩,⟨Z614,(R Z1900 u103 103),Z3339,Z4098⟩,⟨(R u84 Z948 84),(R u48 Z2224 48),Z3670,(R u84 Z948 84)⟩,⟨Z1218,(R u34 (R u18 Z2557 18) 34),Z3886,Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1283 u81 81) u90 90),(R u84 Z2680 84),Z3920⟩,⟨(R u65 Z434 65),(R u94 Z1646 94),Z3085,Z4039⟩,⟨Z652,Z2083,Z3505,Z4143⟩,⟨(R u84 Z1021 84),Z2283,Z3759,(R u84 Z1021 84)⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z1389 u95 95) u123 123),(R (R Z2747 u119 119) u125 125),Z3941⟩,⟨(R u15 Z517 15),(R u98 Z1736 98),(R Z3198 u61 61),Z4060⟩,⟨(R u15 Z735 15),(R u34 Z2131 34),Z3561,(R Z4164 u56 56)⟩,⟨(R (R Z1070 u81 81) u86 86),(R u48 Z2342 48),Z3803,(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨Z275,Z1426,(R (R (R Z2906 u104 104) u119 119) u128 128),Z3981⟩,⟨Z558,(R u98 Z1839 98),(R u63 (R u48 Z3274 48) 63),Z4081⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2193 u47 47) u59 59),Z3616,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u48 (R u40 Z2452 40) 48),Z3864,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z380,(R u94 Z1478 94),(R (R Z2964 u123 123) u125 125),Z4019⟩,⟨Z618,(R u98 Z1948 98),Z3445,Z4114⟩,⟨(R u84 Z952 84),(R u48 Z2235 48),Z3703,(R u84 Z952 84)⟩,⟨Z1228,(R (R Z2615 u55 55) u59 59),(R Z3900 u8 8),Z1228⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
