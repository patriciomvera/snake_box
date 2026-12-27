import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2575812 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 138550679928886) (lf 286731) (lf 286731)) (lf 15637815465) (lf 15772262603) (lf 7047094321)) (node (node (lf 1140973575) (lf 16912449637) (lf 1140973575) (lf 1140973575)) (lf 1450033) (lf 16443416787) (lf 68727262249020)) (node (lf 3691175943) (lf 31339772796951) (lf 12839366271999003951132) (lf 3342675)) (node (lf 123705863938201) (lf 95509714816837451367415836) (lf 57181517430822) (lf 10469531676))) (node (node (node (lf 1543626759) (lf 123158187999296) (lf 1543626759) (lf 1543626759)) (lf 129204361732267) (lf 14832771277) (lf 134156727894194)) (node (lf 360297316978098184) (lf 97318524526737) (lf 66526426882133) (lf 3285391)) (node (lf 119307817394327) (lf 35737953558553) (lf 139103053717661) (lf 3277173)) (node (lf 1400995) (lf 614467) (lf 66527500755017) (lf 12483584058))) (node (node (node (lf 9740205152083657170950) (lf 15436636262) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 4094042157) (lf 6510223433) (lf 136905641320629)) (node (lf 3422740499) (lf 92484965266054652776169490) (lf 136904298930389) (lf 3326245)) (node (lf 3959644171) (lf 33539064487979) (lf 123709622460577) (lf 123154966773776)) (node (lf 56628003282983) (lf 1876173) (lf 58830449360938) (lf 16241279011))) (node (node (node (lf 10403045515) (lf 16912449622) (lf 10403045515) (lf 10403045515)) (lf 26391433527310) (lf 63227757748243) (lf 66527500640313)) (node (lf 10182981059645553156114) (lf 8929061901273685835922) (lf 14967005339) (lf 3277113)) (node (lf 121506840682651) (lf 35738222026805) (lf 1876069) (lf 13087473688)) (node (lf 127005875364007) (lf 7047094345) (lf 8389501005) (lf 128654538260526)))) (node (node (node (node (lf 1204359) (lf 12482953274) (lf 1204359) (lf 1204359)) (lf 32438747504683) (lf 5436448843) (lf 6979977264)) (node (node (lf 3154239499) (lf 136354877866086) (lf 3154239499) (lf 3154239499)) (lf 35737416622121) (lf 16443482325) (lf 16980541676)) (node (lf 100615582834835) (lf 30790016974870) (lf 16980386013) (lf 3318163)) (node (lf 106113677861009) (lf 35738154893360) (lf 128108608643239) (lf 10469810204))) (node (node (node (lf 4764917767) (lf 128655746220096) (lf 4764917767) (lf 4764917767)) (lf 102816082649227) (lf 15906480269) (lf 68727597867123)) (node (lf 79724190736521) (lf 106114751766673) (lf 53332287348761) (lf 3211529)) (node (lf 7969714099905612644488) (lf 66524279136281) (lf 1843297) (lf 3187075)) (node (lf 1384611) (lf 1663171) (lf 108807751456828358694338600) (lf 1597603))) (node (node (node (lf 110511187435657) (lf 16241942642) (lf 110511187435657) (lf 110511187435657)) (lf 11879686315) (lf 663569) (lf 139104933028053)) (node (lf 5570453523) (lf 100617462112403) (lf 123709622395033) (lf 3162411)) (node (lf 102814874558603) (lf 270248416591036442) (lf 1013431976714698912) (lf 128652524994576)) (node (lf 56628003266567) (lf 5839069255) (lf 130307900137643) (lf 16912449571))) (node (node (node (lf 13624369291) (lf 128657893703776) (lf 13624369291) (lf 13624369291)) (lf 97318524510351) (lf 16309182611) (lf 66527433523256)) (node (lf 117108525703317) (lf 7852171315) (lf 122060556353690) (lf 3350935)) (node (lf 8117288054694580748428) (lf 68723570860085) (lf 958565) (lf 15369175064)) (node (lf 8486285992611741450374) (lf 14027399367) (lf 139104127639725) (lf 102266795671606)))) (node (node (node (node (lf 1335435) (lf 126456320278586) (lf 1335435) (lf 1335435)) (lf 58827831894059) (lf 7315529805) (lf 63779392733266)) (node (node (lf 3154239495) (lf 138554169589866) (lf 3154239495) (lf 3154239495)) (lf 3288719377) (lf 48934106488855) (lf 139104597410012)) (node (lf 100065692762246) (lf 100617260679318) (lf 16980353229) (lf 3342691)) (node (lf 1008894837687255184) (lf 12953452704) (lf 8781695141208057757862) (lf 133051376877596))) (node (node (node (lf 10134610055) (lf 704579) (lf 10134610055) (lf 10134610055)) (lf 6862972516324592599178) (lf 5033746447) (lf 68727329415221)) (node (lf 7674638247921714299016) (lf 1466419) (lf 66526963769429) (lf 3244315)) (node (lf 972865490711117960) (lf 35737953443865) (lf 6510313552) (lf 9663963152)) (node (lf 1482921) (lf 11953940565911115726914) (lf 1049465172316979368) (lf 15033720928))) (node (node (node (lf 2885804043) (lf 16913031292) (lf 2885804043) (lf 2885804043)) (lf 15906218125) (lf 5436416017) (lf 9298276040563618513108)) (node (lf 10403111059) (lf 102816619585683) (lf 1008925627771322520) (lf 3178801)) (node (lf 12550627467) (lf 32438948806682) (lf 63229100089443) (lf 85772107743256)) (node (lf 88859811120682653817520134) (lf 5839052807) (lf 1071986469458493610) (lf 105564793733166))) (node (node (node (lf 112709673787531) (lf 15435874405) (lf 112709673787531) (lf 112709673787531)) (lf 96218744414351) (lf 6241820755) (lf 16712106200)) (node (lf 30238247673875) (lf 4094074901) (lf 1810525) (lf 3293509)) (node (lf 990879889489035404) (lf 35738221977629) (lf 2007269) (lf 136349643374616)) (node (lf 3825541159) (lf 15638077641) (lf 1135037413527748780) (lf 12214517814)))) (node (node (node (node (lf 873787397950750854) (lf 138550948364346) (lf 873787397950750854) (lf 873787397950750854)) (lf 90068884478223274941366282) (lf 14027432139) (lf 134706483716275)) (node (lf 79174434898054) (lf 4362477609) (lf 48384350666774) (lf 3187075)) (node (lf 396347555212083220) (lf 100617260679318) (lf 123709890928797) (lf 3244397)) (node (lf 352291) (lf 12953452704) (lf 1908841) (lf 11678277678))) (node (node (node (lf 13355901063) (lf 1876035) (lf 13355901063) (lf 13355901063)) (lf 1417261) (lf 4966629390) (lf 112434676543674628493180980)) (node (lf 1204243) (lf 32439284424723) (lf 53332287234073) (lf 3195173)) (node (lf 3959660571) (lf 94298575369917379513745432) (lf 123710025212065) (lf 102264245534736)) (node (lf 1876149) (lf 1679561) (lf 58830516477995) (lf 15435874339))) (node (node (node (lf 5033517067) (lf 15435874390) (lf 5033517067) (lf 5033517067)) (lf 26941189316623) (lf 123159329734856) (lf 2039929)) (node (lf 14161240211) (lf 6863008549520194945170) (lf 14967087259) (lf 3309875)) (node (lf 51131384569883) (lf 12550815898) (lf 133606435250403) (lf 100065759117336)) (node (lf 100616656707719) (lf 5436416071) (lf 8389501035) (lf 123156980039726))) (node (node (node (lf 918828891648401546) (lf 16241279077) (lf 918828891648401546) (lf 918828891648401546)) (lf 1071953480082866342) (lf 5973385237) (lf 68727329366077)) (node (lf 47832447000599) (lf 16443154581) (lf 53332555702301) (lf 3342667)) (node (lf 180238) (lf 68723839311901) (lf 57731273252903) (lf 95667980976156)) (node (lf 7046897705) (lf 1663051) (lf 131407344877742) (lf 126456051843126))))) (node (node (node (node (node (lf 286739) (lf 105565599039546) (lf 286739) (lf 286739)) (lf 15637749897) (lf 15772246155) (lf 7248609360)) (node (node (lf 3154255887) (lf 16913309820) (lf 3154255887) (lf 3154255887)) (lf 35737416622125) (lf 14832836821) (lf 68727262117948)) (node (lf 5838659591) (lf 31339772698647) (lf 12839492372788570325020) (lf 3211609)) (node (lf 106113677893777) (lf 95509714830349899516968988) (lf 56631426072614) (lf 13087506460))) (node (node (node (lf 2617368583) (lf 12885729344) (lf 2617368583) (lf 2617368583)) (lf 102815948431499) (lf 15906513101) (lf 134156727763122)) (node (lf 360314359609671692) (lf 106114751783081) (lf 48934106603545) (lf 3293443)) (node (lf 119307817394325) (lf 66524816023607) (lf 139103053652125) (lf 3309941)) (node (lf 1466531) (lf 680003) (lf 66527500754985) (lf 12885426211))) (node (node (node (lf 84122371432583) (lf 15704342595) (lf 84122371432583) (lf 84122371432583)) (lf 3288702989) (lf 663625) (lf 139104664576213)) (node (lf 5570224147) (lf 92487031301390908245950482) (lf 123709622493337) (lf 3162407)) (node (lf 10404224881745549475850) (lf 33539064487963) (lf 1013431976714764496) (lf 9664503824)) (node (lf 56628540153895) (lf 1876181) (lf 131407546245347) (lf 16241680498))) (node (node (node (lf 11476787339) (lf 15033213024) (lf 11476787339) (lf 11476787339)) (lf 26391433494542) (lf 12470386349580669698066) (lf 66528238960728)) (node (lf 86321931657363) (lf 1482805) (lf 14966939803) (lf 3326265)) (node (lf 121506572230805) (lf 35738222026797) (lf 827491) (lf 10201251864)) (node (lf 127005338427527) (lf 5436416009) (lf 8389500973) (lf 133052584837166)))) (node (node (node (node (lf 1335431) (lf 123157785346106) (lf 1335431) (lf 1335431)) (lf 58827026571307) (lf 6241755211) (lf 1990771)) (node (node (lf 122891) (lf 138553901154406) (lf 122891) (lf 122891)) (lf 3288719401) (lf 16443416725) (lf 16980541660)) (node (lf 100615582834823) (lf 30790016876566) (lf 15101304989) (lf 3162467)) (node (lf 123705863905425) (lf 4362567736) (lf 131407277777063) (lf 15369207836))) (node (node (node (lf 4765048839) (lf 133053792796736) (lf 4765048839) (lf 4765048839)) (lf 129205167055019) (lf 8707854109071898132620) (lf 66528306159701)) (node (lf 88520417992841) (lf 106114751733905) (lf 66526426882121) (lf 3293449)) (node (lf 972865490711134356) (lf 35737953542169) (lf 53332555800657) (lf 3219847)) (node (lf 1417379) (lf 1728707) (lf 136904835915977) (lf 704547))) (node (node (node (lf 1138699) (lf 16643981379) (lf 1138699) (lf 1138699)) (lf 11611234445) (lf 6510223437) (lf 139104933028021)) (node (lf 10134659219) (lf 133602945179827) (lf 136904298930329) (lf 3244331)) (node (lf 10537361547) (lf 32989308665898) (lf 1013431976446263456) (lf 133050571571216)) (node (lf 56628540137479) (lf 6912811079) (lf 131407411765419) (lf 16912769148))) (node (node (node (lf 13624500363) (lf 133055940280416) (lf 13624500363) (lf 13624500363)) (lf 131403519221931) (lf 1089987672217763986) (lf 136905641238745)) (node (lf 954862087519248530) (lf 4094107701) (lf 122060556288154) (lf 3178821)) (node (lf 990879889489084564) (lf 33539064438813) (lf 1876195) (lf 126454038577176)) (node (lf 8486322021408760414342) (lf 14564270279) (lf 130307900154029) (lf 105565330604086)))) (node (node (node (node (lf 1597579) (lf 128655343566906) (lf 1597579) (lf 1597579)) (lf 58827026554891) (lf 5436448781) (lf 63779392733234)) (node (node (lf 385039) (lf 136355683172466) (lf 385039) (lf 385039)) (lf 35737416605713) (lf 47834326425623) (lf 1958111)) (node (lf 1253401) (lf 12282380454) (lf 14832738461) (lf 3309929)) (node (lf 1008911880453062800) (lf 1581232) (lf 1044962122311188646) (lf 136349911810076))) (node (node (node (lf 11208351879) (lf 1597526) (lf 11208351879) (lf 11208351879)) (lf 8633859947400709554314) (lf 5369315398) (lf 68727597867093)) (node (lf 7674638256168252850316) (lf 32439284441139) (lf 53332287332377) (lf 3293467)) (node (lf 1269787) (lf 66524816023593) (lf 6510280784) (lf 10939924496)) (node (lf 1876137) (lf 1646787) (lf 1117020815994978472) (lf 1876003))) (node (node (node (lf 5033287691) (lf 15033172054) (lf 5033287691) (lf 5033287691)) (lf 1433647) (lf 6510223377) (lf 9150688575524852891828)) (node (lf 12013723795) (lf 133603213631667) (lf 1117012018828214424) (lf 3244337)) (node (lf 837755303000948874) (lf 102816351084699) (lf 106993846205060452603936802) (lf 10200834072)) (node (lf 100617059377319) (lf 126457260597442) (lf 1062978719843958954) (lf 11677491246))) (node (node (node (lf 112710479093899) (lf 15436914790) (lf 112710479093899) (lf 112710479093899)) (lf 131403384971431) (lf 7852433491) (lf 16712007896)) (node (lf 1677910023) (lf 7852236853) (lf 68725987057749) (lf 3342661)) (node (lf 1812127759) (lf 68723839311925) (lf 1892455) (lf 138548666662936)) (node (lf 3825606697) (lf 15638143177) (lf 16040943847) (lf 123157516910646)))) (node (node (node (node (lf 1105927) (lf 12885450816) (lf 1105927) (lf 1105927)) (lf 90068884532266470469812234) (lf 14832738507) (lf 134706483585203)) (node (lf 95667109314694) (lf 4362477585) (lf 47834259308566) (lf 3195139)) (node (lf 396347555212083208) (lf 35737953558581) (lf 139103322218701) (lf 3309933)) (node (lf 417827) (lf 12953452704) (lf 8121032807) (lf 12214255651))) (node (node (node (lf 13356032135) (lf 1597541) (lf 13356032135) (lf 13356032135)) (lf 3288703019) (lf 1712209) (lf 112434676557187076642734132)) (node (lf 1543675923) (lf 63225878470707) (lf 66526963769369) (lf 3227941)) (node (lf 32437539397651) (lf 94300641405253634983526424) (lf 123710025179345) (lf 105562780467216)) (node (lf 1026919682631073954) (lf 1745097) (lf 59380809351242) (lf 15436374118))) (node (node (node (lf 10403029131) (lf 15704342614) (lf 10403029131) (lf 10403029131)) (lf 25841409253391) (lf 114912656949392) (lf 66528306077785)) (node (lf 14161436819) (lf 8929061901273753084066) (lf 14832787611) (lf 3326259)) (node (lf 414364153013288980) (lf 12550750362) (lf 8634112179769926238370) (lf 102264782405656)) (node (lf 127005875314855) (lf 5973286983) (lf 7315742797) (lf 11677769774))) (node (node (node (lf 918828892453707914) (lf 16242221170) (lf 918828892453707914) (lf 918828892453707914)) (lf 1071953480082866318) (lf 7852499029) (lf 68727329235005)) (node (lf 3691175955) (lf 134152566751380) (lf 68725987057693) (lf 3162451)) (node (lf 1745010702) (lf 68723570810909) (lf 56631493189671) (lf 100066027552796)) (node (lf 11879653543) (lf 7181279307) (lf 7315726417) (lf 128655075131446))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12482797626) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1044931881915957384) (lf 1053954476615417994) (lf 7248609328)) (node (node (lf 139279) (lf 128658296356966) (lf 139279) (lf 139279)) (lf 26941189365777) (lf 16443449557) (lf 68726725247036)) (node (lf 5838921751) (lf 30239992635415) (lf 15101305045) (lf 3244381)) (node (lf 123705863938193) (lf 1581121) (lf 131407277777123) (lf 10469687324))) (node (node (node (lf 4764852231) (lf 15369502784) (lf 4764852231) (lf 4764852231)) (lf 129205167038635) (lf 14027432077) (lf 133605831098546)) (node (lf 360314359609671688) (lf 97318524493969) (lf 53332287348809) (lf 3326211)) (node (lf 119307280490633) (lf 31339772715033) (lf 9298167940976408625308) (lf 3342709)) (node (lf 1859747) (lf 811075) (lf 8121032777) (lf 12886237248))) (node (node (node (lf 110512261111943) (lf 15705071722) (lf 110512261111943) (lf 110512261111943)) (lf 7315267629) (lf 794705) (lf 139104664576181)) (node (lf 3422773267) (lf 92487031319405306755432466) (lf 136903762026649) (lf 3211559)) (node (lf 102814874558611) (lf 33539064422427) (lf 8302034753247350751392) (lf 15369109520)) (node (lf 30239724199943) (lf 1026937276964864194) (lf 131407546245323) (lf 16643981347))) (node (node (node (lf 13624270987) (lf 15369764960) (lf 13624270987) (lf 13624270987)) (lf 25841342136334) (lf 12470512450370236071954) (lf 66528238960696)) (node (lf 117110136283283) (lf 3825639475) (lf 122060556353738) (lf 3277117)) (node (lf 121506572230797) (lf 35738222026781) (lf 860261) (lf 123155503644696)) (node (lf 127005875298439) (lf 7047159881) (lf 110016824868412175078228012) (lf 136351119769646)))) (node (node (node (node (lf 1597575) (lf 12483076154) (lf 1597575) (lf 1597575)) (lf 58827831877675) (lf 7315497035) (lf 64329148555315)) (node (node (lf 3154239495) (lf 133056611369066) (lf 3154239495) (lf 3154239495)) (lf 35737416622097) (lf 48934106587207) (lf 16980476124)) (node (lf 83573018345606) (lf 30239925518358) (lf 16980353237) (lf 3260771)) (node (lf 123708011454617) (lf 4362567728) (lf 1071984270166999238) (lf 126454307012636))) (node (node (node (lf 10134560903) (lf 136352327729216) (lf 10134560903) (lf 10134560903)) (lf 129204361715851) (lf 5436432399) (lf 66528306159669)) (node (lf 6493974569610265067656) (lf 797232803100295312) (lf 48934106505241) (lf 3326217)) (node (lf 972861642219094152) (lf 66524816023605) (lf 53332488683600) (lf 83572547584016)) (node (lf 1482915) (lf 1859779) (lf 136904835915945) (lf 1335382))) (node (node (node (lf 1812045835) (lf 16644595832) (lf 1812045835) (lf 1812045835)) (lf 15906218155) (lf 5436448785) (lf 136905641074869)) (node (lf 10403094675) (lf 102816485367955) (lf 136903761928345) (lf 3309867)) (node (lf 12550643867) (lf 32989308665882) (lf 1013430876934635680) (lf 136349106503696)) (node (lf 88858040197222780681601030) (lf 56629748359175) (lf 1071986469458690250) (lf 100067235512366))) (node (node (node (lf 7453250302387237781643) (lf 136354475212896) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 97318524477583) (lf 1744981) (lf 136905574121688)) (node (lf 1237015) (lf 3825639445) (lf 120960373571738) (lf 3195205)) (node (lf 990879889489084556) (lf 68723570860077) (lf 1908965) (lf 128653061865496)) (node (lf 1384489) (lf 15638012103) (lf 139104127393965) (lf 12214362166)))) (node (node (node (node (lf 1335443) (lf 133053390143546) (lf 1335443) (lf 1335443)) (lf 58827831861259) (lf 7315628109) (lf 63779392602162)) (node (node (lf 96216999387275) (lf 138554706460786) (lf 96216999387275) (lf 96216999387275)) (lf 4362477613) (lf 48384350765126) (lf 1949918)) (node (lf 48932092846103) (lf 12282380438) (lf 16980353181) (lf 3342697)) (node (lf 1335331) (lf 1581216) (lf 1071984270166769830) (lf 138548935098396))) (node (node (node (lf 13355835527) (lf 15033172035) (lf 13355835527) (lf 13355835527)) (lf 8633913990596238000266) (lf 5369315342) (lf 68727597867061)) (node (lf 7674638256168252850312) (lf 63225610018867) (lf 66526426865689) (lf 3326235)) (node (lf 1946378259) (lf 66524816023577) (lf 123710025212121) (lf 95667175669776)) (node (lf 1482925) (lf 1679555) (lf 1925227) (lf 1335397))) (node (node (node (lf 2885902347) (lf 827478) (lf 2885902347) (lf 2885902347)) (lf 26941189349415) (lf 123709085556881) (lf 9298262528114529304756)) (node (lf 14161207443) (lf 133602945163411) (lf 14967087315) (lf 3162419)) (node (lf 1286173) (lf 102816283967642) (lf 106994141352965631956762658) (lf 10939990040)) (node (lf 96218610196615) (lf 109964519030918) (lf 1071985919098699946) (lf 13087653934))) (node (node (node (lf 95118293082253) (lf 15704342629) (lf 95118293082253) (lf 95118293082253)) (lf 131403384971407) (lf 6241853525) (lf 2072701)) (node (lf 3691192343) (lf 12148170901) (lf 53332555767837) (lf 3162443)) (node (lf 213014) (lf 35738221912093) (lf 57731273482311) (lf 10469269532)) (node (lf 3288670217) (lf 15638012041) (lf 16040943791) (lf 12214640694)))) (node (node (node (node (lf 1006706695) (lf 13087801408) (lf 1006706695) (lf 1006706695)) (lf 102816082665643) (lf 15906480331) (lf 133605898215603)) (node (lf 1187857) (lf 91880723694654925561987088) (lf 1777753) (lf 3227907)) (node (lf 88520954929301) (lf 66524279136309) (lf 123709890863261) (lf 3285391)) (node (lf 811043) (lf 1597507) (lf 7047274569) (lf 12215148598))) (node (node (node (lf 7305658333200028598407) (lf 1876163) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4094009387) (lf 6510223437) (lf 139104933028083)) (node (lf 1812111379) (lf 63225610002451) (lf 66526426767385) (lf 3260709)) (node (lf 32437539397643) (lf 94300641436780481642561560) (lf 123710025179297) (lf 13087408144)) (node (lf 1368103) (lf 1876169) (lf 59380809351210) (lf 15704342563))) (node (node (node (lf 11476770955) (lf 16241279062) (lf 11476770955) (lf 11476770955)) (lf 216198623455920142) (lf 1728595) (lf 66528306077753)) (node (lf 7748434236364146507923) (lf 8929043885775664726162) (lf 14832722075) (lf 3178809)) (node (lf 414364153013288972) (lf 102816283967642) (lf 8929260084949279064226) (lf 105563317338136)) (node (lf 127004935774343) (lf 7047028807) (lf 7315742765) (lf 15369355310))) (node (node (node (lf 1171471) (lf 16643981413) (lf 1171471) (lf 1171471)) (lf 1071953480082833550) (lf 14564368595) (lf 68726792364093)) (node (lf 5838659603) (lf 1499191) (lf 68725718556701) (lf 3277139)) (node (lf 88521223381137) (lf 68723570745373) (lf 57181517660230) (lf 102265050841116)) (node (lf 11342766217) (lf 7181262859) (lf 7315726385) (lf 133053121708086))))) (node (node (node (node (node (lf 1138823) (lf 13087752250) (lf 1138823) (lf 1138823)) (lf 1400875) (lf 1679437) (lf 7248412720)) (node (node (lf 3154255887) (lf 133056342933606) (lf 3154255887) (lf 3154255887)) (lf 3288719405) (lf 14564368533) (lf 139104597410012)) (node (lf 47832446984199) (lf 30790016974886) (lf 15101305037) (lf 3342685)) (node (lf 123708011454621) (lf 35738222010417) (lf 128108608643271) (lf 123155772080156))) (node (node (node (lf 2617434119) (lf 126456722931776) (lf 2617434119) (lf 2617434119)) (lf 129204227498123) (lf 15906611405) (lf 2007157)) (node (lf 360314359609655304) (lf 106114751783057) (lf 66526963769431) (lf 3350935)) (node (lf 720660063086346376) (lf 66524279136297) (lf 1843423) (lf 3252619)) (node (lf 10773348927599370633250) (lf 1630403) (lf 8121032745) (lf 1597475))) (node (node (node (lf 92919001391241) (lf 16241279043) (lf 92919001391241) (lf 92919001391241)) (lf 7315365933) (lf 6510223377) (lf 134706483601589)) (node (lf 5570256915) (lf 102816619602099) (lf 136904298930377) (lf 3309863)) (node (lf 10537361555) (lf 32439015923739) (lf 1013431976714764448) (lf 126453501706256)) (node (lf 56628540203047) (lf 1630279) (lf 130307900334283) (lf 16644333688))) (node (node (node (lf 11476885643) (lf 126458870415456) (lf 11476885643) (lf 11476885643)) (lf 97318524510375) (lf 16309199059) (lf 66528238829624)) (node (lf 99516339658901) (lf 4094074931) (lf 999920077649821850) (lf 3326269)) (node (lf 720662262378037388) (lf 68723839311931) (lf 893029) (lf 10201374744)) (node (lf 6715398561535624495238) (lf 5973286921) (lf 139104127639757) (lf 138550143057966)))) (node (node (node (node (lf 1204363) (lf 15369453626) (lf 1204363) (lf 1204363)) (lf 32438747488267) (lf 6241787981) (lf 64329148424243)) (node (node (lf 122887) (lf 136355146301546) (lf 122887) (lf 122887)) (lf 4362477615) (lf 48934106587159) (lf 139104597410012)) (node (lf 100065759912082) (lf 100617327796375) (lf 14832803997) (lf 3309923)) (node (lf 123708011454609) (lf 4362534960) (lf 1071984270166999206) (lf 128653330300956))) (node (node (node (lf 11208302727) (lf 138551351017536) (lf 11208302727) (lf 11208302727)) (lf 129205167022219) (lf 5436399631) (lf 68727329415253)) (node (lf 7674566190327676371080) (lf 864788446778294416) (lf 66526426882073) (lf 3277077)) (node (lf 972865490711134344) (lf 66524279119897) (lf 6510313560) (lf 85771570872336)) (node (lf 1417385) (lf 630857) (lf 136904835670185) (lf 15033172003))) (node (node (node (lf 1812062219) (lf 16912449603) (lf 1812062219) (lf 1812062219)) (lf 15906250925) (lf 6510223433) (lf 139104664330421)) (node (lf 12013707411) (lf 133603213615283) (lf 1117015867454554312) (lf 3326251)) (node (lf 12550627475) (lf 32989308600346) (lf 1859683) (lf 138548129792016)) (node (lf 88859811084653856798556166) (lf 6912925767) (lf 1071986469458690218) (lf 102266258800686))) (node (node (node (lf 86321394720907) (lf 138553498501216) (lf 86321394720907) (lf 86321394720907)) (lf 131403519221927) (lf 5973385299) (lf 16712106216)) (node (lf 1677910035) (lf 7852204085) (lf 122059885199514) (lf 3227973)) (node (lf 990878240020267148) (lf 68723570860061) (lf 1941733) (lf 133051108442136)) (node (lf 3288670247) (lf 14564335817) (lf 1067481769849749676) (lf 13087719478)))) (node (node (node (node (lf 1597587) (lf 136351925076026) (lf 1597587) (lf 1597587)) (lf 90067113590792198824411146) (lf 6241755149) (lf 63228495937586)) (node (node (lf 96216999387271) (lf 138555109113976) (lf 96216999387271) (lf 96216999387271)) (lf 35737416572945) (lf 48384350765078) (lf 3162371)) (node (lf 396330512580509704) (lf 12282282134) (lf 139103322218709) (lf 3178861)) (node (lf 319523) (lf 12953452704) (lf 1071983720075411622) (lf 11677319203))) (node (node (node (lf 11208417415) (lf 15033983072) (lf 11208417415) (lf 11208417415)) (lf 8633913991695749628042) (lf 5369282574) (lf 112434528969722038816768052)) (node (lf 7674638256168252833928) (lf 63225878454323) (lf 66526963769417) (lf 3178789)) (node (lf 1946378251) (lf 66524279021593) (lf 123710025212113) (lf 100065222246416)) (node (lf 1876141) (lf 1745091) (lf 59930565173291) (lf 1876131))) (node (node (node (lf 5033385995) (lf 1876054) (lf 5033385995) (lf 5033385995)) (lf 26941189349391) (lf 123709085524113) (lf 9298276040562678857908)) (node (lf 12013756563) (lf 133603213598867) (lf 14967087307) (lf 3277107)) (node (lf 33537051025421) (lf 12550815914) (lf 106994141370980030466244642) (lf 95667712540696)) (node (lf 127005338443943) (lf 1646665) (lf 1941613) (lf 11677646894))) (node (node (node (lf 112710479126669) (lf 15705350250) (lf 112710479126669) (lf 112710479126669)) (lf 792729753094504590) (lf 7852466261) (lf 68727329366109)) (node (lf 5838675991) (lf 16443154611) (lf 68725987057741) (lf 3244363)) (node (lf 213006) (lf 68723839311917) (lf 57731273482279) (lf 10940022812)) (node (lf 7046832169) (lf 8560262142083443769480) (lf 16040911023) (lf 15369420854)))) (node (node (node (node (lf 4764803079) (lf 12885606464) (lf 4764803079) (lf 4764803079)) (lf 96218878664843) (lf 13758980237) (lf 134156727894226)) (node (lf 216182128902242312) (lf 106114751783085) (lf 53332287348821) (lf 3260675)) (node (lf 119307280507029) (lf 35737953558569) (lf 139103322218653) (lf 3178869)) (node (lf 1368227) (lf 581699) (lf 7047274537) (lf 12482723875))) (node (node (node (lf 9740205152083120300038) (lf 15435874371) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 7315234859) (lf 663629) (lf 136905641320661)) (node (lf 1812127763) (lf 63225878437907) (lf 103972048106303450790821912) (lf 3309861)) (node (lf 3959644179) (lf 1531963) (lf 123709890961569) (lf 9664380944)) (node (lf 30239724216359) (lf 1745101) (lf 59380809154602) (lf 15704809578))) (node (node (node (lf 13624254603) (lf 16643981398) (lf 13624254603) (lf 13624254603)) (lf 26391433527334) (lf 63227757764691) (lf 66528305946681)) (node (lf 1220629) (lf 8929061900174174208146) (lf 14967005387) (lf 3211577)) (node (lf 88521223397525) (lf 102816283967642) (lf 8929278099347788546210) (lf 10201096216)) (node (lf 100617059360903) (lf 5973352521) (lf 68726792478765) (lf 126455514972206))) (node (node (node (lf 1140973579) (lf 16644874360) (lf 1140973579) (lf 1140973579)) (lf 1071952929991475342) (lf 14832804051) (lf 68727262249052)) (node (lf 47832446984211) (lf 31339772796967) (lf 68725718491165) (lf 3293523)) (node (lf 106113677893785) (lf 95507501207548606221221916) (lf 57181517660198) (lf 105563585773596)) (node (lf 15637749927) (lf 12175328511995280900106) (lf 7315529777) (lf 136351656640566))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f4244cc5670bc9 0x1cea44dc2910536 0x226e44d8735051e 0x15f244ec4450865) (w 0x15fa44fc39f074a 0xf12450c197033a 0x226c30448a387de 0x229e0418260914b)) (q (w 0x22a6433859b10d9 0xe3a455c13306b1 0x15642c648ad8536 0x22c62cd8662915f) (w 0xd5a459c4530e8d 0x7fc2d948b58456 0x22e620c88a2916f 0x1aec38cc7270e31))) (q (q (w 0x1c6437748bb8bca 0x9fa2f2c3b10bca 0x71c12f47198456 0x22fe103835a917b) (w 0x23060bb82610266 0x230e08581df062d 0xe3a462c2d306ad 0x3b418a48c7851e)) (q (w 0x160c0de83189193 0xea41d685cc9197 0x22962cd88a4919b 0x14ca467c21104c1) (w 0x202c40b88d1894e 0x198430448d39012 0x235e1c7853311ab 0x23660d182d70031)))) (q (q (q (w 0xb0c35b87290da9 0xc8c18346d5834e 0x23761b3838891b7 0x18d631a83690d01) (w 0x174246fc59b0cd1 0x5e2470c27b00ca 0x93434448e381ea 0x239e1b3838a91cb)) (q (w 0x23a60bf81811041 0x23ae4108509105d 0x151c2a4847d1171 0x23b629384eb09d2) (w 0xec438287270ddd 0x7842c748ef8a02 0x23ce31e862291e3 0x23d641987ad0031))) (q (q (w 0x6247bc3470619 0x201c3d081470296 0x214400c48f9829a 0x1e9400c48fb8f96) (w 0x20dc00c47a5903a 0x1e8400c47b18f62 0x1a9c37947a1900e 0xf1247ec6c10762)) (q (w 0xe5a47fc51b0a2e 0x15c43444901849e 0x5c0a949038ade 0x1edc00c49058026) (w 0xea41d584e48f6f 0x15bc2b88686920f 0x242e06881109213 0x1e763f7879d0031))))) (q (q (q (q (w 0xe5a486c21f04f5 0xc8c42f490f853e 0xc62488c81f0fe2 0x14441e2491383c2) (w 0x1fc425387fe922b 0x7fc0dd49178fe6 0x2084191886c9233 0x1cac35c491b8fe6)) (q (w 0x6ea48ec1a70dbe 0x220c3e587e7053e 0xb1435086d6923f 0xa8c3f346a18d7a) (w 0x1eb40dd491f923e 0x1bac1d847ad90ae 0x220c3e581ba9243 0x69c35386c08f97))) (q (q (w 0xec417686f30d4f 0x1b06030827e85db 0xd5a491c63d0ce1 0x2462492c3930492) (w 0x19c433985710c82 0x15c43104919833e 0x19c1ab49278ad6 0x1ec2495c3591253)) (q (w 0x9e2496c7d90452 0x8ac2e8492f8456 0x22ee45d81a69263 0x173a499c63d0c41) (w 0x18f433649358ab2 0x24e60c68394926f 0x24ee0f085f70b29 0x1e5249ec1e104fd)))) (q (q (q (w 0xe3249fc36706ca 0xd943c6494186f2 0xd9440a49439022 0x8a413f49458f22) (w 0x1de41bc87e6928f 0xe9c1d685969293 0x25362cd85809297 0x247643e891d0675)) (q (w 0x1a4c11486c106b5 0x1e643ea80188d83 0x25462a88868929f 0x187a4a9c2f501d5) (w 0x9ea4aac56b0ae2 0x67c0f449578452 0x74c151827c83d3 0x204409c878c92b3))) (q (q (w 0x2576163835692b7 0x257e2b685710cdd 0x258608482d10629 0x258e3eb84a70fc9) (w 0x25962b784230be1 0xe3a4b3c211069d 0x18c0564969851a 0x1ca434b496b80ba)) (q (w 0x69c00286b712db 0x82e105821312df 0x199a4b8c5990cc9 0x84413249738c56) (w 0x223c191882892eb 0x25e6158831092ef 0x1a5e34c86970009 0x185234cc6270d01)))))) (q (q (q (q (q (w 0x92411a497b8c52 0xc84191877092fb 0x205c10887e492ff 0x260e0e382649303) (w 0x15724c2c1c70b05 0x17522aec1a50ad6 0x17524c3c06700d2 0xe3a4c4c06300ca)) (q (w 0x81c13f498b8646 0x263e313868a931b 0x166c4c8c4530c11 0x143628689149327) (w 0x1ada48ac0f50611 0x26560d386fb0e52 0x263a4cbc2f70d15 0x53c274499989e2))) (q (q (w 0x267615d834c9337 0x13ba4cfc5d70d19 0x1bea4d0c3a90756 0x16642be46fb8e52) (w 0x269639486f49347 0x181a4d3c6490d15 0x176434249a98502 0x26b6194882c9357)) (q (w 0xf124d7c5d90c0d 0xdbc3bf49b18a0e 0x26d62cd86649367 0xf124dbc4850789) (w 0x84440149b9898e 0x26c628289b09377 0x26f641385511051 0x19ca4dfc6270cd9)))) (q (q (q (w 0x80433949c18b32 0x2716116827e9387 0x62480c90112c9 0xe623aac7610eaa) (w 0x25b437549658502 0x156a4b6c3b1000a 0x25ba4e3c5f70bea 0x624e4c2b30572)) (q (w 0xfc41e241a98352 0x273616983189397 0x273e2a584210a8d 0xd7a4e8c5990cdd) (w 0x23f40d349d385a6 0x15241f7854691fb 0x156e2b5855a93ab 0x14ca4ebc3eb07a9))) (q (q (w 0xb4c1ac49d988a6 0x13a4244861e93b7 0x142434549dd88ce 0x1f34041873693bf) (w 0x1a8635081a693c3 0x5d249ac5f31269 0x106c27449e38266 0x3dc0ba441b89de)) (q (w 0x279e169862493cb 0xd324f4c2c90629 0x11542a449eb86ce 0x18a433349ed831e) (w 0x27c62ac861e93df 0x13a427280690809 0x27d61bc838a93e7 0x27de17b861b0ca5))))) (q (q (q (q (w 0x150c2a3818508b5 0x185a4fcc3bf0776 0x16ea4fdc5c1068e 0x5fc1ca49fd8bb2) (w 0x132426183c493ff 0x26e626089b89403 0x5da501c2f706ad 0x4e40ba4a05810a)) (q (w 0x28260498176940f 0x1882505c5e70b99 0x113c3014a0d85a6 0x11143034a0f8b3a) (w 0x284e22285309423 0x180a50ac63f0b65 0x100c2ea4a17888a 0x286e2ac86931433))) (q (q (w 0x5e250ec4af0931 0x3e43ab4a1f810a 0x28861e78499098a 0x258c511c1050931) (w 0x4140ba4a25879e 0x1b2514c133144f 0x190c2f8406d80de 0x156450d861f044e)) (q (w 0x14ca113c3bf0fba 0xaac1cc4a1b8882 0x28b622285329457 0x18fc338848309d9) (w 0x28c6278852e945f 0x1f62519c96309da 0x28bc5198a358a4e 0x28ce4f28756945f)))) (q (q (q (w 0x4cc31f8671098a 0x1c042328494946f 0x3f400286a50dd2 0x5d43cb87d30206) (w 0x1f5c1e781330096 0x11b43058a3512c6 0x28bc51b82270fbe 0x1262113c4030fae)) (q (w 0x12745104a2f879e 0x1f5c2ac86710fbe 0x28b2510c63f0c3e 0x28e651a8a3792c6) (w 0x28e251dc4fb0a5d 0x9341184a219442 0x1a4c31285d511b2 0x42450e8756947b))) (q (q (w 0x6416a80dd01da 0xc5250ec7990faa 0xf3c50e8a3f81a2 0x18fc24587e50fae) (w 0x28843e682d50c46 0x6451e85590fbe 0x28763cc87d5044e 0x1f343ef8a250fad)) (q (w 0x1f643cc801905aa 0x187c312863f0a4e 0x89c50e87d50b8e 0x165c0ff8a14844f) (w 0x187c11383d50b1a 0x1f543ee8a1d0b8e 0x4cc4f242278d26 0x1d5c3eb84ed143b))))))) (q (q (q (q (q (q (w 0x18fc33884c50906 0x28960ec83169443 0x10f4379c6f30761 0x290631388b0947b) (w 0x28e2521c59b0af9 0x29043f24a219442 0x258c51cc61f0c7e 0x187c31f85270fb2)) (q (w 0x28863ef8a210b8e 0x1634522c03b0b1d 0x190c2f881af142a 0x28841df85590c3e) (w 0x89e3ee8693044e 0x1a5250ac07d02f1 0x288630f85c38b86 0x2362523c59b142d))) (q (q (w 0xf3c5114a49845e 0x29360c5845a9497 0x1224527c5430a8e 0x62c2a54a51877e) (w 0xb64007823094a7 0x295e082817894ab 0x28e63ef86191471 0x89c51c85c30c49)) (q (w 0x19c22e1c2271442 0x28e624e89630c7e 0x1f942578a510ead 0x1f5c510849d0c7e) (w 0x170c51c87d9044e 0x28861a982308b87 0x170c2f982270d29 0x170e24e8672844f)))) (q (q (q (w 0x12742964a398b32 0x1d5c07b849894a3 0xc5401b81e894b3 0x6f42c14a5b8626) (w 0x19c5104a5d8626 0x297e31285d51443 0x1f7c30c89a30cdd 0x166430149a38a9e)) (q (w 0x1274531c67314c3 0x29743e68a2314cb 0x153c52387e51346 0x1f641e7844514be) (w 0x13b434985270fae 0x10742eb879909ca 0xf143ef85eb084e 0x29763ee87d5044e))) (q (q (w 0xec0ed8a4914a9 0x195c2d6858d0b1e 0x18942ea82f70376 0x29742ac85f30c3e) (w 0xf1420e85e70bd6 0x1f543ee8799044e 0x29262408670844f 0x1f9252ac5d7142d)) (q (w 0xf3c24a4a5d948e 0xf3c532849494bf 0x89c22e85d7088a 0x29743ec87d70fbe) (w 0x29763ef85d70fb2 0x299621384230a85 0x150c533c49d0929 0x1f5c22e84270846))))) (q (q (q (q (w 0xf144dc8a4894d3 0x1f5c1e78a689493 0x1f541138a5d1492 0x1f5a534c7df0fba) (w 0x11742a1849d14be 0x29ae2118427044e 0x2972536c18b0ead 0x150a535c7df14d6)) (q (w 0x1f541e2847d08fe 0x89c52e8a6b0fba 0x29ae21d860294bb 0x1f942eb859b14ba) (w 0x258a52ec7df14d2 0xf3c24a849d14c6 0x89c22e85d7088a 0x297451a87d70fbe))) (q (q (w 0x29760c58734946b 0x19ca06ac0d50629 0x17ac0dd4a698b5a 0x19c42408641078a) (w 0x166450b4a6f94d2 0x163a539c58d14e3 0x188253ac5ad03b6 0x13aa53bc6410596)) (q (w 0x109c2f585d51442 0x156423383c5083a 0x17cc34a4a218be6 0xec253dca3514f3) (w 0x41418446ef8dde 0xf1c530858c94fb 0x156422e85d7092a 0x11141138a350be6)))) (q (q (q (w 0x29fc24e8a6e94ff 0x29ec29387d70fb2 0x89c3ea87dd0f32 0xec1ea4a6f946a) (w 0x165a53dc58d0b1e 0x125245bc58d116e 0x89c22e87d712c6 0x17cc53788b7078e)) (q (w 0x29fe3ee8a350ab2 0x6c400c85b31489 0x1754275865700ce 0x10742f384270c42) (w 0x11a429383c51442 0x22dc53f87d908ce 0x1f543ee879914de 0x28d42f98559044e))) (q (q (w 0x1e6631e8686844f 0x13c4510c44514a1 0x29162788a12946b 0x1f541e2840109ca) (w 0x25243e84a518fba 0x100428384e494df 0xf1452887d914ff 0x1e62528c7dd0faa)) (q (w 0x11142964a818a1a 0x2a160ff85b09507 0x189c3414a878ce6 0x1bd402983fe9513) (w 0x1bac394889d086e 0x288c252849f0762 0x16d43ed87d3088a 0xc4a375c7df079e)))))) (q (q (q (q (q (w 0x1f342c189a3037a 0x17342a783cf0dd6 0x101c29384010fb2 0x1f5c3ee87d5078a) (w 0x294434987df044e 0x1bd637883b08dd7 0x15f4313854f0c3d 0x195a4d1c59b1162)) (q (w 0x294630f862505ee 0x2a2e2cd83cf0af9 0x2292546ca430fbd 0x9142f248a5831a) (w 0x1c3c2ab857c8bcb 0x12841d886f10e12 0x1f4c1e789a30956 0x16d430587db0f2e))) (q (q (w 0x1f7c3f2859b080e 0x1f541e286eb0fae 0x18f434446eb8fba 0x268e04284348de3) (w 0x1f9a547c3f9088e 0x21421b4a918d1a 0x2a560a884ee9527 0x19c424e84c514b1)) (q (w 0x18fc3eb87df079e 0x22c43ef4a598dd6 0x2a661e7889c952f 0x1f7c27283f90fae) (w 0x198a54dc6eb0912 0x293c3ab859b095e 0x12bc4528756953b 0xe2a452c7df152e)))) (q (q (q (w 0x1f5a54fc3351292 0xefc54d87d9153a 0x189c3ef8a590fca 0x2a6e3758489090a) (w 0x1f5a54ec5e10c05 0x153c3f287df1516 0x2a6c550ca590c3e 0x291c33b88b09537)) (q (w 0x29742a24a479506 0x2a322a2c43b0892 0x1f7a52ec7df079e 0x149c3ec8963148e) (w 0x2a6c55086430fce 0x1bae52c86eb0fca 0x152a4b1c4f10a61 0x1a1a523c5490906))) (q (q (w 0x149c34a4a5991fe 0x2a6e20083c4951b 0x1bac550c5f31519 0xf1c1fc889c9547) (w 0x1f6431f87dd116e 0x89c2ac85cd0c3e 0x2a6c55186eb0be6 0x15642e687dd0faa)) (q (w 0x1bae37585f3044e 0xe3a3e6c3150f99 0xdc1894a9b8642 0xf3c5494aa3862a) (w 0x1cd421d87df154b 0x299c283854308aa 0x119c3eb83c5079e 0x1bac22e87d50fba))))) (q (q (q (q (w 0x1572533c6930fbe 0x33c4a9455d875a 0x156e0d2855a92a7 0x79a16fc1a305bd) (w 0x15c432841e7833e 0x194e2b886528ca3 0x157a32ac5710ca9 0xe9c1e9455f834a)) (q (w 0xf561d383d487a7 0x8c216ec1a305b9 0x68411a42318342 0x8ce0d08232846b) (w 0x7aa235c3ab08d5 0x68c17041eb833e 0xb6e0d182da85c3 0x195a16cc1a305b1))) (q (q (w 0x68411b46578ae2 0x17be2b785ee846f 0x22e2202c3a90809 0x15b42d848b98752) (w 0x16ce2b685b28b63 0x226a2f8c56f0be1 0x6844be4aa7870a 0x271e0d289c692fb)) (q (w 0x27da4ebc3a713ad 0x66410c49f78ae2 0x18e62b486388433 0x86a1ffc3a107fd) (w 0x15942d4421b8332 0x18ee2b4863a8b53 0xb1231bc5690c6d 0x66c16142c58336)))) (q (q (q (w 0xb060cd82c08587 0x11920e6c1970399 0xe8c23144658746 0x85e0cc821688c7) (w 0x73a0e8c19703a1 0x6742aa41cf832e 0x154e0ce85528aab 0x28922abc19d0aad)) (q (w 0x66c36a4a258216 0x24763e2891c8dab 0x82a4fcc51913f1 0x1a8c002420b8332) (w 0x1a9635280048d47 0x1234dc69b0009 0x1a7c002469d8d3a 0x1a7e35b81a6800b))) (q (q (w 0x69a35bc6b9034d 0x1af40d346b98d76 0x69e35f81a68d77 0x1c2a1d8c6ed0761) (w 0x1ca436146bd8e52 0x1b0e39486c88d7f 0x1ada34dc72b0d35 0x1cac1d846b78e56)) (q (w 0x1a76393869c8763 0x1bba35cc7270d71 0x1c7438646c98e4e 0x1638e80048ddb) (w 0x1aaa35dc71d0d75 0x1c2435946ab8e12 0x1bbe38486fe8d67 0x1bd2351c7090d45)))))))) (q (q (q (q (q (q (q (w 0x1ba435646f58e12 0x1ad637486b48d5b 0x1b6a367c6e90d9d 0x1ba437146db8dd2) (w 0x1b9e37486e68dc7 0x62352c6e90d49 0x6b400c419f833e 0x6960d28018835b)) (q (w 0x620cac1950031 0x68c00c41a18342 0x6ae0d580188347 0x62374c7b50031) (w 0x1f0c00c46ff8f76 0x1c2e3bb80188e13 0x62386c7c70031 0x1ccc00c471d8f7e))) (q (q (w 0x2e00581ba8033 0x6ea008c0110375 0x1ea40dd4015802a 0x15561d285548377) (w 0x155a2a9c3a50aa5 0x158c2aa4557874a 0x154e2b185528aab 0x1eda2abc5630aad)) (q (w 0xeb42ad4727907a 0x157e2b5855e8ab7 0x27da394c56b138d 0xeb40d2472b8902) (w 0x6563d38194834b 0x6ea374c83b0dd1 0x108c2f741bb907a 0x1bfe42086fe8e67)))) (q (q (q (w 0x1c2a384c8490e11 0x2134386470b8f06 0x1c76422871c8e1b 0x1bd200cc73d0031) (w 0x2a323bbc4ab0942 0x1ea62938a7914ce 0x1a043dac3870cc9 0x2c0d147b78c0a)) (q (w 0xd941c547bb8022 0x1f0e1ef88fc8f7f 0x23f23e3c335071d 0x1a0a41ec5a10b46) (w 0x8ca4e3c77906de 0x3641ac49f780ce 0x1b6635186d894cf 0x1cd4554c0f7143d))) (q (q (w 0x2ab63bb81a69557 0x2abe31084810c49 0x1f741e2850513e5 0x1f82558c7a90faa) (w 0x119c5584ab393fa 0x2ac63ea87dd078a 0x5e408180fd0d49 0x2ade1bb86a6956b)) (q (w 0x2ae61e883c912d9 0x2ac255dc6430d15 0x11243034ab18a4e 0x61439a889b157b) (w 0x2b065558756957f 0x1c42561c1e5062d 0x1522562c5550d4a 0x147422a8ac7830a))))) (q (q (q (q (w 0x2b2e099816c9593 0x253a566c6a50e01 0x2b3e00880150016 0xdc41ba833312dd) (w 0xe3c010807f01fa 0x2a9c0bb8175071a 0x2b4e31e868a95a3 0x1a3256ac3290ccd)) (q (w 0x112421a4ad78846 0x83447e4ad9810a 0x2b764d587e095b7 0xe4a56fc08514ad) (w 0x17643038ae18502 0x141c3d487e11522 0x17645484ae39562 0x1f84571889b0c0e))) (q (q (w 0x108c55885070f52 0x2a46558843b08aa 0x134a56cc3f915b1 0x150c2a483bf031a) (w 0xe32571c5270a0e 0x2b963e88949154e 0x4cc275841d0d19 0x2b94283852715a2)) (q (w 0x6040c587790e6a 0x1f4c3ed87d709a6 0x15243f283bf0f2e 0x1f4429385070a86) (w 0x2a465588a9115c6 0xa041cc818d1465 0x7ec1894a338c0e 0x4cc2ec8a3295a3)))) (q (q (q (w 0x1f8421d841909d6 0x1d5a519c5270a0e 0x1524571c18d1552 0x149c4f687351466) (w 0x2a9c4d749ed8a0e 0x1f9c3f0843b08aa 0x2b9e22e84e89467 0x3dc4f284970266)) (q (w 0x150c24e852715d3 0x132c3ab85270a0e 0x27b43e88a330a86 0x27b63f385070a4e) (w 0x150c2658a1d0ead 0x1e6420e842309d6 0x141c54887d713da 0x1ea655887a90a4e))) (q (q (w 0x1f543ee85050789 0x287607a817493db 0x180a519c5d90cfd 0x3dc24b4a918bb2) (w 0x175c4d44ab1895e 0x175412685f095d7 0x2bbe019819e95db 0x1c4a578c2b11191)) (q (w 0x29343ab4af38dea 0x117424b4a4d895e 0x62c574875695eb 0x150c3eb8a4d08b6) (w 0x29364f685270a8e 0x1f92574c5d90d01 0x4cc5024a4d949a 0x18a453c8a9695ef)))))) (q (q (q (q (q (w 0x2a5c4ef87e6952f 0x10ec2a44af98a4e 0x1f5457c89f295f7 0x2bf624e8af98a4e) (w 0xf14526847d090a 0x1f944f687d50fba 0x2812526c7a90fc6 0x1cd43bc8aff8272)) (q (w 0x23f2580c18f030e 0x1822581c5e30bc2 0x19a432e83990502 0xf3c21b465d8cc6) (w 0x2c1e2938546960b 0x29244f2813309d1 0x149c3eb8a4f0eae 0xf144f68a4d0982))) (q (q (w 0x19c24f6c7d50fba 0x352524c6830c4e 0x1f1c3ab40d581b6 0x61c0c087d11136) (w 0x293e15883588f8f 0x13c43454b098266 0x2c36278868c9617 0xf12567c7dd159d)) (q (w 0x148c1e24abb9576 0x76c18b45218a42 0x2c46314867e961f 0x169c30481f30cc9) (w 0x2c5617b83589627 0x22ba58bc5530c25 0x156452848af8be6 0x2c6e2ac85cc9633)))) (q (q (q (w 0xa041c64b1d8be6 0x19a41778638963f 0x263c3334b218cc6 0x2c9632286209647) (w 0x2c9e207840b0865 0x10cc02980210d49 0x30c2324b29886e 0x1c02595c4950932)) (q (w 0x126406184651652 0x10742024b2d892a 0xf1423386ea965f 0xe5a375c7dd0faa) (w 0x18d410b4b318306 0x1b2438285029667 0xac418087cc8e0b 0x118a3e6c0ed0c2a))) (q (q (w 0x2cd630986110192 0x10dc219805307fd 0x2ce60768174966f 0x180c30484150bc9) (w 0x16ea59dc59b0bcb 0x125a59ec4150816 0x1a9c38a47cd8f9a 0x1bae20086ea967f)) (q (w 0x1a925a0c6291465 0x100c2754b438116 0x100c2764b4582a2 0xfe421a4b4782a2) (w 0x9341dc85f09693 0x156458d85d5044e 0xfb42c74b4b8be6 0x5341ac43ed8b2e))))) (q (q (q (q (w 0x2d3e0a4835a969b 0x38c06e4b51845e 0x13ac06c846a81bb 0x141c2008a7f16a7) (w 0x1f6253fc527077e 0x2be63f28a3715f2 0x1a9c2f0836d0d01 0xadc38787110eee)) (q (w 0x123430886150aa6 0x15142198b13079e 0x1f6c24e84af0eae 0x151631487970fa6) (w 0x1f5c27283f915f2 0x1f6429385b50fca 0x142c4e34af9946e 0x1f9431489c789e2))) (q (q (w 0x199a5aaca370fb2 0x13ac1fc85450f9a 0x2be422e846b01b2 0x29341dd865116aa) (w 0x28dc3ec852714fe 0x1f9c3f186290fae 0x25ca2a2c5b50fca 0x13924b9c45f0f9a)) (q (w 0x10640a383bf08d6 0x27542a488ed13da 0xd9c3bc87d1030e 0x1f542ec868106de) (w 0x1f943f186290fba 0x28dc3ec85270fc2 0x18a451b87d9138e 0x1f9c2a287e50fc6)))) (q (q (q (w 0x26a64d483968a8b 0x2a9a2a2c5450f9d 0xe2c1c6833514da 0x1f9458087d106ce) (w 0x19924e3ca370fb2 0x271c4ea4a4d8bfa 0x28dc3ec85270f52 0x155c53c8a5c938f)) (q (w 0x178431986f50e1e 0x2b742da86850d06 0x13c4285877906de 0x1f4c3ed8527138e) (w 0x1f3c3eb87e70fca 0x15143d483d70c16 0xe322a2ca370fb2 0x117424a49c786ce))) (q (q (w 0x197e32f8682954f 0x134c0c0818d14dd 0x11aa537c5490a86 0x106427284eb029e) (w 0x1f842ec868114de 0x1f8c314850714fe 0x27b41df87e50fce 0x29be2a28a370fb2)) (q (w 0x12745a08a970fc1 0x1f9c4ea854b09e2 0x1f3422e8afc95bb 0x18a42a1849d13de) (w 0x12bc54b47cd8772 0x1f843e8818d0eae 0x142c5a086831292 0x18a456e87cd09e2))))))) (q (q (q (q (q (q (w 0x36c53347cd8fce 0x17cc4f9846b1293 0x1f544ea88a50d2a 0xee43f186290fae) (w 0x1ddc4b948a58776 0xdec2f081a71606 0x1a0c33f8779048e 0x2c4c45284f10a16)) (q (w 0x1f6c3e6843b08ae 0x18a43eb87970fa6 0x19441eb87e70fc6 0x28dc3ec8a6f0776) (w 0x2afa1ebc7e50a8a 0x27d41c587790cf2 0x1f943e883350cce 0x2aaa2a2ca370fb2))) (q (q (w 0x1d5c2a28651831e 0x28dc3ec849d0992 0x2b8c57245458fae 0x150c22b87350f8e) (w 0x1f9c3f289d50a8a 0x1f641eb87a90fae 0xe543e84545946e 0x152c2648757153e)) (q (w 0x142c1eb87a90fca 0x1f1e51b87d90a8a 0x1f843e6c5d91351 0x1c3c2068776914b) (w 0x155c21986030cba 0x1f7c52e83cf0b36 0x2b9445285b5115e 0x10ec22b83f107d2)))) (q (q (q (w 0x1f943e987db0f8e 0x1ea430587d70fce 0x1f642a2850b07ae 0x2a7c53643d7946e) (w 0x2b021f4c7d115ca 0xf5c1f4818d031e 0x28dc3ec87e50a16 0x1f7a1ebc5450fae)) (q (w 0xa540d343e9915e 0x1f1e11285f08a8b 0x28dc3ec852707ad 0x17543e385cc87af) (w 0x2296112835a8f8f 0x18524b9c43f1539 0x13aa52ec4e908ba 0x3b40bc4a6787f2))) (q (q (w 0x152456b89ec94db 0x1f641eb850913aa 0x2d4c2724a6f946e 0x1a3454ec41d152f) (w 0x1f644f683bf07ae 0x2b8c44d4a9f946e 0x115c555c7350c0e 0x175c53785430876)) (q (w 0x28dc3ec83d70d1a 0x10142754abf953e 0x11ac00780d91583 0x189c4ef4ad793e6) (w 0x2b8e19a866715bb 0x1f9457186510fa1 0x1d5c1eb8a370fb2 0x2afc24e84c90ca3))))) (q (q (q (q (w 0x2a7c5378a370fb2 0x1f641eb85090fae 0x28dc3ec8527146e 0x2afe1698312953f) (w 0x28dc3ec852714dd 0x4c406580ea94df 0x267c55540cb825e 0x150c21d84570fae)) (q (w 0x29bc54f87a907ae 0x2aae51b87d90a4e 0x127426486510fad 0x1f6454f87a91556) (w 0x1f642848a6f146e 0x1c921ebc3d7146e 0x13ec29846518d4e 0x144c28783c4946f))) (q (q (w 0x2a7e313866e94df 0x2aae35c86cb0431 0x2b8e59b89a51241 0x2a6425283cf0816) (w 0x16a2572c475088a 0xf9427984f715e6 0x181c298853303ee 0xec0f34af38c06)) (q (w 0x19c201dc58f0b1a 0x2bf62978af9893a 0x2c0623080fd0935 0x16d42998ae50a61) (w 0x12343084b53888a 0x1af44d28553166e 0x127c25286771242 0x2bcc2f085330a62)))) (q (q (q (w 0x127c2964677888a 0x1f6c33b49a589e6 0x16d43ec86590fa6 0x1f5c1eb85730fce) (w 0xfac53d46778fc6 0x13141e24b558b1a 0xbdc32a4b57899a 0x2d6e24e8a2c96b3)) (q (w 0x1f5c3e987db16a5 0x19de33b87df0fb2 0x228a5a9c4f70a61 0x19ca210c4830842) (w 0x284c3ec48a38b56 0x2d7e2f4868c96bb 0x11d425289c10bc9 0x1f4c3ed85310a66))) (q (q (w 0x11142da87d70cea 0x19dc3ec8b5b07ae 0x11142ec8af28bcb 0x19643e987db0ae6) (w 0x19de3f387e107ae 0x85c31882b70c25 0x1e5c3ed86cf0d4e 0x13cc317867e95e7)) (q (w 0x8ec2cf8af30de6 0x283c2de86030c0e 0x11142ec83fd07f6 0x15443e987db1566) (w 0x1f9c33b87df0fc2 0x17962f287d90fc6 0x180a33bc9c10af9 0x2ace2228599133e)))))) (q (q (q (q (q (w 0x19ca579c5ed0d19 0x2d863ec83d71566 0x2d8e24880fd1651 0x19ba2f2cb610bc9) (w 0x11c43794b618c96 0x1f645ad85e496cb 0x282a2f2c7d9148a 0x192c3454a0b8802)) (q (w 0x2da62f3868c96cf 0x2dae1ad80d705b9 0x17cc2ae4b6d86ae 0x2dc61f8867296df) (w 0x2a5a550caa10bc9 0x10cc1dd8b7387f2 0x1f5c53f83cf13da 0x10ec55087df0a4e))) (q (q (w 0x2a862f285270a86 0xf5c2a1843b14c5 0x1f9c55087e10bb2 0x1a12531c5e50a4e) (w 0xde44a08aa18bfe 0x112439a818f0fa2 0x23c35286f88e6b 0x2c0421b8b370116)) (q (w 0x1cd43eb8b75879e 0x19cc2a5859912e6 0x149c3cb87d316e2 0x142c3bc84f10fce) (w 0x27b445187df0fc6 0xf5c2f28a630a0e 0x1b0c10b4b778b6a 0x17645304b798d3e)))) (q (q (q (w 0x2dc4339854b0e6a 0x13c43f385270fc2 0x141c4f6850b0ef2 0x2ddc1eb85e514c6) (w 0xefc20c8a968e6b 0x149c39a85090a86 0x2dc44f64a618bca 0x1cd4284854314c2)) (q (w 0x1cd62f2852707ae 0x125c099845d0835 0x127429380f702ea 0x1f744dc84cb0eae) (w 0xf5c39a87d70faa 0x2da41e245e58bca 0x1d5e2228a908e6b 0xe44eb47d58fc2))) (q (q (w 0x127451687d893db 0x298e320867094c3 0x1bae2d586eb1695 0x1a225a5c4690c49) (w 0x42c5614b698bae 0x2a9e553861e9587 0xf3c54184f31659 0xb3c3114b2d888a)) (q (w 0x1bac3ef4b778c82 0x1b2437b8b37079e 0x2a0c4b989a5094a 0x1f4c3ed85b5088a) (w 0x17943f387d907ae 0xe2a364c5990fae 0x1b243ea4b3786e6 0x1b263f387d90b32))))) (q (q (q (q (w 0xfa61e383cf07d1 0x189c33f85e115c5 0x2a0c4d284a50cda 0xf5c3e987db088a) (w 0x16d43f38a610fb2 0x17943eb86c907d2 0x17644df867e87d3 0x1b243f38a6107ae)) (q (w 0x2cb21f4c3e90fc2 0x1f8437587df15ca 0x1e5c3e987db0eae 0x1f5c3f387d90c16) (w 0x16642f283d707d2 0x298433983d687d3 0x1d405643e987d2 0x18f45858b5c8d93))) (q (q (w 0xfa61eb85e507d2 0xfa43d484c70ce1 0x1a8a375c3d70bca 0x13742e94797817e) (w 0x1f3c3f088a5044a 0xdbc2eb85d90a9e 0xf3c341867f0afa 0x150c28587d70ef2)) (q (w 0x189c3208acf0a4e 0x16643f384c70dd6 0x16ac3ef83f10b5e 0xf5c2f283e90f52) (w 0x1de61698a5a8dd7 0x1ea426386eb0ce5 0x1bae1eb85e507d2 0x13c42938b710a85)))) (q (q (q (w 0x17943d484c70dd6 0x150a375c3d707d2 0x19b41f887d58a12 0x17943d484c70c7a) (w 0xf5e37583e907ae 0xf5e1eb852707d1 0x8c21f4c2010b61 0x192433845e5849a)) (q (w 0x185c174863a8dd7 0x19241e247a98c22 0x1f6e1f8866c8fb3 0x1f7e0bb81371569) (w 0x1a0a3f0c72b0d1d 0xa6435349a58c52 0x70c2bf49bf852a 0x4cc0bb41c38b46))) (q (q (w 0x1664140860494c3 0x60c1ca4acf8726 0x1bd4391863695cb 0x2cb632886369617) (w 0x2d7617984771615 0x2dc6342867f0896 0x19fa5bdc63f0c3d 0x133a5aec68516ba)) (q (w 0x1c8a267c3b9077e 0xefc2f747238dea 0x19a4300838e96fb 0x166c3044b7f8a66) (w 0x2e0e46c83589703 0x2e164dc8507152d 0x19c239ac8ff0e69 0x192c3444b878c96))))))))) (q (q (q (q (q (q (q (q (w 0x2e2e322868a9713 0x19525c6c24f0d11 0x2e463378b8f890a 0x18225c9c3f91531) (w 0x107c03c4b95888a 0x2e5e4e08608883f 0x19925ccc559116d 0x1b0c10d4b9b9236)) (q (w 0x8a41ad4b9d8d3e 0x104c23c82ec973f 0x5740ad81f30486 0x90e103826082bb) (w 0xd7a176c3350ffd 0x15642ea44138456 0x2e86103827a88f3 0x2c0a5d1c4470a61))) (q (q (w 0x1a925d2c5a50b4e 0x2cda5d3c13f0282 0xbbc3414b37865a 0x1a7a5d4c3730716) (w 0xf125d5c2830512 0xe2a5d6c51d0a32 0x69a5d7c3610656 0x1e725d8c2830512)) (q (w 0x2ece3fb80150022 0x1a9a5dac4470e6d 0x5341ad4bb78666 0x2ece0058bb29773) (w 0x11f6242847d0c3d 0xd6a5ddc09704f9 0x156423e4bbd8456 0x9f44be827e977f)))) (q (q (q (w 0x13ac06c84e492fb 0x2f060eb858e81b3 0x2c825e1c2cf06ad 0x1fdc5d947238e46) (w 0x2ece15483969643 0x5c25e2c2d706b1 0x2bb2066c16d019a 0x1882576cb1b0ab2)) (q (w 0x9e258dc2cf0c82 0x35c1ab4bc783ae 0xa441304bc986b6 0x2f360de82629797) (w 0xb725e7c2bb0c25 0x27f44374bd185ee 0x2f5606981a297a7 0x189430f82f705b1))) (q (q (w 0x2f662ef868097af 0x271a5edc23d12dd 0x78418b4bdd8536 0xd9c1ac880897bf) (w 0x6840cf827e97c3 0x165c0ff81e697c7 0x84412f4be58b1a 0x2fa61b2838c97cf)) (q (w 0x17325f5c4270be1 0x1cfa2f2c5d50bca 0x16c43374bed88a6 0x2fc60e386fe97df) (w 0x7060e481c112dd 0x19cc0e4c5990c09 0x2fd64af887e97e7 0x189c5fbc49d0cd9))))) (q (q (q (q (w 0x2fee15d830697f3 0x25ba5fec28f1535 0x98a5ffc3a50ac6 0xd42cb4c01810e) (w 0x18a43324c038066 0x301e1478260980b 0x13aa604c43b0c0d 0x2a5654a846b08fe)) (q (w 0x302e2de860d0d01 0x219a606c24f0bdd 0x6f412f4c0f838e 0xacc1b4834a9823) (w 0x30562a886129827 0x1a2a60bc5e70d11 0xfcc3374c1989aa 0x187c60b83ab078a))) (q (q (w 0x1a2260bc47d0c7a 0x19c431e8c170ade 0x10742ea4c178c7a 0x1124549441d8b9e) (w 0x301c50b88209527 0x307604381789837 0x89c29380931835 0x166434a85cd0bae)) (q (w 0x301c4104c1b87e6 0x13ac27885070a5e 0xfcc1e28093093a 0x15b430f83ab08fa) (w 0x43c1e9803c980f 0x1124304403d8996 0x1a4c60383d6821f 0xd4c1c984011836)))) (q (q (q (w 0x11f41e282070456 0xb64100856d0756 0x36c1f985b10362 0x5e21e9c6210c3e) (w 0x306e07a8c078126 0x71c1314c1f8eca 0x303e60787f29843 0xb62611c4490e81)) (q (w 0x36c2d881b106b6 0x309630f83f30c42 0xde4613c28f0719 0x21bc3c388211853) (w 0x41424b4c2b942e 0x30be03e8176985b 0x175c1138c2b007a 0x2d140a685d30346))) (q (q (w 0xeac60b840109b6 0x187c06d81b105b2 0x10742fa86930c42 0xf4c61283930266) (w 0x16c454282030402 0x187c1d5847d078a 0xf62cc83f30ada 0x295a101ca3109d5)) (q (w 0xf4e1eb82278126 0x1fca01ec03d0cdd 0x275c5f2447d945a 0x1e1a4ebc231000e) (w 0x2d1650b880b0272 0x166450b8a2310a5 0x30ae50b87f2984b 0x78c2cb83c7184a)))))) (q (q (q (q (q (w 0xb3c4eb822d0346 0x17ac2cc85ad0f76 0x17545aa856f0bae 0x137c2938b1d15da) (w 0xeac60b8a790be6 0x1274310861f01b6 0xf5a01ec671007a 0x275e09985eb9412)) (q (w 0x10e2576c4450869 0xd9c1a54c25879e 0x27162fa89c49863 0x85c619c6a30d99) (w 0x1d2c153882a986b 0x440058708986f 0xa7c0054c3990f6 0x2c3d04c3b8546))) (q (q (w 0x9e261ec80f0022 0x4400581a1033e 0x1845774c3f8376 0x30f2577c27b04f2) (w 0x2f245774c3d802a 0x30fe00a8c3e9883 0x874621cc4106b5 0x311e22489ae988b)) (q (w 0x312634484890ca5 0x543d24c4b8d1a 0x3136412800b0022 0x313e0ef810b0631) (w 0x165a628c3ed07a9 0xf3c40f4c538ab2 0x15642c74c55904e 0x17a46248b5e98af)))) (q (q (q (w 0x13bc20d84049893 0x316e21385ee98b3 0x239462ec68b0d12 0x317e12685ee91cb) (w 0x318613f822112f9 0x173a631c4a714bd 0x17d41108c658bd2 0x31a610e835a98cf)) (q (w 0x1882635c5f50d29 0x13c42a14c6d8e52 0x31c6388855498df 0x2232639c5f30b29) (w 0x18a43a54c758c52 0x15443fc4c778e9e 0x2d4212807a98f3 0x9241ad4425815a))) (q (q (w 0x22d616788b498f7 0x1a2c344822b18b5 0x31f615181ba98b7 0x175238cc5f50e31) (w 0x78c13e4c7f8456 0x7545dd4c819806 0x115422b83c49907 0x108c1f88458990b)) (q (w 0xc401b827c88b3 0x2f54644c693190f 0x2a12645c3170626 0x3236337867107e6) (w 0x195424283bb150d 0x103c3e14a87991a 0x180c12081f305d6 0x19fe30286810cfe))))) (q (q (q (q (w 0xd623e1c2670625 0x323e17b8a0300ce 0x1a4c126824f04f1 0x9f403182349923) (w 0x32562cd86049927 0x1021cdc1fb0735 0x14cc21b83e7003e 0x1a3200fc447014a)) (q (w 0x149c4f940a58a1a 0x1a6034815287cf 0x14ca0a9c43b0a61 0x8442de4c978876) (w 0x326e0a684e89933 0x32761f983eb115d 0xf1264fc5ad0b1d 0x15442c14ca18b56))) (q (q (w 0x205c257875a9947 0x1ffc2578758994b 0x129c2578764994f 0x1dc4254886c9953) (w 0x12ec3b14cab9952 0xa8c1cc44bb90a6 0x186c06d82de995b 0xf3c2c04caf85ee)) (q (w 0xeec1df845a9963 0x32ac25d885e9967 0x32de17b8312996b 0x24f265cc3f50161) (w 0x77c086493d8bee 0x21a4254876c9977 0x1dbc254886a997b 0x330614f8392997f)))) (q (q (q (w 0xb7a661c06304f1 0x331618b831301a6 0xefc28b85ef0d21 0xc741598308998f) (w 0x238611688e09993 0x1e2661ccc304f9 0x1a3402d8ccb8852 0x9f202dc16b02e2)) (q (w 0x181a666c20103fe 0x19cc65a4ccf8536 0x8a45ea4cd1893a 0x1a52669c35906b6) (w 0x267c3034cd58bee 0x19341e24cd789e2 0x3366049817a8c9b 0x4c266dc50b11d9))) (q (q (w 0x189c17d4cdd81ce 0xd3434180df0562 0x337206fc36f02b6 0xeb42af42fb96ae) (w 0x1ca61d687288abf 0x107a399c24f0e65 0x15b4542405f80be 0x24c62fa8930883f)) (q (w 0x12ea542c1891455 0x543dd44bb9952 0x2f1e2fb8bc68f77 0x31225ffc19d17fd) (w 0x17d44704c49836a 0x27ce48389f291c3 0x2c2a528c95514a1 0x66461a4b0b8ad2))))))) (q (q (q (q (q (q (w 0x32364af8c8c986b 0x2c0a17dc1b905f5 0x15945d24b038ace 0x7060cb81c0974b) (w 0x2b5a41ec5651079 0x13045c24ad7920e 0x1eee0dd87ba970b 0x2e125ccc5f31731)) (q (w 0x203c61e4b858a4e 0x2abc32b8620987b 0x1f3e50487ce9953 0x23f266fc4f109d1) (w 0x15442bf4ce1848e 0x339601581cc99c7 0x1cba673c4470e9d 0x93411a4ce9888e))) (q (q (w 0x9f2675c2791986 0x155a676c07d037a 0x240f44cef8e22 0xf3c4454cf185be) (w 0x33d6018831699e7 0xc5c67bc1e11919 0x163c1f685b299f3 0x33f61fc8aec99f7)) (q (w 0x1b7e35b86df0671 0x225a57dc4f115f5 0x253267fc88b0b36 0x1ac1184d01879e) (w 0x732681c5cf0b9a 0x2cfc2d44d058d8a 0x341e224873a967f 0x342633782f70629)))) (q (q (q (w 0xb2c3208cf70625 0x173c20e85f099ef 0x221c2cd88929a17 0x22142cd888e9a1b) (w 0x344600a8be29a1f 0xa8c0dd8c3b0022 0x5437f4d13853e 0xa8c14f8c3b0022)) (q (w 0x4400a870c9a2b 0x165a68bc87f0016 0x18a44304c5198a2 0x149c66a4d1990ba) (w 0x347629384ea9a37 0xd6268fc42900f5 0x27dc1ac4d2181a2 0x348e0da895d13ef))) (q (q (w 0x1a3247ec33711f9 0x9341ab4d258a12 0x34a61be81a69a4f 0x1de63bc81fb157d) (w 0x21fc43d86291105 0x23ec3148c389a57 0x2c00880150e1a 0x540d24d2d9a56)) (q (w 0x34be2b5800b0022 0x67a698c2c70f75 0x120432a4d33802a 0x34d6224874a8903) (w 0x34de4ae82670725 0x1b9269cc23d16f1 0x10642024d3b8d76 0x34f631487fe880b))))) (q (q (q (q (w 0x1fc269fc2a30725 0xed43e34ca7994e 0x1a923e3c3ad0752 0x1a926a0c137026a) (w 0x5342754d4381e6 0x351e04b827e9a8b 0x2dbe2e88b6f0ba5 0xaac6984d4987f2)) (q (w 0xdc18a4d4b8552 0xc526a6c2d3157e 0xdc0ec8d4f9a62 0x354e4df86f29aa3) (w 0x31746258b7d0ca5 0x3556085812c96fb 0x19ca67ac03319e9 0x19526abc3f107de))) (q (q (w 0x9fa32ac2d3058e 0x270c13c4d5983be 0xb4451f835e9387 0x356e2fa85d4947f) (w 0x312e5be824f1895 0x3576685824f0b9d 0x33ea6afc6b71a09 0x2a7c3094d618402)) (q (w 0x35961fc84ee9ac7 0x337a6b3c1e10625 0x76c6984cdf88ba 0x31426b4c315062e) (w 0x2e443394d6b83b6 0x35b61e785829723 0x2c0c5d284ab0cc5 0x35c60c683989adf)))) (q (q (q (w 0x35ce19480f90615 0x1d526bac2bb0611 0x2c3b48011002a 0x2c38e47558ed2) (w 0x35de43b80150022 0x2f226bcc1d3062d 0x2c0d04d7b843a 0xb241894d7d802a)) (q (w 0xc5c08581909aff 0x360e31e866e9b03 0x361608280f50ec5 0x361e3f482110ff5) (w 0x4400a800b0f61 0xcc11a827a9b13 0x3dc4044d8b800e 0x3dc3f84d8d8eb6))) (q (q (w 0x626c7cd850eb2 0x21946c44d918022 0x5400586fe9b13 0x22f26c9c8730022) (w 0x5461c4d958422 0x175c1fc85be9873 0x366604988ce9b2f 0xf3c6cdc0930871)) (q (w 0x367e082830a9b3b 0x98c12f805117b5 0x368e09c8a1c9b43 0x31926d2c2cf1649) (w 0x24c1314c65844a 0x36a6190838a9b4f 0x2fc6d5c2b90619 0xd3402a82189b5b)))))) (q (q (q (q (q (w 0xbbc0d34daf8696 0x67a6d8c56903e2 0xc5401b8c8f1a42 0x301a6d9c2f70626) (w 0xaec6184db581da 0x36e604486a29b6f 0x2fea6ddc10510a5 0x1a2a2bbc6650aee)) (q (w 0x36f643087850a2a 0x19b26dfc1390699 0x32626e0c5710ada 0xa9c1cb4dc38bb2) (w 0x29426e3c18f1b8b 0x37261d683ab076e 0x5d26e5c48509a5 0x7846484dcd9b1e))) (q (q (w 0x37460ea827c9b9f 0x1bd26e9c08302ed 0xdcc55b4dd589e6 0x18142258ce0956f) (w 0x2cec2984ce18c12 0x12dc379844b1baf 0x12dc37a4dd98962 0x26fc3924ddb8962)) (q (w 0x12c417986391bbb 0x18e61c586690cca 0x180c29985db1bb5 0x377e0d384451bb7) (w 0x1eb2550caa10a61 0x26ba6f0c2a1054a 0xbbc5854de3888a 0x1a041c584f709e6)))) (q (q (q (w 0x1bca6f2c5d91356 0x18da6f3c4f709e6 0x286a6eec2ef1bba 0x13dc6ea4de9896e) (w 0x37ae3058cc49bab 0x35826f6c3e10cc5 0x7426b0c8f103c2 0x37be12f82610046)) (q (w 0x73a6f8c2cd06b1 0x8fc44c4df3804e 0x37d630486050896 0x2eda6fbc44511ad) (w 0xe34463836306c2 0x333467d4bb7851e 0xc743534df98b1e 0x100c47a4dfb864e))) (q (q (w 0x37fe0e987ac9bfb 0x3142700c07d19f9 0xd5a701c5970072 0x51447a4e058452) (w 0x382603781669c0f 0xf12705c5d71421 0x1afc6f74e0d87da 0x11ec4584e0f8d3e)) (q (w 0x12c435f852f1bde 0x2edc1b186f30d3e 0xccc196838d0422 0x34645e74def918e) (w 0x11a44cd4bcf90ba 0x384622288529337 0x384e303867d0a61 0x166c5218ce50afd))))) (q (q (q (q (w 0x1a7c35f81ce99cb 0x385e116827a9c2b 0xfb42cb8c0307a9 0x255e04a89569c33) (w 0x386e25884b71605 0x1e124cac99508c5 0x197c2974e1d89f6 0x37a43538de70cbf)) (q (w 0xe2a70fcb370716 0x50434b4e218cbe 0x3896488838a9c47 0x36dc42e4e27903e) (w 0x38a626586709b6f 0x2444715cb5b0ce1 0x3892716c81f11ce 0x327a712c81f06ce))) (q (q (w 0x17d42ac8c9f83ae 0x504047896e9c5f 0x1a041a78179048a 0x30c44e382b90602) (w 0xd9c3d588551062 0x7b410388e70636 0x189c71286410f5a 0x88440f87f11c5a)) (q (w 0x207c3f88db710b6 0x17d45464db7840e 0x36dc429885b1c5b 0x38c671787ac9b6f) (w 0x217415d82071861 0x38d609c87849c67 0x81c71bc5d90b79 0x20246db86210a9e)))) (q (q (q (w 0x38ee1b38ae89c73 0x189c4048db7103e 0x207c3f88e331c72 0x28b44294db79012) (w 0x38e624e84cb1c67 0x1b2c2bf82ff1b5d 0x178c2e786b90a9e 0xc7c1b386810bae)) (q (w 0x19cc31385990636 0xc843b18e390ce2 0x1eac42a885911ce 0x38f642d85f504a6) (w 0x15642eb86990079 0x389471e8699926a 0x216c40f83670fe2 0x38f6473881e9c4b))) (q (q (w 0x8ec35c86cb1b5d 0x1eac42a8c31138e 0xc7c18d8e3f86ce 0x217415d881f1c7a) (w 0x38961298e250fe2 0x152c2a385191909 0x39065648a011c7b 0x14ca721c62715d1)) (q (w 0x1114340859917f2 0x214c1b385d90eae 0x132c721867097f3 0x2444190876317f2) (w 0x207c1b387f111ce 0x1bf42314e259c4a 0x184c30b86bb0c5e 0x30c41a6820d027e)))))))) (q (q (q (q (q (q (q (w 0x36dc7124e4586ce 0xc040ba4db79012 0xa6c0874e25869a 0x392627d8ba29c8f) (w 0x6f41864e4b8f0a 0x31b4721885a9c9b 0x1cfa721c8330bea 0x1f45d049939326)) (q (w 0xe5a5d0c177069e 0x1f413e4e4f82fe 0x142c0c388ec9ca3 0x215c09981390f0a) (w 0x390c34a4e539066 0x39566c781789c87 0xa9c39f808513fe 0x3966598873e9caf))) (q (q (w 0x363c0bc8e5b810a 0x4e43c28e571c9e 0x1cfa72ecdb71012 0x39745d082a7140a) (w 0x20246db8e430d26 0x397e6ea81a69c87 0x17643ab8a0f0b3e 0x395c72d81769cc3)) (q (w 0xdbc3c28db71cba 0x862721ce431012 0xf942f186f30d9e 0x181c1a5847509ee) (w 0x14cc29889af0c12 0x214c1a684530282 0xd3272dc8551062 0x1cfc72d8e5d9ca6)))) (q (q (q (w 0xaec1298281054e 0x396e404885d0fe2 0xc3403e81bd04ed 0x81c3b18d8f11c6) (w 0x4e43c2834b13fe 0x1fc442e82bb069a 0x384a72dc8091cb6 0x5d2709c85308a6)) (q (w 0xa9c39f8e131ca6 0x27fc6c783930502 0x202472d836f0f0a 0x396e0c383949c27) (w 0x36de6db8e431c25 0x1bca709ce4910a5 0x36a43b14e43974e 0x336a731c7f11c93))) (q (q (w 0x215c4f58e658266 0x40434b49eb9066 0x5f45ee873e9ccf 0xd9c7314e699012) (w 0x39b66df87849cd7 0x36dc1588e6b1cd2 0x39a6404881f06ce 0xc7c18d8bf91c7d)) (q (w 0x94c3f8838b1222 0xac4294881f06ce 0x39b25fcc8091b6e 0xac45fc885313d6) (w 0x202440f83671b6e 0xdbc6df49eb9cd2 0x6f472b827697f3 0x1f41a5830d040e))))) (q (q (q (q (w 0x27fc6c787f102f2 0xac44f58bf90f0a 0x2cc271fc8091b6e 0x4fc4b74b31854e) (w 0x5d4192804f0102 0xdb41b4830902f2 0x1fc4598873f1c7e 0x1e144ff8d8f0ec6)) (q (w 0x20246db82b117f2 0x27ac41888550f56 0x1a2c2138b56864b 0x244431e86710de2) (w 0x215c14089eb871e 0x207c19288611066 0x25c631389709b6f 0x5f439f829b13d5))) (q (q (w 0x218440f883310ae 0x24441c749eb864a 0x17dc4da88589c7f 0x5b40668aef1caf) (w 0x336419824d04a2 0x21640eb855907d9 0x215c2f383c5136a 0x242c0974e699066)) (q (w 0x133c6c581fd02da 0x39a42f78ceb0852 0x217c06687ad0c86 0x191434686270c7a) (w 0x133e19288610d16 0x108c333849d0a99 0x190c2678e690bde 0x18f442f80cd0f5a)))) (q (q (q (w 0x1a2c322868d0c4e 0x244472b832510c2 0x1a2c313863d10be 0x354a066c32510c2) (w 0x145406644cf8896 0xc9443089eb1b6e 0x27ae042873e819b 0x2e826a9c5e90f59)) (q (w 0x24444da4e578272 0x24cc42c862710be 0x395c39485f718da 0x3343c283651b6e) (w 0xc9443088091066 0xd0c18440cd903e 0x398c6dbc17518db 0x1d8c6c787f10642))) (q (q (w 0x202440f80cd1caf 0x398e2118a00819b 0x18ea538ca711b05 0x1afc34f4e6988e6) (w 0x1cfc24e89d88d7f 0x80415286731cd7 0x114c6674e6f90a6 0x93c3d682a50e7e)) (q (w 0x36f4325868d0bae 0x2184429898b10be 0x207c14081550fe2 0x217c2658b069ce3) (w 0x1fc473881811316 0x1eb2738c281103e 0x7bc70a4e738c96 0xaec46d8d75004e)))))) (q (q (q (q (q (w 0xc3270ac36106c6 0x216434b81cb0202 0x81c11d8bc70d3e 0xc6c09f81410696) (w 0x20c41c6838b069a 0x217415d87ab10aa 0x4047264e7583da 0x1eb45ff84e91922)) (q (w 0x192c346823b08ba 0x5041a586130c2a 0xc7c18d8133027e 0xe2c1a68e751222) (w 0x217415d881f071a 0x39c434586270fe2 0x3936404832510c2 0xd3452ec13314b9))) (q (q (w 0x262c2bb8e149ceb 0x1eac42a885f1222 0x217415d8613103e 0x17dc42c4e158fe2) (w 0x2bba73bc5510d2a 0x139427485c9028e 0x20cc73b885b0bea 0x16642e185329cf3)) (q (w 0x175c50b84451cf7 0x39fe29388529cfb 0x117470a8e791cfa 0x1a3412986130c2a) (w 0x217415d868b0c4e 0x202419288610fe2 0x3341928e711c9a 0x39c6126868c9c2b)))) (q (q (q (w 0x1fc442e82bb1b7d 0x38543c2881f06ca 0x389a70ac809019a 0xc944308e4d15a6) (w 0x202470a82b11cda 0x1a440be8cca9c4f 0x6d417b816b02de 0xb6c00780d7019e)) (q (w 0x94466542db85c2 0x33c0b5816f02fa 0x32bc5eb800f01ae 0xb6c345868d0c32) (w 0x389c1b2878505b7 0xc9443088091c2a 0x33442e42e1903e 0x1fc440482b10576))) (q (q (w 0xb8472b881e819b 0x149c27442e19012 0x385628a8e6c9997 0x38541b285150f09) (w 0x202406682e1103e 0xd3a066c32510c2 0x1532170c27b040e 0x38562658649190a)) (q (w 0x3212243c48702e1 0x389e2a385490986 0x1cfc4ff8cb513b1 0x2a5a726c853054e) (w 0x1a2c322864f15b2 0x1cfc14f82a30f5a 0x214c2298963054e 0x3732327c2a70e7e))))) (q (q (q (q (w 0x1d8a56cc395031a 0x37361948395031a 0x396c3c2813915b1 0x2184404864f15b3) (w 0x332327c0cd064a 0x193e3278e578726 0x1cfc7268aff0f09 0x193c72b8527054e)) (q (w 0x214a327c809019a 0xa9c39f84f11746 0xa7c5b387ac9c9b 0x218432783930546) (w 0xe4a327c0cd064a 0x393632780cd1c9a 0x1e1449c8da30ec5 0x1fc44048e4d0a3e))) (q (q (w 0x193c066832510c2 0xc960808178819b 0x4fc0a08697011a 0xe2c1c68e251756) (w 0x193c18d838a8c9f 0x393614789c68c9f 0x20243eb8861103e 0x36b41a64e57819a)) (q (w 0x155c0e14dad8572 0x1a5c351869f0e1e 0x154c31886129cdb 0x1a943518711034e) (w 0x35d40e281bf017e 0xd3a73cc2bb17f6 0x5fc3c28e7d8272 0x3a0e18181789d03)))) (q (q (q (w 0x2592742c32712dd 0x39b2740c2611d02 0xacc1a3817b0202 0x40418e8e849cdb) (w 0x36b4736830d060e 0x39b6104820f038e 0x2f940bb801b174d 0x1a141ec83c71bce)) (q (w 0xfe42eb84350872 0x17cc2ac8479126a 0x3a041038e6d10b2 0x20c404988e30ec6) (w 0x1f5c3f887ab10aa 0x182c430885310be 0xa047274e6d8b6a 0x3343eb82611d03))) (q (q (w 0x6fc1834e859cae 0x1a5c34f8e87864e 0xd040bd80fb0202 0x1d8c742820f068a) (w 0xda43c2809311c6 0x20c4736836f06da 0x1f5c3f887ab10aa 0x218442f8e57019a)) (q (w 0x20c72c4e6d9012 0x71c12f82650502 0x91464c4e5990b2 0x1a5c388869f0aaa) (w 0x9940e281bf174e 0x39642b98093119e 0x4fc09c81410f0a 0x1eac42a8831069e))))))) (q (q (q (q (q (q (w 0x216c1088c130c16 0x259412f4e5990c2 0xae41a849658422 0x393c3b14e85827e) (w 0x1e1446788e30502 0x6fc4b24e4f86de 0x1a5c39f869f0306 0x393c044808d0106)) (q (w 0xdbc1b687851d0a 0x216c1088c131cb2 0x1eac42a88311cda 0x395c06687d70fe2) (w 0xc324b2c80910c2 0x2ffa727c26502e6 0xdb472781c5037e 0x3a141a8834b0282))) (q (q (w 0x1a4c2e74e599826 0x1a0427885d71cea 0x4045ff4e6d934a 0x15dc186832701f6) (w 0x2fea2bbc2bb038e 0x1c446fd86a7037e 0x39b41b485770aa6 0x153c3d588550b6a)) (q (w 0x3964104820f040e 0x84442d45778576 0x2f3c15d8e590aee 0x217c4b2885d1a32) (w 0x202406687d70fe2 0xa1c34f457790c2 0x9940e281bf0d2e 0x20c40a0809304c2)))) (q (q (q (w 0x5ea4b2c7ab10aa 0xd440498265060a 0x3a1406687d712ca 0x202443087f11826) (w 0x2f3e09f8e2292cb 0x5da711c5d90c09 0x17f42bf4e59868e 0x1c3c17785570d02)) (q (w 0x7cc34b86a30d3e 0x396418683070202 0x1eac42a883104c6 0x36b4104820f0422) (w 0x1a6442c8093038e 0x216c103860b0fe2 0xd1450446998422 0x259443086991cb3))) (q (q (w 0x1a6606687d71012 0x6fc4b2cbcf0d3d 0x304c727836d038a 0x98a736c3510696) (w 0x267409c87851d02 0x1c446d88b169ceb 0x71473c8ba70d46 0x238c3b18e75038e)) (q (w 0x83c4ce813f0126 0xaec73682110412 0x396441888550f56 0x1a6442e82bb1cda) (w 0x1eac42a88310aee 0x218406687d70fe2 0x28222bbce571012 0x3ec73346999ca6))))) (q (q (q (q (w 0x15dc34c87d6962f 0x15de40480cd1cae 0x272234cc5071371 0x82410781c5037e) (w 0x39660c783969caf 0x70a733c2110695 0xae44e486a519de 0x152c28e89b899df)) (q (w 0x20c4327451d8a92 0x1fc440f87ab10aa 0x216c1588e668c9f 0x39e660b89331ceb) (w 0x19bc2cc857f0a9e 0x3a063f881c70c7a 0x3343eb864f1011 0x3a16147825e8c9f))) (q (q (w 0x39e42ac885b0422 0x39a430b4e7990b2 0x1c942a98e698c26 0x1a7c35386bd1d13) (w 0x3a3618f831b1d17 0x2722747c559182d 0x841448e918112 0xc2c1a0826504be)) (q (w 0xd8c0e38e9391b6 0x21544188e929d2b 0x163a749c3630f56 0x17cc2ac862112e2) (w 0x14c14788ce92e3 0x27244b8885b0b82 0x215441882b10682 0x32d274bc7ab06c6)))) (q (q (q (w 0x1664290866905b6 0x15644b8858f07da 0x1e1441988570be6 0x207c404864f06ca) (w 0xb6e2bb891110be 0x17041a880570f2d 0xc2416d885b0422 0x1a7c35e85551d2e)) (q (w 0x6f40e281bf034e 0xd841b1860b1d26 0x217c4888e9510b2 0x3343eb881f0c9e) (w 0x21543d588090fe2 0x30c23142db9062 0x184c30b862b0f2f 0x2f3c1a84e938dde))) (q (q (w 0x1af474985530422 0x3a1c0e281a70d3e 0x217415d830917f6 0x21544188e9505b6) (w 0x3343eb87f10f56 0x2024327836106c6 0xb6e488885f103e 0x36f274ac51515a5)) (q (w 0x30c74bc6150c4e 0x98c10780210d46 0xc7c1c381a704be 0x217415d8bfb061a) (w 0x215441881c71d2a 0xd841b186750f56 0x3a3274cc3650f0a 0xd8c183838717ce)))))) (q (q (q (q (q (w 0x14544cf4be78576 0x3a6e02b85bf1d1b 0x3a6c35180c71d2d 0x39a42a9821106a2) (w 0x1a7c35386bd0e4a 0x2f9c0e281bf034e 0x3a6474a885d0576 0x19d43d588551062)) (q (w 0xd943c2836106c6 0x207c32782db0cb2 0x3343eb87f11012 0x2b8412f42db8aee) (w 0x25325f3c1c70c9f 0x166c2bf4e978052 0x37ec38885578aae 0x8246778e970616))) (q (q (w 0x21544188be7041e 0x193a5f3c1c70f56 0x3a5c4b74cef8422 0xc341078209063a) (w 0x20c41a58e87060e 0x3a5e0e387ab10aa 0x33bc74b82bb17cd 0x37f25f3c1c71b5a)) (q (w 0x1eb41f681dd08d2 0x11e420e85e9078a 0x2abc3278207126a 0x215c1588b250c4a) (w 0x216c2ac85f31066 0x7765f3885919de 0xc340b98ae104c5 0x7760ee834d155f)))) (q (q (q (w 0x1c3c2aa85dd1931 0x38d474d86a31392 0x395c4b8834f10b6 0x20c415882b905fe) (w 0x216430587ab10aa 0x33be0df81c5037a 0x7262c785d70391 0x37f62f98559126a)) (q (w 0xd2c42d820704aa 0x7740de8cef1cce 0x2aba0eecbe710b2 0x18b43094e978576) (w 0x3a6638781a70aa6 0x71474c813f0d45 0x3a1c10782091d2e 0xaec4ce8e670696))) (q (q (w 0x20c45f381dd10ba 0x1fc440487ab10aa 0xb6c2bb80cd0fae 0x844e441dd90be) (w 0x3a4404887d69d2f 0x20c4132825f050e 0x1fc440487ab10aa 0x1f5a74ec0cd0fae)) (q (w 0x2abc4ce4e9f8126 0x71c740885d0576 0x175c3784aaf8fe2 0x1a2a740c54f1932) (w 0x3a3c73a4ea18a1a 0x3343eb88090aee 0x39d474089329ceb 0x2abc42c8e8f10b6))))) (q (q (q (q (w 0x3343eb857705b6 0x265273ac1dd1012 0x184c30b82ef08e6 0xa2c67e85d50a9e) (w 0x36b4186817304c6 0xd343d5885517f6 0x8241038e6710b6 0x37d24cac2bb0696)) (q (w 0x31c351871b13a2 0x153c30986170c4e 0x1c6e33a87ab1062 0x95438d81c90b9d) (w 0x83c4ca81bd038a 0x216c1a585f3040e 0x217415d8e67069a 0x202455788591cea))) (q (q (w 0x77406687d70fe2 0x72642982db0aee 0x97a0eec08d1b71 0x193a38dc2410412) (w 0x26560e3864f8682 0x155e30585b50aad 0x27461a8817304c9 0x1c442ab885b0422)) (q (w 0x2654183830d1bf6 0x1eac42a885f0e36 0x16646c14557838e 0x265660b854f0afe) (w 0x6d4557c0db05b1 0x33f62f789330c3e 0x2b4c21389950ab6 0x20242ab863d0de2)))) (q (q (q (w 0x15cc0e482db0aee 0x3343eb87f1038e 0x27441078b168aaf 0xc34743831d0d3e) (w 0x217c38d8bfb132b 0xaec3d588551062 0x1b84078833c9b5b 0x2e542cf86bb1b42)) (q (w 0xbac0e382630042 0x1c6c5fd830d15c2 0x217415d8dad0cb2 0x215441881c70aae) (w 0x1f5c3f888090f56 0xb6c1c28853019a 0x7dc74e40f18392 0x156431086270cca))) (q (q (w 0x3343eb825f0562 0x15540ee870e8aaf 0xb6c32781c89b5b 0x193e40480cd0fae) (w 0x1c6c3278995060d 0x1fc43d588551062 0x217c0e480cd0fae 0x14c562464f9012)) (q (w 0x91c46785bf1932 0x189c52649958482 0x14c34488cf149b 0x155464c85c10bae) (w 0x26544e4869f0d7a 0xd0417f897110b6 0x20c415882b30572 0x6f442c87ab10aa)))))))))) (w 0x265630581bf038a 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(15,79792682979110599140712462),(29,71939646596776408078729384),(30,9187577560622870315190),(45,76472675432724834878128272),(47,111611974123661),(52,914332989407846546),(54,61057026490673648194666635),(82,1139540463399272642),(101,65289816489413132611166344),(102,102266796630102),(106,14161469587),(108,122060556288147),(110,63475173277808086433841299),(111,6678284355217773535258),(120,1008908583327031382),(135,6979715089),(169,14026547292),(174,1115162498626862568999740453831568170053509146),(202,80273610948643),(207,873790146729820294),(208,873792345753075846),(209,873796743799586950),(210,124804368777350),(211,14905419600110310195234),(212,873791246241448070),(213,873793445264703622),(214,873797843311214726),(221,107214464712872),(224,2089335797133173826439968242941962),(225,544992186337779753),(228,1008908583326892092),(230,10846928735012546469894),(231,10847144907794660253702),(232,10847144912192706764806),(238,14942159963120948363279),(243,819750800968704134),(244,1035923583082487942),(245,1035927981128999046),(257,999910178286215256),(261,2170465435547780508135207559380998),(267,10994520702001000833034),(268,10994736874783114616842),(269,10994736881380184383498),(275,5838921775),(280,837765199746654346),(281,1053937981860438154),(282,1053944578930204810),(283,1053944579064422538),(289,94011465785358),(352,11289668611578937106450),(353,11289920813158069854226),(354,11289920815357093109778),(364,837769598330101906),(365,1008911882130997334),(366,1089971177462849682),(367,1089973376486105234),(368,71937580309192385799610394),(374,9150404751430072582169),(381,616555801939071663091001532552),(402,3691102215),(461,106114214846624),(472,14499591248083033849922),(489,11677655095),(490,13423403142),(491,1425454),(499,8634089657372602106050),(500,128108541313201),(502,1071983720075436198),(511,1486246156249423882),(514,128656887865482),(521,1058448728716075162),(525,122059885224090),(526,1071985919098724522),(527,128108541313191),(528,1026942225639678146),(530,435806883542358030672054009992),(556,130307766091985),(561,1522263958689046546),(562,1522279351851835410),(565,133055135768722),(572,8966189605742276329642),(574,123157516845110),(576,1135041812513841332),(579,8117544790660069171340),(605,123155503849561),(615,16617317549041412627748213487919570978),(646,1139536064882999490),(654,616563056637872157411526312093),(656,9335079443521531822237),(674,122105197422654854925713442),(681,194620672491619),(682,194621209362531),(683,330793511405225555538905989021974820896806),(685,15705358563),(686,16242229475),(687,16242262243),(699,138550948839510),(724,13282196222757367775272),(728,128108541313192),(729,136355079848104),(737,16712007769),(754,71939757254709658328088714),(757,1425434),(759,130307833036972),(760,138554371571884),(794,563016481123033141),(795,13724918087124272185396),(796,20605488388510002600292689730945294370),(797,13724936103172250435636),(806,75264672202539662455619765),(807,9150593969143264493606),(808,13761721467540317995042),(809,1117027414004367540),(810,9298262511619103187123),(811,1135043461982617780),(814,7121163854919699726416),(815,4612231007314788188217),(827,1121515061384069190),(831,20771540461079818354592964227447070754),(843,14351864145614343323654),(844,9187505493132288139458),(845,14499438098204019736582),(846,14647012050793696149510),(847,14315123789751604543522),(848,2312442300355490579888528234397714),(849,14942159955973048975366),(850,15089733908562725388294),(851,15089887040847405711394),(853,3318025),(854,3350793),(857,3318043),(858,3350811),(859,14499591230488700059682),(860,14647165183078376472610),(861,14794739135668052885538),(862,3187043),(863,10884029392041627942946),(864,1004405532986228875),(865,3186987),(868,53199119357155448965939336),(871,3350827),(874,282280554095039643588122443794),(876,11326598117525976858630),(877,3350835),(879,2028399433919380983149711151349784),(881,3350841),(883,3350845),(884,80273610948709),(885,139104932790485),(886,3285347),(887,3318099),(888,139104933011692),(889,15052993570294320398402),(890,14942313105852063088706),(893,3187027),(895,1035908187906162790),(898,307039356319737415769300418588),(900,1089951383434608754),(901,702641815480746012),(902,1116972981198831736),(908,1058448728514674830),(909,274752016017104934),(910,1053922586415644778),(913,20605488388510002600252167781001789506),(915,125903880405126),(916,16040878255),(917,136355885244595),(921,130307833077937),(922,76473229087284363116740802),(938,810742502202212376),(939,68726658236513),(955,122408203798455938494070850),(956,8966153550553756868782),(971,1522263958689046551),(972,1139547611231781084),(974,819735405792378934),(976,837749804301860922),(978,864771402066083904),(980,112434676557185976996888658),(982,98967590600790),(984,1008886590141939808),(986,4464634540573453688881),(987,4612231017761222754369),(989,1026919683100868776),(991,35738087784477),(993,824256600223375531),(995,1135037963753251003),(997,1135006073687965820),(998,869282697402212432),(999,102266258800666),(1002,1139534415682797776),(1004,76473745672681269380055234),(1005,1121530462131069129),(1007,15089828501748160110606),(1008,9335169523761758757043),(1054,2454431560583041301546289728946210),(1100,13429788191944845393964),(1101,105564794388529),(1102,6510166086),(1103,6980165699),(1104,6980165667),(1105,136904701575369),(1106,129205167038618),(1107,26391433527313),(1108,1117019166458323040),(1109,12550815771),(1110,4362534929),(1111,1094503917638443206),(1112,66528238952536),(1113,1035907085978312785),(1114,1094503914618134703),(1115,74962182506742967994745030),(1116,1026940026280878283),(1117,2515288693821595256373964144181282),(1118,463901001410535466),(1119,12550619179),(1120,102807558807566),(1121,100617059246215),(1122,133603213631658),(1123,4362534959),(1124,12282380311),(1125,6752310054181652938822),(1126,130857723322563),(1127,481917598943272974),(1128,66526963753040),(1129,1117015865373098042),(1130,544984488548442160),(1131,544988886595018800),(1132,8965991420966902775942),(1133,544971292731129894),(1134,562985691509096496),(1135,66527366414392),(1136,1062978716488294539),(1137,3691192334),(1138,139104597393579),(1139,68723839295544),(1140,725165861937872960),(1141,995401079087431744),(1142,8412728728487013384346),(1143,247617025508219547944967749660),(1144,8781695141208057634991),(1145,1139547611231568050),(1146,80273610948694),(1147,2176963522319282823190),(1148,86322065752122),(1149,1134987379708313724),(1150,164713282643592123120496281013406914592793),(1151,9335079445721964413122),(1152,1135037412252590240),(1153,2072805),(1154,107214867234971),(1155,14899970243),(1156,16980418780),(1157,100065961238662),(1158,8781442908839042203787),(1159,106114617548960),(1160,1116998272918667321),(1161,1040432131183337622),(1162,30790016974873),(1163,1117015865104736310),(1164,1121529912374952103),(1165,9150593972441799458873),(1166,614054529363309102598229131288),(1167,9298028306845622304814),(1168,14315123807345938333762),(1169,139104933011672),(1170,106115422896301),(1171,16309330098),(1172,102816283844747),(1173,12550815883),(1174,67706745750898610778406958),(1175,8781708627814328426662),(1176,1062978718233223343),(1177,1139547611231699122),(1178,1094504467595583658),(1179,1139547611231748312),(1180,15101075609),(1181,1044962120432017583),(1182,1040432130981970062),(1183,1134992872366907451),(1184,68723839205405),(1185,8486340029205837258813),(1186,8929061886975671803965),(1187,8781492448434473517195),(1188,14161502355),(1189,130857387450534),(1190,66527366266918),(1191,783706608773414958),(1192,8634085096041432768608),(1193,116560246309013),(1194,16309330130),(1195,8781492448984833335435),(1196,8781519474430888452238),(1197,1035930179346415643),(1198,102816619602090),(1199,2040037),(1200,102816619372691),(1201,14831853648),(1202,2028404386283927211470834052063238),(1203,481918149437284378),(1204,35737886384145),(1205,6494024117452704669832),(1206,2028448957264014187361744988487686),(1207,2028404384168011861222355525255174),(1208,73450914551732747451179064),(1209,8389460045),(1210,481917598876090382),(1211,9150639008432972570679),(1212,100616455241779),(1213,563016481592983602),(1214,71939720181062681064751242),(1215,1116976274834137143),(1216,9150422825756194070571),(1217,463901001343385614),(1218,463924642386993199),(1219,1071985919098314891),(1220,1071985919098216587),(1221,66524816007216),(1222,1071952929722843179),(1223,16980344949),(1224,57181114597393),(1225,5313207285414621790256),(1226,344406133078785819648596784968240101449767),(1227,139102986346675),(1228,16979501149),(1229,1094496770007195795),(1230,517946946456313882),(1231,16980344941),(1232,14899765402),(1233,5369315345),(1234,563016481593065532),(1235,139104932823253),(1236,106113610383440),(1237,68726658138172),(1238,9150449786876590481433),(1239,68726658039856),(1240,1026944424931295426),(1241,7084252354570109820987),(1242,66528238952504),(1243,9039931536143424225474),(1244,9187505493132019597506),(1245,7084387452663326171179),(1246,8634112159971199967296),(1247,15089887047994768236578),(1248,16711876713),(1249,75264413894063490061377702),(1250,1058442130840731787),(1251,68723839295536),(1252,16616688732438838669006218255830958086),(1253,8597209675625951494338),(1254,1094477526070509718),(1255,1013431976446238880),(1256,2176941006520437751831),(1257,1094477526070542490),(1258,1013431976714641568),(1259,1425563),(1260,6510280721),(1261,133603213631642),(1262,1094498969164882074),(1263,16980541665),(1264,819750799357165583),(1265,1269782),(1266,5838684185),(1267,1094498968359362743),(1268,100617461874835),(1269,9664380943),(1270,14564253847),(1271,563016481593032760),(1272,1099011915513651410),(1273,1053964373361049804),(1274,68723839270941),(1275,8633918497494601662635),(1276,1013431976446304413),(1277,34760565358550211042435099),(1278,68726658187338),(1279,12953297049),(1280,8412728726838417309849),(1281,134702725243050),(1282,213009),(1283,3959660566),(1284,385050),(1285,1139541563380875469),(1286,1099011914909311159),(1287,59380540907593),(1288,7248551984),(1289,794716),(1290,1171478),(1291,7248609377),(1292,1071985919098437771),(1293,6510280777),(1294,3691200537),(1295,180241),(1296,14563418204),(1297,48384350666807),(1298,100616656593031),(1299,5838921754),(1300,10402586679),(1301,106114214789265),(1302,794712),(1303,56630755123222),(1304,14831853656),(1305,68727262240860),(1306,14832836705),(1307,68725986951197),(1308,16710967385),(1309,68725987016733),(1310,123314123386402266510065730),(1311,102816619511955),(1312,134698295418968),(1313,66527366496326),(1314,1810529),(1315,1013431976244936864),(1316,1121515062860415036),(1317,56630755123255),(1318,1103448436474576945),(1319,12550619187),(1320,9298276039463033012434),(1321,8302034751047790174353),(1322,15905652833),(1323,5838921742),(1324,76473561164708137047490754),(1325,1035928531555958952),(1326,8191345224424454766619),(1327,56630755123282),(1328,1269774),(1329,136905506881717),(1330,1067476821644869837),(1331,122060555894859),(1332,136904701575337),(1333,14026637416),(1334,1237006),(1335,1026942224498704541),(1336,1139547611230732385),(1337,8781690634857771532385),(1338,9187550532427431993513),(1339,1121529913046130869),(1340,15772475614),(1341,8781695141208057774274),(1342,47832514355250),(1343,133056679387341),(1344,76473745663678469782438082),(1345,6510313560),(1346,106114214731921),(1347,76171514204267914326343847),(1348,134698563764284),(1349,66527366496343),(1350,1949921),(1351,13623894033),(1352,68726658236496),(1353,573457),(1354,73148203350883731512639627),(1355,1089993170380030154),(1356,56631359103050),(1357,35737819283481),(1358,8929291606847666159821),(1359,16712007797),(1360,563003285909766193),(1361,12282380423),(1362,56630687957009),(1363,9003105606930432450630),(1364,5838675985),(1365,2150183021712667094620374800023562),(1366,20106601897586841678289148997976522786),(1367,950361788171845811),(1368,66526292623385),(1369,139103859081313),(1370,15089828501748159987722),(1371,123617277192009961460531234),(1372,2028456387322249135360833805762570),(1373,76473524235186793153626306),(1374,7248150545),(1375,133603213631654),(1376,8634076146573316931722),(1377,127005875183751),(1379,8302034753246813462673),(1380,1013431975707648145),(1381,990879889488969755),(1382,12507189738243388162054),(1383,15637946476),(1384,100617260769449),(1385,139104933011676),(1386,544999332492271641),(1387,8929278096048784048332),(1388,1013416031244959803),(1389,145657470096019569166547312004427082432546),(1390,16980385909),(1391,5838921745),(1392,1581105),(1393,262473514573404318147650568258),(1394,12953297041),(1395,122060555894867),(1396,68727262240828),(1397,15906250832),(1398,6510166030),(1399,71938244396500788295458962),(1400,12281339927),(1401,139102986543277),(1402,116004383023126),(1403,1269777),(1404,16712106073),(1405,1013431972687224913),(1406,136905573015644),(1407,3959660561),(1408,63227757641747),(1409,309517956149306867213540851746),(1410,56630687957006),(1411,123709823844512),(1412,12549775387),(1413,297140974714950986839901093940),(1414,16980475997),(1415,127005875314838),(1416,563016481593196636),(1417,66528238764073),(1418,134702725243034),(1419,14351864157160289263626),(1420,623996742166823858302160109778),(1421,1121529913046163637),(1422,1094504467595583690),(1423,11878801468),(1424,819754099772031030),(1425,1139531660124684344),(1426,1139544311555596466),(1427,6241755206),(1428,123615616849935886723506194),(1429,12470512452569527910470),(1430,2434178864865468816020628893401122),(1431,130307833028746),(1432,106114617417873),(1433,6044467583472009910183531433517066),(1434,12470521474612927840340),(1435,68727597441077),(1436,1237018),(1437,20605488368702659740253697723727413314),(1438,58830449516621),(1439,2434149150677748454006948261855266),(1440,563016481593188444),(1441,15089733908562725429254),(1442,8264979100321725612059),(1443,1058466872805515403),(1444,13623754766),(1445,133605830836371),(1446,12550815901),(1447,102815746990219),(1448,129205166907531),(1449,68725986951245),(1450,8781695141208057913538),(1451,9187505488733100589209),(1452,1135041812513849523),(1453,1777761),(1454,20771621605574722358532351492748804162),(1455,139103993299117),(1456,139104932921525),(1457,123615948967898105889701911),(1458,123314123368387317909225538),(1459,139104932823221),(1460,16980541549),(1461,8929066404873380454570),(1462,1089973926376145066),(1463,1090000867967975594),(1464,170161124192868125561281504387281610932290),(1465,1089993170380030027),(1466,284758249370278387237243076642),(1467,1121529911972421813),(1468,2028384577127457100133599765872650),(1469,1121529913046376658),(1470,9335169527061232910508),(1471,544988887131889720),(1472,66527366348848),(1473,8965991420965225054342),(1474,75264561522086766211317954),(1475,139104932790453),(1476,139104932954293),(1477,139104530170037),(1478,139104596926637),(1479,1135041812513890484),(1480,1135044011537268916),(1481,111607343226967),(1482,6980116528),(1483,136903693828144),(1484,74962366992199753001402566),(1485,614085966415816481548637372512),(1486,2150183023526277184971203076702218),(1487,102816082509963),(1488,8781442908831458222106),(1489,6510313489),(1490,309521583849251543470790049826),(1491,15089733922307694616582),(1492,68725651284021),(1493,117269494144196338226946082),(1494,8412728729037172129949),(1495,35738087759897),(1496,122105197422654854925770786),(1497,106114483224721),(1498,819734303528853558),(1499,123617129618057371649957922),(1500,12550750365),(1501,8781442908838572466311),(1502,129205167055002),(1503,1094503917571219669),(1504,8781695141208057569449),(1505,133603213615274),(1506,133603213394067),(1507,1040428282691272873),(1508,12550750355),(1509,25841341964302),(1510,91812442529806),(1511,14351864159359312551942),(1512,1103514961828012178),(1513,9298167878296594546762),(1514,873796744135131270),(1515,8966135548799832473746),(1516,563013732276863021),(1517,16616688737389691836617105506075492358),(1518,68723839295505),(1519,127005875363990),(1520,6567734513308464062525),(1521,71938244391981243870298246),(1522,71939609680754869359984774),(1523,477881428970616750385027014703),(1524,35738087718941),(1525,138554371711148),(1526,79171347464273),(1527,1121530463070519464),(1528,69518621698681120282239015),(1529,136903694057520),(1530,1876088),(1531,136905574121561),(1532,68723436568605),(1533,517946396499173414),(1534,35737819275289),(1535,29922832695026112912244742),(1536,26391433494545),(1537,1071983720074961031),(1538,563016481593163832),(1539,385046),(1540,14026637360),(1541,37783175100541702561488938),(1542,130307833036977),(1543,8486511180284925698087),(1544,91812442529834),(1545,562982392705753130),(1546,522480785875066930),(1547,1139547611231772898),(1548,139104597303507),(1549,3691372569),(1550,3154296849),(1551,1008889885857603631),(1552,463901001410535438),(1553,123154966773841),(1554,56630687907854),(1555,4362567727),(1556,68723839197213),(1557,1008906379337728054),(1558,48384350765111),(1559,1171482),(1560,562985691509047338),(1561,11031450212346624032774),(1562,163425616307353245215308726278),(1563,8929021365024385925136),(1564,8929251051358054056050),(1565,8412584591307564245127),(1566,837768498281513018),(1567,71939498793112749145948328),(1568,71938244446040934288015515),(1569,8781523980229606236330),(1570,8781523980229606236333),(1571,68726657777681),(1572,1139547061408850093),(1573,9335169527061232910513),(1574,864790096045736000),(1575,824256600088977543),(1576,1071983720075149446),(1577,8966189605742276296870),(1578,126456722677824),(1579,8966189605742343676070),(1580,1053964372689502346),(1581,9335151482422194176171),(1582,139104597393580),(1583,130307833036971),(1584,71937949244090909535092874),(1585,544992186270933074),(1586,9335124487216131694765),(1587,1139539913509036205),(1588,102816082665626),(1589,15772401839),(1590,2250768520160596942870),(1591,1013431976446263389),(1592,224308023312483),(1593,1058473471284658342),(1594,8929278042715825545322),(1595,9298248963432396005392),(1596,8486321992267675230262),(1597,102816216883354),(1598,7195099482442733838508),(1599,8781708649256550097071),(1600,8781690634856295686279),(1601,8781442908838773792903),(1602,8412728724089973784721),(1603,1071953480082710663),(1604,1004399485672153223),(1605,67404772604471676373352586),(1606,136905574105255),(1607,134702725243019),(1608,1067475718978773158),(1609,589330187723269991831885406374),(1610,66527702081584),(1611,14026547288),(1612,486447590205251631),(1613,999920077649698973),(1614,1094503917571219657),(1615,9187550532427431927977),(1616,75264229494205887253414082),(1617,517972787932479526),(1618,9150422813659485626426),(1619,1116992773347287094),(1620,9298276039463032750258),(1621,1117015863091470423),(1622,106114617516192),(1623,134704335896755),(1624,57181517570086),(1625,14295900304),(1626,136354475475033),(1627,134702456807590),(1628,70427603743407104456769676),(1629,6752296552731908432018),(1630,8634085116382599127127),(1631,8929233021562488823895),(1632,12953444525),(1633,1071953480082833547),(1634,1089973376687440038),(1635,9335151508264073207980),(1636,544967994196271126),(1637,123709823795354),(1638,1071984816164249742),(1639,59378997141521),(1640,127558382452825),(1641,7158178969947227742342),(1642,15503966383),(1643,139094462693424),(1644,3154329622),(1645,8412728714191080497306),(1646,7969808679346547925128),(1647,122056126210131),(1648,141574081956659439493087107318158106886178),(1649,517972787999858726),(1650,88860512317665723365572648),(1651,1134986279256858705),(1652,702640713217220636),(1653,71939831077705953421156518),(1654,1071953480081793039),(1655,344406133078785819648559891480092682346535),(1656,599232499111751435999570624679),(1657,1135033558256771143),(1658,12282093703),(1659,1121529910160433327),(1660,1121530459916198038),(1661,9150657044280012767398),(1662,42041886290877463906136281529709969590),(1663,1135043460975263849),(1664,66527366406182),(1665,71939794188743396533059756),(1666,14462490573459618586630),(1667,105562780606528),(1668,1121523862846480534),(1669,9298230999068712468650),(1670,1117025763930816617),(1671,1117021365884239977),(1672,39549157744366023161490262293113553030),(1673,71939498851661743459262606),(1674,69521647212432485109850214),(1675,1116991675178483832),(1676,1135040155125456982),(1677,15503990959),(1678,123709823729818),(1679,1067447680156934282),(1680,102816283811987),(1681,8633918500243850543278),(1682,16980476129),(1683,130304678707373),(1684,1000293334364073782189368819741),(1685,1135043461781430389),(1686,76171477310752275358351477),(1687,124806650757288),(1688,8412557571359201657000),(1689,564559297457987292910505246854),(1690,133050571571281),(1691,7121285486199667286183),(1692,2028392006581302911773276692037642),(1693,11695686131284848214050),(1694,9150404784419448447030),(1695,12953444521),(1696,15089733908563463725062),(1697,123615100178949695544115210),(1698,999920077112828061),(1699,8781438402490166026375),(1700,1090000867967713355),(1701,68915893003520062491336849),(1702,133603213631623),(1703,8412557571358731862166),(1704,8412557571358731853959),(1705,9335119983613417160790),(1706,7969817682696907849863),(1707,16711819465),(1708,8781474434036232470663),(1709,1058470170803429546),(1710,9298230999068712509610),(1711,2028374673607142817089751238328326),(1712,74962182506741865597247663),(1713,1121523858282397746),(1714,122059884806219),(1715,127005875388591),(1716,8523422685585472848022),(1717,8781690634856765399174),(1718,56631426211878),(1719,20771641892936387919147812837428363298),(1720,123708011577497),(1721,544983387358937113),(1722,517946396499173398),(1723,1053941280395296874),(1724,100617059377302),(1725,102816082665619),(1726,68915929865476964667949194),(1727,100617462005907),(1728,67706598154436270779138183),(1729,139104933011688),(1730,10200997911),(1731,8633913996085943459883),(1732,1008905284121591904),(1733,589330187723269991831885373575),(1734,102264782405655),(1735,12215058455),(1736,564555065922452710034360025104),(1737,1035926881885814886),(1738,3948067134974747607087),(1739,130305751867434),(1740,58827831902255),(1741,4966629423),(1742,56630687907887),(1743,47832514355238),(1744,136123914136696357036982884273683326713862),(1745,32439284244505),(1746,1139544311555645621),(1747,3221610534),(1748,35738154885145),(1749,265742617134940179),(1750,282281160218219465731658104847),(1751,90068884541281916531621932),(1752,14905496164052754554914),(1753,1103488573884522677),(1754,1237039),(1755,274752016621166614),(1757,123151745212439),(1758,134148740792348),(1759,32989308665885),(1760,16711983320),(1761,563008783870550063),(1762,106114617442449),(1763,123708011569297),(1764,138555110088899),(1765,1117027412326547608),(1766,8301904094423606042679),(1767,8744797145060078903469),(1768,8781442908838773768327),(1769,3154329617),(1770,122408351372412926619615298),(1771,20605488368702659740271712122236895298),(1772,8275530163993541524290556178145346),(1773,1002768005775273026318007664706),(1774,2434178864865468816027776591470626),(1775,20106743911596198202220523516328214562),(1776,810745251450986582),(1777,68726658179120),(1778,2535598340524221193396838226993212),(1779,123315045737123898500644930),(1780,8120967241),(1781,837770148085809267),(1782,544999332492484681),(1783,11053799358312139906719129391511691749409989976098),(1784,102816485163155),(1785,10847144907794660253719),(1787,66526963572784),(1788,74962182506741865060286606),(1789,123617129618052973334986786),(1790,8966176092740277026864),(1791,6752319075129434103894),(1792,13624270945),(1793,1071983720075149463),(1794,102816284008587),(1795,6899789433930282745942),(1796,5903665253400882323595),(1797,15905595440),(1798,589329282578656983376088023206),(1799,16949685320931284596141119062757670946),(1800,15033090129),(1801,1008875041779326993),(1802,42041886293348810070098561461151539345),(1803,8781708621766947094667),(1804,1071983720075149455),(1805,2535600814892773518725530872250402),(1806,702630267856855126),(1807,20771641853318679109707977365339308066),(1808,4612231007314788229180),(1809,68726658236464),(1810,270248417060904986),(1811,564568668182831995553506861201),(1812,136905574064281),(1813,16712106081),(1814,15772426415),(1815,9187573052624927580329),(1816,616567590478671110747331067990),(1817,15033106518),(1818,85767678812187),(1819,68726658187306),(1820,136903761535062),(1821,563013732276903995),(1822,564568668182813981154997411985),(1823,9150449851749722759216),(1824,564568668182714883271296229521),(1825,2028448957264014187375489957715974),(1826,1393953122577400505285032514889474322278449186),(1827,6979854353),(1828,684594426722877495),(1829,702630267856797713),(1830,68723839295535),(1831,2029367053930761338907),(1832,1071953480082833423),(1833,1013416024802287643),(1834,12215058446),(1835,2028404386284037923464322595741730),(1836,123708011577489),(1837,15101075613),(1838,8301904075180407742514),(1839,20771215915288153484462606280588328994),(1840,20771357907012776060223271383727439906),(1841,71637267540893617354195097),(1842,8412728714191080497179),(1843,481918149437308975),(1844,112434676557185976996626482),(1845,119306676084822),(1846,2535548808413768866215935795871778),(1847,9187487452342412189782),(1848,139102986281131),(1849,9335174032305966874710),(1851,8191142561890930810966),(1852,42041886288358963620746195434996097062),(1853,136896244883536),(1854,32989308600349),(1855,14966063190),(1856,76473745663673513858785327),(1857,31339772698638),(1858,35737282363430),(1859,544965794837422121),(1860,8276099617318823726808539922333746),(1861,168799994745461830155495944966730982686754),(1862,16979828845),(1863,1139547611231772903),(1864,136123914096138966376609638433908121001990),(1865,122408203866014880639631383),(1866,139104933011613),(1867,136123914096138966376498939951768081129482),(1868,67128468243458542767206983551720685602),(1869,9334759625265221165067),(1871,11677646863),(1872,1139544861445783746)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575812,get4 s2575812 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575812 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfb4505850d1575 0x20cc42b85f30ab2 0x175c52686889417 0x3a6c3c24a4d9932) (w 0x31c4526413d827a 0x5cc05f88cf0d4a 0x4f43d588310612 0xdac4ff8784949b)) (q (w 0x1b9409d838286d7 0x1a7c35d86971577 0xca418e876306d6 0x216c09e8a4d158b) (w 0x215441883511416 0x21641c286750f56 0x37f442d4a0b8c16 0x282c103821104aa))) (q (q (w 0x7140de8859132a 0x5043514255837e 0x2fc13082411d32 0x1eac42a883102e6) (w 0x118a4cac2bb06a2 0x184c30b813b0c56 0x1c4437285530706 0x3a646fd86bb0dde)) (q (w 0x3324194876306d6 0x21542da899518da 0xd441c286750f56 0x12c4231413b8576) (w 0x1a7c17986670c2a 0x1a9434b82410e02 0x35d40b980bf119e 0xaec3d588551062)))) (q (q (q (w 0x4ec42d813d158a 0x1eac42a883106a2 0x217415d83850cea 0x1c4431686a68277) (w 0x3a4c06185530c2a 0x3a64351817b1d32 0x83c104834504b6 0x217415d813b0422)) (q (w 0x193c0e281bf04aa 0x1eac42a883110be 0x3343eb87f11012 0x72416d88530aee) (w 0x3a0442d413b81e2 0xaec42e8e8f1266 0x33f212dc7f10562 0x2b4c42d84271d02))) (q (q (w 0x2024747863d0de2 0x4ec2bb80cd0fae 0x3a221b5c0f110b2 0x7e45ca43838e22) (w 0x8441c186a703e6 0xc1c18682eb13a2 0x193e3d588550e36 0x363c1c8c1890721)) (q (w 0x98414082910e7e 0x20c45d346e582e6 0xf842d446ef8f56 0x91c30386050e37) (w 0x2aec5ff49958482 0x39a409e89950d76 0x1bbc38a87250706 0xd443728c6d05d6))))) (q (q (q (q (w 0x19d43f887ab10aa 0x216412d8659070a 0xbac0618d74827b 0x18542a987110d4a) (w 0x82474582f30c26 0x6fc09e8211041e 0xdac42e864f038a 0x1eac42a883104b6)) (q (w 0x72433a87f11012 0x1f5c078865910b2 0xb6c2bb813b019a 0xa3c1c440f190a6) (w 0x14c1448e968277 0x16fc12f82650616 0x71c1a08e84827b 0x7260e388db0276))) (q (q (w 0x1f5c40f89110275 0x6f42ab413b819a 0x15642f383c507da 0xd0441988570be6) (w 0x217c48881c910b2 0x190c34680cd0fae 0xd943c2851f0d16 0x217409d80f1103e)) (q (w 0x15dc40487f10576 0x2154418813c84b7 0x155464c413d8f56 0x4f40df869f0d7a) (w 0x1a342eb825b10b6 0x1eac42a82bb0682 0x1f5c42f89110392 0xd841b187f1019a)))) (q (q (q (w 0x4ec1b287850a3e 0x3c42bb881f1012 0x15643218e0c827b 0x184c42e425b8be6) (w 0x1a7c35e855304b6 0x215446d81bd037e 0x216441987ab10ae 0x1a7a16dc62710b6)) (q (w 0x179c16d436b962e 0x72442d868d0d16 0x3a6c35141c98a3e 0x20c41848351017e) (w 0x7140df81a70f56 0x4f40e4821111b6 0xd8c1b283610f0a 0x215440f89110276))) (q (q (w 0x1f5c3f888090f56 0x217c0788577019a 0xd3c0b9830a8277 0xa2c0488e90827b) (w 0x20c4132825f050e 0x2162048c7ab10aa 0x21740de81c712e2 0xe6c0c68d8e838b)) (q (w 0x24d459285e90f5a 0x2164185855912e2 0x1fc40e2885d17ce 0x216c0e28091040e) (w 0x2463f882bb0562 0x4f6108813d04c9 0x71c15d8cef10b9 0x2463f88091027a)))))) (q (q (q (q (q (w 0x95209ec09304c9 0x217409e81c5838e 0x1fc415d80910682 0x1fc44048dcd10be) (w 0x3c42bb80cd0fae 0xc1a048c13b10be 0x373472e87f1038a 0x3343eb87f11012)) (q (w 0x4ec42f80f10aee 0x71c74c41c58122 0x82474383070d46 0x40407d8211041e) (w 0x20c4729830906a2 0x217c3f887ab10aa 0x398c34641c990ba 0x95628485490a8e))) (q (q (w 0xdaa0e4c1c90fad 0xd440bd820f0412 0x24c3d588551062 0xc9c18e8e53041f) (w 0x2440e281c910be 0x1f5c3f888090276 0x36f2048c0f1019a 0x4ee31e86750272)) (q (w 0x19b42cc857f1cf1 0x1fc4724863d0996 0x2b4c28f8784838b 0x395c1a741c986ca) (w 0x1eac42a8831038a 0x153c0e4813b0fe2 0x7241a682b11266 0x2c1a09dc81f0276)))) (q (q (q (w 0x71628f84cb0302 0x71416dcd8f0611 0xaec1c583650f0a 0x60447641c58fe2) (w 0x4cc09c87850a3e 0x83a1b5c83310ae 0xdac3f8885d0576 0xc7c18d83210ec6)) (q (w 0x202409d885d038a 0x15dc06687d70fe2 0x24640f809101e2 0x336639855f0b25) (w 0x3c44048ad90121 0x218447388088123 0x216c14a8e608277 0x335434a88590bea))) (q (q (w 0x215441889c70cbe 0xcb41b388530f56 0x31420e2c85f1012 0x1b6c161420f8ab2) (w 0x2e846188de7027e 0x387c140823b1bd2 0x1a4c1b38e21138e 0x1eac42a8831038a)) (q (w 0xcb4199880905fa 0x214c048860b10be 0x271c1418e1e838b 0x20c40e287d706ce) (w 0x218442987ab10aa 0x217c09d83331012 0x12dc6f68532838b 0x1a0412286a71bce))))) (q (q (q (q (w 0x20c41b389a5138e 0x202442987ab10aa 0x71468c885d10be 0x217c09d8333065a) (w 0x16746f2413b90c2 0x216c22285d90c06 0x1a5466a85f510b2 0x202443083671062)) (q (w 0x214c305813b0cb2 0x9ec70085d0838b 0x88448c8c8a86d7 0x1a4c41988e106d6) (w 0xec438184be86d7 0x180c2eb836a8737 0x14cc24e86730b32 0x7144e382810122))) (q (q (w 0x111440488610276 0x39ec30141c590a6 0x71442d836b8bb2 0x214c09d8861088a) (w 0x92412785d0838b 0x12fe61387d68763 0x20244308367038a 0x155e72687d6838b)) (q (w 0x10ca2bbca8915f9 0x1bcc1ff83cb0882 0x271c43043cb8df2 0xadc6d7464f9012) (w 0x13cc1e586cf137e 0x2e84550814109ee 0x214c3d588551062 0x16d43eb885d06ce)))) (q (q (q (w 0x23d232fc2950502 0x33146618d7f190e 0x197c42c81e117be 0x2024430864f0502) (w 0x197e04887d7038a 0xc4c6618c8717a9 0x3912372c1e117be 0x2e841a386810c62)) (q (w 0x1b9442c85511c6e 0xd9c41987ab10aa 0x2443eb885d1012 0x197c42d85d9038a) (w 0x193c14c828110c2 0x197e2a88e368c9f 0x193c4048e4d10c1 0xd9c2bb464f903e))) (q (q (w 0x398431886808ddf 0x176437789c7052a 0x17dc2fa885910b6 0x214c3d588551062) (w 0x193c2ab885d06ce 0x71409d88611012 0xbdc543413b903e 0x330c64541c5991a)) (q (w 0x1bbe6ff8cc48c9f 0x376231cc639071d 0xa6414a83610d4e 0x28b237cc38b0cd2) (w 0x42447a4703996a 0xd8435f8ce491b7 0xe2c2a88299052a 0x21642cd8639071e))))))) (q (q (q (q (q (q (w 0x24417e87ab10aa 0x22ea31cc80910be 0xe3c64a844b0666 0xe3446b836306c2) (w 0x20243d5885511c3 0x166c37c49718b6a 0x26fc6ec8a2c8df3 0x215441886f9065a)) (q (w 0x216442f85b50f56 0x217c404885912e2 0xa046fb88528df3 0x214c41986f90dca) (w 0x19d442f80910fae 0x1a242588a408df3 0x325422785d719c2 0x25c62cd838d11ae))) (q (q (w 0x215441882951bbd 0xcb4199859b0f56 0xccc196897110a6 0x215441888590c72) (w 0x217c33a88530f56 0x1a242918c0c92e3 0xa045f487850d16 0xc4c6b0855f0c32)) (q (w 0x78440488330dca 0x1be442d89710122 0x1be63eb813b103e 0x14c24b8c5e90de1) (w 0xa044cac44519ae 0x360c1f983e893a3 0xfcc29043e99246 0x282e4918d8315a6)))) (q (q (q (w 0x74c64682211ce5 0x173a526c27d04f6 0x3234138864b1aa6 0x20cc4c48c8b03a6) (w 0x193a138ca4d0d2a 0x157431e8989991a 0x1a5441989d104e2 0x25c471842718122)) (q (w 0x16ac750497199ee 0x25c46628b610c96 0x20cc42b827103c2 0x19c2138c09110a6) (w 0x2d8432585b107e6 0x276451c857e92e3 0x3784662873f037a 0x21742a88e6f12e2))) (q (q (w 0x2164048885307d2 0x18f44c4869493a3 0x14bc2258b649313 0xadc24e86a70a66) (w 0x8e430986110ce6 0x189c2cc859d0b3e 0x74c646857f0f5a 0x21544188cc5037a)) (q (w 0x216442e80910f56 0x6c44b84a399012 0x21742a88a39149b 0x20cc42c89d11312) (w 0x39aa4c4c8530122 0x274667b89231bc2 0x1b944e8855f1c05 0x216c4c481e117be))))) (q (q (q (q (w 0x20cc3eb86f904e2 0x9c609d88530122 0x156437cc2cb1649 0x14845f487849313) (w 0x16024e8c83310ae 0x238442c4a89837a 0x214c40487ab10aa 0x4ec2da885f0cea)) (q (w 0x2386138881f051e 0x1a3434585e704b5 0xe341b287850a42 0x215c3d681db07da) (w 0x156414788091066 0x97a12dc0911312 0x33ec49a81bd040e 0x156412d81af0bd2))) (q (q (w 0x11c4297425b851e 0x18ac25886111313 0x113c38886f30aa6 0x217446b8bb70896) (w 0xa3c470857304b6 0x1eac42a88310b6a 0x4ec40f88531012 0x1cfa12dc85f04e2)) (q (w 0x113c6f748e1810e 0x2022550c8d70896 0x5f40b64abb9c6a 0x216c1478aa0958b) (w 0x2154418885f04b6 0x24417e88090f56 0x96e1388853103e 0x282c2ae8e0b1a05)))) (q (q (q (w 0x215c1c683650f0a 0x2a8642988091066 0x1cfc03e8cb90ce5 0x10ec229849d04c2) (w 0x14bc10382490496 0x13c44e885cf0a62 0x17a4378868d0aba 0x94c42988091542)) (q (w 0xfac2ca4aa1851e 0x16ac0ed8a6907d7 0x1a3432589d10f5a 0x2b6640480910d12) (w 0x2d5c0ed83eb09a1 0x19bc33987ad0c92 0xfae419885716c2 0x16ac1e28521134d))) (q (q (w 0x1e1456c85e707d6 0x20cc42b838d06ca 0x19ca1f5c0911012 0x27442d589a79442) (w 0xfac2f4868d09e2 0xa3c42988091542 0x9c440f813b04b6 0xafc3928e6887d7)) (q (w 0x7c402981c10d4e 0xe3c2e088cf04be 0x2154418885d0aa2 0x1e1474a82110f56) (w 0xe341b1836506c2 0xa3c32c867510b2 0x295434841c190b6 0x192c2cc85ab0a42)))))) (q (q (q (q (q (w 0x157c53a87ad16c2 0x309c1b287851d2a 0x2440e0883310ae 0x33120e0c80910a6) (w 0xa3c04889d19822 0xd943c28e95036a 0x216c10881c1184e 0x2024138825b07d6)) (q (w 0x19ca0e0c13b103e 0x170212dc5ab099a 0xa3c4ca42718aa2 0x26562fa87d707d7) (w 0xccc1968ddb0a89 0x18e4222859b071a 0x20c43eb85f710b2 0x309c42f87ab10aa))) (q (q (w 0x11141c388d68a8b 0x217c3eb85f70c72 0x366440446398a8a 0x5e40138bce94ab) (w 0x2eac049826502ee 0x1eac42a883114aa 0x18e4404821106c2 0x265442d86750a8a)) (q (w 0x192c51c454590a6 0x2b4c345885d1cee 0x17dc222853109e2 0x214c4ca885b0d26) (w 0x207c09d81c10a8a 0x1a2c32589d08c73 0x1e145058a45051e 0x844147838d06ca)))) (q (q (q (w 0x216c2a286390fae 0x20244198857132a 0x4ec40f88530122 0x706546813b8382) (w 0x116a2a2c50b158d 0x15244ea8e410bce 0x1d8c28f81810d1a 0xe3c1b283350f0a)) (q (w 0xa3c4198857071a 0x265604982608c73 0x1ed62cd87b51929 0x2424e8c1d31989) (w 0x2bc40ba46ef8dde 0xd9c2fb84be9473 0x62c57d44bf9012 0x216c3b189ab1522))) (q (q (w 0x1cfc1c585f5066a 0x271c726829b0fae 0x4ec25f88590b36 0x20241b381c10d26) (w 0x12fe430885f103e 0x14744dc89f91909 0x26e42a34a759592 0x2a860768316951b)) (q (w 0x2b1e1328179037a 0x1a662a486990a95 0x32144dc85050a8d 0x155a34cc69908aa) (w 0x271c40f45578bea 0x140256cc8611012 0x16643838a0712e6 0x33e433789bf01da))))) (q (q (q (q (w 0x1a0423d862705de 0x2bee2ec83671356 0xe2a592c4551371 0x2443d5885515f6) (w 0x155c42d83670a52 0xa3c3eb88611012 0x207c56c81c1097e 0x1a4c31c44bf8276)) (q (w 0xa3c3eb455790be 0x21644cf8c948c73 0x1f5a56cc85f0bee 0x216a2abcad90aae) (w 0x2b643eb855714aa 0x4ec28481c11012 0x389a2abc81f097e 0x2b743324a558316))) (q (q (w 0x1cfc52a8763066a 0x17dc42c829b0b36 0x1424349883310ae 0x207c2ab863910be) (w 0x155e25f813b0382 0x192c56b85ed0ddd 0x7244ef868d0c92 0x207c40485f5071a)) (q (w 0x12fc2ab85090d26 0x2a5a2f6c13b0382 0x277c34686490b8a 0xe3428486930392) (w 0x12fc2ab881f1012 0x216a0e4c13b0382 0x17b43eb81c91b32 0x28e46df41c99012)))) (q (q (q (w 0x202409c83650122 0x1cfc34c81850f0a 0x215c2ab81c90536 0x1a4c09d881f1066) (w 0x18a43ca413b8382 0xa3445341c18f22 0x12fe191877a8393 0x4b2162c6d90589)) (q (w 0xac41864557805e 0x278c1ac45c5837a 0x18e645f82608bdb 0x1a664ec8adf122d) (w 0xc5c10381bd04b9 0x5e409980ed06b6 0x77c327425d82ee 0x8a45a746d9801a))) (q (q (w 0xf5c140825c8ddf 0x28e6377870c914f 0x20c12e4ad98db2 0x2b641eb8afb851a) (w 0x230c51c4ad9894e 0x20c4534a3992c2 0x20b456c8a3907ae 0x1a644b089d9094e)) (q (w 0x2c2418446998326 0xc8c0828a27114f 0x2b6639d87371473 0x28b25b0cd3106b1) (w 0x1a643a68b65894e 0x2e8625389d88d33 0x5ba56ccad90e99 0x1dea5dbc35b0496)))))))) (q (q (q (q (q (q (q (w 0x129c1918be79476 0x293e5278308981b 0x129c5f38c71820a 0x303451d877b1452) (w 0x28e44004a29894e 0x28ec44b4a299452 0x171450a827c9473 0x345a2e2c2a506b2)) (q (w 0x28f42984be798d2 0x295c513808f1a82 0x13ec3e2887d1096 0x1ffc44b817d0f26) (w 0x1e4c51c849f094a 0x28f634c817d1452 0x20b43bf84a71475 0x1ac40a14c0d905e))) (q (q (w 0x28f460646b18d3a 0xd7a51ec69902fa 0x74c1508d3102a2 0x8a404a827f04f6) (w 0x28ec3c5870b18e7 0x23ea645c8c312c2 0x129c645888318e6 0x9ea639c8c312c2)) (q (w 0xde41148095163e 0x31cc44b87930e1a 0x2c2639c9611186 0xd6c02e8063192e) (w 0x18e0238a250e16 0xd7c0de820704c9 0xccc70f4c8b8626 0xe1c12e4cb98716)))) (q (q (q (w 0x1e4411c8cb913de 0x24c64582d31a62 0x1e041eb896100c6 0x18e3c587750f12) (w 0x97265cc1331411 0x18c1408cc98126 0x129c63983d71972 0xd6a031c4a71476)) (q (w 0x1f7c3794ce1849a 0x13e40498de919cb 0x31cc1eb852f09ea 0x1f24440884f094e) (w 0x322a031c0630f2a 0x2ea448e4c8b8126 0x25041c582890506 0x31cc1eb82fd0226))) (q (q (w 0x225c3c9837909f6 0x28f4606817d00c6 0x1a6634c817d00c7 0x246c51ec14d18e1) (w 0xf8c0204c718fe6 0x1a8c026809f0146 0x5dc0bc810301fa 0x230c496409f8d56)) (q (w 0x27c04183d707c7 0xddc1c3835b034e 0x218c08989a518e7 0x21ac16888350f5e) (w 0xccc196835905a6 0x1a042fe838c99df 0x218c0898c731042 0x18a416888350f5e))))) (q (q (q (q (w 0x1d041ac82d310d6 0x21b44108333065a 0x21ac31486670cc6 0x31ce436835905a6) (w 0xe3420a82451559 0x29a556cb370d02 0x103c20b80810082 0x69c3558777013e)) (q (w 0x33bc5568377070e 0x1ebc43181130666 0x18a459b84ab106a 0x27e1ac82d310d6) (w 0x25a41eb83e306b5 0x31cc1ac82d1013e 0x27e410874110da 0x1a644378c71029a))) (q (q (w 0xf8e48d89f4814f 0x1e1a053c0a70325 0xf8e437882107c6 0xc540858c8b1259) (w 0x35ba355c96106be 0x1a0c340833309fa 0x21ac31489f5166e 0x1ebc355896985a6)) (q (w 0x20843c38379106a 0x2ce418a46ab90de 0x1ebc4b48133155b 0x21bc3c38379106a) (w 0x29c0be83e30d56 0x29e34c882110da 0x11940a186b50e01 0x13c6168699818e)))) (q (q (q (w 0x14cc5da8a57144e 0x30b614d873692d3 0x1ad4001c0030285 0xe7c6ea86f3034e) (w 0x289c02786990936 0x30b4082831b14ae 0x189c3408567048a 0x25a424e84a50ce2)) (q (w 0x7cc2bb84f709e6 0x40014699871a 0x375437981a70d6a 0x126a000c4f309ee) (w 0x288a001c39f0746 0x14cc5da8a57085e 0xe941d186108d6b 0x91418d8a270002))) (q (q (w 0x1a040f98c2d0ace 0x12943388627071a 0x1a642bb86b5093a 0x9f41eb40018716) (w 0xa0403e81bd04b2 0x66c06282c48d33 0x1ad623584ec858b 0x5f40aa833f0001)) (q (w 0x17c26286b48003 0xbdc166816f0ce2 0x29a262c0e7059e 0x176466740018002) (w 0x13b2616c45312d3 0x48c30d816f00be 0x33343378673171e 0x295c03e809307ae)))))) (q (q (q (q (q (w 0x29c4af87bb02fa 0x13160be80a7098a 0x874639cc0707ad 0xd6408284c51917) (w 0xcec45644c586b6 0x44c0f686bb0dc2 0xcee3cd87f50cb2 0x1274370cbb50a65)) (q (w 0x27841468260999f 0xbdc3dd821d07ae 0x1cdc19d8ccf0ce2 0xdcc1ad8207098a) (w 0x5f41ac800106ee 0xe3a000c0a712be 0x53400044c5852e 0xe0669d83808003))) (q (q (w 0x5f44f0cadf0e9d 0x712000c0011002 0x3b41eb831717be 0x257c0bb81750106) (w 0xc5a667c2d30266 0x28b4085849d0aae 0x2ab44b08ccf0032 0x5f4099814902be)) (q (w 0x7fc5db8d3082bf 0x19bc0908123062e 0x2a091c95f0ce2 0x5ba2abca25176e) (w 0x68c02ec35b00ba 0x19541db80e90aae 0x25844af82c70246 0x4053815f06b2)))) (q (q (q (w 0x57e2ac841c8003 0x5d427d81050ef5 0x33be1bc8576955b 0x2ab65568a270ef6) (w 0x2ab267bc3cf1309 0x2ab600080a70266 0x200267ec28f07ad 0x2ab65568133144e)) (q (w 0x2bf2681c2290e15 0xc6c34f4d3b8c82 0x358634c830c9aa7 0x37426dcc2f715f9) (w 0x8a43dd870b054a 0x1f404983d718d2 0x257c6dec35b14ae 0x374663483d69b9b))) (q (q (w 0x31ca6e6ccef1b99 0x37326ecc35b0456 0x34ec1ac8dcd85ae 0x22c04786b09a77) (w 0xb7405c81791bb7 0x1e04082833f06b2 0x36e41ac4ddf8eea 0x33be6778a271bbe)) (q (w 0xb5c6de4d3b9a76 0x127424b42d786b2 0x19045bb867108ba 0xb5e082895f05ae) (w 0x153c0de85970f19 0x185c18683c7079e 0x376c06382bd1602 0xb5c3c8817502f2))))) (q (q (q (q (w 0x1dd43c08105067e 0x351e1158d4685af 0x2ab469d84fb05ad 0xb5e05380010326) (w 0x34ee1bc84fb0aed 0x29c16b8db98ef6 0x16bc33942d78002 0x22445ff85c09b7b)) (q (w 0x4d4216808f063e 0x14c41848dd9026e 0xdc41ba817502f2 0xd64158835b040e) (w 0x35841c64bff820a 0xd641588dd982f2 0x2ffe3ca810517fe 0x5d26efcce70a61))) (q (q (w 0x12945114de582b2 0x23c35286f30792 0x5d40bc8137026a 0x2ffc27a84f9020a) (w 0x1e543e48881109e 0xf24252849897ff 0x2ffe5ff88009bdb 0xb5e0008aad05ae)) (q (w 0x2ab64af81e10389 0x258438588c30bd5 0x37be09981511a76 0x340e4b088c31a05) (w 0x122c0d180431aa9 0x25843388655076e 0xf5c0498ac69aab 0xde41ad82071a06)))) (q (q (q (w 0x31a46bc8d30958f 0x8a4556827e9a07 0x230c3858aad812a 0x1541324df592c2) (w 0x3f418b86b1037a 0x5e40bb80ed0206 0x1dd46fa83d70126 0x64c2bb84fb0f02)) (q (w 0xd644ed833f158e 0x28846aa4ac79bde 0x42c03388fa9bdf 0x37d64b0831506ae) (w 0xc5c33781e5083d 0x355408584cd171e 0xb4c163815111f6 0x2b1c6fa4d5592c2))) (q (q (w 0x355656381931aaa 0x3b40498d030fcd 0x1f9e0ac8de502ee 0x258447d88c319f9) (w 0x1bcc2528a1a99fb 0x2ab41eb8093156a 0x1f9c1c68cfd0096 0x64c50984f509f2)) (q (w 0x1f24440884f12be 0x35544ed83590f2a 0x29c00082d7158e 0x1cec56f87ea8003) (w 0x1f9e0c982d782fa 0x286e21e849f12d9 0x14bc09b8135011e 0x37b40ba81790a62))))))) (q (q (q (q (q (q (w 0x13ec40d87a31046 0x2b1e082882f0efe 0xb5e00087eb05ae 0x3a42ab805d0f49) (w 0xb1c66781230caa 0x313202ec961104a 0x7fc0a48c8f176e 0x42c33986710f4a)) (q (w 0xc541898121023a 0x29c0c9805d12c2 0x176000873b05ae 0x40c07e84411435) (w 0x2ab463985310a5e 0x208c1698def0096 0x1dfc27d881b0f46 0x1e92025c82f02fa))) (q (q (w 0xc541ac810b1252 0xb5c02e89610096 0xe32000c0a70002 0x2b7c3f9404b851a) (w 0x476000805d8e82 0x1e1c1bc81051bb1 0x177c605412390de 0x8ac0d382c510d2)) (q (w 0x1a8c18f831b040e 0x22c09a89f504f6 0x5d4140807d011e 0xf5c091838d02f2) (w 0x1ebc431833f044e 0x21bc3c38379106a 0x4740be8123820a 0x47600088210fe6)))) (q (q (q (w 0x230c3d8892d169d 0x44108afb07ae 0x1d040c9811d12c2 0x16dc30942d78002) (w 0x2ec410d82ef0d02 0x4dc13286a30d9a 0xc5c4fa8177037a 0x3b408180fd0506)) (q (w 0xcfc0498c07071a 0xde441a87af10c6 0x155e169886b0562 0xf5c4618aad0f61) (w 0x258443782d30aae 0x16de07689e28aaf 0x1e1c2ab831506b2 0xb5c2abc82102fa))) (q (q (w 0x608e80a70002 0x4143bd8bb5146d 0x89c40040a782f2 0x29e1eb8093014e) (w 0x19c417b8d3f0f75 0x4764af852f093a 0x127434b80c7092d 0xbdc19e86710dba)) (q (w 0x8c13e8d1305c6 0x13c0de819703e2 0xc34184800300fa 0xe140828a57144e) (w 0xb5e4af86590562 0x1dec40084fb0239 0x44c0538cc105ae 0x1d32053c18902fe))))) (q (q (q (q (w 0x4765d1852f094e 0xb5e3c98ce911a1 0x13ec44b8ce711a1 0x5fc08ec11d05ae) (w 0x14ba053c0a70312 0x22ac51342d7894e 0xcf45da8530867b 0x2b7c397433d8312)) (q (w 0x278440046dd8ef6 0x5fc19e86dd09f6 0xe4a053c0a70312 0x2d8c0bc433d98f6) (w 0x1e243c084a51bce 0x21429984fb0eea 0x284c27d872f19d2 0x10da36ec18902fe))) (q (q (w 0x14cc0bc89298922 0x339c50dc08513c3 0x40c486dd0e9e 0x25646898c3e8dbb) (w 0x1f404183d71982 0x62436e805c92b3 0x2bdc19e4aad8002 0x2d8e0fd8392969f)) (q (w 0x3b418b8b4f1a62 0xb1c432895902f2 0x42c49587b092b3 0x2ab44ac8961062a) (w 0x40c486dd0e82 0x8740e483d68003 0x81c0e446dd840e 0x269e66689a68393)))) (q (q (q (w 0xdcc19d4aad80fa 0xcee2bb8a5706ee 0xcea5a7c5ad0b29 0x1eec0e483d7155a) (w 0x72636e895f059e 0x2884338848916b1 0xf5a0e4c4f10392 0x1f44d3833b8126)) (q (w 0x257c16787bb14ae 0x1b7639b81051916 0x64266800d14dd 0x257c17b82cd0ce2) (w 0x1eec6668b90934f 0x28544af8229134e 0x322c36e8c0707ae 0x7242788737020a))) (q (q (w 0xd6c27887e71bbe 0x726000819302c2 0x1b7600084f11745 0x225c08283230611) (w 0x2b623f3c82f1002 0x37320e4c1c90dba 0x5f45638cef059e 0x1b746dc87ea8dbb)) (q (w 0x72426c84f102fa 0x2ffc41746dd8002 0x7240be84d90dba 0x2c7c64446dd8002) (w 0x2e7c3868043025a 0x12745f382f5059a 0x1e4c2e283791472 0x5f460684d91452)))))) (q (q (q (q (q (w 0xac436e87e70392 0x41463981050002 0x1f9e5148c0c8b8b 0x1b743f385c50ffd) (w 0xd620e4c1c902fa 0x40e485c589b2 0x1b7624486548393 0x72436e84f115f9)) (q (w 0x2e8438647e78002 0x269e46186ef0032 0x20b42538afb0e99 0x269c1eb8a2d094e) (w 0xb443f381c902fa 0x18c0c941c98392 0x42e287e70392 0xc5c6b4841e80c7))) (q (q (w 0x19bc4af8121099a 0x62436e811d0ce2 0x40bf84d9067a 0x13641ac8063014e) (w 0x287c3a040638002 0x18c082817d014f 0x18c09188208393 0x77c49641238392)) (q (w 0x2bec18b835b07ae 0x64c3a0812102c2 0xb4436e85570ce2 0x18c41081230fe6) (w 0x31c41f141238002 0x58404f41c980c6 0x1364355409f82fa 0x48c43681c9013e)))) (q (q (q (w 0x1714000806310de 0x256402e409f8002 0x62426c83590e82 0x60008063013e) (w 0x134202ec4a90eb9 0x19c4337848307e6 0x27e150827a80c7 0x363c6034123843a)) (q (w 0x26520e4c3d702c3 0xbb43ac433d8502 0x26b43ae42ed92fe 0x3dc60343e392fe) (w 0xa940e9827c8907 0x6ec0088d7c89a3 0x5bc2f380788aaf 0x93400780e30466))) (q (q (w 0x1e6569868d05ba 0xb744a980d30259 0x11c33889230c92 0x11c438246ab970e) (w 0x2e1c35587ba8dbb 0x11c09646ab9b82 0x24b64aa887a8fcf 0x5345b3807906b1)) (q (w 0x1e60c98bb90a2a 0x2daa4a9c5d714e1 0x2f224aac1b5049a 0xb744acc00f0466) (w 0x25564aa8c5d0c96 0x25524bfc3cf1945 0x254e349800112a6 0x4c00b82270f39))))) (q (q (q (q (w 0x179c3558b57001a 0x5f42b789530bd2 0x254e349800107ae 0x92c02481530161) (w 0xd6c278850d0492 0x25620a9c1b70d1a 0x2d5c28684ed0802 0x54c35584cd12be)) (q (w 0x3c0a780db0136 0x1bc416e8009002e 0x1e40be89531712 0xd5a0a9c6930002) (w 0x254e69386ab93ee 0xc422c82010161 0x11c3f386731216 0x34513879c88b3))) (q (q (w 0x1924075845916ae 0x347c5b3868b0aae 0x24ac09984d9029e 0x349c2b7835706b2) (w 0x1e40be89530bce 0x3ae0a986930002 0x30e222cc5c50d19 0x3ac22c45c590f6)) (q (w 0x3ae349800102a6 0x301a0a9c2270fd5 0x3ac3f3c7f31b76 0x21c3a540eb87ae) (w 0x1ac2e482329217 0x1a343958ce109da 0x14540a6868b06b2 0x89c3ff49539772)))) (q (q (q (w 0x2566191838a92ab 0x25544d3c28f1bed 0x199c4cc852e92ab 0x10f427a8ce49333) (w 0xf5a4d6c5330a5e 0x2c34509495592aa 0xf5c4aa815293ef 0x255611387f282a7)) (q (w 0x3ae1eb80eb02a6 0x1ae03585c9165d 0x54e2eb828f1421 0x1a4c2e4c4030ba1) (w 0x28a60cf83129443 0x278251cc00b0022 0x2ab60498a71888a 0xa3c12e4ac787ae))) (q (q (w 0x2b1c410825d8126 0x1c72075c3d701d6 0x25fe38486ff12fe 0x175256cc093086d) (w 0x226c1304afd8c32 0xf5c103809307ae 0x28ea586c9d706b6 0x13ec5094b2f893a)) (q (w 0x214c430878516b3 0x2c360758b0d02fa 0x2dae3dd855706ad 0x2c325c4c6f51761) (w 0x254c0c9407980f2 0x5da03ccb0d00f2 0xe34509815982b2 0x1e140c9c28f0126))))))))) (q (q (q (q (q (q (q (q (w 0x64c1eb4b0d903e 0x13e427a86f29743 0x207c5d08784976f 0x65c1324ba190a6) (w 0x5f45d04be78332 0x1cfa03cc0eb00f2 0x1e4075881f15f6 0x34ec4304afb87ae)) (q (w 0xfac0be8785103e 0x3ac1eb8853103e 0x2f3418b43eb95f6 0x12dc21e86f49743) (w 0x2ec429785310962 0x1eac42a883106e2 0xcb45c44bb187ae 0xe2c25884b7087a))) (q (q (w 0x2154418852f0a62 0xc5a5c4c3d70f56 0x2ec45c44bff9b6a 0xf5c0be87851992) (w 0xe3404981589713 0x5f43c28b89051e 0x214c40f885f15f6 0xfac07583d700f2)) (q (w 0x3ae0de826480f3 0x1fa2025c3670095 0x12c400415994ae 0x24c0ac82270e6e) (w 0x2ed44f0404b8276 0x5664aa8093044e 0xfae03c83d70276 0x5da0c9c1930ef9)))) (q (q (q (w 0x1dec0498afb8272 0xf5c0c982271713 0x89c5c487e88327 0xf5c1f5817d0276) (w 0x3b45d043eb80f2 0x127c3794ba182f2 0x110421e8ab5135a 0x1e7c3e789e1026e)) (q (w 0xf5c049880d100a 0x20160de8cb08f9f 0x232615888c9140d 0x40c2208e4302ed) (w 0x5e44f084f309ee 0x2e822bbc3670aee 0x2ec614789ad8126 0x33121f5c3eb07ae))) (q (q (w 0x276439c4bb583b6 0x278622389e09817 0x198a606c34504c1 0x1cea61cc5690aca) (w 0x1dfa4f0c82113c2 0x27840be8c3f95f6 0x200c09d83d70126 0xe2a03cc07907d6)) (q (w 0x16321f5c32d06c2 0x19c24f0c3ad074e 0x88c1ad4b15962a 0x31ee0a48e0698e3) (w 0x2da644c07502d9 0xa3c31c4c8f8876 0x18e60a683d70126 0x379a12ec25d07ad))))) (q (q (q (q (w 0x546c84cc9956e 0x2b1c5864ccf8016 0x1eea31cc63907ae 0x19343384ac785ee) (w 0xbee17d8b570092 0x192c17d85230d15 0x4bc00581108c9b 0x19241e280490b5e)) (q (w 0x2c365ab86730ce2 0x3222670c2270fed 0x2fc44bf4ce5948a 0x17945eb8be50f3a) (w 0xe9c00980170752 0x1a4c1d6800d0756 0xa3c304479d87ae 0x19cc2cc844512ff))) (q (q (w 0x29140b6807716ae 0x1e40258ce113ae 0x18e409d879d07ae 0x2c3403b816c8097) (w 0x145464489090c9a 0x1dc5ab8130961b 0x38c00a8169008e 0x3224484864d161a)) (q (w 0x12c0ac89d70a2a 0x4ec1eb80790f3a 0x1eec52d404b8c72 0x5664af825b0b5e) (w 0xf14074848902d5 0x2d5c339867102b2 0x5a217dc95f05f6 0x49a244c50f01d2)))) (q (q (q (w 0xc3c097450f81ce 0xf1412d83f514b6 0x2d5c33986710c92 0x148c57943f592be) (w 0x19c40ac87d88f3b 0x257c5ab8b870ce6 0x248c0ff8cc482b3 0x39c02d47d98ce6)) (q (w 0x44005819e80b7 0x257c49187d9198a 0x28e63dd8a38961b 0xc5c16f81ff1b05) (w 0x1cc0b4811f062a 0x2c3451c8a250352 0x49a039c52312be 0x42400a831703fa))) (q (q (w 0x3312039c07301c6 0x6bc3ce83f51416 0x2e8208fc95f036a 0x7f61eb80931136) (w 0xf140248a6d025d 0xf5c049895f16ae 0x144e289816c87eb 0x24c530848907ea)) (q (w 0x23ea1fac07507ae 0x1e9c41d87a10aee 0x340098017073a 0x7f21cec3d70126) (w 0x143a1fac39d07ea 0x289418b800b005e 0x68c51444898216 0x148e0a581470a1f)))))) (q (q (q (q (q (w 0x7f417d80770a25 0xe741fa84890a46 0x257c03941fd92be 0x1cc326805a80e7) (w 0x47c0ac84890a46 0x13b202dc51512be 0x16c1d583a914c2 0x12c04981fd0a2a)) (q (w 0x18e409d83d700f2 0x18e40c9813a8097 0x12e1eb8bb10096 0xf5c11389171459) (w 0x260444740738276 0x12c5d88072823f 0x2302025c3d70c72 0xb9448e40738126))) (q (q (w 0x214c4aa83d682b3 0x2c2a0c9c25d0096 0xa3c4c541fd87c2 0xbee177868084bb) (w 0x1a7a1cece4d10dd 0x40c0bb8bcf07d6 0x26b460382830512 0x20d43d7886310da)) (q (w 0xd9461342838126 0xe74141805b0f0e 0x64c4058955106e 0x1e41eb804b10a6) (w 0x16e32a86708097 0x386203cc047024d 0x71c65841938d26 0xfae16783588507)))) (q (q (q (w 0x345a1fac4bf0f25 0x1c2a244cb210646 0x12fe008800b002a 0x1882289c5150d19) (w 0x29ca2bbc61f155e 0x1a4c6324639878e 0x1956320866e8c9b 0x25b248ec45d09d9)) (q (w 0x135c346495588be 0x19bc6848b8e92db 0x29c440f49818ce6 0x20843e880931417) (w 0x5441ad404b8096 0x29ce0768c729453 0x1ca586c2490aad 0x3c2039c3930502))) (q (q (w 0x338a556c3d7155a 0x24c6104b8f838e 0x41442e4bf18502 0x1fec11380f099c3) (w 0xe4c1408d9899df 0x1df43e780f099fb 0x12c67789ff19fa 0x1cc02540f187ae)) (q (w 0x12a039c0f107ae 0x392c43040f1872a 0x1cc3f347cf8e7e 0x26d440b407387ae) (w 0x6f46d347e79022 0x8040fd858e99df 0x340e0da8c5c99fb 0x339c68fca3b19d1))))) (q (q (q (q (w 0x5451c4d278a66 0x2e841eb4a398376 0x6c40da82ac9743 0xe4c1408ba09a77) (w 0xf5c039804b0126 0x2e860c4839480e7 0x1d040bf8aff0f0d 0x3c40c48aad1016)) (q (w 0x2bfc3a040f18096 0xec2556c80b0f0e 0x62415688a509c6 0x1cc34983950726) (w 0x1a2a452c0f10096 0xd5c26c84e315fa 0x90c349835b16da 0xe4c14083d70126))) (q (q (w 0x2184709873e95fb 0x2bf40008d558f0a 0xe544ff81b10d26 0x1cc07888a5150a) (w 0x4240cf40018096 0x3c618a83131546 0x229618b8d8117a9 0x2bf639c81390e5d)) (q (w 0xea40788bcd1149 0x92412783b11442 0x6241408093055a 0xf5c1ca89ff0726) (w 0x12c00080730d26 0xea420181a880e7 0x219c6118aa4914b 0x2ffa510c74110a6)))) (q (q (q (w 0x1cc1eb839303f6 0x3172000c04b0002 0x26b2025c1b50c8a 0x207a039c3930502) (w 0x1d7422285330952 0x1cc29482530002 0x1d163a28cce935b 0x2a9623c824d1639)) (q (w 0x218258ec5291969 0x13ec3c94bcd9c3a 0x1dcc254886097ff 0x2ffe5ff8896999f) (w 0x14ca6bec0f71839 0xfc08b4b1d963a 0x45e254876a807f 0x1c8a06fc13901bd))) (q (q (w 0xc44e6472388f6 0x360652284e8939b 0x1d2a154c2a90725 0x22c43c64d91888e) (w 0x12cc37941c18382 0x2ed26ccc44b089e 0xb1c6914bb58362 0x22cc63b88b09a47)) (q (w 0x22c44394c778e9a 0xb1c68b8d311a5a 0x6ec0058d329a5b 0x2e3462e4d338022) (w 0x36e631e8c8c971b 0x2d8e1898b6314b5 0x34c26e6c2f705bd 0xe4c18a831703f6))))))) (q (q (q (q (q (q (w 0x113c3914dd99206 0x14cc29788b10896 0x93c15647238b36 0x304660883129bbf) (w 0x1d324f4c10913d1 0xa440874de59746 0x37d610083929bdf 0x37de4af8a871989)) (q (w 0x3312464c8c917f1 0x3252678ca5b19e2 0x1d3c3a48dfd8bb2 0x31d62ec8c749bff) (w 0x2214700c62915d1 0xe4a701c88b110e 0x2ffc5094b8d971a 0x382e100858e9c0f))) (q (q (w 0x4743e74e0d83b6 0x12fe3c584be8f9f 0x31de299845318ed 0x14a463b84a71aa9) (w 0x22cc4d74c778cb2 0x38664f1835a9aab 0x216a5e5c0871795 0x12a44044cbd997a)) (q (w 0x347c2994e1d8eb6 0x1d4425487849a3f 0x3886129889a9c3f 0x36ea6d8c1971b61) (w 0x17cc23c4dbb8a4e 0x2a962f98aa488f3 0x23c268ac8731a29 0x1a4c36c48f18bee)))) (q (q (q (w 0x34860698d208db3 0x193a372c5f70dc9 0x145c345464f8d26 0x2cfe2b28b3e8a2f) (w 0x34e25bcc19916f1 0x5f47204d398332 0x27260cd89c89c4f 0x952543c95f150d)) (q (w 0x257c0e242558a4e 0x351e2fa8d46838b 0x1f6228bc6430a2d 0x111c58246438362) (w 0xd5c2b787ba8fb3 0x2b024aec95d0b9e 0x3164235847f077e 0x2b06126855688ff))) (q (q (w 0x8ca718c2530bf1 0x17644344e358492 0x1d9447487869c83 0x5e40bb80f70272) (w 0x39161268d249c87 0x134a724c0f7140d 0x2022269c54b148e 0x27bc67f4a47994a)) (q (w 0x121c2a34ca58cd2 0x22e454b44878a32 0x152a45cc5490a33 0x8045c84e4b9402) (w 0x11245824e538362 0xe00188309caf 0x397625d88a90cd1 0x398642d84af0ed9))))) (q (q (q (q (w 0xf5a731c5091211 0x1cc735c3930546 0x74c2fa892e9cdf 0x39d616881a29ce7) (w 0xc526f2cde510d9 0x1f0c51f83131976 0x21a46fe88668f87 0x34b43e14a3f90de)) (q (w 0x32d45168a3e9977 0x31dc51f4d2d8502 0xa9c1408d2d13fe 0x28fe03983d70726) (w 0x2ffc4ec817f1955 0x21b442f874d1bca 0xf5c1c982a7147e 0x17dc67d4a3f80e6))) (q (q (w 0x157c51f8c7783c2 0x28fe03983d71cde 0x25762fa822b12b9 0x202640484a71015) (w 0x1f3c299817f0975 0x1f1c62144bb888a 0x28fa3e3c5f50456 0x1f3e03983d718d6)) (q (w 0x1dca51fc4310b7d 0x2162696c76b1bfa 0x34b425788611bfa 0x32ec73082811a5b) (w 0x32946864cbb853e 0x12bc3b54ca58cd2 0x32ec1c94de590b2 0x1f3c0c683d71cde)))) (q (q (q (w 0x34c43e14cbb80e6 0x32ec43f83931982 0x634737807307ae 0x37f440847c38f9e) (w 0x1dca65dc8131032 0x22c42ec8d191c92 0xdbc7014d19992a 0x31d44484e039116)) (q (w 0x380c64a88b11a32 0x34b473041c18382 0x7065708cbb0382 0x1dc440b8e490f25) (w 0x1f0c0e08c7590be 0x7063e7818d030e 0x1f0e4ad8a050e8d 0x1cc3e7cc6b07ad))) (q (q (w 0x31dc1eb41c18382 0x1cc0e08a790abe 0x28b46c441c19cde 0x12ee25d8d889977) (w 0x281c2a884911485 0x346625787510ede 0x12bc3968aff0ea1 0x17dc4a586e495ff)) (q (w 0x17d42e74d2d83c2 0x39be03983d69c07 0x2afa0e0c1c10729 0xf5c3948ca91a6e) (w 0x362273bc69505a6 0xa9c151891f1a3e 0x1a5248fc3d7053e 0xb2c1898d1f84de)))))) (q (q (q (q (q (w 0xa7c15184ba9cf3 0x7041eb8e79054e 0x27643a644bb80e6 0x32d425d8e7b90da) (w 0x12ee03983d7054e 0x1eb43aa8e49097d 0x12ec0c38e79187a 0x39dc1eb829f0546)) (q (w 0x247a25dc0730382 0xa8c6c487ad094e 0xf5c73c83d7053e 0x6340bf80730382) (w 0x37c3c9491f8976 0x225c40b8d1717fe 0x5fc0c6891f10da 0xf5c14f82a30976))) (q (q (w 0x37e03981c11cee 0x20443b58e490f19 0x37c1c941c190b2 0x12ee51d878481bf) (w 0x202a228c4510de9 0x129c430491f9816 0x28b44364bff90de 0x37e06f83949817)) (q (w 0x151a73bcdfd10d1 0x2ee40c84e798a16 0x99c4f183549d03 0x3a1e18a831301da) (w 0x1e3a744c59b19c5 0x1645bc4e91940e 0x69c22684509d27 0x3a56042874e88a3)))) (q (q (q (w 0x274274bc22104f5 0x2c0c33f49d18362 0x3a6e1488c468cff 0x1e5274eccd51cdd) (w 0xc42751c81915f6 0x312c1ac8d370b6e 0x39bc151829f1a62 0x16de1c980df1206)) (q (w 0x31244ae82a31ce5 0x37c737855d0b6e 0x231413983128b6f 0x39bc2db869505a6) (w 0x21a44548ce284e7 0x296a2dbc86b10ce 0x1544545495d95a2 0xa045b48c9494b7))) (q (q (w 0x2b4664982789517 0x18ac228c5dd08a1 0x22c464a83370c12 0x1d9472e87411152) (w 0x218c41a87af10d2 0x28b4435886710da 0xb8c1c98281196a 0x33044e88cb51976)) (q (w 0xe4a5b4c2731cde 0x39bc5b48c49854e 0x113c3718bb696d3 0x227c2bf81f10672) (w 0x237c299852f0c5a 0x154461c88b10b36 0x35dc68b8d931b12 0x114219cc4bf0b8a))))) (q (q (q (q (w 0x3254304862b03e2 0x219c45488b111be 0x1ebc41a886310da 0x21ac43485b70e82) (w 0xb8c1c98281145a 0x27441c282fd0672 0xce61398e6f1982 0x1eb468b84a71b11)) (q (w 0x129c4c9885888a3 0x2edc03f86a4897f 0x2e8c0bb810301fa 0x1d342528139140e) (w 0x212c43e88170f26 0x12fc2dbc85f0f8a 0x281c248857c897f 0x21a43c388a90aa2))) (q (q (w 0x202c429886b10ce 0xce41c98281097e 0x2da4089818902fe 0x2b74458433984e6) (w 0x12fe0c681870382 0x398468c810f0e7d 0xe4c14084bf148e 0x63c63a81c10b36)) (q (w 0x37c19c8187031a 0x2aec502433984e6 0x189c54544bf8e7e 0x28b4433886d1162) (w 0x1b8e06f8393196a 0x264e3138a8b0725 0x21b44338a8b9162 0x375a5b4c0df145a)))) (q (q (q (w 0x215442c873f08a6 0x12c425b84a71062 0x113430445b78b6e 0x1a5c4a689210d32) (w 0x8403f849101fa 0x12ac2508a07089b 0x1e1c3a088a91c86 0x21b443188350f5e)) (q (w 0x16dc405885310ce 0x1b8c0c4817f16d2 0x16d41398675070a 0x39bc19c85f501be) (w 0x31d454581c08b6f 0x37c139818d030e 0x11340bb46e38b6e 0x1d44396813902ea))) (q (q (w 0x166c3b387530ebe 0x12ac2508de5095e 0x4544c98664889b 0x166c3b18abb02ea) (w 0x291c63a8de5089a 0x61c0c6818f0dc6 0x37c19c85f50b6e 0x2a9a19cce6f04e6)) (q (w 0x70445883cf0c4e 0x290468a444d98ea 0x39ec660839318ba 0x16de2ad844d0306) (w 0x28b43a080851c85 0xe142db8189123e 0x216439188528b6f 0x16dc418885510be)))))))) (q (q (q (q (q (q (q (w 0x156c37c860b0cea 0x1b8e40488168b6f 0x16dc6608d3f08a1 0x12fa2dbc55b0df2) (w 0x6340c3855b089a 0xce463585b7031e 0x113606f82731cde 0x12fc5238aff18e9)) (q (w 0x61c0c6818f089a 0x37c19c8c6b0b6e 0x37e1ca8e6f04e6 0x1d32139c0ed143d) (w 0x6f46714339810a 0x12fe503878c889b 0x334a06fce9d01bd 0x34c474345b781a2))) (q (q (w 0x166c4c88dfe8df3 0x222c6aa88848ebf 0x25470b475f8ebe 0x26460d08d0a923f) (w 0x264e3de88431605 0xf5c25389a7103d 0xe324d3ca2d01be 0x129c09d4a4786c6)) (q (w 0x88c5b04a8b945a 0xb440d0422386b6 0x5c553c35b06b2 0x2d8606f8a8a95ff) (w 0x49e071817d024d 0x1a9c1c682471929 0xcb423d86f3137e 0x228446f88b10666)))) (q (q (q (w 0x227e61c859b113e 0x2d825b4c17d1911 0x8b450c4c89973e 0x32244d34a198bea) (w 0x112c227889e934f 0x2d8244fc5330a5e 0xd624d3c9a702a2 0x2a9a5b0c7a505a2)) (q (w 0x2d8444f84a71066 0x2bfc37f4b6181be 0x269c06f8a8b16c2 0x8ac168835e95ff) (w 0x227c25388f496c3 0x269c0a787a50dfe 0x37c5458aff01be 0x269e28a84e8913f))) (q (q (w 0x223a545c07d14d9 0x25043c98b511bc6 0x194257fc28f112e 0x15442de8e690bba) (w 0x81c1178893111e 0xd6c17582b105a6 0x1f1461388c706b2 0x19d411181ed10fa)) (q (w 0x1f94444887f15fe 0xd541038c108ca3 0xa3c328870d05a2 0x393444b43558fca) (w 0x17042bd825e8ca3 0x100c447811f113a 0x1e4c28a84eb07f2 0x20b43f2828f17d2))))) (q (q (q (q (w 0x2224328881701be 0x20b41aa88170fca 0x217a08fc89f01be 0x145406c83f91532) (w 0x2fa47268793112e 0x37c41687e5051e 0xd5408f870d102e 0x37c44f882d1112)) (q (w 0x213455340d9973e 0x4ea06cc89f01b2 0x13c427583f91532 0xbee17d838a823f) (w 0x222406f811f1425 0x1e4a06cc89f01b2 0xb545a5411f8a2a 0x15ee2fa891e86ab))) (q (q (w 0x562328c15101b1 0xd320acc2950532 0xd943f2c17515e2 0x20b440b8793123f) (w 0x227c328814b01be 0x1c320a5c0d90266 0x36444f814b029e 0xd3408981588ca3)) (q (w 0xd9463a8be90716 0x19440a388170f26 0x20b417e814b0e1a 0x36409980df113e) (w 0x66c0ce861681b3 0x17541d481a28297 0x5665b0822b06be 0xd3a1afc3330989)))) (q (q (q (w 0x2e7c55344c5842a 0x227e11d86d48ca3 0x231236ec3a30db9 0x11844aa406780ce) (w 0xee42f38a5892ab 0x3c0a88a9494b3 0x2a9e0de8cc2952b 0x264a54ec3bf1539)) (q (w 0x119c4f949938bb2 0x6ac4c84aff877e 0xa6c55e4991834a 0x2d2e1bc89aa957b) (w 0x21825a8ce470e6d 0x2d863c2885b1696 0x2f5a57fc9b115fd 0x2fa61d683ab002e))) (q (q (w 0x1faa573cae712f5 0x21439743e387c6 0x1fdc07a87689823 0x322607a8a1e98eb) (w 0x6040c2875b0e72 0x28cc32d8a909927 0x152a65dc4451506 0x161c30f4d1788ae)) (q (w 0x17d41eb45878cda 0x355661383d69a33 0x1faa22bc45714a5 0x1a7a529c3e30612) (w 0x63c68b4dd7865a 0x379650e87649a2f 0x260a290c9030a41 0x71c39b4dff8126)))))) (q (q (q (q (q (w 0x260c3f54e178e8e 0x1eea721c093104e 0x2e0a72ec2cf043a 0x39741ac4b838dde) (w 0x2e0c6418e5d86b6 0x2eee0f18bba9cc3 0x5240a281a115dd 0x2d3a0a2cbbb1706)) (q (w 0x327a0a4c5f703ae 0x39044374b4f8bee 0x327e71089949707 0x310a720c2290341) (w 0x166c5a84e738502 0x2656147899496a3 0xe3a73dccd518e5 0x2a4c39b4e739ce6))) (q (q (w 0xcf619e83929d3b 0x310c16782a30f75 0x3a96481822b06ae 0x9fa033c06713b5) (w 0xb4418781a30062 0x35660188d589d4f 0x126a754c27b07ad 0x24144d04eab879e)) (q (w 0x3abe01981ea9d5b 0x2162758c53d0ce1 0x2db2759c7f11842 0x8743d64eb5836a) (w 0x3ae60428e569d6f 0x18243038247167d 0x12cc25c86f29d77 0xa0437283d68967)))) (q (q (q (w 0x19c275ec38d184e 0x157c2cb4cb7996e 0x14c420a86069d7f 0xde43c84ec18896) (w 0xa6c3a54ec3912a 0x3b1e128816e9d8b 0x10d46f380570d49 0x3c0864ec98a62)) (q (w 0x7c412f4ecb800e 0x9c0f88bda9d9b 0x98c13080bf00aa 0x9e175817902ee) (w 0x379c3538ab705f5 0x2f6e0fc8b3e85f7 0x383a767c68d1129 0x9c1c64e0f9d9a))) (q (q (w 0x2f40ba4027871e 0x171205ec0ef0232 0x49405b407980f2 0xd42092c07702d2) (w 0x9043534ecd8422 0xe2c0f78ab69da3 0x3a9c18b4ed3871e 0x17d411581d30626)) (q (w 0x17a44b683b09d4f 0x1744104ed58d26 0x3b5e04a812280bb 0xc540ef82d1033d) (w 0x18a44174ed9862e 0x3b760f085969db7 0x289a4d6c9ad1041 0x98c1eb4edf8272))))) (q (q (q (q (w 0x440058d109dc3 0x91c11f834e9a23 0xbb617683e29dc7 0x4f21f1c50915ad) (w 0x17dc0de83d70426 0x3b9604987ce827b 0x3b9e28f81850a8d 0x29ea774c2bb0619)) (q (w 0x5c00c4a7b93c2 0x1efc3c34eeb8026 0x193a776c8211016 0x1240654eef83a6) (w 0x23541c740cb91fe 0x64c666858e9de3 0x27a0c9c69319f6 0x1a4c0af409f8442))) (q (q (w 0x22ae45589e482bf 0xe4a779c18f1765 0x1be66608d3f0df2 0x6742e04ef58372) (w 0x287c3974ef78332 0x2aa655487509df3 0x19ca77dc3c70199 0x3bfe18b8efd93da)) (q (w 0x3c0647a8c7b1be1 0x3c0e03b8a0119b9 0x3c160948031015d 0x22b2783c9ff0275) (w 0x22c58b4f099222 0x3c360a68f069e17 0x2d2787cb390251 0x38c0888031190a)))) (q (q (q (w 0x4c4097820101d2 0x3c46023817d0ce6 0x244409780ed149d 0x5f404887f11e22) (w 0x2a1402388571066 0xa9412e87d6949f 0x132c500885f024a 0x207c52785350a76)) (q (w 0x1fc442b8833150a 0x14d4562412582fa 0x215c50080771c4e 0x30bc05745359066) (w 0x4cc63d8043149f 0x14ec50080770a6a 0x20cc713809102fa 0x3a4787453590ae))) (q (q (w 0x20cc0be854d190a 0x3c12562c04310ae 0x2b140b281630a6e 0x5f40998c7b0086) (w 0x58e42b88331c4e 0xd640b382f51619 0x1eb20b2c0b706b6 0x1240b280751e06)) (q (w 0x389c0be8bad0a6e 0x32120b2c8571066 0x5940b5854d01d2 0x2440be853502c6) (w 0x293a0b2c83310ae 0x58c29d8a0100ee 0x59402381250266 0x5f442b88331c4e))))))) (q (q (w 0x53404841258122 0x1f4536812882c7 0x38c088812e82cb 0x5960be804702ca) (w 0x5f40b28031025d 0x21540134165808e 0x207c29ac8310f56 0x24445bf453793fe)) (q (w 0x20cc03b8b5710be 0x207c092885310ae 0x14ee0b2849d13fe 0x14ec05b842102d9) (w 0x11c0be88571066 0x1f5a05bc16502c6 0x2dc14082a50a6e 0xb780fa))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,123160269013145),(1,548886),(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(15,79792682979110599140712462),(19,30225580753343826241011726),(29,71939646596776408078729384),(30,9187577560622870315190),(31,5354774034573095824041765148688390),(37,139104530284725),(45,76171514087164425658622131),(46,8265006119719191371840),(47,111611974123661),(49,1121530462668038296),(51,133603213631627),(52,914332989407846546),(53,15906463915),(54,61057026490673648194666635),(57,12953509935),(60,4908788834487560870160056357888114),(72,12483739734),(79,8781708621217057087630),(82,1139540463399272642),(83,123154966773782),(91,55012360499111805146226774),(94,48382269923347),(101,2821354642521776052110290101586552022348538001),(102,1089998668676251814),(106,14161469587),(108,9150621010532305518689),(110,63475173277808086433841299),(111,136354341593271),(117,91812375379982),(120,873798944970449034),(135,6979715089),(139,8486186877131357364311),(142,9298275991628773335127),(143,1139547059998621724),(145,8781492448434943303822),(146,8301854574623411282006),(147,5792966772361025167496),(157,12886425686),(158,1076487315742613515),(162,4929214862968680015745367277805713),(164,1121523314097250473),(165,7718191139),(169,130298637983791),(172,4827795385798770404393713549787270),(174,1115162498626862568999740453831568170053509146),(175,8966176092743834116266),(176,12215058479),(201,9150625516333640835238),(202,80273610948643),(207,873790146729820294),(208,873792345753075846),(209,873796743799586950),(210,124804368777350),(211,14905419600110310195234),(212,873791246241448070),(213,873793445264703622),(214,873797843311214726),(221,107214464712872),(224,1035930179346825318),(225,544992186337779753),(226,9298280542513172734119),(228,12215238808),(230,10846928735012546469894),(231,10847144907794660253702),(232,10847144912192706764806),(238,14942159963120948363279),(243,819750800968704134),(244,1035923583082487942),(245,1035927981128999046),(254,2434178864865653283477311055216692),(257,999910178286215256),(261,2170465435547780508135207559380998),(263,8966189605742276034694),(267,10994520702001000833034),(268,10994736874783114616842),(269,10994736881380184383498),(273,8412557571358463312011),(275,5838921775),(280,837765199746654346),(281,1053937981860438154),(282,1053944578930204810),(283,1053944579064422538),(289,94011465785358),(298,9335079445720152146073),(301,136904701452441),(302,66524816007215),(312,517972787932512298),(313,1237009),(321,468430991934283823),(340,12953428113),(352,11289668611578937106450),(353,11289920813158069854226),(354,282270278373146871828672757766),(363,66526963794007),(364,837769598330101906),(365,819738698823688242),(366,1089971177462849682),(367,1089973376486105234),(368,71937580309192385799610394),(374,1116998272919207993),(381,170159130066893476938941845739308423905314),(402,3691102215),(412,136349106503695),(413,1425423),(414,12952395818),(426,133605830877331),(431,66524815892497),(437,1121465033873432656),(448,2515266397298923014271456770277404),(449,1010196553185014907750503055410),(456,106114684493969),(461,2434136767347830231678982132613144),(462,9298167872247065698351),(472,1071985917487882413),(485,8275485592711739674375548742156298),(489,11677655095),(490,13423403142),(491,1425454),(497,76473487368722993485873356),(499,8634089657372602106050),(500,1139547611231731889),(501,133603213615258),(502,1071983720075436198),(506,9150404801458388541468),(511,1486246156249423882),(514,128656887865482),(521,1058448728716075162),(525,122059885224090),(526,1071985919098724522),(527,128108541313191),(530,435806883542358030672054009992),(550,752164366870970471),(552,9150593965844059193433),(555,8302034751047320412305),(556,1139540463063621810),(561,1522263958689046546),(562,1522279351851835410),(565,133055135768722),(572,1094503917571096746),(574,123157516845110),(575,8929278096044354322570),(576,1135041812513841332),(577,5838856217),(579,8302034749395301539980),(580,74960116241692341310070841),(601,123314123386405014953541657),(605,702630267856814166),(607,1035913683047768086),(610,481918149437112331),(615,16617317549041412627748213487919570978),(616,8781474434036165386382),(617,74961702850853658038632600),(646,1139536064882999490),(647,873798942822842502),(649,16980476061),(651,139104530211029),(652,73148424801902754744926417),(654,616563056637872157411526312093),(656,1139532215182966941),(657,873798943561179270),(666,387345305303375886),(674,1013431975908974737),(681,194620672491619),(682,194621209362531),(683,1026919682631098536),(685,15705358563),(686,16242229475),(687,16242262243),(699,9003105606937009897652),(701,1058442681200550027),(707,75264635376620353927921863),(724,13282196222757367775272),(728,128108541313192),(729,136355079848104),(731,7158178969947026382982),(737,16712007769),(738,1089970077414260850),(740,1071986469458231435),(754,71939757254709658328088714),(757,1425434),(758,12550815766),(759,130307833036972),(760,138554371571884),(794,563016481123033141),(795,13724918087124272185396),(796,8781690634851731644487),(797,13724936103172250435636),(801,9335174016363987919017),(806,9335110971469245931693),(807,8228121655819296432294),(808,7158178974346683564166),(809,1117027414004367540),(810,136905507012789),(811,1135043461982617780),(814,7121163854919699726416),(815,563013182521401386),(827,1121515061384069190),(831,1393954483208407668336018004288269117213179938),(843,14351864145614343323654),(844,130845172359183),(845,14499438098204019736582),(846,14647012050793696149510),(847,14315123789751604543522),(848,2312442300355490579888528234397714),(849,14942159955973048975366),(850,15089733908562725388294),(851,15089887040847405711394),(853,1053945129088696492),(854,3350793),(856,163425615864559321056148537350),(857,3318043),(858,8929215040155234287762),(859,14499591230488700059682),(860,14647165183078376472610),(861,14794739135668052885538),(862,3187043),(863,10884029392041627942946),(864,1004405532986228875),(865,3186987),(868,53199119357155448965939336),(871,3350827),(874,282280554095039643588122443794),(876,1004403334030155911),(877,3350835),(878,37480390175748646505087004),(879,2028399433919380983149711151349784),(880,819734303528910902),(881,1117015865373171770),(882,1040438178832842927),(883,3350845),(884,80273610948709),(885,139104932790485),(886,3285347),(887,102816082534539),(888,139104933011692),(889,15052993570294320398402),(890,14942313105852063088706),(892,1026926830463410351),(893,3187027),(895,1035908187906162790),(897,136354475475041),(898,307039356319737415769300418588),(900,1089951383434608754),(901,702641815480746012),(902,1116972981198831736),(908,1058448728514674830),(909,13282196222757367849000),(910,1053922586415644778),(913,307045703955139225257006268482),(915,125903880405126),(916,16040878255),(917,136355885244595),(921,130307833077937),(922,76473229087284363116740802),(930,810742502202146832),(938,810742502202212376),(939,68726658236513),(943,76170960747855221330026544),(955,122408203798455938494070850),(956,8966153550553756868782),(971,1522263958689046551),(972,1139547611231781084),(974,139101979648157),(976,837749804301860922),(978,864771402066083904),(980,112434676557185976996888658),(982,98967590600790),(984,1008886590141939808),(986,4464634542775027114045),(987,4612231017761222754369),(989,1026919683100868776),(991,35738087784477),(993,1035930179346759782),(995,1135036311264428207),(997,1135006073687965820),(998,869282697402212432),(999,15772401710),(1002,1139534415682797776),(1004,463924093771718670),(1005,1121530462131069129),(1007,15089828501748160110606),(1008,9335169523761758757043),(1010,100609340956698),(1011,9150620990736599302200),(1026,91816201085015),(1028,1008908579233275962),(1054,2454431560583041301546289728946210),(1100,13429788191944845393964),(1101,105564794388529),(1102,6510166086),(1103,2312442299146564760276648040136722),(1104,6980165667),(1105,136904701575369),(1106,1058457524204880006),(1107,842203920335069206),(1108,1117019166458323040),(1109,102816283287577),(1110,4362534929),(1111,1094503917638443206),(1112,66528238952536),(1113,1035907085978312785),(1114,1094503914618134703),(1115,74962182506742967994745030),(1116,599231896087876840161552269472),(1117,2515288693821595256373964144181282),(1118,463901001410535466),(1119,12550619179),(1120,102807558807566),(1121,100617059246215),(1122,133603213631658),(1123,4362534959),(1124,100613703032861),(1125,6752310054181652938822),(1126,130857723322563),(1127,481917598943272974),(1128,66526963753040),(1129,1117015865373098042),(1130,544984488548442160),(1131,544988886595018800),(1132,8965991420966902775942),(1133,6752197464743073595478),(1134,562985691509096496),(1135,66527366414392),(1136,79170608947215),(1137,3691192334),(1138,139104597393579),(1139,68723839295544),(1140,725165861937872960),(1141,995401079087431744),(1142,8412728728487013384346),(1143,247617025508219547944967749660),(1144,1044962122311065775),(1145,1139547611231568050),(1146,80273610948694),(1147,2176963522319282823190),(1148,86322065752122),(1149,1134987379708313724),(1150,164713282643592123120496281013406914592793),(1151,9335079445721964413122),(1152,1135037412252590240),(1153,2072805),(1154,107214867234971),(1155,14899970243),(1156,16980418780),(1157,1089950282311655439),(1158,8781442908839042203787),(1159,106114617548960),(1160,1116998272918667321),(1161,1040432131183337622),(1162,30790016974873),(1163,1117015865104736310),(1164,1121529912374952103),(1165,9150593972441799458873),(1166,120959836307539),(1167,824194469896364058),(1168,14315123807345938333762),(1169,139104933011672),(1170,106115422896301),(1171,16309330098),(1172,400868200960679950),(1173,12550815883),(1174,15369650290),(1175,8781708627814328426662),(1176,1062978718233223343),(1177,1139547611231699122),(1178,1094504467595583658),(1179,1139547611231748312),(1180,15101075609),(1181,1044962120432017583),(1182,1040432130981970062),(1183,1134992872366907451),(1184,68723839205405),(1185,8486340029205837258813),(1186,8929061886975671803965),(1187,8781492448434473517195),(1188,14161502355),(1189,130857387450534),(1190,66527366266918),(1191,783706608773414958),(1192,8634085096041432768608),(1193,1139547057717362845),(1194,19109680895795185690677187267669344262),(1195,8781492448984833335435),(1196,66524816048183),(1197,1035930179346415643),(1198,1035928531555983534),(1199,2040037),(1200,102816619372691),(1201,14831853648),(1202,2028404386283927211470834052063238),(1203,481918149437284378),(1204,563008782662639633),(1205,6494024117452704669832),(1206,139104060432587),(1207,2028404384168011861222355525255174),(1208,1139547610358915240),(1209,8389460045),(1210,481917598876090382),(1211,9150639008432972570679),(1212,100616455241779),(1213,563016481592983602),(1214,71939720181062681064751242),(1215,57179973885999),(1216,9298280542513306984598),(1217,463901001343385614),(1218,463924642386993199),(1219,1071985919098314891),(1220,53332220223571),(1221,66524816007216),(1222,1071952929722843179),(1223,16980344949),(1224,76171108344353298612043910),(1225,70726772624412777812230184),(1226,4362461226),(1227,139102986346675),(1228,1139477232688496696),(1229,1094496770007195795),(1230,517946946456313882),(1231,16980344941),(1232,14899765402),(1233,5369315345),(1234,563016481593065532),(1235,1139532765609566362),(1236,106113610383440),(1237,68726658138172),(1238,8265145753304180457519),(1239,68726658039856),(1240,1026944424931295426),(1241,7084252354570109820987),(1242,66528238952504),(1243,9039931536143424225474),(1244,9187505493132019597506),(1245,7084387452663326171179),(1246,8634112159971199967296),(1247,15089887047994768236578),(1248,16711876713),(1249,75264413894063490061377702),(1250,1058442130840731787),(1251,68723839295536),(1252,2028404386284037923462673126735878),(1253,8597209675625951494338),(1254,8965959893569615552647),(1255,1013431976446238880),(1256,1089973376687399081),(1257,1094477526070542490),(1258,1013431976714641568),(1259,1425563),(1260,6510280721),(1261,133603213631642),(1262,1094498969164882074),(1263,16980541665),(1264,130857454854339),(1265,1269782),(1266,5838684185),(1267,1094498968359362743),(1268,100617461899411),(1269,9664380943),(1270,14564253847),(1271,563016481593032760),(1272,1099011915513651410),(1273,1053964373361049804),(1274,68723839270941),(1275,16980476001),(1276,1013431976446304413),(1277,34760565358550211042435099),(1278,68726658187338),(1279,12953297049),(1280,8412728726838417309849),(1281,134702725243050),(1282,213009),(1283,3959660566),(1284,385050),(1285,105559626350606),(1286,1099011914909311159),(1287,59380540907593),(1288,7248551984),(1289,794716),(1290,1171478),(1291,7248609377),(1292,129207784300683),(1293,53332153073681),(1294,3691200537),(1295,180241),(1296,126458870759520),(1297,48384350666807),(1298,100616656593031),(1299,5838921754),(1300,12550750347),(1301,106114214789265),(1302,794712),(1303,56630755123222),(1304,14831853656),(1305,68727262240860),(1306,14832836705),(1307,68725986951197),(1308,1026921332435419304),(1309,68725987016733),(1310,842259447819993143),(1311,486447588393173007),(1312,134698295418968),(1313,66527366496326),(1314,1810529),(1315,35738087718957),(1316,1121515062860415036),(1317,56630755123255),(1318,139104932905141),(1320,9298276039463033012434),(1321,74960485185570012660121622),(1322,68917073752787108832157841),(1323,5838921742),(1324,76473561160204537420161218),(1325,544998784011919447),(1326,8191345224424454766619),(1327,56630755123282),(1328,1269774),(1329,136905506881717),(1330,1067476821644869837),(1331,122060555894859),(1332,136904701575337),(1333,14026637416),(1334,1237006),(1335,1026942224498704541),(1336,6510272526),(1337,1425559),(1338,616563056637872149712663191697),(1339,1121529913046130869),(1340,15772475614),(1341,1071984270166999240),(1342,47832514355250),(1343,133056679387341),(1344,76473745663678469782438082),(1345,6510313560),(1346,106114214731921),(1347,9298280542513172742311),(1348,91816201084998),(1349,1237135),(1350,616563056637872164009267445920),(1351,13623894033),(1352,68726658236496),(1353,573457),(1354,1089993169171865739),(1355,1089993170380030154),(1356,56631359103050),(1357,35737819283481),(1358,1090001416851521741),(1359,16712007797),(1360,12282282007),(1361,12282380423),(1362,1094503917571096749),(1363,1071953480082612263),(1364,702645110592208913),(1365,2150183021712667094620374800023562),(1366,1008908581582536800),(1367,950361788171845811),(1368,66526292623385),(1369,139103859081313),(1370,15089828501748159987722),(1371,123617277192009961460531234),(1372,2028456387322249135360833805762570),(1373,102265051070491),(1374,7248289809),(1375,133603213631654),(1376,1067478468093370536),(1377,127005875183751),(1379,1103507265045233832),(1380,1013431975707648145),(1381,990879889488969755),(1382,12507189738243388162054),(1383,15637946476),(1384,71939720181063231424790694),(1385,139104933011676),(1386,544999332492271641),(1387,8929278096048784048332),(1388,5369282607),(1389,145657470096019569166547312004427082432546),(1390,16980385909),(1391,5838921745),(1392,1581105),(1393,262473514573404318147650568258),(1394,12953297041),(1395,67103500249627421611810866),(1396,68727262240828),(1397,15906250832),(1398,6510166030),(1399,71938244396500788295458962),(1400,12281339927),(1401,139102986543277),(1402,116004383023126),(1403,1269777),(1404,16712106073),(1405,3959660558),(1406,837755302261776400),(1407,601709589665870998995495092418),(1408,63227757641747),(1409,309517956149306867213540851746),(1410,56630687957006),(1411,123709823844512),(1412,12549775387),(1413,297140974714950986839901093940),(1414,1026919682966642856),(1415,127005875314838),(1416,563016481593196636),(1417,66528238764073),(1418,1121515067021893786),(1419,14351864157160289263626),(1420,623996742166823858302160109778),(1421,1121529913046163637),(1422,136349643186256),(1423,11878801468),(1424,819754099772031030),(1425,1139531660124684344),(1426,75264044999737504878313617),(1427,6241755206),(1428,123615616849935886723506194),(1429,12470512452569527910470),(1430,2434178864865468816020628893401122),(1431,119305401016349),(1432,106114617417873),(1433,6044467583472009910183531433517066),(1434,12470521474612927840340),(1435,68727597441077),(1436,1237018),(1437,20605488368702659740253697723727413314),(1438,58830449516621),(1439,297137347494716228791800496162),(1440,563016481593188444),(1441,15089733908562725429254),(1442,8264979100321725612059),(1443,1058466872805515403),(1444,13623754766),(1445,563008783467946013),(1446,12550815901),(1447,1121523315976298665),(1448,6715263427703984365622),(1449,68725986951245),(1450,8781695141208057913538),(1451,9187505488733100589209),(1452,8389402653),(1453,1777761),(1454,20771621605574722358532351492748804162),(1455,139103993299117),(1456,9298212941230500397121),(1457,1035934029449674926),(1458,8120967255),(1459,139104932823221),(1460,8117346601489736605841),(1461,1026923531458674856),(1462,1089973926376145066),(1463,1090000867967975594),(1464,170161124192868125561281504387281610932290),(1465,1089993170380030027),(1466,284758249370278387237243076642),(1467,1121529911972421813),(1468,247605539200129040543652315146),(1469,1121529913046376658),(1470,9335169527061232910508),(1471,544988887131889720),(1472,66527366348848),(1473,1135035763991093344),(1474,75264561522086766211317954),(1475,139104932790453),(1476,819740898048262191),(1477,139104530170037),(1478,139104597393601),(1479,4243233079294842822703),(1480,1135044011537268916),(1481,111607343226967),(1482,6980116528),(1483,136903693828144),(1484,74962366992199753001402566),(1485,614085966415816481548637372512),(1486,2150183023526277184971203076702218),(1487,102816082509963),(1488,12953264273),(1489,6510313489),(1490,309521583849251543470790049826),(1491,15089733922307694616582),(1492,68725651284021),(1493,117269494144196338226946082),(1494,8412728729037172129949),(1495,35738087759897),(1496,12281454639),(1497,106114483224721),(1498,1089998115900416169),(1499,123314123386407213708361757),(1500,12550750365),(1501,8781690607368437637255),(1502,129205167055002),(1503,1094503917571219669),(1504,8781695141208057569449),(1505,133603213615274),(1506,133603213394067),(1507,1040428282691272873),(1508,12550750355),(1509,3154460689),(1510,1134992874514653270),(1511,14351864159359312551942),(1512,1103514961828012178),(1513,9298167878296594546762),(1514,873796744135131270),(1515,8966135548799832473746),(1516,563013732276863021),(1517,297137347494716231541116469282),(1518,68723839295505),(1519,127005875363990),(1520,6567734513308464062525),(1521,71938244391981243870298246),(1522,71939609680754869359984774),(1523,3154403342),(1524,133603750527158),(1525,138554371711148),(1526,79171347464273),(1527,1121530463070519464),(1528,97313691721775),(1529,136903694057520),(1530,1876088),(1531,136905574121561),(1532,68723436568605),(1533,517946396499173414),(1534,35737819275289),(1535,1135030259722166361),(1536,26391433494545),(1537,1071983720074961031),(1538,563016481593163832),(1539,385046),(1540,14026637360),(1541,136354475212888),(1542,2250768515762013560846),(1543,8486511180284925698087),(1544,85771570872335),(1545,562982392705753130),(1546,522480785875066930),(1547,1139547611231772898),(1548,139104597303507),(1549,3691372569),(1550,3154296849),(1551,1008889885857603631),(1552,463901001410535438),(1553,123154966773841),(1554,56630687907854),(1555,4362567727),(1556,68723839197213),(1557,1008906379337728054),(1558,563008783803490321),(1559,1171482),(1560,562985691509047338),(1561,11031450212346624032774),(1562,163425616307353245215308726278),(1563,8929021365024385925136),(1564,8121000024),(1565,8412584591307564245127),(1566,837768498281513018),(1567,864776894657552398),(1568,71938244446040934288015515),(1569,8781523980229606236330),(1570,8781523980229606236333),(1571,68726657777681),(1572,12953444497),(1573,9335169527061232910513),(1574,864790096045736000),(1575,824256600088977543),(1576,1071983720075149446),(1577,8966189605742276296870),(1578,126456722677824),(1579,8966189605742343676070),(1580,1053964372689502346),(1581,9335151482422194176171),(1582,139104597393580),(1583,130307833036971),(1584,71937949244090909535092874),(1585,544992186270933074),(1586,9335124487216131694765),(1587,1139539913509036205),(1588,102816082665626),(1589,15772401839),(1590,2250768520160596942870),(1591,1013431976446263389),(1592,102815948292235),(1593,1425430),(1594,125906296438807),(1595,9150625516330956480680),(1596,8486321992267675230262),(1598,7195099482442733838508),(1599,8781708649256550097071),(1600,8781690634856295686279),(1601,8781442908838773792903),(1602,8412728724089973784721),(1603,1071953480082710663),(1604,3691192337),(1605,102815948431382),(1606,136905574105255),(1607,6493974569610130817105),(1608,1067475718978773158),(1609,8301872591221211742263),(1610,66527702081584),(1611,14026547288),(1612,486447590205251631),(1613,999920077649698973),(1614,1094503917571219657),(1615,105562780327978),(1616,75264229494205887253414082),(1617,517972787932479526),(1618,76171477310779759725838392),(1619,1116992773347287094),(1620,9298276039463032750258),(1621,1117015863091470423),(1622,106114617516192),(1623,134704335896755),(1624,57181517570086),(1625,14295900304),(1626,136354475475033),(1627,1121515066753458342),(1628,1269807),(1629,563016481056235612),(1630,1053965468308422745),(1631,8929233021562488823895),(1632,12953444525),(1633,1071953480082833547),(1634,1089973376687440038),(1635,9335151508264073207980),(1636,20771215915288153484462613428554760226),(1637,123709823795354),(1638,1071984816164249742),(1639,1134990677303369817),(1640,127558382452825),(1641,7158178969947227742342),(1642,15503966383),(1643,139094462693424),(1644,3154329622),(1645,8412728714191080497306),(1646,7969808679346547925128),(1647,122056126210131),(1648,133048557821975),(1649,517972787999858726),(1650,6383294111765882871905),(1651,1134986279256858705),(1652,702640713217220636),(1653,71939831077705953421156518),(1654,1071953480081793039),(1655,11207573551),(1656,73148498426729119549341864),(1657,1135033558256771143),(1658,12282093703),(1659,463924643527843887),(1660,1121530459916198038),(1661,9150657044280012767398),(1662,1071983720075239593),(1663,1135043460975263849),(1664,66527366406182),(1665,139104597393589),(1666,14462490573459618586630),(1667,105562780606528),(1668,1121523862846480534),(1669,9298230999068712468650),(1670,1117025763930816617),(1671,1117021365884239977),(1672,589328374629706489465985630350),(1673,71939498851661743459262606),(1674,8486371567602402451558),(1675,8302034751047320739985),(1676,16040943662),(1677,15503990959),(1678,123709823729818),(1679,122057670385831),(1680,12550594707),(1681,1053945129424298158),(1682,16980476129),(1683,1134992877668802648),(1684,1000293334364073782189368819741),(1685,1135043461781430389),(1686,127005875372207),(1687,124806650757288),(1688,8412557571359201657000),(1689,1026919682631073959),(1690,133050571571281),(1691,7121285486199667286183),(1692,247606446115881703097323814922),(1693,99517682008208),(1694,9150404784419448447030),(1695,12953444521),(1696,15089733908563463725062),(1697,123615100178949695544115210),(1698,999920077112828061),(1699,8670811983992216232071),(1700,1090000867967713355),(1701,68915893003520062491336849),(1702,133603213631623),(1703,8412557571358731862166),(1704,8412557571358731853959),(1705,960671696029278924051612762146),(1706,11677474876),(1707,16711819465),(1708,8781474434036232544391),(1709,1058470170803429546),(1710,9298230999068712509610),(1711,2028374673607142817089751238328326),(1712,8780897904556331155471),(1713,1121523858282397746),(1714,122059884806219),(1715,127005875388591),(1716,8523422685585472848022),(1717,8781690634856765399174),(1718,56631426211878),(1719,20771641892936387919147812837428363298),(1720,123708011577497),(1721,544983387358937113),(1722,517946396499173398),(1723,1053941280395296874),(1724,100617059377302),(1725,102816082665619),(1726,47831910129681),(1727,100617462005907),(1728,122059884806241),(1729,139104933011688),(1730,10200997911),(1731,8633913996085943459883),(1732,1008905284121591904),(1733,589330187723269991831885373575),(1734,102264782405655),(1735,12215058455),(1736,1089950282312065105),(1737,1035926881885814886),(1738,3948067134974747607087),(1739,130305751867434),(1740,123314123386405015289085977),(1741,4966629423),(1742,56630687907887),(1743,47832514355238),(1744,136123914136696357036982884273683326713862),(1745,32439284244505),(1746,1139544311555645621),(1747,3221610534),(1748,35738154885145),(1749,265742617134940179),(1750,282281160218219465731658104847),(1751,90068884541281916531621932),(1752,1819518574713471015),(1753,1103488573884522677),(1754,1237039),(1755,274752016621166614),(1756,1139547611231731879),(1757,122601989398551),(1758,136903694819497),(1759,32989308665885),(1760,16711983320),(1761,563008783870550063),(1762,106114617442449),(1763,123708011569297),(1764,138555110088899),(1765,1117027412326547608),(1766,1103514962096447634),(1767,8744797145060078903469),(1768,102815948292142),(1769,3154329617),(1770,122408351372412926619615298),(1771,960678044181140015910979174434),(1772,9334921798841735151766),(1773,19949415999091713996111887),(1774,2434178864865468816027776591470626),(1775,1067450430144184464),(1776,810745251450986582),(1777,68726658179120),(1778,1008889885857603610),(1779,123315045737123898500644930),(1780,8120967241),(1781,837770148085809267),(1782,53332153016342),(1783,6979706897),(1784,102816485163155),(1785,10847144907794660253719),(1786,15637946537),(1787,76171514204267911507796148),(1788,74962182506741865060286606),(1789,123617129618052973334986786),(1790,563016481056284720),(1791,56628540203050),(1792,563016481593188412),(1793,1062978719843737770),(1794,102816284008587),(1795,1135043456009175137),(1796,5903665253400882323595),(1797,8781690634856362746022),(1798,8781690634856765464745),(1799,16949685328359529442341665865445228578),(1800,15033090129),(1801,1008875041779326993),(1802,42041886293348810070098561461151539345),(1803,8486322008206566809616),(1804,12550750230),(1805,2535600814892773518725530872250402),(1806,837753100084912186),(1807,702645111263797276),(1808,105562780344367),(1809,68726658236464),(1810,270248417060904986),(1811,68917073752772812697968785),(1812,136905574064281),(1813,16712106081),(1814,15772426415),(1815,9187573052624927580329),(1816,131407344877615),(1817,15033106518),(1818,1053939631262097546),(1819,68726658187306),(1820,136903761535062),(1821,563013732276903995),(1822,564568668182813981154997411985),(1823,9150449851749722759216),(1824,7158178969948368552070),(1825,8486367065094702358570),(1826,139103321825451),(1827,6979854353),(1828,47832715468825),(1829,564568668182777957857818312857),(1830,68723839295535),(1831,2029367053930761338907),(1832,1071953480082833423),(1833,1135044011536818345),(1834,12215058446),(1835,56630687440910),(1836,123708011577489),(1837,15101075613),(1838,8966144543353965183130),(1839,20771215915288153484462606280588328994),(1840,40380128150011786453273767090389729425),(1841,16980418785),(1842,8412728714191080497179),(1843,481918149437308975),(1844,112434676557185976996626482),(1845,12953395246),(1846,2535548808413768866215935795871778),(1847,12953510062),(1848,139102986281131),(1849,71938244446040384195797048),(1850,7158178974346951868550),(1851,70730425151817309387227184),(1852,1013431976445870237),(1853,15503966230),(1854,32989308600349),(1855,14966063190),(1856,8264983611621491540112),(1857,31339772698638),(1858,35737282363430),(1859,842273747579052207),(1860,544998784011919398),(1861,168799994745461830155495944966730982686754),(1862,16979828845),(1863,1139547611231772903),(1864,1053928081825685526),(1865,247610677356250354299502420008),(1866,138548129792015),(1867,8781708621766947348622),(1868,67128468243458542767206983551720685602),(1869,68726657769489),(1870,100065222377526),(1871,11677646863),(1872,1139544861445783746),(1873,1135009371148746766),(1874,5132051340522722422661778066759852),(1875,71031550081333810697674890),(1876,1071953479747092526),(1877,56630687973398),(1878,122058878435484),(1879,1035927981128999055),(1880,1121530462735163553),(1881,8486321976320796778510),(1882,1089973926376087722),(1883,6899893027719043416150),(1884,6912925713),(1885,2434141716387387666637115038695458),(1886,1040438178831933500),(1887,8929296117045101379750),(1888,6510190640),(1889,9298248970028995584061),(1890,1089950282311802929),(1891,8744747577974642131092),(1892,170157800778008366903696169689291595825158),(1893,10201784459),(1894,481917599077490714),(1895,1090000866960703602),(1896,123616354679158742884614178),(1897,123617277192009961124978722),(1898,1139539913307725997),(1899,8781492448434943303819),(1900,7158178974346683531402),(1901,9298023770806375309376),(1902,8781690634857772146863),(1903,47832715681821),(1904,95660733153294),(1905,59927343505434),(1906,15772401679),(1907,9335065933273478963345),(1908,517946396431925270),(1909,107212048482320),(1910,8265006138415385411640),(1911,8228121655819296432297),(1912,544984488548507696),(1913,123708011552913),(1914,869297544702107823),(1915,7181254691),(1916,85771570872342),(1917,1089998668675989575),(1918,136904768544919),(1919,1121523863920238758),(1920,6899897521420851265622),(1923,102265118728278),(1924,9150449851749722759185),(1925,14351864157160289263631),(1926,86322065907798)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2575812 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9a0b1c1251c65 0x19cc48841658126 0x4c2210c81f118e 0x58c24e804702fa) (w 0x81403b89ca8263 0x10843eb40ad815a 0xdc05682a50402 0x215c419812f0222)) (q (w 0x2dc02389ff02fa 0x38c0748163093a 0xe41fb40ad8262 0x1dc09781a9078a) (w 0x2d4057820100de 0x4c407480e3015a 0x20cc05b8163093a 0x2b6023817d10ae))) (q (q (w 0x39c0b58a3519b9 0x215c1ac8e5d05ba 0x2b40be812510a6 0x3c3402180090122) (w 0xd6c7808eb6815f 0x2b478680af0dde 0x31c447a40af8122 0x24403a816701c6)) (q (w 0x3c0205ac17d1e1a 0x1eb4073816700de 0x244056817d1e1a 0x301c3eb40b5816a) (w 0x1eb2057c0af01da 0x2de0be80e719ca 0x2dc0b58a350251 0x214c05a8043015e)))) (q (q (q (w 0x5f40928f0d015a 0x17643788860815b 0x26e433840af8bae 0x20cc569863d0a36) (w 0x132c3b140b590ae 0x310a05bc3210ce6 0xf52074c21d053e 0x2d545344035806a)) (q (w 0x44634985ad1066 0xb3c1ab82070b79 0x156442d80af0a9e 0x2f1a092c0911636) (w 0xe3414085bd040e 0x18f462e41298bb2 0x29e20b1c8610263 0xbea088c5590222))) (q (q (w 0x14bc22785d906ee 0x214c430849d0a66 0xe3c05b8d830ce6 0xa3c088885b184e) (w 0x7b441887ab10aa 0x3a4c2de41678b5a 0x4a41b9837713fa 0x58c1eb81ed0bb2)) (q (w 0x38bc5a7885b0a9e 0xcfc42a816707ae 0x1fc4048881f035e 0x216c623873e8253) (w 0x44443082810556 0x16b40948d830726 0x311c779873e8223 0x4a657089af1c22))))) (q (q (q (q (w 0x4a4430863d1719 0x49408887ad10b6 0x8946ae83928253 0x4a42ac85f31d1e) (w 0x49408887ad0122 0x57c31f8ca08253 0x17cc112803d0076 0x1c6a0afc55914f2)) (q (w 0xc7c35386050e2a 0x26bc613838f06e6 0x2d5c0314163851e 0x18f442b88331246) (w 0x2b4c37880b5084e 0x216c057816310c2 0x1f5c094881f02be 0x20cc3d588550122))) (q (q (w 0x19642b988570fe2 0x49408887ad0472 0x2d66238860815f 0x24d4094c6f110b6) (w 0xa04150824f0e7e 0x39746bd821d15de 0x4443d680af0bee 0x24442b8833024a)) (q (w 0x4460c78394815f 0x378c4298c470e7e 0x49642d898b103e 0x1cfc3c285f70289) (w 0xa3c14d89f507ae 0x244419881f1222 0x287a0a2c281015e 0x63c39f815f9b1e)))) (q (q (q (w 0xa040a28397031a 0x1fc4057885f024a 0x1e144ff8cb482c7 0x59e4298e1313b2) (w 0x6240c18cb50975 0x5141cb81670e7e 0x58c4298281015e 0x2bc42f87f1024a)) (q (w 0x34fc3d6412590c2 0x20cc2fb80e90096 0x63400041458122 0x1cfc14888c082c7) (w 0x2440498e550312 0xe5409281450fae 0x23d45dd873e828b 0xd641c7814f0536))) (q (q (w 0x8a40eb81930c32 0x31743d685f719aa 0x39cc140821d0096 0x17dc42f883311ae) (w 0x33542938853088a 0x217c40f825d07ae 0x244409280910fe2 0xe4a092c0af028a)) (q (w 0x19346d287ad19fa 0x20a2c5f30ab2 0x24543b181678a4e 0x5142ac8ca90562) (w 0xd642708624828b 0x29e40a283f7859e 0x97440f41458ab2 0x2bc42f87f1028a)))))) (q (q (q (q (q (w 0x5163eb8091024a 0xca43b181630729 0x217c3f881451222 0x2be0928a79015e) (w 0x516326824f0f8d 0x1eb40eb8e0b178d 0x2bc1158935028a 0x156453c85f307ee)) (q (w 0x39ca057c091024a 0x3a9440f81259222 0x20cc1158d0b182e 0x207a0b1c6930122) (w 0xfa405a44219c7e 0x3784151873f0842 0x2dc70840b58502 0x26bc1c786050b32))) (q (q (w 0x2de40f85d90fe2 0xbec2978b710a61 0x2dc14a8e7f141e 0x20c43d588550cb2) (w 0x207c2ec81ed0c16 0x1e14730873e816f 0x39cc4fa83530536 0x217c4888ca91316)) (q (w 0x1fc4419881f016e 0x2184349809110ae 0x216c05a88591a7e 0x2441fb81af02c6) (w 0x6bc09840b7815e 0x1086784881e8263 0x199425dc62718b9 0x4c442f89110b36)))) (q (q (q (w 0x216c05a80b70726 0x2bc42c81af02c6 0x49205ac09107ee 0x1eb4074881f043a) (w 0x20cc34983f7016a 0x3abc13c40b78122 0x173c09440e984f6 0xa046f0824f0e7e)) (q (w 0x1eb410e80b701d2 0x2bc04883f7016a 0x138c72e40b58d26 0x156c34988570762) (w 0x22d404840b78122 0x2de05b87ac824b 0x1084337861906ad 0x1cfc05b82a30402))) (q (q (w 0x156c11581251bc2 0x2de04880af016a 0x20cc11586931885 0x24405a80b70ab6) (w 0x2d5c49140b5815e 0x4966cc8530816f 0x1fc440f828f1841 0x2b8475941298fae)) (q (w 0x3a7c3eb85730252 0x34ec1218b6c8253 0x1cfc47082910726 0x216404880af0fae) (w 0x6240b040af8252 0x2be3eb80af072a 0x2bc40f828f0a69 0x2be3eb80930fae))))) (q (q (q (q (w 0x23fc094c4c908ad 0x166c6f7413194aa 0xb9c06086a082c7 0xa541c583070616) (w 0x2154121c38f0532 0x214a210c33f0f56 0x1d5c519843b18de 0x189c43085991522)) (q (w 0x38e433889230ce6 0x1d8c34a85f510b6 0x2d421089110642 0x24405787f110ba) (w 0x100449840b5903e 0x280c3d644218bce 0x342c2ae8a690ce2 0x2bc11585f51d6a))) (q (q (w 0x2fca22bc9110122 0x19c43138681070e 0x244422b885b0bb2 0x2d43058861103e) (w 0xc843b189111c72 0x285a05ac81f0fe2 0x14cc1cd83e5133e 0x13c427a84f9088a)) (q (w 0x2d4191883110aa 0x284c40f87f10642 0x391a22bc78510a6 0x32c70a45359382) (w 0x62c5c386710c92 0x14de29a873e8197 0x215c41984570196 0xc843b180b51c72)))) (q (q (q (w 0x2d6488881f0fe2 0x38e405a80ad0a6d 0x1fc448883210ec6 0xb9c18340b5903e) (w 0xe3c12082990702 0x1eac42a81550716 0x5da22bc675067e 0x4cc41887ab1e16)) (q (w 0xc1c18582b106b2 0x9041b882990d3e 0x1eac42a838b071e 0x207c05a84570f0a) (w 0x363a22bc0910fe2 0x1e1439f830b015a 0x21841c789f50536 0x1fc440f80b508ae))) (q (q (w 0x115e4ff8d8e816b 0x1cfc29bc1891b89 0x335c5d1453b9c26 0xa9c39f864d88a6) (w 0x14ec43083930502 0x1e146c7893910a6 0x2bc3f8830b08ae 0x235442f4457816a)) (q (w 0x1cfc325845313b2 0xa0415182a70f5a 0x14ee660839318ba 0xa041538bed135d) (w 0x216c29d88610726 0x2874584830c8a77 0x1fc449c87631b1e 0x115c29d88530122))))))) (q (q (q (q (q (q (w 0x2ef222bc0b5015e 0x14ee153873f15ee 0x20cc2fa822b1886 0x2d404880af08ae) (w 0x17d429d8278816b 0x6f404880af0456 0x34fc2ab4457816a 0xe540c489ea8a77)) (q (w 0x4cc0ba8d8f02ee 0x215c69f8e5c8d43 0x1bbe04880af0d42 0x87462e82f70a75) (w 0x17dc567858e8a77 0x17642de855110b2 0x21742af853b10c2 0xd641ad82070dde))) (q (q (w 0x24405788570d42 0x115c42d80b5037a 0x13c42938a5488af 0x132c0658b610a77) (w 0x2d82065c8571066 0x1a863c2886109f6 0x317442c86271829 0x1bbe2da81af14d2)) (q (w 0x165c6f0803504f9 0x21645c385f707da 0x16d42af885d0aa2 0xe3c2ff8530806b) (w 0x1bbc34682ff09e2 0x8742de87ad0bae 0x2bc3f88b6d040e 0x38e4048881f016a)))) (q (q (q (w 0x317217fc85d08ae 0xbfa377c1b50c96 0x2d40de80af006a 0x248c2da86ef1c72) (w 0x112c29840359c72 0x1a9c37a8bb705ff 0x12c425b8371034e 0x2dfc1c58299052a)) (q (w 0x215442f89111316 0x207c3f888310f56 0x494297471588ae 0x113c25c8532824b) (w 0x1a9c0928bb70e37 0xe2c14c829506e2 0xd43b183211536 0x20c43d588550e2a))) (q (q (w 0xd622b881f0fe2 0xa541c082e705b5 0xc8454d838b0532 0xd43c280ad0ec6) (w 0xcfc3f887ab10aa 0x19d422b881f0122 0xb6e14d864c806b 0x115c40f80350e7e)) (q (w 0x49438d82fa806b 0x2a6c7698299052a 0x1cfc05687630642 0x218435085d9185a) (w 0x20c43d58855006a 0x115c40f80b50fe2 0x13c0a140358b6a 0x5e41848175018a))))) (q (q (q (q (w 0xdcc0d386b31b1e 0x1d8c190838b13ea 0xcfc3f887ab10aa 0x207c14a82990122) (w 0x20cc29d412588ae 0x207c0568b6110ae 0x49454d414388ae 0x207c3f881430ec6)) (q (w 0xd442985b508ae 0xa6c623412590c2 0x207c43081250e7e 0x38e429a412588ae) (w 0xe3c48883210ec6 0x115c40f87f10536 0x1d8c05680ca8287 0x207c3f889110642))) (q (q (w 0x149c09840ad88ae 0x4c642b88330197 0x1fc46c788a71439 0x2b409887630122) (w 0x214c09281430e7e 0x1ed201ac5b5006a 0xe3a056c6270bae 0x8ac13c82811d06)) (q (w 0x6f438c807d0bea 0x115c40f803510b6 0x1fc404880af016a 0x13602686b0806b) (w 0x3502043c087004d 0x2460bb81790202 0x25ba057ca43104d 0xd3c0288021041a)))) (q (q (q (w 0x1bca05ac17502ee 0x1fe2092c49f094a 0x1bca098c7ff11be 0x25ba0a1c443087e) (w 0x7d400e824105e2 0x46c1c780bd0232 0xd9c34240bd82f2 0xa4c14b8dd685f7)) (q (w 0x13a2149c38d0716 0x1a7a034c4e500d2 0x19421c0c37b06fa 0x300c49e444382a2) (w 0x2f41c544578bee 0xaba29ac04f017b 0x14ee661827f012a 0x19da326c0ed1c31))) (q (q (w 0xf3c2a88a2f093a 0x1a861148e188cef 0x1ace40b83231005 0xd4238aca570ff9) (w 0x34fc3a2471b8576 0x623dacef51982 0x1f5e3498cc30db2 0x1d323f8c1d30d81)) (q (w 0xe3c19a8613153e 0x24ec3a487470aa2 0x230c01c8ea70e5a 0x8043f88019001a) (w 0xb443a587d70502 0xc4c55f83170562 0x663da81d30e76 0xe841d285bb1085)))))) (q (q (q (q (q (w 0x1f5e1f985b08f6b 0x126424d846f08c9 0x18de23d86368fe3 0x229e1b382fb0d02) (w 0x5da45ac361034d 0xc6c18f836312ca 0x5e41c7838d0202 0xd341b0869e9183)) (q (w 0x354a46ac173162e 0x23540ba8309179e 0x22c04788d59392 0xe3c4608363063e) (w 0x252462c48c1871a 0x275246bc00f029e 0xa6c60448e18302 0x147c0c085489223))) (q (q (w 0x236e08588da922b 0x2ae09680ab0255 0x4b626184c90e69 0x16c41dd83f300b5) (w 0x16e16382d31722 0x253a39ac5f518fd 0x24c616880ed180e 0x2c342a882011ac5)) (q (w 0x1cd413f827d0e3a 0x1a4c4a586ff1262 0x69418782c70562 0xea439382d30e12) (w 0x1c9e54582d10346 0x1bfc076867711e9 0x1c6438e86950bee 0xb4c384830f1262)))) (q (q (q (w 0x19de3938a8b05a2 0x2c342688a1f0031 0x3b416386d91ab2 0x257c349867719ea) (w 0x2544433401994e6 0x1c9e254872c8db3 0x125a498c4dd16dd 0x26ba4a4c52f19be)) (q (w 0x278c23f4951851e 0x6407682d105a6 0x25be35281248033 0x2eb456481851519) (w 0x146e28d8af29397 0x64187871918e5 0x66076867719ea 0x6400980070885))) (q (q (w 0x3142221cdb507ae 0x111461146778d26 0x28d61478e2293d7 0x216a527c76d0ee6) (w 0xd6a51ac861146a 0x8be349822f130e 0xb4c36081e1150d 0x110c18b4987858e)) (q (w 0x257c6b481c494e7 0x2a3622182d314e6 0x28d42418167149d 0x149c4d6448387ae) (w 0x2e441eb85990906 0xf5a241c2c705a6 0xe4c51ac2811b4e 0x2e442c4822f0906))))) (q (q (q (q (w 0xb1c16981bd03d2 0x261c54681af000e 0x3a020f4c443062e 0xe4c1ca8b0d1a96) (w 0x40db81af058e 0x254c0c8422f9982 0xe4c6ec8d4b0886 0x1eec69f8001072a)) (q (w 0x64611782c71206 0x31dc2298b8110e5 0x15ac43f88650e8a 0xf5c37c82a70546) (w 0xa0411782c700e6 0x8ac70144838726 0x64454684828df3 0x74c51c4191845e))) (q (q (w 0x1cc4a7422f9dea 0xc544958d210907 0x249411781911546 0xe4a492c1910626) (w 0x249403987dd1d0e 0x15442de41918322 0x249626a861e8fbb 0x8d2495c2a31ddd)) (q (w 0x330c13c864f119a 0x8d634982a303a6 0x175c1c982811421 0x9cc18a48cd93ee) (w 0x2c724a9c2f7129f 0x1dc2229c74d08a6 0xa9c1c8885f1c92 0xe4627d8ba30e9a)))) (q (q (q (w 0xe540c1817f08a5 0x205c44b83910f26 0x193a1c8c8cd0322 0xa8c0e989d11b92) (w 0x261e165831488a7 0x253a508c07d15f5 0x254c344494f8596 0x342c73b886c92a7)) (q (w 0xc5c18a8267038a 0x15744a9886f04e6 0xa044a7869310ce 0x253c1398bde929f) (w 0x36241c982a70e82 0x8d60c88cc1046a 0x2714165855f18ed 0x253e0f08d67196e))) (q (q (w 0x254e62480ed014d 0xe4c43682811929 0x2f7c17b886719f2 0x24ac6c48953062a) (w 0x330441b82350bae 0x99c685875e846b 0x23341c88281054e 0xb2c67c83930aba)) (q (w 0xc5c18a8bdf05ee 0x99e11a8cc10d26 0x1d1a3afc59b1729 0x8d41c8875f143e) (w 0x2e521c8c2a70502 0x14cc24e86730b32 0xe441408235088a 0xe461c9826701da)))))))) (q (q (q (q (q (q (q (w 0x17c41df84270d69 0x9a4032855f0ba2 0x253c03088cd18ee 0x230c09081ad196e) (w 0x99c0d882351982 0x1a4c4a586e51afe 0xe446b382cb03c2 0x38ac381823480c3)) (q (w 0x1846b382f7046a 0x28e2030c3950722 0x184660812192be 0x114c2288a2c835b) (w 0x8d46608191119a 0x34fc0d6406180c2 0xfa4662406180c2 0x18473741ad83f6))) (q (q (w 0x99e2248436846b 0x1cda1c8c3e117b5 0xfe44fe4451810a 0x1c6018c6088a7) (w 0x17c60f085f718a2 0x1ad61ec83dd0c05 0xc5466081d31a61 0x35f43c246e5862e)) (q (w 0x107a381c72f0ea2 0x298c32a831307e6 0x2bec38143f38596 0x19560bc8d8d083f) (w 0x6446918a7912b9 0x16a381c393058e 0xe4c5b187791ca6 0x110c117831280b7)))) (q (q (q (w 0x8be4af8cc10dca 0x2732372ca730625 0xeac4f340338066 0x34843afc1a1034a) (w 0x30544154779918a 0x22c2466c829104e 0x1924750492b894e 0x55c026494f8776)) (q (w 0x287c05180bf0206 0x1b92026ca05010a 0x121445c415783b2 0x15bc56041d98a8e) (w 0xfc42648542890b 0x149c6b380009173 0x257631e861e92a7 0x1de24e2c5f318ad))) (q (q (w 0xf0c4a7406780ce 0x253e2fb8bc08ef3 0x2a724e6c3c114b1 0x51437c4427884e) (w 0x293e4f08b54828b 0x562052c9030149 0x6ec68841598bea 0x29660cc8aaa8377)) (q (w 0x164a4aac3a312a9 0x16b40ed83171dfa 0x8ac2fa827a94e7 0x2a6e32c80d8951b) (w 0xf8a4e6c3b51399 0x19646524a9d8a4e 0x1ac40278a56953f 0x2aae0828eaa9547))))) (q (q (q (q (w 0x2afe02780230589 0x289c6cf8a7d06e2 0x3942560c38b14ae 0xdb45ec4ac58502) (w 0x2b8611a80de959f 0x37e570852701bd 0x1f40498e9707ad 0x2bbe042874495c3)) (q (w 0x37a579c90316d5 0x2ed20d6c1b1035a 0x2bde06f85ad1b06 0x6b2090c12101bd) (w 0x377c37841ad95ee 0x33041548cc50726 0x37c37281b5035e 0x27b42fb8ebe8553))) (q (q (w 0x6c45c389710596 0x2bde06f83170626 0x1f0a39fca1f0e7d 0x61c0c7873f145e) (w 0x1a239fc395093a 0x71464682d50c36 0x1cfc0768315062e 0x61c06f853f0a7a)) (q (w 0x24c20f4069872a 0x4841c9829f07ae 0x19cc49c83f31bea 0xe540c7818701be) (w 0x32c425f41c580d2 0x32dc18a81bd01da 0x16643388df705ee 0x61c0e280df0ce6)))) (q (q (q (w 0x2aea034c069072a 0x1d3a0e2ca05030e 0x714397841f9192 0xe540c7818700d2) (w 0x1ce46c68a1e80d3 0xe540c7893900d2 0x7162cc810e80d3 0xf5a29eca6d17bd)) (q (w 0x61c0c789390caa 0x21429e8395010a 0x107c39c406980d2 0x61c0c780690e5e) (w 0x33bc1eb4069872a 0x37c03486e503c2 0x16a20fc3930502 0x107c03480df045e))) (q (q (w 0x4846608cf080b7 0x37c1f481ad12e2 0x4841278d2480d3 0x1b9464681fb0c96) (w 0x37c02d839300d2 0x1a542c58672845f 0x377c34685390a7e 0xe540fd81e1031e)) (q (w 0x8bc02d80df0dca 0x107e0de8a3487d3 0x107c15481110559 0x44602d83e9035a) (w 0x192c57b8eb114f1 0x33040f083950242 0x37c1f481ad0222 0x16e1c9822f00b6)))))) (q (q (q (q (q (w 0x1846358af70241 0x6b402d8cc103c2 0x1a6737839300d2 0x9bc3818b0d1451) (w 0x2fd402d81910d2a 0xe4c37281fb0cb2 0x794241806901be 0x9bc3818b0d1792)) (q (w 0x2fd402d81910d2a 0x37c37281fb0cb2 0x17e2088c0690726 0x93c34681111262) (w 0x2c34090835b118a 0x7ec34a826f0e06 0xe4c03486e50322 0x16c06f865917ea))) (q (q (w 0x32dc3eb866e80d3 0x1a46fb89d105ee 0x39bc02d806119aa 0x44606f86e50626) (w 0x19645fa8c3b0725 0x18466a811107e6 0x64606f8e6f00b6 0x143c1c9829f18f9)) (q (w 0x34c08883f30322 0x335406f8313062e 0x446737805b00c2 0x16c0308d1f0725) (w 0x2882088c1111cde 0x3dc3b5419180b6 0x1e3442c89ff02f2 0x6b6034888b146e)))) (q (q (q (w 0xc5c17b8919150d 0x12740868671062a 0x1e142998f071982 0x6b472b8861146e) (w 0x444007800701be 0x64403983d7088a 0x37a086c08500d2 0x644222874906d6)) (q (w 0xf5c63580690e9e 0x16c11a810d00e6 0x74c69b812080d3 0x1a43728e6f1982) (w 0x1a67378c4901be 0x16c737806119a9 0x18fc2c3405b80d2 0x1a66ae827a80c3))) (q (q (w 0x1ce3ad8335102d 0x2f1a06fc17f121d 0x3a2086c94f0402 0x87c13f40e98442) (w 0x262088c69312fa 0xb12090c009001e 0x22a45cd419185ca 0x1acc3f441ad90da)) (q (w 0x1a345758392843f 0x8d664b842a845f 0x239a137c31b137d 0xd9c6d4427f8646) (w 0xab6150857a8553 0xfa615286931905 0x20621f9c1331779 0x107e49f877d06f2))))) (q (q (q (q (w 0x1752215c2eb1a51 0x23f2241c5cd090a 0xcbe25a84bd065e 0x157430b82b11225) (w 0x143a25ac60b0a9e 0x1fe229cc9e91186 0x16c01a453d820a 0x29dc01e413b8276)) (q (w 0x1664544403d8c82 0x102c1d08ae28b0f 0x14f22e6c4330b17 0x195624b8495079e) (w 0x379a29dc22d0a75 0x1ace29785330882 0x1a145d482450d3d 0x1c0e1c6838b03e6))) (q (q (w 0x296239fc3e51bcd 0xd341a580550476 0x5761ef815c8f87 0x1f5e04b80430d91) (w 0x147c77389d5136d 0x23f61038d489193 0x24c64138b811059 0x23fa026c04d0719)) (q (w 0x24e628f878b0f06 0x3aa249fc5ab11fd 0x253e349807d0126 0x5d40828a050e6d) (w 0x25f62578b2292e3 0x1d2a4dbcccd07ad 0x26da4f4c82b1c8e 0x1a4c0bc8c0700fa)))) (q (q (q (w 0x28d64b88034936f 0x146c293864907c5 0xf9a1f1cb5f0d16 0xd5c3958b5f0a36) (w 0x194c1db868d049a 0x9360da868b07c6 0x9321f1c28f0c0d 0x3914462424d8a12)) (q (w 0x16c3bf424d849a 0xf9e19483350ef6 0x4e402d891f1059 0x4ea28dc793102e) (w 0x146c3ff8653944e 0x146e3c988170272 0x14c429984a5176d 0x23166bc8d4e8e57))) (q (q (w 0x36aa1f3c3e70ea1 0x10442dd491f81fe 0x7c42bf4a6d8812 0x1544408457f83f2) (w 0x31e43fd4a899026 0x2bae644874a9577 0x10e44c185b919ed 0x17cc6294af7879e)) (q (w 0x2c8e366821a963b 0x26c25a7cab50249 0x276c3f54b558252 0x18a5b1ca5716c3) (w 0x18f405b89231372 0x2efc64e83c4816f 0x21e146808696d7 0x2f4a146c33511bd))))))) (q (q (q (q (q (q (w 0x1e325b7c8690db2 0x22325b8c88b06f2 0x221c44988951bfa 0xe761ce880a9703) (w 0x271c29885ff05f5 0x13614d804c971b 0x2a0e27984b11505 0x2e4660181e31bf1)) (q (w 0xcb419986610cfd 0x14b42fd8b108cff 0x2adc5d0877e8a5b 0x1e2467485fb0d02) (w 0x3b422fdc1f90eea 0x2e6e340860705d6 0x178c5d282e51d31 0x37542fd8b9b0bb2))) (q (q (w 0x198c0fc85a51bce 0x1e043ba87891162 0x17ee1f384f30c52 0x2e8e02d8dfb0ef5) (w 0x2c4c5cd877f0bc6 0x12dc2958de70cfe 0x1e043ba87890bf6 0x1dfa2fdc4f30c52)) (q (w 0x1df420f836d1746 0x2e6e33a87750f12 0xc225d1c9ef0f25 0xb9c3bd897b0f2e) (w 0x9043bf86a700b6 0x154c57489af156e 0x19944da85a7166a 0x3754490870f0df6)))) (q (q (q (w 0x129c25b852b1bce 0x13cc27b85fb1746 0x18a43c087750f12 0x3a622fdc7870f26) (w 0x26d42d38ba505ce 0xb9e2f186290cca 0xbac5cd833f06fd 0x1bd437382e70cfe)) (q (w 0x2c442f185e10de6 0x1e043ba8789134a 0x12dc173c6291466 0x17ec3c387930962) (w 0xdfc296866286ff 0x1e4c31487870bf6 0x184422f878486ff 0x2e9435387110aa6))) (q (q (w 0x269458882eb0bc6 0x28cc3c087750f12 0x199c33181f90c52 0x14b63c986291162) (w 0xa041c38d710efd 0xf7c3a886650c12 0x1e121efc4bd0b4a 0x26941ef82e70942)) (q (w 0xdfc3c986290a5a 0xe3433e8abc85cf 0x634397877f0536 0x244439743df8316) (w 0x1e0c3c58a550a92 0xf7c278867d0a4e 0x151c53f8a00897b 0x12f4574878f0a4e))))) (q (q (q (q (w 0x13c430587830f16 0x18a41bf82e707be 0x29fc3c744bd8f26 0x280421d89a90bb2) (w 0x1e0c3c585470a92 0x149c1ef84f10c16 0xb9c1bf84bd0efe 0x27bc257878485cf)) (q (w 0x1e4c17383e70ea2 0x233c45e8dac85cf 0x260c2aa437f8422 0x1a7c0d386bd03ba) (w 0x370c1bf82870516 0xa6c41441dd8422 0x45c433437f8e92 0xf7e2fb8edc822f))) (q (q (w 0x1f41368efb086d 0x1a45e1855c84db 0x8ac2fa8a8d1a26 0x1d946b9886c80d3) (w 0x1c9445344bd8fe6 0x30c44df860d0a5b 0x2ba42ec8c130b7a 0x26fc29645fb86ce)) (q (w 0x19fe18d88e68a5b 0x17ec30681fd0c09 0x11ec60985bd1862 0xbec207836715d2) (w 0xf8456d41fd8bb2 0x181418f840f03fa 0x2ba423d88dd135e 0x7f62ec82fb06ce)))) (q (q (q (w 0x12621f0c5b90865 0x118c35184370042 0xf941f08617018e 0x212c3e286f307ba) (w 0xd9c574847b10fa 0x205c10a85d905f6 0x154459f43e18e02 0x18041f083af167a)) (q (w 0x176429689bf05f6 0x1f1414a81a7102e 0x2a421d7c87d0532 0x26741d783e18286) (w 0x17ec4df852d0576 0x21f442587c503fa 0xbec1b38ae908f6 0x19fc40b888f0bb2))) (q (q (w 0x2045e742fb902e 0x1ae21d7c17902ea 0x16ec0cc80591666 0x1af436185550b7a) (w 0x166c14e86d10da6 0x2a4412081f70aca 0x14ca2dcc5d9135e 0x9822fdc5ff1c36)) (q (w 0x1d466345ff9216 0x2b2464288c9090e 0x121e28f85270a92 0x14743a5843b12d1) (w 0x1476424887b14ea 0x61c0c28ec51055 0x18365d789648c03 0x1f1a33fc0f7145d)))))) (q (q (q (q (q (w 0x1b4611585f51aba 0x634373cc1b0edd 0x13ba387c05b0ffa 0x3d460e4781951e) (w 0x21ac3c080010ede 0x16c3fe87e30e1e 0xe543a580db01ae 0x6245d9807881af)) (q (w 0x3d460387e280f3 0x16c3fe876f0e1f 0xb3406780d700f2 0x1c3c3fe407981a6) (w 0xa1434f40d380b6 0x81c1328261037e 0x5dc09b835b162e 0x21e442387c1180e))) (q (q (w 0x20c3c8805b0ffa 0xe540c4817f0e96 0xb8c3f180d30ede 0x1e602d807905ba) (w 0xd6403c8cb90fc5 0x374c5d0874a80f3 0x4cc03c40838fc6 0x238c3fe40798106)) (q (w 0x24c03c876f00b6 0xf6c49040798fc6 0x284c56c84750816 0x24c2228a2d15da) (w 0x5e40808177179e 0x21e442387c10126 0x1e440a805b0ffa 0x32cc28c40798fc6)))) (q (q (q (w 0x149c2a48a550a8e 0x20e43d8849031a 0x22342ff88fd0869 0x34d474d89010522) (w 0x22542a5874b1216 0x26c42848a010252 0x63429380830a0e 0x21ac373887b1092)) (q (w 0x1f8c02d87fd00f2 0x20e28a8d4480f3 0x34e2788a6715d9 0x211c3e0828f02c9) (w 0x1e441587e310f2 0x29845a484ee80f3 0x28dc0ae838a81af 0x1e20aec4fb1476))) (q (q (w 0xb6c435416598d6 0x741a182c4837f 0x46c184804f05e2 0x211c38a8a270232) (w 0x7625787fd020a 0x1a3208cc4111175 0x3d46db411b80d6 0xb365ea8412850b)) (q (w 0xb6e07686a100f1 0x1e442485b70e11 0x267c2df42f185b6 0x284c27884eb07f2) (w 0x223407681750266 0x16fa208c64d040e 0x13ac44a83f90bb2 0x284c09984f10822))))) (q (q (q (q (w 0x81c44680ed02ea 0xc438c44118c9a 0x3442094519806e 0x104428c870917aa) (w 0x34603c884905b6 0x211c0bc8abf02e9 0x2cc45d9842485b7 0x1e43a58c37031e)) (q (w 0xb40188273070a 0x34443582f1000e 0xbdc00c8b7c805b 0xd6c10e88e517a2) (w 0x24003807906b2 0xbc407681750266 0x42c3b7401982ca 0xc619183350ffa))) (q (q (w 0x1dbc139c1810a39 0x224c37287fd0642 0xe3c1bc87910062 0x1e46438281071a) (w 0x59444680d110d6 0xb441582f1006e 0x2a4201bc019112a 0xfe42168b851382)) (q (w 0x1764424887b0b7e 0x5e445f888d112a 0x21ac07681750266 0x34600c816501a2) (w 0x1edc4df84770285 0x2cdc0188a9f1522 0x3444498b811a1a 0x225401b85f70bb2)))) (q (q (q (w 0xbc4016882b0032 0x211c3e08165111a 0x20aa00cc07910f2 0x17dc170402d938e) (w 0xc609c836f00f2 0x4e41b782e100f1 0xde40a88950f22 0x2d4352859f07c1)) (q (w 0x2bec17484fd011e 0x30410a8ae91356 0xd341a78175111a 0xc444380370bea) (w 0x1e443c88470f82 0x1e4409c889506de 0x281461b4031902a 0x4e41408079138e))) (q (q (w 0x20543c888950062 0xc640a87911422 0x3b8c10c80c11865 0x280a01bc34f069a) (w 0x61c01840d18456 0x6fe29381be85c3 0x212443d8601090d 0x8741268eb485d3)) (q (w 0x2df40e986e4849b 0x31741ab8a031a62 0x1e44248ed885e3 0x1e443d82f10452) (w 0x3d416d830885e3 0x93417887fd0486 0x25141b283710032 0x32c174876f0f22))))))))) (q (q (q (q (q (q (q (q (w 0x5941c7829b0e96 0x21ec43c87c10a4e 0x492121c0791092 0x3f42488b29164e) (w 0x11145168a1302ea 0x217443c88470f82 0x5a216dc52710d6 0x2ac054849d1462)) (q (w 0xb6c09980ed024e 0x38c0be852710d6 0x1e404b80950e12 0x9ec03e81790153) (w 0x2352055c69300f2 0xd0c1c6808f052a 0x21e442387c1102a 0x13c0be83991056))) (q (q (w 0xc7c158835905b6 0x6f4099830b061a 0x5e4349807904fa 0x5f41cc882b142a) (w 0x124537412785b6 0x14e4037896b02d2 0x1ff426885c501ce 0x212443d8a15024e)) (q (w 0xb6c099869300f2 0x14e2037c0ab02fa 0xc542e282f51c12 0x1a4c03c884909a2) (w 0x33843fe40ab82fa 0x1bc07680a90156 0x1be3a582db0266 0x2a60de82c50619)))) (q (q (q (w 0x2b0404782050636 0x1ff40828179136e 0xfa4023870912c2 0x1e44ab8137108e) (w 0x2e84415885d0d26 0x2ae16d8139102a 0x1f404780a904f9 0x14e43fe810502f2)) (q (w 0x217405585c505c6 0x4e409b881512ae 0x211c3a5806f0f22 0xb6c34980791092) (w 0x364450d885c80df 0x1bc04e852710d6 0x30dc042801e80df 0x19cc4498ef10b4e))) (q (q (w 0x16641f286f30d5a 0x21e44238ec10c12 0x1274140811300f2 0x21ac298853308ea) (w 0x21aa00fc06f0a4e 0x7e00f8527088a 0x14cc0bc842f0931 0x217465f80f700df)) (q (w 0x7c3b7852710d6 0x28b42228928803f 0x21ac16d885d02e6 0x15542e0409d8a4e) (w 0x1c043f883cf0862 0x22341038ba70e22 0x5e4570894f011e 0x4fc42387c1013a))))) (q (q (q (q (w 0x7c622881510ba 0xb6c42480790d26 0x271c0df8894813b 0x20ac1ad874b102a) (w 0xa0414f82490542 0xb6c099801f013a 0x2760b2801f80f2 0x2a62054c20704ed)) (q (w 0x221c375885d16e6 0x127403c86950bee 0x7c29884f10a66 0x224c253885c8157) (w 0xe2a055c0ab0a66 0x26fc55b8ae905de 0x2ac1b58894824f 0x2a4c2dc4169911a))) (q (q (w 0x17dc2c68ae9078e 0x5a44498d0d0cb6 0xf940fb8de7024e 0x225454889af0b32) (w 0x1f042af888d0156 0x1e41298879108e 0x7c0b285310a66 0x59600f86948157)) (q (w 0x1e20b4c48b1d8d 0x17120dfc01f19aa 0x8163398b870b5e 0x2a6a055c4450155) (w 0xb216dc1df03c2 0xb601882e10c02 0xc60ba8c6d0715 0x21ec47f8bad1d85)))) (q (q (q (w 0xb86055886b1092 0x6043c883791d9d 0x1dbc26582e10a8e 0x224c1c6838f0642) (w 0x2ac435801f1316 0x26bc052889485d3 0x223442482810e66 0x2bac3b742f18876)) (q (w 0x21ac1b5c18d031e 0xbc617883970156 0x177c191831f1659 0x1a0c342838b08da) (w 0x13c417083c51752 0x21e43e08547139e 0x21ac00f884910f6 0xb86415888d0156))) (q (q (w 0xa6c6868b250e95 0x212443d89af1522 0x10ec0df80ab10d6 0x20ac44682e1070b) (w 0xbb433442e185e2 0x130426188931a1a 0x12740df80ab10d6 0x1d2c14d82e8872f)) (q (w 0xf14642842305d3 0x225447f8547072e 0x7c424887b05c2 0x20ac17e80ab10d6) (w 0x299417442e185e2 0x212443d83c5190a 0x32cc055886b003e 0x2ac43582e10a82)))))) (q (q (q (q (q (w 0x2052174c2f11056 0xc846d183091612 0x1e443b780f5143a 0x2ac43581850316) (w 0xbc441582e105d2 0x224c265876e85c3 0x21ac1c7898b0642 0x26c42a142e98156)) (q (w 0x21ac00f884910f6 0x1f32178c2e10156 0x2d2c4158dc51a6a 0x14fc5d688950f22) (w 0x212443d84f111fe 0x2234055886b00f2 0xdac2a4439785e2 0x2ac43582e1072e))) (q (q (w 0xc8429a436b803e 0x1dbc07a8a1d02f2 0xba414d874b0316 0xe5c2a4836b1056) (w 0x211c3e082f1093a 0x2ac435801f10f2 0x7444942e185c2 0x1e440c2851d10ba)) (q (w 0xe2c121889513ea 0x7c094876f0642 0x223417e80ab10d6 0x9cc3c8401d85c2) (w 0x2ac435801f06f2 0x9ce28f88e08253 0x9cc4a2824d0409 0x224c3b78129112a)))) (q (q (q (w 0xe3c4c582e90642 0x743a5829b071a 0x2ac435801f00f2 0x2baa00ec2e1111a) (w 0x237c24e81299a2e 0x2ac435801f0652 0x20ac17081bf110e 0x6347254205803a)) (q (w 0x934094876e849b 0xb841dc801d1056 0x212400f80ab10d6 0x814449412990f6) (w 0x74415824d0ede 0x2ac43582e10772 0x7643d8849003e 0xee400e89b90251))) (q (q (w 0x2124055886b05c2 0x355c686401d90f6 0x225400e843b1522 0x76170888d037e) (w 0x741dd83b91539 0x76055886b05c2 0x2254368802d1029 0x1574055886b00f2)) (q (w 0x27400e402d837e 0x224c146876e803b 0x212443d89b91402 0x6fc44380ab10d6) (w 0x743fe805b1056 0x355c052409d893a 0x10ec42486070bae 0x321426086ea814b))))) (q (q (q (q (w 0x21ec052829b0e96 0x20ac055886b1092 0x29600e87fd00b6 0xcd4094c2430715) (w 0x34344f480cb0ede 0x212443d80a51126 0x16c055886b1056 0x2960df801d0ffa)) (q (w 0x21aa102c33512f9 0x16c41580ab0252 0x1dba094c01d0ffa 0x166c19a89e90196) (w 0x2ac435884910f6 0x16c41581bf110e 0x2e12121c01d0ffa 0x21741e7843307f2))) (q (q (w 0x6fc443884910f6 0x224c3ea80ab10d6 0x21ac00f81290486 0x1f52094c0a50156) (w 0x294055886b003e 0x1dbc33f885c814b 0x212443d8d350196 0x6fc44380ab10d6)) (q (w 0x296052849d0252 0xcd43a58a550edd 0x224c5c08a9f0536 0x21ac00f884910f6) (w 0x1274052882b0156 0x743fe805b037e 0x26ac31b8ae88253 0x1f0409383870e4a)))) (q (q (q (w 0x29444a882b10f2 0x90e00e87fd00b6 0x20542cc80191301 0xcc412189c70c0a) (w 0x16c415801f0656 0x22542ec801d0ffa 0x1e4200cc659014a 0x641c789f50c02)) (q (w 0x223409484cb0ede 0x20ac055886b005a 0x225400e87fd00b6 0x2ac4358549014a) (w 0x141c04e4019803e 0x66055886b0032 0x22344e386d11029 0x11543a583850536))) (q (q (w 0x2ac4358079013a 0x16c41581bf0aba 0x29444a801d0ffa 0x17645f940198032) (w 0x2054368888d1702 0x20ac2ae8079138e 0x6fc00c80a5112a 0xb600e87fd00b6)) (q (w 0x13c40c28b4b0f21 0x21ac00f85430a96 0x6405288950156 0x20ac016829b0e96) (w 0x223400e87fd00b6 0x27603c81650bea 0x1e4437984ff1695 0x2a4423689f90b3a))))))) (q (q (q (q (q (q (w 0x49c04e843b190a 0xa642fa874b111a 0x6401681650536 0x16c41580a5112a) (w 0x6fc443801d0ffa 0x1e400f80ab10d6 0x211c43c887b1092 0x287c39d40198f82)) (q (w 0x33d4076850f012a 0x1c6440e82d117be 0x8ac1ab805b03c2 0x7e2cc826c803b) (w 0x18141a582470d3d 0x19a419b8351179e 0xa0406682070b32 0x6c64380391ab2))) (q (q (w 0xb7c18b87a505c6 0x784411881b0f46 0x359c15888030bee 0x3312016c05b003a) (w 0x359c00e81e10592 0xc5c765802c80f3 0xb608981e100f2 0xa04224801f0c11)) (q (w 0x9e400fc2a10e76 0x184a04ec22118c2 0xe0c302834b0cf2 0x16642a78351174e) (w 0x35640668597040e 0xa043d2801b0072 0x6d41718d2d0a76 0x1e416f83170362)))) (q (q (q (w 0x15cc40d87a3005a 0x200c2da85f703c2 0x7400c8d670562 0x3c04e402d80b6) (w 0x32dc53482df189a 0xb424e84af105a 0x207c6b385f703c2 0x24f2007c05b003a)) (q (w 0xb245868c4d003e 0x744e88d67104a 0x14ea00fc05b0fa2 0x7c16f81a3036a) (w 0x17dc0f0881d13a2 0x3c3ae88c31ace 0x34b402d87d1003a 0x24d2007c05b0fa2))) (q (q (w 0x8045868c4d049e 0x20944e282cb1a5a 0x3c6b381e100b6 0x1f42007c05b0fa2) (w 0x1f44134805b1a5a 0x27b465b401d80b6 0x3c2af83df03c2 0xc5c67d805b0fa2)) (q (w 0x2ed400e827d161a 0x157c2fb81e1104a 0x7602d87d1001e 0xc5c6698e0d190d) (w 0x7410e83531a62 0x17dc0f08825103a 0x16c3e8800f0abe 0x7602d87d11ace))))) (q (q (q (q (w 0x115c2fb81e118a1 0x1f4400e800f0abe 0x1a24417401d80b6 0x153c67586191c6e) (w 0x321c64080331226 0x9e466182070f4a 0x20a43e885f703c2 0x3e02d801d001e)) (q (w 0x99a00fc1c50e75 0xce49d802d878e 0x1cec3e88281003e 0x3e090800f00b6) (w 0x1cec15782010065 0x3c13e893d0492 0x16c3e885f703c2 0x3c042873a801f))) (q (q (w 0xb2c6b3400f80b6 0x1f4415082a5189a 0x34b4007801d00b6 0x83a007c05b0fa2) (w 0xfe44fd401d8be6 0x269c28a845d09d6 0x338c2fe825e803f 0xe655181748067)) (q (w 0x269203cc49d15a9 0x332c34b84f10702 0x4dc09a802508ba 0x5d40bc8ab10266) (w 0x1dec24c89ef066e 0x1e43cd87ed0fea 0x300203cc05b093a 0x24da04ec1c70522)))) (q (q (q (w 0x151a052cad3127e 0xd9c52440ab8a3e 0x4a658e80188243 0x77209bc2111cd9) (w 0x4dc15d82b30572 0xaec52e871a82cb 0x2f0c3228c5a837f 0xe4c151829f15e6)) (q (w 0xeb41d48734838b 0x2ef426e873483bb 0x136453c420f8d16 0x31745de820f0aba) (w 0x28d2107c1c50d16 0x4cc153824380b6 0x2bcc10782f706b2 0x3ad2107c3930546))) (q (q (w 0x16c0e2820f043a 0x71402d81c8838b 0x83e0e289d68393 0x1cda124cc0f0979) (w 0xf5c02d8bcb044e 0x624107835b040e 0xd40e281c9072a 0xe846cd41c580b6)) (q (w 0x15c456341c9873e 0x9362848cca841f 0x6212fc2530d55 0x142448342698c4a) (w 0x2bfc00c426d8a4e 0xa364e4834a84e7 0x99413082911c2d 0xa7e082803484cb)))))) (q (q (q (q (q (w 0x1702159c8f30031 0x62164c21507fa 0x188400c42d19952 0x20bc700882885bf) (w 0xba621d8b1285c3 0x40c07e8b4302ed 0x14bc0ba843d024a 0x208c40d87a30a62)) (q (w 0x2d8c0478d4085e3 0x14c4297843d024a 0xbc409981391006 0xbc6411881b0f46) (w 0x5cc6a08ded176d 0x3154595432b811e 0x1a940078701024a 0x5d451380fd0fd6))) (q (q (w 0x24c045808f0656 0x207c411881b0f46 0x200a19bc4f909ea 0x2bec52b813316c2) (w 0x207c305833702ee 0x208440f877f05e2 0x333433942f18a4e 0xd2e3498946866f)) (q (w 0xdae3498d130731 0x1f40de88f702f5 0x1a4c103827b04f2 0xa9415081ba82f7) (w 0xf7c1eb43818d26 0x6416988aa8707 0xe5e5218810870b 0xeee58c864713e1)))) (q (q (q (w 0x7cc15d831b0f85 0x1b604a806c87c3 0x6201ec5590079 0xb3c00c42cb8596) (w 0x10463208018859f 0x62211c6450031 0x188c00c44258c3e 0x115e2ac801888ab)) (q (w 0x157a236c8d90031 0x186400c448b8c16 0x12f630e8018895f 0x6216ec60b05b9) (w 0x119c00c44c18c7a 0x11ae305846a88cf 0x62234c4690031 0xb4c00c44c38c36))) (q (q (w 0x136631f801885a7 0x6216ac2d50031 0x182c2ae44f59232 0x13fe4f3801889fb) (w 0x6228cc9dd0031 0x1e6400c451d94a2 0x145e28b80188a6b 0x2b5a29dc8af0031)) (q (w 0x182c54b453f8c16 0x156653180188a83 0x622aec60b14fd 0x2c6c00c455f9732) (w 0x16be3058a868b4f 0x622dbcbc50031 0x182c69545b99266 0x17fe6a680188b8b))))) (q (q (q (q (w 0x62300ca0d0031 0x372400c46198de2 0x18763058b7c8c37 0x6230fc60b1895) (w 0x2ddc00c46219b06 0x18965eb80188c47 0x6231bca810031 0x2b4c00c463d9b4a)) (q (w 0x190649180188c7f 0x62322ca770031 0x11e400c46479d1e 0x19364cd801888f3) (w 0x622bbc5770031 0x12c00c465b954a 0x19e63058a9e8097 0x62341c60b1bed))) (q (q (w 0x36e400c468593e2 0x1aae30589d08d43 0x109a1aac3550031 0x182c54a44278c16) (w 0x1b9e72e80188d5b 0x332378cbe90031 0x274c00c40cd8c16 0x11fe305847e8e13)) (q (w 0x62387c60b16d9 0x24dc00c471592ba 0x1d2e3058bd08e67 0x62240c60b0901) (w 0x276c00c43f787ee 0x1e0649280188edf 0x623c8c60b1199 0x19c00c475f8ebe)))) (q (q (q (w 0x76630581d880cf 0x623cbc9270031 0x182c75a406180c2 0x1f065bd80188f33) (w 0x623e3cb8b0031 0xfac00c40b7816e 0x1f365b5801887d7 0x62305c60b1b99)) (q (w 0x29400c401d803a 0x1f564c38018814b 0x62178c2f10031 0xf400c43bb8776) (w 0xf644d8ee08033 0xe323f1cb5514a9 0x1a7c1b183490476 0xd2618f831b0602))) (q (q (w 0x391a1cec39d1041 0x39041ad47fd9152 0xa8400845b78b6e 0x17dc6fc4011854a) (w 0x8b42458c50902b 0x20960c68d849037 0xe4630383910c09 0x204c4088b8f0fd1)) (q (w 0x133e22784ce9057 0x211e3f582bb0f21 0x202a424cb8f0fd5 0x1c84734485d945a) (w 0x209c42488288e43 0x21ae15d8ecc9093 0x1dea43ccb5b0fe5 0x14442a0487b965e)))))))) (q (q (q (q (q (q (w 0x2af21dfc3bf0802 0x28043ac48878bae 0x1ffc3468205084e 0x149c01a87ef0fee) (w 0x8165ad87f30a12 0x363a446c4cb1b1d 0x1fdc34684271402 0x1fcc29385090fde)) (q (w 0x281c3f4489396b6 0x1dec10287eb038a 0x4f44aa42059126 0xf242c68497019a) (w 0x12643fc83c707a2 0x1fec2458a2f0cd6 0x101c21383bf0d0e 0x142444982051372))) (q (q (w 0x1fd45ad87f30a4e 0x12743f787f70f36 0x278c665413d806a 0x26e4283849708ba) (w 0xd424e87f70fde 0xefe51d87f2840b 0x20043bd849d040a 0x12741df4205827a)) (q (w 0x81444688010ef6 0x17f43404205827a 0x1fea1dfc3791282 0x1b7a213c55d1c02) (w 0xefc213837b06fa 0x1fd46c780f71402 0x1dec3f787f70f36 0xd469e866303f2)))) (q (q (q (w 0x200410287ff13de 0x20021bdc49d027a 0xbb21bec13d10f6 0x27bc69e875900f2) (w 0x1fcc1bd82050ffe 0x127409e880106fa 0x10ac2134079806a 0x1e450084070dea)) (q (w 0x126424b83dd08be 0x7e41be87f306f6 0x1ffc69e89ef0cc6 0xd409e8801040a) (w 0x1fb43cd87f50ef6 0x1e624e87ef0fee 0x13142a9413d93fe 0x81635e8697179e))) (q (q (w 0x1a0410285e30d3d 0xddc700420586ce 0x1b5c37686bb0aa6 0x18442ba82050582) (w 0x1e6c3fa849312f6 0x18a433181f90fda 0x40c24e89ef065a 0x38ec3f4420581fa)) (q (w 0x157422e8c9b0ff6 0xdee01a84950a4e 0x1bcc4778ab71349 0xf74102849708be) (w 0x101c09e87eb06f6 0x13245008035175a 0x1fdc3f6879b0fea 0x14a403c81550fde))))) (q (q (q (q (w 0x27bc314866303f2 0x396c176413d893a 0x127432c89ef027a 0x287c39b413d80f2) (w 0x149c1bdc9cb040b 0x1ffc26384cb1b1e 0x1e43f787f7027a 0x1fdc3f7837a827b)) (q (w 0x363c03c8527098e 0x11744f184e886f7 0x147c01a8d8f1562 0xdec3ff87590a4e) (w 0xdee03c813d1002 0x20041bd818104a9 0x1e43f787f7027a 0x115209ec87900f3))) (q (q (w 0x115c3c0437b8562 0xefe22e842486fb 0xbb2213c1851c79 0x1fe4098859b0cba) (w 0x1f3413941318ffe 0x1e43f787f70262 0x2b2421d83ef190a 0x61453a8e27194e)) (q (w 0x1fdc3f78527084e 0x4c428585488263 0x363a098c1850a4e 0x1cdc50f85470302) (w 0x1e409885270a16 0x142c1fc8d1c84e7 0xfbe14a86d485db 0x1fbc3fb8e651409)))) (q (q (q (w 0x57a215c1310e6e 0x4c439b842b0302 0x57e2858b068263 0x3322215c4570da1) (w 0x4cc48e44c583f2 0x132649c8690898f 0x3bb22aec38b1005 0x37cc18345759236)) (q (w 0x16ac399458d8612 0x15e406688268cbb 0x18242cc803d04ce 0x1cec22487d11c42) (w 0x336313837a807b 0x1fdc3f787e31d39 0x14c45938ae286f7 0x1fd4299849f094a))) (q (q (w 0x16d422280350fda 0x1fcc293837a8af3 0x180a1bdcd8f0af2 0x2824045842f006e) (w 0x1dec09c836f15f6 0x200451687f30262 0xde3f487ed0f36 0x11f429385091171)) (q (w 0x1fdc01b86470abe 0x12440818d8f0b6a 0xf3c3fc853b0b32 0xde1bd83c7006a) (w 0xdbe22f847b0c21 0xb721bdcccd0375 0xd640b582f5019e 0xef42b68a7a819f)))))) (q (q (q (q (q (w 0x252c40d8be285eb 0x202c70e885c8a77 0x391c2cc8cd08abf 0x19ae4d6800e8af3) (w 0x17235ec7270e81 0x20b202ec6bd0af2 0x26cc417457985c2 0x2e4c24146bd883e)) (q (w 0xd9426488828ddb 0x15bc2b883bd06ce 0x132637c83d6877b 0x6cc0dc895f0911) (w 0xef41c54727836e 0x313417e8727101e 0x1f460db81b90366 0x6dc0d9838b1899))) (q (q (w 0x28f43c5481b8372 0x398c3e5881b06f2 0x313417e87270fa2 0x6cc0dc81b70f5a) (w 0xf0c06a846a8e4f 0x149c2858c9a81ab 0x14fc50484c888d7 0xf0c1e084e90266)) (q (w 0x15c430080d50ade 0x30a462643c18ad6 0x6dc0d98e630f96 0x354235878b0372) (w 0x1fdc2b585710c02 0x26ac43b43c38e4e 0x13c41e183d70df2 0x11ac3c583790782)))) (q (q (q (w 0x180473187cb01aa 0x31342b785710ad6 0x6cc0dc81b70a4e 0x2fd206ac7270fee) (w 0x364c6f581bd1a02 0x1fdc2b6856b11e2 0x6e40db87ad0e4e 0xef46aa80d50366)) (q (w 0x6cc62680d5101e 0xe321e0c1b70372 0x6dc626880f077a 0xf0e0d980d50372) (w 0x1c1c20786330a01 0x26fc54889ab15d2 0xcb42cd887717f2 0x30c41038bf51c06))) (q (q (w 0xf5c4788d930716 0x1f2c15883c3051e 0xef41e08e630f2e 0x1c9c3fb80d5101e) (w 0x15bc2b685610ad6 0x6e40d98c4d0f66 0xea06ac529036e 0x15b40d9856b0be6)) (q (w 0x1e5c557892c877b 0xe3462643c18372 0xf0e0db81b90366 0x132619184a716fd) (w 0x3544328a451211 0xf5c14783c28c03 0x49c5078de68787 0x20e43d985610bb2))))) (w 0x313414c80d510ca 0x1c9e0db81b90366 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,123160269013145),(1,548886),(2,14794586003383372562438),(5,1026919682631073927),(7,127005874454574),(8,8412526042863006523531),(10,1026919682631073939),(12,1121525515335147634),(14,1058472917166243954),(15,5131999322557335861122395032477723),(19,30225580753343826241011726),(22,13354803214),(24,292766415130648598),(25,34760639186070445586989094),(26,1491030),(27,8670807484237389152279),(28,1764733061134334676477710600126470),(29,71939646596776408078729384),(30,490282290416566705422061797390),(31,5354774034573095824041765148688390),(37,139103925870706),(38,26297088352943291505066001),(45,1581239),(46,8265006119722882375767),(47,111611974123661),(48,75264155639667351533183090),(49,1121530462668038296),(51,842273745766760562),(52,623992812678263218750029684878),(53,15906463915),(54,61057211016662830317445259),(55,53332220239894),(57,9150422813657874776121),(60,1013429225384730678),(65,1139532765072941213),(67,3689646088054599073809),(72,15089733920108671377422),(78,56628540203025),(79,8781708621217057087630),(82,626472924034096136243490865266),(83,123154966773782),(84,792729752825872427),(85,9335065933273478987933),(86,9039972015756733325373),(87,8486367031561879601216),(90,17780452848009836217045239751548026898),(91,76473745596116227424010354),(94,2028458857761755621914343507148810),(101,9335079445720152088721),(102,115456573587507),(103,66497819980831275630149747),(104,1103511113872875695),(105,999883786181910542),(106,15369773248),(107,122059884199950),(108,9150621010532305518689),(110,63475173277808086433841299),(111,869290946961055897),(116,589330491578065396123341004968),(117,91812375379982),(120,873798944970449034),(134,1040455770481967273),(135,6979715089),(136,70730388533078430749868174),(139,8486511163792654278743),(140,2515288693821595278891962281033762),(141,139102986526891),(142,9298275991628773335127),(143,1139547059998621724),(144,9187451394952520015931),(145,8781492448434943303822),(146,123314123386405015691821122),(147,1012672735015357649503190843426),(148,1058472919313989746),(150,76473229087284363452235929),(152,123707273224246),(155,2535566149850446600698311792255010),(157,1523798),(158,119309226369078),(161,1837523629186359362),(162,8670987650767372279981),(164,1121523314097250473),(165,7718191139),(169,130298637983791),(171,1121499123834757255),(172,581900129672843494267743715462),(174,20771215915279992976898767254022496282),(175,123709554950301),(176,12215058479),(177,66527366078481),(178,309517352276665844811805614114),(179,14966702233),(180,74055451198996002899206298),(189,67404108485591896326234134),(200,282270278373169389826809610246),(201,9150625516333640835238),(202,80273610948643),(207,873790146729820294),(208,873792345753075846),(209,873796743799586950),(210,124804368777350),(211,14905419600110310195234),(212,873791246241448070),(213,873793445264703622),(214,74961887327292797087547488),(221,71939498793112199188775054),(223,67103500078485134052352042),(224,1035930179346825318),(225,544992186337779753),(226,16980123835),(228,548911),(230,10846928735012546469894),(231,10847144907794660253702),(232,10847144912192706764806),(236,74055119180125625220595827),(238,129205704024239),(243,819750800968704134),(244,76171514118675878886400139),(245,1035927981128999046),(254,170161124050871441018041038352705722384418),(257,999910178286215256),(258,100065222246422),(261,2170465435547780508135207559380998),(263,134702188298408),(267,10994520702001000833034),(268,10994736874783114616842),(269,10994736881380184383498),(271,9150449853955188408377),(273,8412557571358463312011),(275,5838921775),(279,139102986444880),(280,837765199746654346),(281,1053937981860438154),(282,71334740848004537191768152),(283,1053944579064422538),(289,12953190426),(292,614087780985137541250898649135),(294,139103322128538),(298,9335079445720152146073),(301,136904701452441),(302,66524816007215),(303,1053945129088679983),(306,8486322008206566834190),(307,4697759758),(308,124258908258418),(310,16980385987),(311,123616354697175890575892514),(312,517972787932512298),(313,1013409982253522998),(319,563016478237351991),(321,468430991934283823),(322,274752016621166617),(326,16616688734915927820970547124394606598),(329,117270269065080568549752849),(335,12214263831),(340,562985691509088281),(342,1058442131310518411),(345,1139547609016713330),(352,11289668611578937106450),(353,11289920813158069854226),(354,282270278373146871828672757766),(356,58830449238027),(357,100617462112370),(358,581890458266250536892253683846),(359,102816485367922),(360,9298276030114096889970),(361,102816619585650),(362,100617327632498),(363,66526963794007),(364,837769598330101906),(365,8191178623677325320289),(366,819754100241612915),(367,134155586650226),(368,76170960576705790703304764),(371,1116978477884399644),(372,114907086225449),(374,123705595478091),(376,1004408280489803840),(378,130857387729122),(381,74962034730071763123183671),(383,6510313549),(402,3691102215),(405,2028481148843523742933278383104015),(407,2454419176951112886146214660423705),(411,9187550524177672118414),(412,136349106503695),(413,1425423),(414,12952395818),(420,7869822533871926741820352751681559),(421,8228090126223186968715),(426,124257096065138),(431,66524815892497),(437,68916999835184433292640398),(439,517967839459205205),(445,71939683476728467378503822),(446,9003069580891253350514),(447,1053947875585507377),(448,68916999776635988869259406),(449,1040455772025577518),(450,842273743283347481),(456,297138254189013385769539436578),(459,8486340009964115378234),(461,2434136767347830231678982132613144),(462,9298167925031744307247),(471,14351864159359312510993),(472,1071985917487882413),(477,623996741871657937073822146674),(478,1058472921394495662),(479,134155586125907),(480,125906565120114),(481,1031429879461584956),(485,8275485592711739674375548742156298),(489,11677655095),(490,13423403142),(491,1425454),(495,1040455772025577647),(496,19109802622433807865576990167013924910),(497,59378997141551),(499,702645112874147868),(500,1004398935513636999),(501,102816485163122),(502,1071983720075436198),(503,2312442302471184555697872650436626),(505,129205167054875),(506,9150404801458388541468),(507,1017936123883069554),(511,1486246156249423882),(514,128656887865482),(520,136905640812658),(521,1058448728716075162),(525,122059885224090),(526,1071985919098724522),(527,1135009371148263485),(528,1139539912099848367),(529,139104664068210),(530,134155586912370),(531,68917073752784909808935057),(533,9298217486068189880434),(545,1121499123834839191),(550,752164366870970471),(552,100065222246415),(553,111608819703906),(554,134154512908402),(555,129208120270962),(556,1139540463063621810),(561,1522263958689046546),(562,1522279351851835410),(563,14295916658),(564,14161174642),(565,123709152518301),(566,7158178972145177116786),(572,1058472919582457970),(574,123157516845110),(575,8634076110285540769907),(576,1135041810433212531),(577,8781708649256550039720),(578,130304208887976),(579,626468390451578589096757665937),(580,74960116241692341310070841),(581,15705333875),(599,134705409581170),(601,123314123386405014953541657),(602,8375646064413279936594),(605,139103925796981),(606,124808731189362),(607,1035913683047768086),(608,139104933027954),(609,134704335839346),(610,170158631606395057595489506811661959766050),(611,120959835725851),(612,544988887064780855),(615,2028481146123219287888522199310370),(616,8781474434036165386382),(617,74961702850853658038632600),(620,136905641074802),(634,1121515066015146098),(638,15436898419),(639,1017928977057505394),(646,1139536064882999490),(647,873798942822842502),(649,16980476061),(651,139103322153074),(652,1017935575871864946),(653,136351925371000),(654,9298276030116244635762),(656,1139532215182966941),(657,873798943561179270),(662,20771621605574722358410737808524582946),(666,1139547610761887858),(667,106114617385105),(668,7158160958848662446218),(669,4827785466864061548877496284397683),(670,1035927976699158551),(671,8634076146573854212211),(672,999920077784039539),(674,1013431975908974737),(681,194620672491619),(682,194621209362531),(683,1026919682631098536),(684,136903694655602),(685,15705358563),(686,864793387063525432),(687,123157785804858),(698,74961665822245425962516576),(699,9003029023752843591794),(700,76171477274730071583096892),(701,1058442681200550027),(703,56631425966121),(707,128104312660038),(709,262473514905463728072156577862),(710,88859811129698100147765288),(723,1121520564580032626),(724,13282196222757367775272),(727,9298280535912747425907),(728,128108541313192),(729,136355079848104),(731,7158178969947227603058),(732,1139547610090455154),(737,16712007769),(738,1135043460908097651),(740,1071986469458231435),(742,32040223987483365243158598),(754,71939757254709658328088714),(757,1425434),(758,12550815766),(759,130307833036972),(760,8523413677836462317741),(765,2535600814892773415135042660007970),(767,102816619225202),(768,16980418752),(773,1103484175300837491),(774,16616688747295327807977961454347427846),(780,139104932954226),(781,138555109695602),(782,9335169522659562455155),(783,9335169522659562496115),(784,139104932921458),(785,1121511768487010418),(786,8338874179505261527154),(794,563016481123033141),(795,76473745632148872465236082),(796,8781690634851731644487),(797,13724936103172250435636),(798,1139534963089514610),(799,139104932823154),(800,139104932790386),(801,9335174016363987919017),(802,1121520564311597170),(803,1139547610694869106),(806,999920076105867378),(807,8228121655819296432294),(808,7158178974346683564166),(809,12482699290),(810,1035927975759634514),(811,1135043461982617780),(813,1058472919582482546),(814,9335174024612338540658),(815,563013182521401386),(821,8523404690978776735808),(827,1040455773703159942),(828,9298194907592080949304),(831,56630755123225),(833,76171514150200526522187891),(834,1099007517198532722),(843,14351864145614343323654),(844,130845172359183),(845,14499438098204019736582),(846,14647012050793696149510),(847,14315123789751604543522),(848,1139547610358800498),(849,14942159955973048975366),(850,15089733908562725388294),(851,15089887040847405711394),(853,837770147750289523),(854,999910180501151859),(856,163425615864559321056148537350),(857,15053106169082507100226),(858,7248355399),(859,14499591230488700059682),(860,14647165183078376472610),(861,14794739135668052885538),(862,9298023806543120015419),(863,10884029392041627942946),(864,1004405532986228875),(865,3186987),(868,53199119357155448965939336),(871,3350827),(872,1135036313881764015),(874,282280554095039643588122443794),(876,8634112177563386011744),(877,3350835),(878,37480390175748646505087004),(879,2028399433919380983149711151349784),(880,819734303528910902),(881,1117015865373171770),(882,136901748514982),(883,8412557566960416800882),(884,80273610948709),(885,139104932790485),(886,589330491430482431931530879063),(887,139104932937909),(888,107214867447922),(889,15052993570294320398402),(890,14942313105852063088706),(892,1062978719843836079),(893,3187027),(895,1035908187906162790),(897,117270416639048001968898082),(898,307039356319737415769300418588),(900,842273747041992818),(901,702641815480746012),(902,1116972981198831736),(903,842273197957398643),(906,1139547610090717298),(908,1058448728514674830),(909,517946396431958042),(910,1053922586415644778),(912,120897157294488381219569714),(913,307045703955139225257006268482),(915,69218087285670608926122033),(916,16040878255),(917,123314123386403915710349341),(921,1139547610493419634),(922,1058470170803527855),(927,1010196854862999930253693624386),(930,810742502202146832),(933,1103481976277581939),(938,810742502202212376),(939,68726658236513),(943,56524034345510701504708722),(951,102816619380850),(955,122408203798455938494070850),(956,139104932765890),(960,1099002568859426930),(968,70730646814484620961644594),(971,15369388146),(972,842273197487636595),(974,139101979648157),(976,837749804301860922),(978,864771402066083904),(980,112434676557185976996888658),(982,98967590600790),(984,1008886590141939808),(986,15704358979),(987,4612231017761222754369),(989,1026919683100868776),(991,35738087784477),(992,1121520566325100658),(993,2150183024130998385228195511517224),(995,139102986346610),(997,1135006073687965820),(998,71032915325061543570718834),(999,15772401710),(1002,100617461874802),(1003,435807790716356108556700885127),(1004,463924093771718670),(1005,1121530462131069129),(1006,517973337956999210),(1007,15089828501748160110606),(1008,9335169523761758757043),(1009,8412728729586524954769),(1010,100609340956698),(1011,9150620990736599302200),(1016,12470512452018630737938),(1022,9150621011625978109969),(1026,91816201085015),(1028,1008908579233275962),(1034,9150625516330419536014),(1042,1013416029835419671),(1045,579425458483194323611368767535),(1054,2454431560583041301546289728946210),(1059,579425458704555253046377447483),(1060,579425458704555252495883436079),(1070,123157785280570),(1077,4243233054552609906714),(1084,123159866425398),(1091,15905333265),(1100,13429788191944845393964),(1102,6510166086),(1103,2312442299146564760276648040136722),(1104,6980165667),(1105,136904701575369),(1106,1058457524204880006),(1108,1117019166458323040),(1110,4362534929),(1112,66528238952536),(1113,1035907085978312785),(1114,1000285777286429109445917474850),(1115,74962182506742967994745030),(1118,463901001410535466),(1120,30225580753349874091950114),(1121,100617059246215),(1122,8412557571358933221526),(1123,4362534959),(1125,6752310054181652938822),(1128,66526963753040),(1129,1117015865373098042),(1130,136123914217843328727649065152279419633670),(1131,128657760149651),(1133,824242854582894678),(1135,66527366414392),(1137,3691192334),(1139,68723839295544),(1140,725165861937872960),(1141,995401079087431744),(1142,8412728728487013384346),(1143,247617025508219547944967749660),(1144,1044962122311065775),(1146,80273610948694),(1148,86322065752122),(1149,1134987379708313724),(1153,2072805),(1154,107214867234971),(1155,14899970243),(1158,8781442908839042203787),(1159,106114617548960),(1162,9335065933272942092441),(1163,1117015865104736310),(1165,9150593972441799458873),(1167,391845606865551379),(1168,14315123807345938333762),(1173,544999333499248727),(1175,8781708627814328426662),(1176,9150620994032718315568),(1182,1040432130981970062),(1184,68723839205405),(1185,8486340029205837258813),(1188,8191047976401876213782),(1189,130857387450534),(1190,66527366266918),(1191,122607359049743),(1192,563008782662639663),(1193,1040454121751462041),(1194,2332724718724998253256490438705158),(1196,66524816048183),(1197,1035930179346415643),(1199,2040037),(1200,102816619372691),(1201,14831853648),(1203,481918149437284378),(1206,139104060432587),(1207,16617317561422626556905373725637033990),(1208,100065222516762),(1209,8389460045),(1210,481917598876090382),(1211,9150639008432972570679),(1212,100616455241779),(1213,563016481592983602),(1215,57179973885999),(1217,463901001343385614),(1218,463924642386993199),(1220,53332220223571),(1221,66524816007216),(1222,1071952929722843179),(1223,16980344949),(1224,76171108344353298612043910),(1225,70726772624412777812230184),(1226,4362461226),(1227,139102986346675),(1228,1139477232688496696),(1232,14899765402),(1233,5369315345),(1234,563016481593065532),(1235,1139532765609566362),(1237,68726658138172),(1239,68726658039856),(1240,1026944424931295426),(1242,66528238952504),(1243,128108071297046),(1244,9187505493132019597506),(1245,7084387452663326171179),(1246,8634112159971199967296),(1247,15089887047994768236578),(1249,75264413894063490061377702),(1251,68723839295536),(1252,2028404386284037923462673126735878),(1254,1139544861915750605),(1255,1013431976446238880),(1258,1013431976714641568),(1260,6510280721),(1263,16980541665),(1264,130857454854339),(1265,1269782),(1266,5838684185),(1269,15033565265),(1271,563016481593032760),(1273,1053964373361049804),(1275,16980476001),(1277,34760565358550211042435099),(1278,68726658187338),(1279,12953297049),(1281,134702725243050),(1282,213009),(1283,3959660566),(1284,385050),(1285,105559626350606),(1287,59380540907593),(1289,794716),(1291,7248609377),(1292,129207784300683),(1294,3691200537),(1295,180241),(1296,126458870759520),(1297,48384350666807),(1298,100616656593031),(1299,5838921754),(1300,12550750347),(1301,106114214789265),(1302,794712),(1303,56630755123222),(1307,68725986951197),(1308,1026921332435419304),(1309,68725987016733),(1311,486447588393173007),(1312,134698295418968),(1313,66527366496326),(1314,1810529),(1315,35738087718957),(1317,56630755123255),(1318,139104932905141),(1319,1071984270166999257),(1321,74960485185570012660121622),(1323,5838921742),(1324,262473513392659557448776220682),(1325,544998784011919447),(1327,56630755123282),(1328,1269774),(1332,136904701575337),(1333,14026637416),(1334,58830449418317),(1335,1026942224498704541),(1336,6510272526),(1337,1121523315976364201),(1338,616563056637872149712663191697),(1340,15772475614),(1341,1071984270166999240),(1342,47832514355250),(1345,68727597703253),(1346,106114214731921),(1348,8634112156672665083962),(1349,1237135),(1352,68726658236496),(1356,56631359103050),(1357,8486502173637977514081),(1360,12282282007),(1363,1071953480082612263),(1364,702645110592208913),(1365,56630687973431),(1366,1008908581582536800),(1368,66526292623385),(1369,139103859081313),(1370,15089828501748159987722),(1371,123617277192009961460531234),(1372,2028456387322249135360833805762570),(1373,8634112154473641828406),(1376,282276625528906304456585830429),(1377,127005875183751),(1378,1071952929722081295),(1381,990879889488969755),(1382,12507189738243388162054),(1383,563013732276854829),(1384,71939720181063231424790694),(1386,544999332492271641),(1388,5369282607),(1390,16980385909),(1391,5838921745),(1392,1071985915743019023),(1394,12953297041),(1395,67103500249627421611810866),(1396,68727262240828),(1398,6510166030),(1399,810742502202146831),(1400,12281339927),(1402,116004383023126),(1403,3948067150367910387726),(1404,16712106073),(1405,3959660558),(1406,837755302261776400),(1408,63227757641747),(1409,309517956149306867213540851746),(1410,56630687957006),(1413,297140974714950986839901093940),(1414,1026919682966642856),(1415,127005875314838),(1416,563016481593196636),(1417,66528238764073),(1418,1121515067021893786),(1419,14351864157160289263626),(1423,11878801468),(1424,819754099772031030),(1425,14905446625006609326090),(1427,6241755206),(1428,123615616849935886723506194),(1429,12470512452569527910470),(1432,106114617417873),(1435,68727597441077),(1436,1237018),(1437,20605488368702659740253697723727413314),(1438,58830449516621),(1440,563016481593188444),(1442,8264979100321725612059),(1443,1058466872805515403),(1445,563008783467946013),(1446,12550815901),(1447,2028481147634597968372238003585034),(1448,6715263427703984365622),(1449,68725986951245),(1451,9187505488733100589209),(1452,8389402653),(1453,1777761),(1454,20771621605574722358532351492748804162),(1455,139103993299117),(1458,8120967255),(1459,139104932823221),(1460,8117346601489736605841),(1463,76170960747899201392476234),(1464,9298194926832661831741),(1466,284758249370278387237243076642),(1468,247605539200129040543652315146),(1473,1135035763991093344),(1475,139104932790453),(1476,819740898048262191),(1478,563003285909807163),(1479,4243233079294842822703),(1480,9150657044280012824711),(1481,111607343226967),(1482,6980116528),(1483,136903693828144),(1486,2150183023526277184971203076702218),(1487,102816082509963),(1488,12953264273),(1491,15089733922307694616582),(1493,117269494144196338226946082),(1495,35738087759897),(1496,12281454639),(1499,123314123386407213708361757),(1500,12550750365),(1502,129205167055002),(1508,12550750355),(1510,1134992874514653270),(1511,14351864159359312551942),(1517,297137347494716231541116469282),(1518,68723839295505),(1519,127005875363990),(1520,6567734513308464062525),(1521,71938244391981243870298246),(1522,71939609680754869359984774),(1523,3154403342),(1525,138554371711148),(1527,1121530463070519464),(1528,97313691721775),(1530,1876088),(1531,136905574121561),(1532,68723436568605),(1533,517946396499173414),(1534,35737819275289),(1535,1135030259722166361),(1538,563016481593163832),(1539,385046),(1541,136354475212888),(1542,2250768515762013560846),(1543,8486511180284925698087),(1544,85771570872335),(1548,139104597303507),(1551,1008889885857603631),(1552,463901001410535438),(1554,56630687907854),(1555,4362567727),(1557,1008906379337728054),(1559,1171482),(1560,562985691509047338),(1562,163425616307353245215308726278),(1564,8121000024),(1566,837768498281513018),(1567,864776894657552398),(1568,71938244446040934288015515),(1570,8781523980229606236333),(1571,68726657777681),(1572,12953444497),(1574,864790096045736000),(1575,824256600088977543),(1576,1071983720075149446),(1578,126456722677824),(1580,1053964372689502346),(1582,139104597393580),(1583,130307833036971),(1585,544992186270933074),(1586,9335124487216131694765),(1587,1139539913509036205),(1588,102816082665626),(1589,15772401839),(1593,1425430),(1594,125906296438807),(1595,9150625516330956480680),(1602,8412728724089973784721),(1605,102815948431382),(1607,6493974569610130817105),(1608,1067475718978773158),(1609,8301872591221211742263),(1610,66527702081584),(1612,486447590205251631),(1615,105562780327978),(1617,517972787932479526),(1621,1117015863091470423),(1622,106114617516192),(1623,134704335896755),(1626,136354475475033),(1627,1121515066753458342),(1628,1269807),(1629,563016481056235612),(1630,1053965468308422745),(1632,12953444525),(1636,20771215915288153484462613428554760226),(1637,123709823795354),(1639,1134990677303369817),(1640,127558382452825),(1642,15503966383),(1644,3154329622),(1645,8412728714191080497306),(1649,517972787999858726),(1651,1134986279256858705),(1652,702640713217220636),(1654,1071953480081793039),(1657,1135033558256771143),(1658,12282093703),(1660,1121530459916198038),(1661,9150657044280012767398),(1663,1135043460975263849),(1665,139104597393589),(1666,14462490573459618586630),(1667,105562780606528),(1668,1121523862846480534),(1669,9298230999068712468650),(1671,1117021365884239977),(1674,8486371567602402451558),(1675,8302034751047320739985),(1676,16040943662),(1677,15503990959),(1678,123709823729818),(1683,1134992877668802648),(1686,127005875372207),(1687,124806650757288),(1688,8412557571359201657000),(1689,1026919682631073959),(1692,247606446115881703097323814922),(1693,99517682008208),(1694,9150404784419448447030),(1696,15089733908563463725062),(1697,123615100178949695544115210),(1698,999920077112828061),(1699,8670811983992216232071),(1704,8412557571358731853959),(1707,16711819465),(1708,8781474434036232544391),(1709,1058470170803429546),(1711,2028374673607142817089751238328326),(1712,8780897904556331155471),(1714,122059884806219),(1717,8781690634856765399174),(1718,56631426211878),(1719,20771641892936387919147812837428363298),(1722,517946396499173398),(1723,1053941280395296874),(1724,100617059377302),(1727,100617462005907),(1728,122059884806241),(1730,10200997911),(1731,8633913996085943459883),(1732,1008905284121591904),(1733,589330187723269991831885373575),(1734,102264782405655),(1735,12215058455),(1737,1035926881885814886),(1738,3948067134974747607087),(1739,130305751867434),(1742,56630687907887),(1743,47832514355238),(1744,136123914136696357036982884273683326713862),(1745,32439284244505),(1748,35738154885145),(1751,90068884541281916531621932),(1752,1819518574713471015),(1753,1103488573884522677),(1757,122601989398551),(1758,136903694819497),(1759,32989308665885),(1760,16711983320),(1762,106114617442449),(1763,123708011569297),(1765,1117027412326547608),(1767,8744797145060078903469),(1768,102815948292142),(1773,19949415999091713996111887),(1774,2434178864865468816027776591470626),(1777,68726658179120),(1778,1008889885857603610),(1779,123315045737123898500644930),(1780,8120967241),(1781,837770148085809267),(1782,53332153016342),(1784,102816485163155),(1789,123617129618052973334986786),(1791,56628540203050),(1792,563016481593188412),(1793,1062978719843737770),(1794,102816284008587),(1795,1135043456009175137),(1799,16949685328359529442341665865445228578),(1806,837753100084912186),(1807,702645111263797276),(1808,105562780344367),(1810,270248417060904986),(1811,68917073752772812697968785),(1812,136905574064281),(1814,15772426415),(1816,131407344877615),(1818,1053939631262097546),(1819,68726658187306),(1824,7158178969948368552070),(1825,8486367065094702358570),(1827,6979854353),(1828,47832715468825),(1830,68723839295535),(1831,2029367053930761338907),(1835,56630687440910),(1836,123708011577489),(1839,20771215915288153484462606280588328994),(1843,481918149437308975),(1844,112434676557185976996626482),(1845,12953395246),(1848,139102986281131),(1850,7158178974346951868550),(1852,1013431976445870237),(1853,15503966230),(1854,32989308600349),(1858,35737282363430),(1860,544998784011919398),(1861,168799994745461830155495944966730982686754),(1862,16979828845),(1864,1053928081825685526),(1866,138548129792015),(1869,68726657769489),(1872,1139544861445783746),(1873,1135009371148746766),(1878,122058878435484),(1884,6912925713),(1885,2434141716387387666637115038695458),(1886,1040438178831933500),(1888,6510190640),(1892,170157800778008366903696169689291595825158),(1898,1139539913307725997),(1899,8781492448434943303819),(1900,7158178974346683531402),(1901,9298023770806375309376),(1903,47832715681821),(1906,15772401679),(1907,9335065933273478963345),(1908,517946396431925270),(1909,107212048482320),(1911,8228121655819296432297),(1915,7181254691),(1916,85771570872342),(1919,1121523863920238758)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2575812 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c9c43b85f50dd9 0x2e3472689c707ae 0x3544328c4d0ad6 0x6cc30087cb101e) (w 0x1eb4376c1b9036e 0x6e40db81b31b26 0x1f4672683d68e4f 0x6cc62686010f96)) (q (w 0x206e40781b70372 0x15c4183866f0911 0x6e40db81b3189a 0x15b42f9858f037a) (w 0x1fdc15d87f70ad6 0x15b42b5881b11e2 0x14ca244c727101e 0x1fdc0fe84cf17ee))) (q (q (w 0x15842b8856b11e2 0x1c9c41c87b30ada 0x18c42798e0110fe 0x122443b89ab15d2) (w 0x21944078c4d06ce 0x6cc30087cb01aa 0xd9c1e181b9036e 0x6cc62686010f96)) (q (w 0x7f640781b70372 0xf5c47886ed1b25 0x1e5c3d682b11cce 0xd9c2b6856b0782) (w 0x6cc62686010f96 0x7f440781b70372 0x342c2fa87d08787 0x1e5c1588c31040e)))) (q (q (q (w 0x15ac0fe83c310ee 0x6cc62686010f96 0x7f640781b70372 0x1d5c14c81270e7d) (w 0x15846f18a2d1426 0x6cc62688390f66 0x35443281b70372 0x35450988648787)) (q (w 0x18041e187ca8913 0x15bc2b586f910ee 0x7f40db81b90366 0x181422784c483fb) (w 0x1ecc2b0867d07c6 0xa3c06a88651072 0x6cc62688c7184e 0x7f41eb81b70372))) (q (q (w 0x1a4444140d58912 0x15c424484f101aa 0x7f64ff80d58ade 0x31d4184832917e9) (w 0x2d3415881fd0ed2 0x1fdc50984fb0f16 0x240c3e580d500b6 0x7f60dc81b70366)) (q (w 0x18d42d28acf1cbd 0x158443f85c51976 0x378c0fb88390f66 0x7f41e0880f142e) (w 0x1f2c2ec80d500b6 0x6e40db81b31206 0x2d6c6e043c392be 0x19845818a168913))))) (q (q (q (q (w 0x1fdc41c87b3063a 0x6e40db87cb1506 0x240c2e28b130366 0x35402d81fd0782) (w 0x21fc51684b7088a 0x17cc2c7431d8912 0x26d45fd8873037a 0x122443f85c5063a)) (q (w 0x203c1e083c310ee 0x1fdc2b6856b03fa 0x7f648180d500b6 0x174c1fc8d9d10ad) (w 0x260c103856f0ad6 0x6cc04983bd1b26 0x1fdc1eb81b9036e 0x215a18ec0d500b6))) (q (q (w 0xf5c04987f715ee 0xc7443b80d500b6 0xa4472c8744863b 0x24c0de82630502) (w 0x21941eb81b9036e 0xef60d980d503fa 0x152c24e8a2310ad 0x99c21d8745031e)) (q (w 0xef42c983c715b2 0xc74439803b0d26 0x24c3fb856d0ad6 0xf5c0dc81b70366) (w 0x35402d81fd10ca 0x15ac2fb82f48077 0x127451142f58076 0x395c3a2818f0a96)))) (q (q (q (w 0x2c1421d83cf0fee 0x6dc3d682f51b26 0x7f443281b30372 0x219217ac0d500b6) (w 0x219218ec1fd0a4e 0x35401d81fd1b8e 0x6dc0d981b915de 0x241a01dc31d05ea)) (q (w 0x32a06ac9050a16 0x39e20d9c03b04da 0x149c2a241b7830a 0x7f646388028373) (w 0xd6411981b505b9 0x2ffc44b42f586b6 0x2084468882c863b 0x1af420f8802877b))) (q (q (w 0xf0e4c685c08783 0xf1220fc99705b1 0xec47643c58076 0x131601d850c8913) (w 0x26e2267c03b116d 0xec00a450d8076 0x2e01d800a802b 0x2d5a2a2c03b14dd)) (q (w 0xec3dd45618076 0x15b601d8c848ad7 0x35422b7c03b1a61 0xec31b45718076) (w 0x95601d82548b1f 0x155a2d2c03b1c4d 0xec51c45578076 0x88e01d82228b8b)))))) (q (q (q (q (q (w 0x26c22e9c03b0dcd 0xec75046018076 0x6ee01d81ba8c63 0x2c32065c03b0195) (w 0xec69946358076 0x198601d8cda8c6f 0x4b20ecc03b03b1 0xec462412d8076)) (q (w 0x1af601d8a748cfb 0x1f3205bc03b016d 0xec24346e78076 0x1a601d8068890f) (w 0x1f8a052c03b0149 0xec1c046ed8076 0xdae01d836a8703 0x421ddc03b0775))) (q (q (w 0xec21340118076 0xee01d837a884f 0x21bc1bdc9eb135d 0xa0415381c510d2) (w 0x60c05346f98726 0x4140ba81390f0e 0x202c02d87f3006a 0x119237cc3950df2)) (q (w 0x126c23780c7159a 0x13c04783cf145e 0x3772063c17902ea 0x26ac1c5838d08f6) (w 0x1174159472795d2 0x3e418482b1092e 0x15c62b886e48567 0xc0c1c7473f836a)))) (q (q (q (w 0x20c408280028607 0x27941a18a7c8e8b 0x271a3b4c3211b52 0x1e2e1b388e707c2) (w 0x2e720e4c1c90fa5 0xe7c44e4797847a 0x18dc67d47b38742 0x191c31e8c65021a)) (q (w 0x115c2fb842b0456 0x149c66a81c8821b 0xe941cf8a428857 0x14d42eb87b48c7b) (w 0xe844fe884f0a12 0x18f44258843074a 0x149c635842b107e 0x1ecc41a41c98392))) (q (q (w 0x185a0e4c1c90743 0x7260e483a3074a 0x5e21d1c3651b7d 0xe8231ec38f158a) (w 0x3b400143a18856 0xac42c181bd0632 0xe7c1d0883f0392 0xe3a287ed074a)) (q (w 0x7740ac814f033d 0x155a0acc1df1432 0x2f920abc73f02ae 0x14944f941c98be6) (w 0xf041c582f08633 0xc0778d42873f 0x16d44de85c08743 0x1cd40f184fc874b))))) (q (q (q (q (w 0x17d40ee871917c6 0xb764cb82dc83c7 0x642074c1af01d1 0x295c1868d9f009e) (w 0x24ba0c8c003144e 0x293c534442b8d26 0x2f74405452588ae 0x191e410874110de)) (q (w 0x1a4c0ed8eff0b29 0x13d44e1473f8b5a 0x13d60d786930456 0x65c18187f5004d) (w 0xc603809304c6 0xf6c3314303851e 0x1a122d0c5a10afa 0x2e5a1ddc3bb0846))) (q (q (w 0xa84342c52913d6 0x1d1634980e90502 0x7ac0be802f0d91 0x31a41c0811112b6) (w 0x287c03e81330e8e 0x4140bc8175018e 0x15642948001006a 0xbe00181af093a)) (q (w 0x65c0ce8d6d0f71 0x1b262cc875683d7 0x1ece3fd88010ce6 0xd424e81eb005e) (w 0x127429480010e8a 0x18fc26a8714805f 0x43a2855b005e 0x19ca017c49d0a52)))) (q (q (q (w 0x1a4c52b807d0076 0xd43d9803b8ab2 0x135632085290002 0x2c8427a8037018d) (w 0xc01a879b0ff2 0x13d401d803489eb 0x42ac802f09aa 0xf12017c49d0a52)) (q (w 0x45c42c403b9146 0x13562938aac822f 0x13d674a84fb1821 0x289c076831508a1) (w 0x4e45038afb0562 0x111c673873917f2 0x2d3c299474599d2 0x1df43ba81770282))) (q (q (w 0x3a8c27d84f70f12 0x4ec3a2853109ea 0x10227ac00309aa 0x28434d81f50d52) (w 0x2fc0a081030146 0x2145028a1f082e 0x1df43ba872f0e0a 0x13d433a81130f12)) (q (w 0x14cc24f84a50a62 0x106001813b09aa 0x22c398874312dd 0x2bec502810301fa) (w 0x2860018139140e 0x1e7c09280850fbd 0xc050880d0e72 0x14cc298804109f2))))))) (q (q (q (q (q (q (w 0x135422284d50276 0x287c57d8d8c8083 0x10409d8aa9010a 0x28e25485328143) (w 0x1cb439c8e490e5d 0x28609d80410142 0xd94089c1390fc9 0x81c4a78afa83eb)) (q (w 0x4e41c6834f0502 0x14f401a441786ca 0x19cc0ff86e489ab 0x48c268855689eb) (w 0x1f404983d706b6 0xc55c44f98d26 0x1ece6bf8dea8e8b 0x1bb21f9c3f3144d))) (q (q (w 0x33e40b346ed8a4e 0x126421785328f6b 0xf3c59385308f77 0x1b1c09281cf087a) (w 0x23c3dd86a30d4a 0x301c0ba81790282 0x1f360f887cb8006 0x116a3e8c2851b51)) (q (w 0x273c6ab84d90ada 0x6342658e290a96 0x82e001820a831b 0x1a7226cc0030eed) (w 0xc002454b8006 0x1a7600186a2800b 0x2ad2351c0030d49 0xc59d46a58006)))) (q (q (q (w 0x1c1600187048eef 0x248237ac0030de9 0xc37947d38006 0x1a5e00186968de7) (w 0x2ca234dc0030d35 0xc5ae47e38006 0x1fde0018b0a8fdb 0x23ba407c00316e9)) (q (w 0xc5d3481b8006 0x20d60018c349063 0x350241cc0031079 0xc6b7483d8006) (w 0x210e0018da0907f 0xf2a425c0031bcd 0xc58b43cb8006 0x215e00189c8909f))) (q (q (w 0x2eda42cc003179d 0xc35848658006 0xb1600182c48d63 0x376a3efc0030fbd) (w 0xc39148738006 0x9e00180268e47 0x3b22259c0030965 0xc05a48778006)) (q (w 0x21ee00188d4816b 0x2f2048c0030121 0xc46040bd8006 0xe6e001839a90ff) (w 0x50a092c0030249 0xc56041438006 0xcbe001832e9107 0x1caa359c0030d65))))) (q (q (q (q (w 0xc043472b8006 0x1836001860c810f 0x5722fdc0030bf5 0xc1d7415d8006) (w 0x5960018164875f 0x332201cc0030071 0xc146488d8006 0x136001804c851b)) (q (w 0x4da195c0030655 0xc06341378006 0x31e2db83d68007 0x33633380cd0611) (w 0x3b9a2dbc33f0275 0x149c48a48938a4e 0x226e29389d4912b 0x27a335c05b0cd5))) (q (q (w 0x9b412a409f8bea 0x3a62fa80e884ab 0x2e42453cd8b15a1 0x23435148ab8bee) (w 0x22de606838c915f 0x2f7439b48b982ee 0x22ee3f587e91002 0x20a4409827f111d)) (q (w 0x113245fc8910ff6 0x113633987b30b32 0x1ece293844510dd 0x2c9c252849f0e09) (w 0x1ecc460c5310a66 0x16c4178881082e 0xcfc09d852710de 0x23166678a2c8f67)))) (q (q (q (w 0x42431a853b0595 0x2b0c5ef8d2d12a6 0x1a4c49e81e10e7e 0x2a2c5ef463582ce) (w 0x1eca464c1670c6a 0x7a470247b399e6 0x230c3728961033e 0x1ecc43048cd82ce)) (q (w 0x214446688191192 0x232614a887a8f67 0x20bc018887f063e 0x20643e488810a6e) (w 0x4140bc808f0116 0x1eea466c8611002 0x5e474a88cd199e 0x2184400810510de))) (q (q (w 0x20040828c730a4e 0x446247bb90c2 0xfec1e148cd90de 0x22c0478955037a) (w 0x126c2a88ca300fa 0x13f4368889102f2 0x222c6798a4b005e 0x37b434987c91102)) (q (w 0xd621e1c801020a 0x3a540918671041e 0x5d40bc813300fa 0x21840828a690d26) (w 0xf0c5ad8801119a 0x21843dd88cd118a 0x23121e1c52710de 0x149c43783c30f66)))))) (q (q (q (q (q (w 0x1ece18e8a2c8787 0xf0e293886f0786 0x20d23ddc6970fa5 0x19c18a423f847e) (w 0x492033c2d30bfe 0x23363f188c5964e 0x3aea07fc0ff0922 0xe3c1c681f906c2)) (q (w 0x1bd438948cf8c12 0x181c0fc85db0b52 0x183c24b41f98c12 0xca407c8ad50612) (w 0x1bd624e806e8b53 0x1c4e4138eb90e75 0x23561478093004d 0xd9c75e48d987ae))) (q (q (w 0x23864bc834c91bb 0x23961e78b0110e5 0xd5416a854f1195 0x297c31383be9197) (w 0x213c34f43bf9162 0xec403682ae91db 0x26ec414406d845a 0x23be34b869e8763)) (q (w 0x722478cd2f0905 0x1bc40d048f38456 0x23f6082813a91ef 0x6f43d082bb061a) (w 0x17dc0d083a70b2e 0x72411b48ff834a 0xe9c0d282fd11fe 0x17cc2f241c98342)))) (q (q (q (w 0x7243f783df046e 0x6841d483a7034a 0x8dc32d82308393 0x6940e488f707be) (w 0x7260d083a9074e 0xecc2c986e50b65 0x6bc04980eb074e 0xf7c1eb81c9040e)) (q (w 0x3ae0d281a1074e 0x6941d383df0bd5 0x76c2b783590266 0x3ac11985f30b2e) (w 0x6841d381a507be 0x23cc37740eb8392 0x16cc2c841db874e 0x8c611585f303ce))) (q (q (w 0x8cc2fb81a5099d 0x3ac0d881db0462 0x6940d083b3074e 0x18da0edc1c9036a) (w 0x27842cb821d03fe 0x35a0ffc3a717ca 0x17dc1eb8093088a 0x9b40ff87b10d26)) (q (w 0x6841d581a503b6 0x1c7206bc0eb0392 0x23cc4f087b10d92 0xe9c0d286950a4e) (w 0x23ec07581c90342 0x62c05941db81ae 0x336418c873d1b1e 0x23e421d84490136))))) (q (q (q (q (w 0xeac17a8a910266 0xf5c19f83b5076e 0x316204dc8fb0e3a 0x166404d826906a6) (w 0x6bc12581e70b26 0x17cc2fb82331c6a 0x3ac06b81db0d26 0xe9c1d581a50392)) (q (w 0xcc3ee409b8342 0x1bfc1038dfe8067 0x1e92059c3d70136 0x2cc3f7805b132a) (w 0x2ce10381a107ae 0x1c0c0ba80bb0d2d 0xde409984f102b6 0x23ec3858c59120e))) (q (q (w 0x654136846b0a4e 0xe3205dc3ab0dd2 0x1f7206bc37902ba 0xd4c22c82690bae) (w 0xeac103890709da 0x35c4288a450752 0x69437481950e16 0x77405d87b10e3a)) (q (w 0x1bfc047808b0166 0x1eea075c1a10136 0x56e24f84a5087a 0x23d4297853101fa) (w 0x3ac47c84ed09e2 0xeac374819502ea 0x2ec3d8833f0752 0x22c05981dd0f4a)))) (q (q (q (w 0x9c2075c1a1011e 0x23d42988003085a 0x4cc0b984ed09e2 0x1e9405d87b101d6) (w 0x23c1d483ab032a 0x77438e82070116 0x68404d86ff0166 0x2cc042873d1892)) (q (w 0x5cc1a840b38342 0x2ee13480030562 0x5d41a88af10fdd 0x1e840d08207144e) (w 0x57617f812481d7 0x5cc2768a2f09e2 0x2c0435180eb0266 0x69437481950176))) (q (q (w 0x22c04783a90756 0x2cc3d082070342 0x2ee04d86ff079e 0x23d2075c1bd1945) (w 0x3544d040bb8176 0x2ec41b80d58a4e 0x3ab2059c1a10166 0x2c1205dc9070a2a)) (q (w 0x26820cac8f5088a 0x65437f41db94c2 0x76a04dc09b0166 0x2cc04d88370a4e) (w 0x8b42e4409b8342 0xbac1f28bda8167 0x6561c6838f145a 0x14c20d0c1e10ced)))))))) (q (q (q (q (q (q (q (w 0x76e21e84350816 0x182430382470329 0x7fe077869c83cf 0x190a116c28f004d) (w 0x358443f423189ea 0xb9c3ca42338576 0x6940d182d0846f 0xb4613b83d68497)) (q (w 0x7f2173c6a70de5 0xa161908da9050a 0x7ee0fd82010b29 0xffa100c9ff0f1d) (w 0x216a17ac54b0dee 0xc6602d87fb144e 0x1a3412884290bdd 0x4e43c7817f02da))) (q (q (w 0x5b640983190266 0x4140b685151d21 0x16c3fd881310b6 0x94629b83d682db) (w 0xf6429943518e92 0x13dc42581250932 0x22445fc82008767 0x1fec40982bb02da)) (q (w 0x2041a8416d80b6 0x20f452b8081811a 0x1fec3de89ff0f1e 0x80618c885b00b6) (w 0x21d4100815d0a5d 0x5fc067415d90b6 0x57427884fb0f1e 0x71444883190266)))) (q (q (q (w 0x35da067c05b02da 0x31cc0bf8cad01be 0x216c082816b01ce 0x1e3c0bf805b0ff6) (w 0x4144f184f109f6 0x37e02d87fb10b6 0x216c02d83d30ff5 0x243c6568d7682bb)) (q (w 0x33c3e3817f02ba 0x57627880df1122 0x5743c781390631 0x37c44881c51026) (w 0x20409a815a81bf 0x5e40ba8531009e 0x1fec08288750f7a 0x1e3c42d80df00b6))) (q (q (w 0x37c297408193fe 0x14a465e40818102 0x23c41840818102 0x2060408a2c81bf) (w 0x56e01180251945 0x57602a80570b81 0x20843f980311015 0x806222876482db)) (q (w 0x80427885310ec9 0xa0462f894e8633 0x1e7476081db0d1a 0xd463b387510e0a) (w 0xed607e84910fc5 0xed43ef832b02e9 0x14c45af835110ca 0x1d4c3b382010632))))) (q (q (q (q (w 0x1d9466784a5093e 0x26dc66842018ec6 0x10846de83c48633 0x8c46c7831886a3) (w 0x127432582010eaa 0x8063b28ccf196a 0x804118ca450d15 0x39d2100c765199e)) (q (w 0x37c35241e983d2 0x4843f2884b0282 0x1d9c02d875d06ce 0x1f321dbc7630ea6) (w 0x289c6ba830d027e 0xedc3ac8d8f0576 0xede3b187530ece 0x1b921e9cdb30ce1))) (q (q (w 0x1d921efc73f0b5e 0x8741eb43ff9426 0xed46458bb88843 0x13ec425852b0ea2) (w 0xf4c1ef875507fe 0x19d43b087530ece 0x129410083b71c3a 0x1d9424e8cb50ec6)) (q (w 0x2c5418c875487bf 0x301c09983d718d2 0xf7c3ac8d8f144e 0x32d424e83b71c3a) (w 0x8043b18765094a 0xed437d87f0876f 0x212c29587d30e8a 0x50409f812109ee)))) (q (q (q (w 0x16c3ae83670fca 0x127c3a98767093a 0x8043b18765094a 0xf7e3ad8cb5076e) (w 0x20c442582ff0de5 0x363c0ba8179011e 0x1d4c3b3875b07be 0x1d8c3b284a5093e)) (q (w 0x35c70f42ff8402 0xb4c1ac8133029a 0x1d4c3b3805b0eba 0xbfc1db82010eca) (w 0x5342e98c7287bf 0x387c27d83fe8853 0xbfc1ef8d8f0852 0xc643b28201076e))) (q (q (w 0xd2100c3df1b1e 0xbfe419813b07a6 0xf5a111c1510445 0x175c12783e3188a) (w 0x111429884f10d1a 0x207c4198693199e 0x13d417f87ad00b6 0x80425480350276)) (q (w 0x6aa1dbc49d196a 0x7a41ac814f02a2 0x2824077887683d3 0x8741eb8c070126) (w 0x284c5e6852b1772 0xedc33a81e90036 0x215417f84f50f5a 0xd409d88330f56)))))) (q (q (q (q (q (w 0x32d424e84a90972 0x39c44a740ef8402 0x2e1c28a8d890702 0xf3c08b41e980fa) (w 0x4841408b271a5a 0x1bcc0f483c3138e 0x23c1eb80a70d46 0x301c3c38141027e)) (q (w 0x202c20b817502f2 0x218c3d78cb5093a 0x16c41084a3095a 0x45e429820101ee) (w 0x5e402e813309f1 0x80407b805b02ea 0x20dc429811707a6 0x176077849d196a))) (q (q (w 0x29c3c38ae51041 0x37940bc81390466 0x218c3d786931016 0x36220f4c85301f2) (w 0x4cc63482ff962a 0x7a46038de507ae 0x127402e87f301f2 0x3bc4298201196a)) (q (w 0x17407b831880bb 0x17610080ef10a6 0x18fc39985ab0989 0x45e077811681f3) (w 0x20842ac818306d5 0xf5c3c387410ed2 0x301c09c807d010a 0x214c07b8de502f2)))) (q (q (q (w 0xc6408b41e99016 0x32d424e81e90fe6 0x214c10080f700ba 0x4cc6e8411781de) (w 0x36240f4c175180e 0x3bc429820101ee 0x32d402e81170ab2 0x80407b8319093a)) (q (w 0x17629380ef10a6 0xcd44f7899910c1 0x16c42f8853103e 0x45e037886c81df) (w 0x2f41e189990f5d 0x80661c833513de 0x13c100866b18a9 0x27940bc8499022e))) (q (q (w 0x174077805b01ee 0x16a403787f281df 0x3bc01a8d8f022e 0xd8c70740ef80ba) (w 0x80619a8998822f 0x302a18cc0031111 0x115c0c9436b80ba 0x5345f0838a8327)) (q (w 0x8041e18a3b0f0a 0x3bc09d82d300ba 0xdac02d881f066a 0x199c33d838a8403) (w 0x209a1c0c3350a5e 0x26641e143b78cfe 0xe0602e83350702 0x8041c0866b076d))))) (q (q (q (q (w 0x80602d805d06d6 0x7dc120808f0c19 0xe3c1c5817902ea 0x1e1a0fbc3350cd2) (w 0x7dc40542418a2a 0x3bc02e80f7070a 0x21b442988630f5e 0x7de02d82011042)) (q (w 0x1ba066caf50199 0x8066c7803500ba 0xca4066436b83ee 0x363c1b587f310da) (w 0x7dc01a80ef00ba 0x17451640ef8a4e 0x149c194c76503ef 0x1a646cf40ef81de))) (q (q (w 0x1cb475c876a86d7 0x149c0fb88528703 0xcc4070803e83ef 0x105c5d786af0d52) (w 0x1a6c05e8a1f0792 0x218c410880b000a 0x118422f806f0f5e 0x5e4012804f092e)) (q (w 0x7dc07b849902ea 0x122c0d0403f80ba 0x7a45de88670ae2 0x4cc04983d7145e) (w 0xfc0ba817900de 0x3dc077805d0a4e 0xc8405e403f83ee 0x1ebc43188210fe6)))) (q (q (q (w 0x5d40bc806f009e 0x7dc07b803f0a4e 0x19c09d403f80ba 0x28a033c03f006a) (w 0x202a051c067088a 0x149c051883711ba 0x119c3e040a38786 0x28bc0378866817b)) (q (w 0x1304031863e81c3 0x174070866b0146 0x19c07b852701de 0xb4c2f64063807e) (w 0x19c07b803f00c6 0x1fcc190816c80c7 0x28e07b806f1042 0x117403786231b11))) (q (q (w 0x3bc02e81a1892e 0x6f40c841f78a4e 0x1bc01285950fe6 0x3842d68499078e) (w 0x3bc02e869302f2 0x1a4c2d68524804b 0xfc01281f681df 0x149c051833f01ee)) (q (w 0x9602e806700c6 0x28c01280f703d1 0x17403380630a4e 0x18f40de830a804b) (w 0x1b940e985c4807f 0x1b9c3e0803a80bb 0x120c1d4840109be 0xee34980ef08ae))))))) (q (q (q (q (q (q (w 0xaca031c5871a11 0x1bec3e940678642 0x2c9c27984411656 0x802051c52f0a66) (w 0x312405340ef80b6 0x363c0778c0707ae 0x96293802500b6 0xca2040c08110d1)) (q (w 0x15c6124025804a 0x297c4aa808b02ee 0x14cc0818b270882 0x29e1e78a2f0a5e) (w 0x143a012c5270049 0x5e403e834b12c2 0x1b0473a40ef804a 0x20cc0f08ac30626))) (q (q (w 0x7de01280350276 0x2b0c5ef81090a75 0x1a4c0bc807d127a 0x31da100c1e1004a) (w 0x3b42478b0f096a 0xace01280010402 0x75c31b8df1033d 0x2e7c24588151156)) (q (w 0x8cc37183f318d2 0x213443e87c5105a 0x1f40828693094e 0x245c513813314ae) (w 0x9400081f70566 0x20841b5838e8653 0xcc652b86931236 0x7dc15989170652)))) (q (q (q (w 0x2f7a159c0250002 0x4100832981da 0x41423e4201804a 0xdae100806f0697) (w 0xdac198c3310fe5 0x40fb82b30402 0x3b5457041f7804a 0x1f43498b870376)) (q (w 0x21644b987d28567 0xdae3fa879b0fd2 0x201c0be854502d5 0xabc1c689c70782) (w 0x2d6401c42af8502 0xc340cd82bb057a 0xdac157827d037a 0x19cc2cc867105f2))) (q (q (w 0x4cc01286930376 0x5e4047807d02ea 0x1a1201cc3c3006a 0xe404f8ae10502) (w 0x1f434982b31146 0x1b1a157ca6902f2 0xf0a0e7c1cf0d3a 0x23c15988310766)) (q (w 0x1e8c41188031426 0x5e40ba8a69055e 0x13c45b442af806a 0x114420b8a130ef6) (w 0x4cc0bc80250fd2 0x203447742b382ea 0xc7c0cd82bb057a 0xacc6cf830d0636))))) (q (q (q (q (w 0x6ec11c8111037a 0x13c03e8693170e 0xd40bc808f02ea 0xaec3ab88128567) (w 0x16640de836b061a 0x228c01c8a7b0222 0x29a434982b30786 0xabc245807d02ea)) (q (w 0x1f2a01cc179011e 0x35d418681f903de 0x1fac40182bb027e 0x1e8c41184451052) (w 0x5d432c85730072 0x6ea01cc2af006a 0xe4088cb1518d2 0x5d40bc813300fa))) (q (q (w 0x284a01cca690d26 0x1fd43cd8445119a 0xe4248810501fa 0x127401a849f094a) (w 0x202c09182fe8073 0x1f411981330e82 0x41452b8a27143e 0x20843d788630fe6)) (q (w 0xd400086930072 0x7dc24e8a690402 0x1a4c0884039804a 0x202c20385610223) (w 0xf24119814912aa 0x20dc3f983c707a2 0x13c41087af10c6 0x126424b813300fa)))) (q (q (q (w 0x1a4c0ba817900de 0xd40fb80250002 0xd41a580390402 0xf8201cc0390402) (w 0x125a0fbcd75070e 0x19f20fcc175098e 0xd4012813b11b6 0x30f40e98dea8403)) (q (w 0x356404c8718855f 0xabc11581590cfa 0x286401286930a72 0x1fa456f8738855f) (w 0x1cd42718bbc8567 0xace27e82b305f3 0xacc15781dd100d 0xabe27e8a190402))) (q (q (w 0x5c1d4809b0ba9 0xabc0a288d2802f 0xabe27e80250002 0x234444483391609) (w 0xe44f582af0b6e 0xace75c8740855f 0xabe01c82af1441 0x2024406879f014d)) (q (w 0x3ba217fc811102e 0xbfc09d434b820a 0x138c6a382cc86d7 0x51439a81590cfa) (w 0x202a0acca1903ba 0x94000815906d6 0xbe417f415989fa 0xd427e80250002)))))) (q (q (q (q (q (w 0xb3601c82af02b2 0xb3440583f30fe5 0x940008159006a 0x203a0acc2af0072) (w 0x284c22283cf164e 0x28b42538889055f 0x88470142cd83d6 0x35e40de80151922)) (q (w 0x14e41e78109129a 0x21b441b88670f62 0x28642da88c3059a 0x56012800109fa) (w 0x16dc00a82cd0661 0x562da803902b2 0x5663fc8adf0e8d 0xbe639b84510fb1))) (q (q (w 0x1fe429e823314ad 0x7ac349882710e2 0x1a4c006801685ff 0x1a0c633856a802f) (w 0x9429c80f10d56 0x12942c5436b89fa 0xf3c5098445093e 0x2044406885d1532)) (q (w 0xbfc0f582ae870b 0x16d41c280390276 0x5400b836b0276 0x401c84fd1432) (w 0x7dc43f4385804a 0x218c40587f3020a 0xdac1c288210f5e 0x542da82530276)))) (q (q (q (w 0x940008a19002e 0x15aa0fbc03909fa 0x158420986eb06a2 0x107427184d716ce) (w 0x8ac0a287350da2 0x286400a801703ee 0x13f401280010d26 0x3ac18b40158072)) (q (w 0x7de081869681d7 0xd463398587196d 0x3840768063062d 0xf3c031c351093a) (w 0x1c341148a2886a3 0x381404d8a0286d7 0xdac221867100ba 0x42c070849d094e))) (q (q (w 0x433e80ed0212 0xbfc408405d804a 0x8cc0bc410b806a 0x1f408842339b76) (w 0x4460ba81790266 0x1fd4082879b014d 0xc3c07742ff820a 0x19f40038e0501da)) (q (w 0x3be419813b0402 0x7a407682231db1 0x4ec41980ef035e 0x26fc42583c281df) (w 0x111446782e3149a 0x20446c988891426 0x80641388710f72 0x23c24d8b2712a9))))) (q (q (q (q (w 0x1f1443e8a13079e 0x5d402784a5094e 0x6ec1a8822382f2 0x4349817900fa) (w 0x3ac447430f804a 0xd4403185c486a3 0x80418780ed0922 0x5407784a7094a)) (q (w 0x9400086ab0072 0x2acc3414063945a 0x2224509867309e2 0x23145094201836a) (w 0x1114248830f876a 0x129c11187c510fa 0x37ac2cc88048447 0x129c10082230ce6))) (q (q (w 0x28b40da8039093a 0x18c012800101de 0x7a41da872a80c7 0x1ee4516878d088a) (w 0x12442c3420190e2 0x88c08886e50ce6 0x28b40128001093a 0x6bc10e8bb90402)) (q (w 0x4077806300ba 0x37aa02ec039004a 0x1664189866f05ee 0x328c2be886d037a) (w 0x18e42983cf14b6 0x328c43681bd0dc9 0x1b6403183cf14b6 0x174429886910ce)))) (q (q (q (w 0x38202ec0150072 0x15943e9406385fe 0x1544047857d0d2e 0x2c9c58083fd160a) (w 0xf3c54c8445055e 0x1294077c1eb1426 0x18c17fc49f0403 0x17401a80390216)) (q (w 0x1fcc119880a8217 0x42c41087af10c6 0x19ca085c05d0d26 0x13544448111136e) (w 0x129c24f84a501de 0x42c0128001093a 0x28b401c805d006a 0x44403e83368467))) (q (q (w 0x446349810514ae 0x21b419bca23093a 0x940008a5b079e 0x54434810b006a) (w 0x8cc3f9803910ce 0x1124026401580ba 0x1cec016803c8073 0x388413181bd004e)) (q (w 0x149c00a402d87ae 0xf648b847c802b 0x94026c5370081 0x18dc628405d802a) (w 0x27fc012400b8016 0x54461781e28217 0xd6c5e4813309c6 0x54085805d0456))))))))) (q (q (q (q (q (q (q (q (w 0x624140837a83c7 0x5401283950726 0x2e349800a8467 0x1740e282330785) (w 0x9437c80cf0216 0x59c29381e3002a 0xb2c1894015804a 0x1a3202ec01503c2)) (q (w 0x129c39140cf9b9e 0x108c1be804a82cf 0xfa0f1c0150f8e 0x1c8c3ff403f8d26) (w 0x1972119c7f90fea 0x18fc3ce85210ac2 0x1c9a189c015004a 0x21bc434835186ce))) (q (q (w 0xdee3d7886306d7 0x27ac299437d9042 0x11e445581c8870b 0xeec50c84df08d2) (w 0x94000801508ae 0x87c20b83f48393 0xf0400a82f10716 0x17400a81c90096)) (q (w 0x289a1d9c0250002 0xede2cc8c2b168a 0x11a40d180710469 0x109416f878109be) (w 0xa0456888a70b12 0x175c2c783c1071a 0x13342b0866f076e 0x642ac8411093a)))) (q (q (q (w 0x6d402e86f10766 0x10409d80010d26 0x1c600a82f1004a 0x31dc69782a10c9d) (w 0x8d634981e11296 0x146a16fcd2f0015 0x54178803d0992 0x411a83b38276)) (q (w 0xede03880250082 0x3e431f85110ac1 0x1dea1ddc015004a 0x1e2443d43c996b2) (w 0x2d64047819b058a 0x289c0278699061a 0x54349810514ae 0xc6c18f838d0276))) (q (q (w 0xf041e1839f0792 0xedc69686f10776 0x1c416f82390542 0xbc401280410002) (w 0x745684071802a 0x6bc0eb82a507d2 0x9400080150d26 0x5420b82f0873f)) (q (w 0xe7c03887871016 0x1f1a038c0250082 0x245c37043b78a2a 0xf26253806e8777) (w 0xeec0828a570672 0x13dc3fb43bb8276 0x37b457484a7093e 0x87c1a18a2d1426))))) (q (q (q (q (w 0x4145138d9f061a 0x378c1408ad1037a 0x400a8693117e 0x4ec01e83c3004a) (w 0xb8c0da81c903c6 0x726012800100ba 0xe140be807702e1 0x127426685610a8a)) (q (w 0x1c407381c90ab2 0x94000805d0de2 0x246c0b64077802a 0x17403b87f3020a) (w 0x17609d80250002 0x16641e1852d0c09 0x104433781e31706 0x202c02e86590032))) (q (q (w 0x1dc41087af10c6 0x195a00cc01505c6 0x173c27184d702d2 0x8842f8857718ce) (w 0x5434984570906 0x17616f80250002 0x940008515019d 0x205c5ee874c80ef)) (q (w 0x1dc1e180cf91a2 0x4335823513d6 0x6416f813b004a 0x295c01e40e780e2) (w 0x93c13d807d0276 0x1a4c28a868d090a 0x295a0b4c0250002 0xbea0b6c7ff0672)))) (q (q (q (w 0x11141de41718992 0x5a41e1803d02e2 0x17416f813b01ce 0x1a7a073c0710032) (w 0x287c164813f03ee 0x271c59b8a05052e 0x1dc3a0854f0786 0x9400082350be2)) (q (w 0x21a416f82390276 0x202c43187af1042 0x1c400c805d10da 0x4ec073833101ce) (w 0x148c03284ec80bb 0x151416a81a3097a 0x17c431a89531296 0x1a4c56181e104b6))) (q (q (w 0x1960128001002a 0xc6c3fb8ae906fd 0x1a14082803f070e 0x13dc32c80250002) (w 0xf0c00a89eb0a62 0x1dc56f873a80ef 0x22ec24e849f094a 0xc4c01d813b070a)) (q (w 0x1c400a80650de2 0x1de02e801905be 0x1e6c3f483510ff5 0x323a073c7eb0fea) (w 0x13c42a285310092 0x2b2c513404982fa 0x1d415080e70092 0x196409d807702fa)))))) (q (q (q (q (q (w 0xf0c01280010076 0x5403286f10626 0x17400c82df00e2 0x196400a837c8093) (w 0x1bc418980491016 0xb7c02e803b00ca 0x6603880150032 0x202a01dc5150d0d)) (q (w 0xec1e180cf138e 0x7ec1ea83b90bde 0x744f584af0502 0x28946b589531a5a) (w 0x4ec00a86930cd6 0x9400081d7035e 0x540c9401d873e 0xee012800103ae))) (q (q (w 0x4ec00e83bb0661 0x7600c839f00e2 0xf1c24e8a231175 0x16b40a48a690c42) (w 0x641cf801d0e7e 0x4ec0128001002a 0x108c60c84548033 0x9a200ec0150596)) (q (w 0x34bc2b588f109be 0x1742024c0150d26 0x12411085e912da 0x940008693003a) (w 0x15ec04d8278803b 0x940008693054a 0x19650f874c80bb 0x129c032407191a2)))) (q (q (q (w 0xc433406583f2 0x28428a80650f5e 0x3b408488a500ba 0x746bc8a2503a6) (w 0x4ec0128001002a 0x2c7c2bd401d8032 0x400a861b0a72 0xb540784075804a)) (q (w 0xab404b824b00ef 0xf0403a8049013e 0x94000804105e2 0x10600a801d0c36) (w 0x23442488339086d 0x191c4f580710a66 0x15ea038c01d0276 0x230c291840300da))) (q (q (w 0x9400086930a72 0x4240a380dc80db 0x1f5c125846905aa 0x1b402482a1055a) (w 0x4020807102fa 0x5400e861b004a 0x191c5f580648083 0x2644452805d0166)) (q (w 0x28940e980ed0212 0x186c02081af1af2 0x400a8693003a 0xda00ec13b004a) (w 0x38c0b74037820a 0x19427188a500be 0x4ec00a8025006e 0x1a32020c0a1003a))))) (q (q (q (q (w 0x2426f86250b8e 0x4ec01b804100ca 0x1f1c5af8049003a 0x10600a80a10a2a) (w 0x1043a08037143d 0x10600e813b002a 0x940008ed501d1 0x17e00e83b280bb)) (q (w 0x202c3c38edf0fe5 0x17e00e813b00be 0x17400a8049076e 0x5aa02ec019003a) (w 0x14540be814701c6 0xfa42bd81a900be 0x4020805d054a 0x5400e86f1004a))) (q (q (w 0x1763e283188083 0x4ec00a805f8792 0x6409d8015006e 0x72c4184065803a) (w 0x5ec1858701069e 0xae414084a108ca 0xc241c480cd0936 0x246c1b38037079e)) (q (w 0x202c433886d0fe6 0xf0c03288210f5e 0x400a801d0082 0x7600c813b004a) (w 0x287c3a387310005 0x10600c813b002a 0x156420884cd17dd 0x19601280150362)))) (q (q (q (w 0x5415680770355 0x3bba036c0251186 0x1940368049054a 0x5a032c0250002) (w 0x2862009c3ad0026 0xb540cf87b5095e 0x4c00a8315062e 0x5e01280011186)) (q (w 0x19400b80ed0081 0x4e009801d0032 0x9400bc02f01c1 0x4c01b8019003a) (w 0xa00ec0150276 0x743d78867006e 0x6409d80150026 0x384253805c8027))) (q (q (w 0x2222020c015003b 0x17600c813b16ca 0x11141a881f51181 0x129c43e882d111e) (w 0x4ec1e781eb0dc6 0x64009801500ba 0x2a9c4a6405d945a 0x5f415087d70356)) (q (w 0x1f546c487fd0e82 0xc3c380ed1af2 0x219c43681f5079e 0x20843d788371016) (w 0x94000869300ba 0x4c2ad83550276 0x1b7202ec0150032 0x19540518de9087a))))))) (q (q (q (q (q (q (w 0xf3c20b85330a5e 0x1fd43f489170ffe 0x74082853d0fd6 0x17400c813b002a) (w 0x17602e813b0662 0x44268890d0375 0xf0a008c693012a 0x28b424e83510c82)) (q (w 0x21c44138811110a 0x5400c80130cb2 0x1274051406580ba 0x1a842cc83c30ce6) (w 0x6f42c185810ac6 0xf3c00180ed062e 0x5409d81eb00ca 0xaca032c05d0032))) (q (q (w 0x19443387b10022 0x5432283551186 0x156c09d80250002 0x4602e80190026) (w 0x124c51187f50145 0x117438a83c301c2 0x54012802f0caa 0x4c008855b0276)) (q (w 0xa009c05d0032 0x1ebc43387f31b76 0x54008801300bb 0x1c22008c0190276) (w 0x6943af84ff09c2 0x53c3b74013802a 0xb4c7028c4f0026 0x4e0128001002a)))) (q (q (q (w 0xc7c18d84451d75 0x20b434c803f071a 0x245c25381910f8a 0x5e40378ded011e) (w 0x9400080150d26 0x440098035067e 0x64082803c8033 0x4400980350ae6)) (q (w 0x5141fb800a8033 0x400a84570076 0x1afc2c6400b804a 0xd400c83308077) (w 0x200cc0110026 0x4c01a80250222 0x814032c6f5007f 0x640088013006a))) (q (q (w 0x3104236835880db 0x3b5c09182a1012e 0x400a8693043a 0x29a45904071804a) (w 0x127403ac0150ab2 0xd43f7807100de 0xd403680650026 0x19600c80110026)) (q (w 0x14cc036c3b50249 0x1cdc228844703b6 0x1de082879b0fea 0x1dc038887900e9) (w 0xd403281050fde 0x19600c80110026 0x12741e381490341 0x36ec01f833703d2))))) (q (q (q (q (w 0x5400c80650fe6 0x4c01a80250002 0x138422a40198022 0x5416780d106b6) (w 0x19601280010456 0x1c600880130079 0x1c408280190081 0xcc40088013006a)) (q (w 0x1060088013006a 0x54012802f08f9 0x10400880130032 0xbc0828016805f) (w 0x6401a8015004a 0x17402080110026 0x4c01a80150032 0x13400040118022))) (q (q (w 0x2009c011004a 0x5e00880250a6e 0x42c00981c5023a 0x66008805b006a) (w 0x6437c800b0099 0x4401280010216 0x127401f877a8017 0xf0c37c8d27146e)) (q (w 0x2844f581c5021a 0x54085800b0a6e 0x4402d80250002 0x4c08580108017) (w 0x12f45f58b468027 0x104c04c8a190166 0xa8c2158c4103aa 0x194115804900d2)))) (q (q (q (w 0x71400580150d26 0x9400080111982 0x47200cc013002e 0x186c00c86f913fe) (w 0x402d8035002a 0x4c0e28017004a 0x77400c40158022 0x6600980250002)) (q (w 0x127408882f902b1 0x27fc00c86f91a4e 0x4c0e28017002a 0xd401280010016) (w 0x6293801100b6 0x21f2005c28f04c5 0xca40ba40119872 0x560008c6a8027))) (q (q (w 0x1ce200bc0cb1b09 0x27bc40c40198196 0x22d2012c817043e 0x1a74149835f06c6) (w 0x4c1eb402f8d2e 0x65430440139412 0x453c403f888a 0x15942b386048083)) (q (w 0x1bc42b685488093 0x13600085170a3e 0x1b3202ec43d16a5 0x205a032c2190d3a) (w 0x541eb40699316 0x1d6000869480e3 0xd8c1b082990075 0x20c402e812480ef)))))) (q (q (q (q (q (w 0x5e40378175011e 0x22c047887a812b 0x21fc0bc82950532 0xfe523803e812f) (w 0x40c42c832d1755 0x301c50488b90716 0x22c57d40998126 0xf044d240a194b2)) (q (w 0x13c4285850911d6 0xa3c01f40b38a52 0xf5c3e2881710da 0x24c14788b8819b) (w 0x1ebc43188d4819f 0x37647e809681a3 0x38e4328371137d 0x39e20a8639164d))) (q (q (w 0x3a62b28567142d 0x3c651684a70275 0x1aca03bc07712b1 0x1746f486f30962) (w 0x42e36381d08213 0x4360cd8c310f91 0x42b98cd50199 0xd9471287be819b)) (q (w 0x466a41118272 0x33607880cc823b 0x344091c11d07ad 0x65c74240cd819a) (w 0x405d861a828b 0x11141de813a8177 0x5d2066c0cd1042 0x1a8a06fc17901be)))) (q (q (q (w 0x51e06f810101f6 0x526406879f11a9 0x22dc5f388591755 0x33c0a4416982ee) (w 0x42a067c11d07ae 0x25d4130869d03de 0x301c0a0813f0206 0x844049813b0026)) (q (w 0x1e8c4018829001e 0xbf40208573019e 0x14240ec868a8027 0x114457d410b8002) (w 0x5be6c28a5282d7 0x28143ae818b0e75 0x1faa0b8c1391b46 0x6043bf416f82de))) (q (q (w 0x268c14e417182e2 0x1b4c28086070816 0x37ec35c87070286 0x29f409d417b864e) (w 0xda41b6847102f6 0x17645a08bf912f6 0x42c417857902ca 0x14a415d816f02e2)) (q (w 0x200c41187a3019a 0x1043f58829105a 0x1cea0b7c0cf0026 0x368c502875d0366) (w 0x61402641718272 0x21452b813a809b 0x5c43bf804d0e76 0x194a026c7eb1006))))) (q (q (q (q (w 0x5c6401877f0272 0x1c4468e855508a5 0x5ee0ba80df0266 0x20bc0b8850b11fa) (w 0x20a43f5816f009a 0x15cc06787a31006 0x4e00980cd0082 0x13aa026c3651cf9)) (q (w 0x40998139023e 0x4e400f8786819b 0x5da067c0010266 0xabc09d411f8116) (w 0x16d443688890f8a 0x12c425b877682df 0x64e166813a82fb 0x1114516817d1425))) (q (q (w 0x16d40c9417d81d2 0x5cc61241938026 0x13ac22e83f90936 0x4e43c38515134e) (w 0x65600083cf0266 0xd8c38b843f1131 0x238434b8609192a 0x3b4081808b0d32)) (q (w 0x6f40ca817502ee 0x4ec1e78b01129a 0x1ebc2da86750bea 0x68640588670b36) (w 0x68e2eb81430c05 0x18b4315868f137e 0x6b44c585150c4e 0xf5c0d087f30aea)))) (q (q (q (w 0x166c43187af01a2 0x4c0c9816f10ce 0x302c111813a82df 0x3c600980f11112) (w 0x262c191825d00ed 0x21c43dc87f90576 0x170414080a880ef 0x10bc21883d70c12)) (q (w 0x5dc0de807d01a2 0x33c5218e891152 0x21a4405886d10ce 0x4c0b780f10db2) (w 0x33e41f813a8153 0xe2c14c8475065a 0xd9c3db89c7134a 0x21bc31488b10b36))) (q (q (w 0x202c3d7886d10ce 0x3c605480130326 0x14c20b7c6db0211 0x2234258883914da) (w 0x70c012866506ee 0xb0417e832312b2 0x168430980c902de 0x2a243148611166e)) (q (w 0x205c40988191022 0x16f2012c80d0f3e 0x212a064c20d0bbe 0x49c2ec816f941e) (w 0x1f14444888f1356 0x1ef42fd419390fa 0x18a459b86811c02 0x271c47381f30326)))))))) (q (q (q (q (q (q (w 0x4c01287b306ce 0xb9a012c0f10152 0x2b3c0f98b3d08e2 0xe2c4d28b370b42) (w 0x18a41b389c70c22 0x218c436886710de 0x1b64434880b0f5e 0x4c05480f1004a)) (q (w 0x2d4099824c804b 0x184c22e82bf056e 0x2a63e2887d0c22 0x3c610682450b79) (w 0x1d3409d80f7075d 0x225434f81850ee2 0x181421d859f0a92 0x147c34685d70c0e))) (q (q (w 0xd841b183870f26 0x205c3e2887d06ca 0x309c3e741938002 0x372a0c9c0010326) (w 0x224c0c2868b1136 0x1d343c980cb0a3e 0x21340c988ad0f7e 0x14c34e4193902e)) (q (w 0x5d40bb85c10042 0x39a415f83430682 0xd8c35381a70e4a 0xfe406641a186c2) (w 0xafc30780b513f6 0xbbc4df87251cd2 0x15fc0d0838d0152 0x154444b87c510fa)))) (q (q (q (w 0xe3c14c81a08153 0x223c2a880a90716 0x222440b88970326 0x94009887d0f8a) (w 0x1d3c24e84268153 0x6966c28d748327 0x9320d4c0cb0e5d 0x91c08c41ab88ba)) (q (w 0xccc1c38c950c12 0x1a2208cc59b065a 0x18b431586a70346 0x1f9c14a82990c4e) (w 0x1e7c4068119071e 0x4c40880a90b36 0xa6c00c41a38b6a 0x201c1c5838d00e6))) (q (q (w 0x17740438d5e8033 0xe1c0658c950e72 0x1cc191832d0666 0x643cf880d100e) (w 0x1cc56e87e680e7 0x2a2474483970056 0x204400c81a31026 0x1ce00980a9004a)) (q (w 0x1d9c3a981190ed5 0x60405541a3866a 0x4420878d025a 0x1dd43c481188157) (w 0x1a2c056868c825b 0x68c055812d0a3e 0x231c3e740ab8b6a 0x22b40d4412d8002))))) (q (q (q (q (w 0x2ac09641a38f06 0x28402640ab86ca 0x4b62eb8a6a8143 0x147c0c2868d0a92) (w 0xa5439680a107ce 0x1dac2cd829b051e 0xccc19a832d0ece 0xa6c0d441af8002)) (q (w 0xafc03241a98f06 0x95c11d80510042 0x281c57d83a30332 0x60412a4065809a) (w 0xe340d780650352 0x2a42da80ab0716 0x2ae03980250026 0x176c34884d91481))) (q (q (w 0x4ec0d3851f0bae 0x1d4c3b583e7192a 0x7320d7c76d0ece 0xac39786c5010e) (w 0x3a2406586b71486 0x1e0c3ba87890aa2 0x6bc19189430f1e 0x6c619a8333070e)) (q (w 0x6c40ddc1810215 0xcd41998387035e 0x6be1b1836106ca 0x15f40d8c02b1a09) (w 0xa6474485510d6e 0x1dd43c4859b118e 0x121a0e1c9430f1e 0x7264208747030a)))) (q (q (q (w 0x189c2a1812d0d21 0x166c46f89b5093a 0x70c28f88ad0392 0xd8c1b08365034a) (w 0x4b600081af071e 0x6bc09681bb0345 0x6c4521412d86ca 0x3a24078828f0d6e)) (q (w 0x1d9c3a9876b0aa2 0x3a2443840f18eda 0xf5c13b80b5037a 0x664103807d057e) (w 0x2bec1d1806512ce 0xcb40d48139009a 0xe34140838b0666 0xcd419980f10376))) (q (q (w 0xe2c1c68959065a 0x9403980ab025a 0x64a039c0130152 0xf0408c8679115a) (w 0x21443e488811116 0x8da055c0010b6a 0x1943b9874f0b4a 0xe2c1c683350536)) (q (w 0x2a401285b50156 0x1cc42888190026 0x28240e640658002 0x1adc34f86c510b2) (w 0x1f2444083230666 0x20641b183610056 0x29b42ed86028157 0x11dc1ed86f281e3)))))) (q (q (q (w 0xe3c33c89b5137e 0x220440c83610156 0x15445218e890f92 0x357a055c88b1122) (w 0x309c1968333052a 0x2ac1c5838d12b2 0x3a24521802b01e2 0x33fc03288910aa2)) (q (w 0x1cc44588810f92 0xf5a032c0a90026 0x205c72680739c5a 0x167435a857c8153) (w 0x49c59e862f0de6 0x17642a889ab15d2 0xe2c0f980a9111e 0x222440b8367138e))) (q (w 0x4ea054c87d0f8a 0x178c0d380ab89b2 0x1edc59b83330bc2 0x2044458859b0cca) (w 0x466314880d0f3e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,223),(1,513466988207816726),(2,1805962143481282566),(5,35737282330638),(7,127005874454574),(8,16643825752),(9,136354945564858),(10,1925295),(11,9335065917875550609431),(12,76473708689098030340079674),(14,74961887327249910429573142),(15,5131999322557335861122395032477723),(18,9150593972442068049985),(19,3689641575109122867214),(22,58034859457021426280972302),(23,2454419169696930635023303122698246),(24,292766415130648598),(25,4243233078741328805926),(26,1491030),(27,8670807484237389422615),(28,391848905601728529),(29,16949685325883951595234815622439567394),(30,136354475720758),(31,36271538161114813932372002),(32,1925351),(36,827440),(37,139103925870706),(38,35738087669789),(45,1581239),(46,8389402701),(47,9150620951152905871382),(48,75264155639667351533183090),(49,569520124632306159106164195415),(50,9150449853951296561217),(51,626472919716927443171187023897),(52,9150422765828649181232),(53,15906463915),(54,247617327592114012010758553623),(55,53332220239894),(56,1925166),(57,15772426286),(58,238),(59,69519949787682791498457147),(60,1013429225384730678),(64,128657894416490),(65,1139532765072941213),(67,450395700019347473),(72,1842002486446235662),(74,37782621648668900190339094),(75,3689641581156973690902),(76,299611715862578628045505421346),(77,94018043199622),(78,56628540203025),(79,1058442131310518414),(80,2150183025642155659744282621050909),(81,37783138171019262444625990),(82,76473745609629226134683762),(83,34760417793613067897724962),(84,614087781022049028955031101505),(85,14942700435762592817228),(86,9039972015756733325373),(87,8486367031561879601216),(89,68010231678996861856669760),(90,2170465433734650055646644197867538),(91,9335174019113975038066),(93,136352529596530),(94,136904366006386),(99,7158178958401013170222),(100,563008783870550061),(101,1139534413803233425),(102,9335169505063348953115),(103,3772837707863318222829089032831010),(104,123151745294383),(105,999883786181910542),(106,15101092026),(107,37782621648656803884671002),(108,9150621010532305518689),(110,6862639191120778027042),(111,224854087581718),(112,1035951065503817750),(113,2028481148842970336122312218394653),(115,8781690634850993414221),(116,827489),(117,6752183934150901555270),(119,69517477842902224514744392),(120,58830852210765),(124,9335174024612338483314),(127,2028481148843597624510455908417559),(132,1837537375564890209),(133,139103321718899),(134,1134942844185034787),(135,6979715089),(136,35738087776285),(137,100609340956701),(139,1137474128873044994436125022074286727720419362),(140,69520097379653079091650618),(141,139102986526891),(142,1892527),(143,213003),(144,9187451394952520015931),(145,1892398),(146,15052993577442018517068),(148,1058472919313989746),(152,123707273224246),(155,309517352276634317415055220770),(157,1523798),(158,119309226369078),(161,224307083640913),(162,35737282363427),(163,1842004686878818314),(164,102258943934511),(165,7718191139),(169,130298637983791),(171,9187320822454533054599),(172,1035927979517853783),(173,517972787932028935),(174,58830448975883),(175,123709554950301),(176,12215058479),(177,66527366078481),(178,37782879916581337575055394),(179,37481165033586331208130647),(180,30225543832836280080777222),(181,819734300978495517),(182,1116992772810670167),(183,123315045773155994524459101),(184,864793393506025527),(189,4564086892222049615256293822709782),(190,558512881361805409),(198,75263934305749618281095282),(200,34457595853724774448676870),(202,76472822695893861195538459),(207,873790146729820294),(208,168799994745464305431037877496514831777826),(211,14905419600110310195234),(212,76472859828104123470192668),(213,139103321669715),(214,74961887327292797087547488),(217,139103321661585),(219,1013431976445845649),(220,123709018054801),(223,67103500078485134052352042),(224,1035930179346825318),(226,16980123835),(230,10846928735012546469894),(231,252553672137058329290067755014),(237,6510190606),(238,129205704024239),(243,297136440615920113027809411106),(245,15435751459),(254,864793386929291311),(255,14942015835837506338822),(256,69517477842902224648986708),(257,999910178286215256),(261,264949393471234821048244518918),(263,134702188298408),(267,10994520702001000833034),(269,10994736881380184383498),(275,5838921775),(278,450395700019347470),(279,139102986444880),(280,16980541537),(281,614087779435349809390255013942),(283,1135043456009134108),(287,32945368614000418885812230),(288,1139533865858891804),(289,12953190426),(292,614087780985137541250898649135),(294,139103322128538),(296,106113140924462),(302,66524816007215),(303,1053945129088679983),(306,8486322008206566834190),(307,4697759758),(310,16980385987),(311,123616354697175890575892514),(312,517972787932512298),(313,1013409982253522998),(319,563016478237351991),(321,468430991934283823),(322,7084387429572978008089),(326,2028389531003566467373077434023942),(335,12214263831),(340,562985691509088281),(342,1058442131310518411),(343,4243228575145057247266),(353,11289920813158069854226),(354,34456525915544701768908806),(356,58830449238027),(357,100617462112370),(360,792727004046802990),(361,102816619585650),(363,66526963794007),(364,837769598330101906),(365,8191178623677325320289),(366,9335043393282626437235),(368,76170960576705790703304764),(372,114907086225449),(374,123705595478091),(378,32039338462675541940060166),(383,8486020244494900469847),(385,12214345775),(391,247617327592114012010355900439),(396,74961886858875548511518742),(398,1135043460572610649),(402,3691102215),(405,247617327739687939308513353743),(407,299611715936415142285970522137),(412,136349106503695),(413,1425423),(414,12952395818),(420,7869822533871926741820352751681559),(421,517961789863288870),(424,309521281802273096545872601122),(426,124257096065138),(437,41875428505705514068095989635116130338),(439,517967839459205205),(445,623992510224960954011648270395),(447,1053947875585507377),(448,1035911486843314200),(449,1040455772025577518),(456,297138254189013385769539436578),(461,297135835857889432578000748568),(462,9298167925031744307247),(464,1841990940970115082),(466,69520318695538267999698986),(472,8633941019883402027051),(474,15089837520495373991959),(479,8338473319550704877655),(480,1135012671697158205),(482,116561924391106),(484,66526963752982),(485,1010191112391569784469671477258),(491,1425454),(501,102816485163122),(502,1071983720075436198),(503,2312442302471184555697872650436626),(506,9150404801458388541468),(514,128656887865482),(521,1058448728716075162),(525,122059885224090),(527,9335043395481851289746),(528,102815948431406),(545,1121499123834839191),(550,616559428421391601848783036519),(552,100065222246415),(555,129208120270962),(561,1522263958689046546),(563,14295916658),(564,14161174642),(565,123709152518301),(574,123157516845110),(575,8634076110285540769907),(576,1135041810433212531),(577,8781708649256550039720),(580,1013430875457847450),(601,15052993577442018426905),(605,139103925796981),(607,1035913683047768086),(608,139104933027954),(609,134704335839346),(617,74961702850853658038632600),(638,15436898419),(639,1017928977057505394),(646,1121520016837673154),(649,16980476061),(651,139103322153074),(652,1017935575871864946),(654,9298276030116244635762),(662,20771621605574722358410737808524582946),(666,1139547610761887858),(667,106114617385105),(670,1035927976699158551),(671,8634076146573854212211),(672,999920077784039539),(677,1787947744971800582),(681,194620672491619),(682,194621209362531),(683,98967590625448),(684,136903694655602),(685,15705358563),(686,864793387063525432),(687,123157785804858),(693,98968060395688),(694,1013426478418247825),(700,76171477274730071583096892),(703,56631425966121),(722,8302034738949739716753),(723,1121520564580032626),(728,128108541313192),(732,1139547610090455154),(737,16712007769),(742,32040223987483365243158598),(745,842269348861263986),(767,102816619225202),(768,123709890822338),(773,1103484175300837491),(780,139104932954226),(782,9335169522659562455155),(783,9335169522659562496115),(784,139104932921458),(792,139104597115074),(797,13724936103172250435636),(799,139104932823154),(800,139104932790386),(802,1121520564311597170),(806,999920076105867378),(808,7158178974346683564166),(809,12482699290),(810,1035927975759634514),(815,563013182521401386),(816,1013416579524960410),(843,1751918947952836614),(845,1769933346462318598),(846,1823976541990764550),(847,14315123789751604543522),(848,1139547610358800498),(849,1841990940500246534),(850,1842020078632157194),(851,15089887040847405711394),(853,837770147750289523),(854,999910180501151859),(856,17530678889124769464139782),(861,14794739135668052885538),(862,75263934305749616066535569),(865,3186987),(871,3350827),(872,1135036313881764015),(874,282280554095039643588122443794),(876,8634112177563386011744),(879,2028399433919380983149711151349784),(881,1117015865373171770),(883,8671010165468115255410),(885,139104932790485),(886,123708078497937),(887,139104932937909),(888,107214867447922),(889,1837523629186318408),(892,1053965471060451424),(897,117270416639048001968898082),(898,37480390175749196260900892),(903,842273197957398643),(905,1035933477075869760),(906,1139547610090717298),(909,517946396431958042),(912,120897157294488381219569714),(913,37481165033586331208130648),(915,309521281802273096545872609314),(916,16040878255),(917,15052993577441884241949),(933,1103481976277581939),(939,68726658236513),(943,56524034345510701504708722),(951,102816619380850),(956,139104932765890),(965,309519770349819128640803627054),(968,70730646814484620961644594),(971,2150183024433192946639856491315210),(972,842273197487636595),(978,864771402066083904),(980,112434676557185976996888658),(984,1008886590141939808),(987,4612231017761222754369),(991,35738087784477),(993,2150183024130998385228195511517224),(997,2028481147029101878752365689094162),(1000,292766415130648601),(1005,1121530462131069129),(1006,517973337956999210),(1008,9335169523761758757043),(1009,15089796978749791723538),(1010,100609340956698),(1014,2535598340524258100406781188079688),(1037,30226687684108831536250908),(1042,1013416029835419671),(1045,579425458483194323611368767535),(1048,1842004685469474822),(1050,17531121683048928624328710),(1054,1841990941238583302),(1057,16616587303057544092882480982233595910),(1059,579425458704555253046377447483),(1060,579425458704555252495883436079),(1061,15053106169082507141192),(1063,1751930493898776586),(1067,247605841542286926641138581510),(1068,1751932692922064902),(1070,123157785280570),(1074,15052993577442286829597),(1077,4243233054552609906714),(1081,2139975450332613459983),(1085,16616668450029234759063359578326515718),(1087,3689641581156973805602),(1089,34457595885251622315941917),(1091,15905333265),(1094,2535548817784198423395765091368994),(1101,123709823721632),(1102,6510166086),(1103,2312442299146564760276648040136722),(1104,6980165667),(1108,1117019166458323040),(1110,4362534929),(1111,15089648340169805389834),(1112,66528238952536),(1113,1035907085978312785),(1118,463901001410535466),(1119,76171477274730076348792938),(1120,37480390193765244306243612),(1123,4362534959),(1124,16616668450029234943530800315422031878),(1125,6752183951743557361734),(1127,297136439988694785724531474466),(1128,66526963753040),(1130,54979943850018),(1131,128657760149651),(1132,95664223035426),(1134,8523269560995225804859),(1137,3691192334),(1138,284757342085487236225473667087),(1139,68723839295544),(1140,725165861937872960),(1141,995401079087431744),(1142,247604632505755320172889169930),(1150,12482699287),(1155,14899970243),(1163,1117015865104736310),(1165,9150593972441799458873),(1167,391845606865551379),(1173,544999333499248727),(1176,9150620994032718315568),(1184,68723839205405),(1185,8486340029205837258813),(1188,8191047976401876213782),(1190,66527366266918),(1192,563008782662639663),(1194,2332724718724998253256490438705158),(1196,66524816048183),(1197,1035930179346415643),(1201,14831853648),(1208,100065222516762),(1211,9150639008432972570679),(1213,563016481592983602),(1215,57179973885999),(1217,463901001343385614),(1218,463924642386993199),(1220,53332220223571),(1221,66524816007216),(1223,16980344949),(1224,76171108344353298612043910),(1225,70726772624412777812230184),(1226,4362461226),(1227,139102986346675),(1232,14899765402),(1234,563016481593065532),(1235,1139532765609566362),(1237,68726658138172),(1239,68726658039856),(1242,66528238952504),(1246,8634112159971199967296),(1247,15089887047994768236578),(1251,68723839295536),(1254,1139544861915750605),(1260,6510280721),(1263,16980541665),(1266,5838684185),(1269,15033565265),(1275,16980476001),(1278,68726658187338),(1282,213009),(1283,3959660566),(1284,385050),(1285,105559626350606),(1287,59380540907593),(1289,794716),(1292,129207784300683),(1294,3691200537),(1295,180241),(1299,5838921754),(1301,106114214789265),(1302,794712),(1303,56630755123222),(1307,68725986951197),(1309,68725987016733),(1311,486447588393173007),(1313,66527366496326),(1314,1810529),(1323,5838921742),(1324,262473513392659557448776220682),(1325,544998784011919447),(1327,56630755123282),(1332,136904701575337),(1336,6510272526),(1337,1121523315976364201),(1342,47832514355250),(1346,106114214731921),(1348,8634112156672665083962),(1352,68726658236496),(1356,56631359103050),(1357,8486502173637977514081),(1360,12282282007),(1365,56630687973431),(1368,66526292623385),(1371,123617277192009961460531234),(1373,8634112154473641828406),(1388,5369282607),(1395,67103500249627421611810866),(1398,6510166030),(1400,12281339927),(1404,16712106073),(1405,3959660558),(1406,837755302261776400),(1408,63227757641747),(1410,56630687957006),(1416,563016481593196636),(1425,14905446625006609326090),(1427,6241755206),(1432,106114617417873),(1435,68727597441077),(1436,1237018),(1438,58830449516621),(1440,563016481593188444),(1445,563008783467946013),(1446,12550815901),(1448,6715263427703984365622),(1452,8389402653),(1453,1777761),(1460,8117346601489736605841),(1463,76170960747899201392476234),(1464,9298194926832661831741),(1468,247605539200129040543652315146),(1473,1135035763991093344),(1475,139104932790453),(1476,819740898048262191),(1478,563003285909807163),(1479,4243233079294842822703),(1481,111607343226967),(1482,6980116528),(1487,102816082509963),(1488,12953264273),(1496,12281454639),(1500,12550750365),(1508,12550750355),(1517,297137347494716231541116469282),(1523,3154403342),(1528,97313691721775),(1532,68723436568605),(1533,517946396499173414),(1534,35737819275289),(1538,563016481593163832),(1539,385046),(1541,136354475212888),(1543,8486511180284925698087),(1551,1008889885857603631),(1552,463901001410535438),(1554,56630687907854),(1555,4362567727),(1560,562985691509047338),(1566,837768498281513018),(1567,864776894657552398),(1571,68726657777681),(1574,864790096045736000),(1575,824256600088977543),(1578,126456722677824),(1580,1053964372689502346),(1582,139104597393580),(1585,544992186270933074),(1593,1425430),(1609,8301872591221211742263),(1610,66527702081584),(1612,486447590205251631),(1615,105562780327978),(1617,517972787932479526),(1621,1117015863091470423),(1623,134704335896755),(1626,136354475475033),(1628,1269807),(1637,123709823795354),(1642,15503966383),(1649,517972787999858726),(1654,1071953480081793039),(1657,1135033558256771143),(1658,12282093703),(1665,139104597393589),(1667,105562780606528),(1671,1117021365884239977),(1674,8486371567602402451558),(1675,8302034751047320739985),(1676,16040943662),(1677,15503990959),(1678,123709823729818),(1692,247606446115881703097323814922),(1693,99517682008208),(1694,9150404784419448447030),(1698,999920077112828061),(1709,1058470170803429546),(1714,122059884806219),(1722,517946396499173398),(1728,122059884806241),(1730,10200997911),(1731,8633913996085943459883),(1734,102264782405655),(1735,12215058455),(1738,3948067134974747607087),(1739,130305751867434),(1743,47832514355238),(1748,35738154885145),(1751,90068884541281916531621932),(1752,1819518574713471015),(1758,136903694819497),(1762,106114617442449),(1763,123708011569297),(1780,8120967241),(1792,563016481593188412),(1794,102816284008587),(1795,1135043456009175137),(1810,270248417060904986),(1816,131407344877615),(1819,68726658187306),(1824,7158178969948368552070),(1825,8486367065094702358570),(1827,6979854353),(1828,47832715468825),(1830,68723839295535),(1831,2029367053930761338907),(1836,123708011577489),(1843,481918149437308975),(1844,112434676557185976996626482),(1845,12953395246),(1850,7158178974346951868550),(1853,15503966230),(1858,35737282363430),(1860,544998784011919398),(1861,168799994745461830155495944966730982686754),(1862,16979828845),(1866,138548129792015),(1869,68726657769489),(1884,6912925713),(1888,6510190640),(1900,7158178974346683531402),(1901,9298023770806375309376),(1906,15772401679),(1909,107212048482320),(1915,7181254691),(1916,85771570872342)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2575812 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17f40d380ab0cc5 0x2ae12285670f72 0x22c44508475019d 0xcb40f980ab0b36) (w 0x1a044d284150716 0x271c054862906ce 0x4c01280a90232 0x23b436f402580ca)) (q (w 0x1641a2823d02ea 0xbac2bf85bb0fba 0x69c07981fe80cb 0x1641a2823d02ea) (w 0x15fc2dd87dd00ca 0x23ac346406585d6 0x30415b80b48153 0x20ba055c175069a))) (q (q (w 0x5f441040a98152 0x16d40098827105a 0x4c62a40b5804a 0x17d413e40cf804a) (w 0x5dc03e825907ae 0x341a079c1bd0502 0x3cc09c877f0372 0x180c21d80cf129a)) (q (w 0x20b42cd8803192a 0x9405a8013104e 0x175c29480a8819f 0x2a601280b5019e) (w 0x4cc09c801f0efd 0x2ba00fc0011006 0x20b405489bd18aa 0x2b9a054c013004a)))) (q (q (q (w 0x2c4434084f10686 0x2d600081330c52 0x4c413892b0275 0x9441680a90c52) (w 0x1b7c174854c819f 0x1d7415d82b711d2 0x178c22e832f12f6 0x1dfc05a8ccb0bc2)) (q (w 0x1e8c09981390166 0x127431488031046 0x3943d240b59042 0x11c021856d189a) (w 0x4ac097854d013e 0xf5c39d8a190316 0x1f440e8093140a 0x4543ae80b302ee))) (q (q (w 0x208405a817501da 0x22c44da849d019e 0x2a4314882709fa 0x10e0098025105a) (w 0x15e44da85d900c9 0x1e8c02189bd1052 0x4c41388031046 0x20b405486290cea)) (q (w 0x226c2694025804a 0x147c06581850ada 0x1b8c39140438002 0x11e40b880d0a52) (w 0x6434680ad13bd 0x2044023880b0a12 0x9400988171032 0x11e08280028033))))) (q (q (q (q (w 0x3ae43a640658ffe 0x4ec5c9886d0086 0x3343c989a708ce 0x4cc4d08889112e) (w 0x1e1a04fc0010272 0x2a6000824d134e 0xc2056c5090481 0xfd43bd8031820a)) (q (w 0x246c01887f28167 0x416d83168063 0x5a41eb8233016b 0x1c1423d8667065a) (w 0x13a422e849507b2 0x3b40b981050206 0x444a484f1081e 0x4ec25388d105ae))) (q (q (w 0x4cc00c809f0272 0x460008013004a 0x32c0d4810f0e5d 0x1e1c4ad87510b36) (w 0x65443340cd8272 0x10c0c08380819f 0x4c06680cf0cc2 0x4ec55884671342)) (q (w 0x4e4054845d004a 0x27c00880010266 0x4600980250032 0x222c294831d0e45) (w 0x5cc00140439102 0xfe409d80a9984a 0x21bc066c50b09d6 0x222c3e487950086)))) (q (q (q (w 0x6409c809f0022 0x409980250026 0x22c14c88c88023 0x213c1a4401990fe) (w 0x10e0ba88ad00fe 0x219c3b580cb0e8d 0xbe03f802e813f 0x27a03fca0900e1)) (q (w 0x1ee43fc80f50086 0x10e0bb817510e2 0x302c09283fb1531 0x22c0d986a310da) (w 0x222444783390ee2 0x1bca067c87d0f8a 0x10cc3a4874307f6 0x12842a1843b0ada))) (q (q (w 0xf3c52f849d0956 0x2814045809f0d46 0x396000817703d6 0x1822079c0b50675) (w 0x1b140e681430532 0x1a8c34d894d0942 0x1ebc04583cf077e 0x218c04988671152)) (q (w 0x123c1df410f85fa 0x8450280e5013e 0x156c07e80f702ee 0x3cc08785170a12) (w 0x3b403f855b019e 0x3f407b81770042 0x27e0ba80bb0276 0x59c3b986ed10dd)))))) (q (q (q (q (q (w 0x220474a813b01ee 0x225c0ba81771116 0x9400980bb013e 0x23f43f4409f8022) (w 0x33e47e87fe8177 0xbc3f981b30e6d 0x3f43fa879b02ce 0x4ec6c78a270a7a)) (q (w 0x8401280bb019e 0x4c04f817502ee 0x23f4400402f8022 0x4404f8175005e) (w 0x1ffc712838a8023 0x42400d86a2805f 0x1c0a04fc0011536 0x1a5c35884f106f2))) (q (q (w 0x15c05f810309d6 0x4cc054800307f2 0x4409d80cf8002 0x20443cf880d004a) (w 0x26fc0a140e58026 0x1edc64a8a910c66 0x1fc40985d90b36 0x20340088b3701ca)) (q (w 0x4c40888170f3e 0x102402b82f480ff 0x5cc0818b050872 0x22243e2801d079e) (w 0x39609f85b510da 0x297c0b986a50249 0x1f1443e801d00ba 0x147422e886d1112)))) (q (q (q (w 0x4cc072855b0a32 0x433a813b0282 0x34741fc80a881cb 0x22243c980e50a16) (w 0x4e409d81330f8a 0xc00e886681cb 0x39346d7401d83d6 0x1b5c1618c310476)) (q (w 0x40c2a580050d96 0xcb44e381eb003a 0x3ce17e83670716 0xf5c0d380b510c5) (w 0xb0c6188e670476 0x40c002869d0dae 0xbf40f5801d01da 0xe2c19689c703e6))) (q (q (w 0x4fc0a080f306ce 0x1f0a00ec0e50276 0xc603887107de 0x2d60f5838b03e6) (w 0x3ce2b485670d01 0xbf405a8af10f85 0x5ea05ac38b03e6 0xc4ad810f8a16)) (q (w 0x8e42b5411583d6 0x21640e982cb0d3e 0x3b40818317062a 0x2641eb80b5022a) (w 0x271c0f9813f03d6 0xd9c079838b065a 0x4c09d80e5003a 0x76008807f004a))))) (q (q (q (q (w 0xb9411d80f30da9 0xd341a781f301fa 0x4ec4e3838b02ea 0xbf403f8367003a) (w 0x21ca00ec011004a 0x2661848179018a 0x4ec3e280651111 0x1960128013003a)) (q (w 0x117442583d90929 0x13c40b984e90d4a 0x245c16b88d11292 0x9fc3cd81310062) (w 0x4e40a080b300ca 0xd9c09d80f30266 0x4008801d00fe 0xcb4060889e8063))) (q (q (w 0x38941a6834f02ea 0x7cc0798031005e 0x1fc1b389c70716 0x460128011003a) (w 0xc5c16581d30ad5 0x51c3f5401d862a 0xbe4178109013e 0x4cc09c80cd0efd)) (q (w 0xc600088030f46 0x269c22e8c630275 0x4fc3bf802f0002 0x1e8c09981390282) (w 0xbe41388031046 0x208c33a81670275 0x1a8c07e813a80cb 0x22c032882f0212)))) (q (q (q (w 0xbc0ba8177011e 0x209c41688230f46 0xbe0098011004a 0x4e405482ed0efd) (w 0x1cea032c7a30266 0x1d740328a050dda 0x207409d800301ee 0x208441388030f46)) (q (w 0x4c0128011005e 0x1d6c06588188023 0x9a012c8070e72 0x76c281402797ce) (w 0xa641c7402f8e0e 0x23c1924065863e 0x27e295812080ff 0x2362054c2010275))) (q (q (w 0x2d6c07c40b399aa 0x25fc2b28026816b 0xf5c0498445051e 0xf142338060804f) (w 0x26440f2812907da 0x100420186e701f2 0x29cc1aa86450906 0x8c2030c5f308ae)) (q (w 0x47401340c58982 0x2540b987e4804f 0x7ac438888b06ce 0x29e09280a68197) (w 0x14c429984750151 0x16c2054c811088a 0x1bac339853f0772 0x13c453880cb002a))))))) (q (q (q (q (q (q (w 0x45168a13093a 0x3a439588c0819b 0x29a072c3cf088a 0x3941b3805d01e6) (w 0x29c4047808b0d46 0x332072c3cf1602 0x21c446a83d70d56 0x2a409d81eb01ca)) (q (w 0x14ca054c0270022 0x3360478831024a 0x2c9c07e87e30249 0xc1878a2c8213) (w 0x20344088445079e 0x424001411583d6 0x13c431f80cb079e 0x11145168a1301d2))) (q (q (w 0x4ec0f5811514e2 0x9e00880a9004e 0x9c43187af0165 0x167c0d040a98002) (w 0x21a436c87e50afa 0x196433a8015032a 0x218c46a83d7079e 0x206a059c7af10ce)) (q (w 0x15f41fd836f0b3a 0x21a436c8b6f1356 0xd9c3f28139002a 0x23541eb80b310de) (w 0x2a4433813b079e 0x218c3d7880b0022 0x16ac31840a9804e 0x2ce41b84c10c42)))) (q (q (q (w 0x202c05988dd10dd 0xab41b540b3906e 0x740ef86a1033e 0x3ae43a088cb062e) (w 0xc46a80ed07ae 0x2cc433813b079e 0x20dc3d788630152 0x4432c80271016)) (q (w 0x9e04c8174803b 0x1a8c4aa843d0e55 0x2c0424d808b11ca 0x295c513807f094a) (w 0x1fa403183cf020a 0x266406879f1022 0x1c943e585631cd1 0x37c09f81f10636))) (q (q (w 0x414513834b14fa 0x1e2c44840a98576 0x30c444540b390ea 0xd9c07980948197) (w 0x1a8a054c1050152 0x2c040818831023e 0xf3c02e8095024a 0x1fe43fa880100c6)) (q (w 0x4ec04c81eb0152 0x4260f3838c80c7 0x504046836310f5 0x194435822d184e) (w 0x18442a780e68233 0x12442468175019a 0x19242a083f9113a 0x13c42fb868b0c4e))))) (q (q (q (q (w 0x29c446a8a1307ae 0x1fa43cd847d088a 0x336000813b0fea 0xcac61e8b690ef9) (w 0x29a45c3873909e2 0x1e7c2af8a1f1426 0x1bc24e8133101a 0x2a2073c13b0022)) (q (w 0x39c054c34b032e 0x3340828a57144e 0x7400886590276 0xe6c1d080de819b) (w 0xbe23a802e81cf 0x39208ec98f0c25 0x26405487f90f36 0x4432c80cd0276))) (q (q (w 0x38dc3e44099803a 0x3360cc819d0f7a 0x111404a805d00d9 0x1fa43cd880108fa) (w 0x9bc092406d8fea 0x2d6402e8109004e 0x20343cf8819088a 0x1bc0548095820a)) (q (w 0x15cc09d806d020a 0x26400e80110cb2 0x4432c809900c6 0x144405b4063803a) (w 0x1bc405a806c8153 0x66408640b58276 0x23c04a80e90032 0x127407c810502f2)))) (q (q (q (w 0x4ec05a810500de 0x7437886590ae6 0x107a00cc01100c6 0x2a438a85b908d2) (w 0x27c1da40958de2 0x1740518125093a 0x1fa43fa80951002 0xdc2ad813b0f36)) (q (w 0x1e6c09d83cf0006 0x41473d40958ff2 0x65c0e7409f8276 0x473d40a383e2) (w 0x151c68b86008153 0x3960c38660816b 0x2d6000818f0169 0xf5c07cc2270275))) (q (q (w 0x2e22086cd1b0213 0x43408fc7e90262 0x43602d8d1b07ae 0x48609d8227023d) (w 0x5aa04fc001013d 0xf5a093c77b016a 0x1be41eb41299b8a 0x4b659883d68257)) (q (w 0x35d409f80a30619 0x2c9c37940a38576 0x127c2528491076a 0x1fd409d85310a66) (w 0x4343f984450f36 0x27e054809f00b6 0x1fec6c38e371001 0x4dc44540a99576)))))) (q (q (q (q (q (w 0x393c0cb81c710e2 0x84405482bb10d6 0x175c289877a8153 0x1fe404987dd15f6) (w 0xba086c21100b6 0x51c5168a130126 0x4e40a08197181e 0x43415d886b1c9e)) (q (w 0x20405486750422 0x4ea017c05b013e 0x16c3f9806d80da 0x16e423482d88153) (w 0x59c3ff810d8e2a 0x2a433a804b025f 0x4ec3fc87f50fe6 0x156c1eb802f00b6))) (q (q (w 0x594445402f813e 0x3cc44040a990e2 0xa1c186834310ae 0x2a46ca81c70516) (w 0x4140408141019a 0xf5c52b808d144e 0x144c6cb84ea8153 0x215a09bc0010a2a)) (q (w 0x71c186828b050e 0x4dc3c687891b2a 0x4cc0a0808d0152 0x4145138a57140e) (w 0x4ec0408211005e 0x1be2017c09f07ae 0x1b602d802f00da 0x18542dc891713b1)))) (q (q (q (w 0xd1c3138caf0e6e 0x4dc3458b3108ba 0x4e43bd8515134e 0x2a6000805b0266) (w 0x1a8c27881250a5d 0x175c20680530d1a 0x18ea029c7dd04e2 0x117c24982f31486)) (q (w 0x59e1a686170c26 0x1a7c2cf80f1014d 0x1a8c38f8167056e 0x14c10a820d0d2e) (w 0x5dc010867501fa 0x1fe455d813b02ea 0x16c3cd87f5013e 0x12c097813a80a7))) (q (q (w 0x1b433a80a900a6 0xbc37c80810ab6 0x16c3fa809f0ff2 0x184c23984628097) (w 0x8343ee40538c2e 0x15443098db10bba 0xc34011869d0146 0x33447e81791aea)) (q (w 0xaec09f814104a6 0x156468a839880db 0x256c3b5888902fe 0x33400140a7813e) (w 0x127425480a7020a 0x4ec08283c91292 0xbc37c808100da 0x1b600081330096))))) (q (q (q (q (w 0x29e351884b1425 0x1b6025806d0ca5 0x145459888b3045d 0x3602054c09f12b6) (w 0xaec2a8861708ba 0x4dc3ba40f18002 0x11c09d412f8332 0x4cc09c812f01e2)) (q (w 0x1bf402940a98152 0x15440cc8215000a 0x3ec51382bb0e36 0x194a002c1750202) (w 0x204025806d0152 0x5600a802f0df2 0x34c509402f8212 0x41eb81330126))) (q (q (w 0x543f983d71412 0xc3200ac05b005e 0x2622017c17919da 0xbbc30a846308de) (w 0x2fec10481f3034e 0x154c0e389831842 0x1c4438080530ac6 0x5cc5f388310d3a)) (q (w 0x4fc0a082bb0202 0xf5c2da8c73020a 0x10dc1ed88648097 0x111442e8a130d62) (w 0x1a8c0b9880b101a 0x5743f480fb0202 0x1b63cf88131512 0x17042dd82bd047d)))) (q (q (q (w 0x13ac22e83f90c2e 0x1fa450984f109d2 0x5e40ad8a891016 0x54408881300b6) (w 0x5740368001013e 0x27c02d88131512 0x1b60998253002a 0x1b4054c1150275)) (q (w 0x1b600a809f1016 0x1d6c50285370e71 0x1fa4036817501ea 0x82a036c01500b6) (w 0xc3404682bd056a 0xcc47e80d382f2 0x204c406882b0b3e 0x204402d87e9038e))) (q (q (w 0x16c05d40f1813e 0xb1208ac0150177 0x234044812f85ca 0x5d40bc830d0616) (w 0xf5c0e380f1022a 0x16c3f4881100da 0xc2a00ac015013e 0x71c046830d025e)) (q (w 0x1a74591406d809e 0x260c61080550476 0x15607d810102e6 0x22c0bb805715d9) (w 0x45477281788117 0x5e200ac001002a 0x1ce2036c17500da 0x287c1eb80f19b8e)))))))) (q (q (q (q (q (q (q (w 0x2ee00a80bb180e 0x23f403c8273024d 0x2ec00a805b01aa 0xde01b813a80f3) (w 0x3be203cc05b00f2 0xbc1538395030e 0xbe0ba81390576 0x1ce00a8c0700e5)) (q (w 0x1ca05dc0030275 0x4cc072407380f2 0x23f450f80f080f3 0x39600a805b0fd2) (w 0x4c447e807902e9 0x2ea03cc05b002a 0x281c01784bf0eea 0x39400a809f11fa))) (q (q (w 0x371c228402f80f2 0xbc05dc77b15f6 0x5402d80e500f2 0x5408f8109005f) (w 0xbe01783d700b6 0x5e40428dc715f9 0xbc2fc801502ea 0x39603c809f00e6)) (q (w 0x39447e80bb0fd1 0x17e402d801500f2 0xbe04f8073005e 0x4e43c1850b09cd) (w 0x41d483ab0266 0x1fbc403865300e7 0x5602d8015005e 0x284c1e780e90b99)))) (q (q (q (w 0xbe252849f088a 0x185c22e8d650b81 0x42a140798002 0x2ee00084ea813f) (w 0x1392072c00109dd 0x448340f18002 0x456000841a8213 0x193208fc00118b1)) (q (w 0x42d241278002 0x36600080d8825f 0x269a09bc0010405 0x4356413f8002) (w 0x5a60008d4482cf 0x235a0b5c00108fd 0x435e417b8002 0x61e000854082ff))) (q (q (w 0x6da0c9c001037d 0x404141958002 0x6000818c8107 0xf5a0c6cd5b07ad) (w 0x77c1eb419f8456 0x68e11483d68343 0xf5a0d2c27507ad 0x1ca41eb41a784d6)) (q (w 0x6be5cf83d68353 0x34ea0d8cc4f07ad 0x19441eb41b384a6 0x6e62e983d6836f) (w 0xf5a0ddced907ad 0x38141eb41bf8826 0x72636883d68387 0xf5a0e6c1dd07ad))))) (q (q (q (q (w 0x94c01641cf9c82 0x12e129804a805b 0xd20e8c0150021 0x41c42141d3805e) (w 0x22f4186891f0332 0x1443cb4107838e 0x1e7c4088c21117a 0x41c3dc8e8a83ab)) (q (w 0xbac0ea82bb06c6 0xa3c6138065118e 0x2de05b863e820f 0x284c18680ff0069) (w 0x111415d81c7145a 0x1e8c41188271042 0x3fe17e80151006 0x75e2b485630c25))) (q (q (w 0x41c2b2828310e1 0x19d432c82fd006a 0x179c30c40ff81fe 0xbf407f86f1016e) (w 0x2de0e880710b6a 0x289c24d81330355 0x3fe40883cf020a 0x200c14280870049)) (q (w 0x6ae00a879f101a 0x27418680170e75 0x5e40e8827038e 0xbf404ec1070069) (w 0x19d432c85b5020f 0xaec00b81d103ae 0x2dc33a80150356 0xc6c0ea401780e2)))) (q (q (q (w 0x7f41478c2700ca 0x6ae00a880d1006 0x1bc44e6850d0c81 0xbf405b80170982) (w 0x18c405401783a2 0xf2a05bc0151006 0x284c04584f3028e 0x209c410882f00ba)) (q (w 0x16d400a87a303ab 0x2dc15d81d7002e 0x1e2c031886e83b3 0x16d400a81d703b2) (w 0x76605b82bb002e 0x541ce804b1411 0x16d40ec81ab002e 0xbf4726809c8097))) (q (q (w 0x27615d81d70cb2 0x1c4c0d5c18502fd 0xbf45fc877f006a 0x200c15d881d0096) (w 0x74400a8017105e 0xa6c0c5873883b3 0xf046d4838d0eb6 0x1c0a0c5c0151926)) (q (w 0x1a5c1bc848909e2 0x13c4728133026a 0x62c01a8a57144e 0x201c408881900fe) (w 0x5c17e879f101a 0x372025c1d90096 0xaec0eb878b0f92 0x76400b85b50096)))))) (q (q (q (q (q (w 0x289c01a404b81f2 0x12c054880a80ff 0x1e8c41181d48153 0x37600b85b5002a) (w 0x21bc44581d31459 0x3cc04b418b8b6a 0x1f0c180819b06ce 0x239c4e381f30636)) (q (w 0x62c0cdc36701e6 0x37400b85b505fa 0xd2054c0f90152 0x12c17e80370006) (w 0x209a06ec8110f3e 0x25a018c0150062 0xc40cd87c91102 0x16d417e803702ea))) (q (q (w 0x374054804b002e 0x301c17e829e802f 0x222a00bc0170063 0x1f4201bc1eb008e) (w 0x5a025c7730642 0x65c01d40178082 0x2fec1b1836103de 0xaec0eb838b071e)) (q (w 0x2a614786048077 0x39a206ec08b028d 0x1c7c43d85510192 0x21640a080a30636) (w 0x41452b8a2714fa 0x12051c2bb03ae 0x209c41489bd003e 0x472002c017002a)))) (q (q (q (w 0x18c08880ad0db2 0x2dc15d8015000a 0x5bc5094005802e 0x20bc41485d901ba) (w 0x2b63d188271042 0x18c08287af012d 0xd415d81d7002a 0xaec0eb8005015a)) (q (w 0x5c17e8015016e 0x223c0be8884800b 0x3fc01a40ad90d2 0x34e2064c00505fa) (w 0xa545bc40f986e6 0x3e42ae838d0636 0x206432f89fd00b2 0x204c40180650192))) (q (q (w 0x5440688111512 0x4bc6c24059802e 0x21fc04b878f06fe 0x6043b540978222) (w 0xec021895b0642 0x14a417e80970aa2 0x26f40ce82bb03ae 0x142408e8017002a)) (q (w 0xaec002810b04da 0x1674548400580b2 0xfec0a386f30286 0x211c4fe82c90c5e) (w 0x209c4178829137a 0xaec0eb82fd0f46 0xd2c01180a28077 0x334032803514ae))))) (q (q (q (q (w 0x196401d80b305fa 0x16400b801503a2 0xaf43904005800a 0x8f40ad820b0d76) (w 0x309c18d800b1d0a 0x7f40e3859b0b3e 0x2a2441588131006 0x543cf880d1022)) (q (w 0xee002801705fa 0x21246ca85fd1931 0xbf44138829137a 0xaec0eb81068087) (w 0x5c002803b0086 0x9744478659002a 0x5c002803b0086 0xe1c5fd4059802a))) (q (q (w 0xaec73381c71b2a 0x231c7468390812f 0x25c03b8943051e 0x399c0a2836106c6) (w 0xaec02180590422 0x5c17e80150076 0x200a01dc675000a 0x1400b80150086)) (q (w 0x27f4218800a8087 0x204c40c81c7130a 0x1400b88111512 0x22fa005c03b0086) (w 0x5c17e8015013a 0x2c01d8043000a 0x84404b80ca80b3 0xec00580590576)))) (q (q (q (w 0x48c002c0050086 0x1a2c31381928017 0x4e4417877f0a2a 0x20a40b2821110d6) (w 0x5440187a31046 0x4a01dc0170016 0x2640684013802a 0x10e005803b002a)) (q (w 0xc6c1bb844f17b5 0x231c61389510152 0x1e7c40988190bb2 0x4c32c803b0ae6) (w 0x10c1ce8017000a 0x224202cc0150016 0x75c0668e4d0232 0x10c02c80778576))) (q (q (w 0x10e01d80170016 0x20340438bfd0049 0x10c01d800b0f3e 0x10e0cc8144804b) (w 0xc6c1b181191d15 0x196403288c7184e 0x9415d81d70cea 0x1400985730cea)) (q (w 0x16005803b0086 0x1dc01d81490015 0x5c005803b000a 0x2e1bb8390800b) (w 0x1bbc08640138bb2 0x96002801705fa 0x74401281230ab5 0x19c3ad403b802e))))))) (q (q (q (q (q (q (w 0x29424e84cb006a 0xd202cc0250ab6 0x1e7c17e8811008e 0x15c07c4067800a) (w 0xd44fe85bd144e 0x176403385730aaa 0x1c9c55b871105fa 0x204c00281d10cb2)) (q (w 0x5c032879f101a 0xec40c80151006 0x15c147806880af 0x1862033c0151006) (w 0x200c002806702a6 0x19e4058057002a 0xc7c04680fb1085 0x8b40e3806d0636))) (q (q (w 0x1e7c40888c7184e 0x54401828f101a 0x309c18d800a80d3 0x2e12e828f118e) (w 0xc7c44687ed0a5d 0x231c613844f0896 0x176412e828f135e 0x1440580671032)) (q (w 0x5c409880d0f3e 0x19e02b80151006 0xbf412e8059102d 0x200c00b8807000a) (w 0x1660338057002a 0x176403485730015 0x1402b80591032 0x200c00b88130f3e)))) (q (q (q (w 0x5400c400b802a 0x1d42c2862080af 0x744012855b000a 0xf943794025802e) (w 0x1d5c02e80dd09e6 0x1e8c0058a2d1426 0x208441788291046 0x16600a8017004a)) (q (w 0x1417e80370069 0xf342c04037804a 0x264c2fe88850396 0xd442798a59051a) (w 0x3345c682950a5a 0xc6c1b380f3138e 0x38940a088e7063e 0x1401b836711ce))) (q (q (w 0x1640e886590016 0x16402b8017004a 0x94005800506f6 0x1640e88659002e) (w 0x22446ca888a806f 0x94005828f1c9a 0x15e00b803700b2 0x9400580cd007d)) (q (w 0x15cc00b81d10cb2 0xdc02c828f00ae 0x9400a8037073a 0xde00a8170804b) (w 0x132c01b88e902bd 0xfe01281d10a52 0x198401a81850e25 0xdc6c281750266))))) (q (q (q (q (w 0x5440e802505fa 0x36140874057807e 0x20a43d1800b006e 0x5c0128005105e) (w 0x15c2b9803f002a 0x6040af40378076 0x1dd41a8403f8996 0xfc3ca878f0f12)) (q (w 0x9400580050222 0xec0e88659006e 0x1d4c1a84025802e 0xd9c15480f30eda) (w 0x74432c80250096 0x1400580370076 0xd443ca4005802e 0x12005c78f0f12))) (q (q (w 0x3b6c3c840058062 0x15fc0554017905a 0xa6417280a0804b 0xe341a6838b0476) (w 0xc609c8365009a 0x45a01bc0150761 0xa3c61388c706c2 0xbac009403b8422)) (q (w 0x1fac03187f28027 0x25201fc005002a 0x1fac3f980110032 0x4ea00cc005002a) (w 0x2084025c09314e2 0x13600e8071002a 0x6202bc03f002a 0x13600a8057009a)))) (q (q (q (w 0x19c418a844d0c15 0x4400f817501da 0x540078827093a 0x3bc073884a803f) (w 0x7c41785d9141e 0x14c459e84750116 0x3c41389bd0a66 0x111441488230f46)) (q (w 0x12c00a80110cb2 0x2dc01f80151042 0x5401f801d009a 0x4ec1da80de801f) (w 0x14c454883e51096 0x208c3d18803145a 0x20bc41084451052 0x6400a804d003a))) (q (q (w 0x7441080c5001e 0x3c00c80150022 0x661fc8186801f 0x1efc1b285510049) (w 0x1fe43bd80310272 0x1fa43cd87f50262 0x7600280150fd6 0x7e43a80310f1d)) (q (w 0x28bc3bf849d0329 0x1bb43ae80f71c92 0x54401881d0e26 0xf043818818804b) (w 0x55434b824d164e 0x23c256845d12aa 0x126c09988e5009e 0x1d6c0ba8179145e)))))) (q (q (q (q (q (w 0x1ce458086ed1b1a 0x20344038039079e 0xc609d80150f3e 0x132c03989e50ec1) (w 0xfe0c2819502fe 0x12e07685c3145d 0x15f40de8599062e 0x7c2a883cf1946)) (q (w 0x7e00e8071007e 0xf3c75c80eb0e91 0x15442be85990096 0x7c1e78eb90e92) (w 0x1c409d80250062 0x7600781d1003a 0x4ec01f86ed0381 0x233a00fc8111082))) (q (q (w 0x1124723826707ba 0x7c3a3829b010a 0x7441388110f72 0x74432c800f002a) (w 0xc63768d8e803b 0x4ec09c800312e2 0x1fa43cd81310ef6 0xa01fc0d5000a)) (q (w 0x18fa001c13b1b1a 0x44c005404b8a12 0xc025800b8782 0x540d586ed03d6) (w 0x9432c803f01aa 0x1ce2001c00f0276 0x1d3a01cc79f0072 0x1d0c3a483510c7e)))) (q (q (q (w 0x2a025ceb90cb2 0x7ac025850b0a12 0x5401280030072 0x4ec32c800f007e) (w 0xe00e81d100e2 0x142429a88870e8d 0x209c1a8888b003e 0x196443887b91022)) (q (w 0x1c444280150022 0xe007801d0006 0x30fa005c121001d 0x4600a88030126) (w 0x10c147804911a9 0x209c012813a803b 0xc00e800f002a 0x2c00fc1230007))) (q (q (w 0xb403080368017 0x24c00881ab193e 0xc00787a31046 0x7c0e880150016) (w 0x2112005c01f003a 0x201c1c180410076 0x1e9c41d87ef103a 0x15cc00583ad074e)) (q (w 0xe00280150006 0x137416e4005867e 0xc5e4800306b6 0xe4c0d380748017) (w 0x2f243a58c5c801f 0xc007879906ae 0x14544cb861c801f 0x2192008c003169a))))) (q (q (q (q (w 0x5650984310122 0xe943bf80af1bd2 0x1e8c4118821137a 0x27da00ec82d0fd6) (w 0x284a00fc7dd0bae 0x262c4ac8de901c6 0x1fe444488710f1a 0x47c22e814b003e)) (q (w 0x7e103801e804b 0x5d4045829511d9 0x1ee4438898b00ca 0xb8c00f87f91112) (w 0x4401281330c3a 0x12ec0d6401f840e 0x4400e801f004b 0x4633a80ad040e))) (q (q (w 0x145409f806b0fc1 0xc0a68083169a 0x1c40078010803f 0x4600181a30842) (w 0x219412286cf042d 0x166c50989310c06 0x743bf808b1bd2 0x208c4108827088a)) (q (w 0xd5a00ec005105a 0x53c50984f105ba 0x1e64012800306b6 0x1c400780110006) (w 0x13c41fc8168801f 0x222c2ec8b110b7e 0xac403c85511112 0x46001814d169a)))) (q (q (q (w 0x96444865f112d 0x224468789771809 0x5201bc7fb111e 0x290c2b388010f92) (w 0x15443ee865f0b82 0x2d6444540159bd2 0x9401dc0150073 0x2040958011046e)) (q (w 0xc1403c4011840e 0xc8c2a88e89004e 0x14400882f1116 0x21c4032888c804f) (w 0x2d0470087f9104e 0x52c6f480270cbe 0x8dc0a6811f08ba 0xc01b80250076))) (q (q (w 0x219c5c187dc804b 0x4401b8025004f 0x4600182070346 0x20d2012cbb90005) (w 0x5dc0bc80bf02ba 0xa0411d82d100fa 0x290c5ca81bd0056 0x142a8859b1d12)) (q (w 0x8dc703803b0072 0x44040812b004a 0x2002015c071001e 0xe670082e112b2) (w 0x54032808b16f1 0xde45b8880110de 0x8dc00e81d706ea 0x1c3c0a682b105c6))))))))) (q (q (q (q (q (q (q (w 0x4401c835b06ae 0x560018005006e 0x225c0a68b59046d 0x4400a835b10da) (w 0x1c4007802b0006 0x460e28002801f 0x27ac1078af90a65 0x4ac5a6812d1cd6)) (q (w 0x1dca00ac0030842 0x28741ca8e950312 0xfe405d813302ee 0x284c2a884f10b82) (w 0x7610388011116 0xae32f8b590f19 0x4400a8207003a 0x3c038812b0102))) (q (q (w 0x1ea4427871e802b 0x3c4099845d02ea 0x11d42e083f90176 0x284c045855109e2) (w 0x20043e4888b145a 0xa015c02b003b 0x9443b9403786b6 0xe640080f51d2a)) (q (w 0x1dec3c480fb014d 0x1e32010cb590042 0x84507844f146e 0xac0cc80510bb2) (w 0x4cc0bb81750072 0x540128011006e 0x196403880810256 0xc6c6cf4015801e)))) (q (q (q (w 0x49441e86a70046 0x17745138a5700de 0x21c43c6853d0bb6 0x9c42df8ef70ff2) (w 0x21a2010c035074a 0xb1c0014023804e 0xe61128002804f 0xa01dc19f0005)) (q (w 0x53c001403f82a2 0x1360a680028097 0xa028c3530005 0xd74001405786ae) (w 0x1761ac800280b3 0xa030c0050435 0x1084001406385a6 0x1a60d1800280cf))) (q (q (w 0xa035c4ff0005 0x6bc001406d8b4e 0x1ce093800280df 0x21ca03bc0050d61) (w 0x17fc0014079800a 0x2060db800280fb 0xa042c1670005 0x5a400140878372)) (q (w 0x23e0dd8002811b 0xa048c70f0005 0x97c0014095837e 0x2663b78002812f) (w 0xa04ec17b0005 0x1444140a18386 0x29622180028147 0xa053c75f0005))))) (q (q (q (q (w 0x72400140a987d6 0x2b60e680028157 0xa057c1cf0005 0x11ac00140b3818e) (w 0x31673a8002816f 0xa063c1570005 0x140c840038106 0x32600280ce8107)) (q (w 0x216a002c00500a9 0x21a43de8885055e 0x145408d405580e2 0x29140c340038006) (w 0x81c2a885c107f2 0x13c400c80208197 0x1fe441380651426 0x15410380150196))) (q (q (w 0xe00780030ef2 0x4cc24d845d023d 0xd45138105079e 0x1c400187f310ce) (w 0x13c4046400380d2 0x17642df8a1307f2 0xc011802b003a 0x3c32c807100aa)) (q (w 0xbfc29e4003840e 0x185a007c175145a 0x3ec06080c31576 0x4cc0078034802b) (w 0x1fc3f9400f806e 0xc01b8133001e 0x1e1c05180348007 0x17c3f988211236)))) (q (q (q (w 0x3e01a803d020a 0x66001801f0022 0x20c1e481970631 0x1cc04d801b020a) (w 0x289a00dca1309e2 0x20843d7886f0192 0x4ac00ec86710c6 0x1a401a803d0036)) (q (w 0x6603880030032 0x155a00dc4c118b9 0x19c036801f9cd6 0xbc44240218ab6) (w 0x8c2ec8a3e8047 0x47c22e849b19e6 0x289c52b80e10266 0x12944464023820a))) (q (q (w 0x1fec23e87271426 0x1fac3cd87f51002 0x743f940238046 0xd410380210046) (w 0x155c0f6865900d2 0x156c033801b00da 0x6600180710032 0x1c5431f84db006d)) (q (w 0x1c42ad8011001e 0x3e00c80250006 0x5d44b882511b1d 0x35c3bd401b806a) (w 0x1e6c3fa88010fd6 0x4cc026801b144e 0x11a00dc035006e 0x6c3f988670f5e)))))) (q (q (q (q (q (w 0xc00c800f006a 0x24034816a8007 0x2ce4188400f81b2 0x3c09980510033) (w 0x14ca007c0d90342 0x6e22281b1196a 0x3e06c800f00c6 0x21a44338a5b10a5)) (q (w 0x214c5588764803b 0x1ac05381b108ba 0x21b400e806306aa 0xc038855b001e) (w 0x187c168400f80d2 0x5c4a0831c8043 0x841408237145a 0xdc0268cf505a2))) (q (q (w 0x68402b82b1004e 0x21b200bc05b01b2 0x36200bc017003a 0x6c4655401b8036) (w 0x219c3d8885314be 0x1ac050845d0036 0x3c00b806306aa 0x3e03880030ab6)) (q (w 0x31c057804b0101 0x5e001800f00ce 0xfc047401b80ae 0x6c0528017006e) (w 0x2002001c003001e 0x172007c7f90cbe 0xec057811f01b6 0x5aa00bc03700de)))) (q (q (q (w 0x5c00480370076 0x119c665401b80de 0x101404f401d8a0a 0x2d443f540219a3a) (w 0x8e0bc8a570a7a 0x29f424d832318a9 0x25c4011845102e6 0x8e01a816d006a)) (q (w 0x114011856d0161 0x142c283860100f6 0x7432a849d0042 0x1c08f845d006a) (w 0x21c02e82b10726 0x19c03a81a5034e 0x6c03880170006 0x3c3fd4017806e))) (q (q (w 0x1d2432f8746801f 0x63c094401b9d2a 0x25c40188174803b 0x9601a81330047) (w 0x5a011c0230069 0x6a00bc003004a 0x63c4128179143e 0x81c008800f072a)) (q (w 0x6e01b80710006 0xdc0548067003d 0x8c001401b8036 0x6e00d801f8266) (w 0x2540c6800b0155 0x2aac0ac400b8076 0x84284800f006a 0x47c22e84cb0dda))))) (q (q (q (q (w 0x2c01b820700de 0xd2011c00309fa 0x2212013c49d0caa 0x33cc1e780791696) (w 0x5ac24d80b918aa 0x36140ba8179006a 0x13c400d814b0046 0xdc1038509001e)) (q (w 0x47c22e80270042 0x5c27e800b00de 0x1f6a005c01f0006 0x1064050845b0986) (w 0x34646658d1d0042 0x1c059401b80ea 0xfc433684c3023e 0x15b400d860100ba))) (q (q (w 0x1d40d480bd1a32 0x19c6de8556800f 0x1c04f8601006e 0x2c03a81a900da) (w 0x9a003c003002e 0x1c286811508ba 0xc0128003002e 0x1f2003c0810007)) (q (w 0x1a4003800902d6 0x1e01b80710006 0x12c05781a10031 0xc00380510266) (w 0x2a840ba400980ae 0xfc062400b8342 0x2400381330016 0x992001c1230006)))) (q (q (q (w 0x4dc12440078126 0x2a1472c8035196a 0x172c2ab80070556 0x1d410380030072) (w 0x2600180751c62 0x127409e852f183d 0x2ec24084f10ce2 0x63c03a85cb01ca)) (q (w 0x155c0038a851456 0x4410380030072 0x2140b540078012 0x17642df83f9013a) (w 0x24c4c188851116 0x81c0088007001e 0x390a003c0910006 0x81c0038003132a))) (q (q (w 0x5e40028176800f 0xda004c093000b 0x16d40044007800e 0x1faa004c8270f46) (w 0x1b0c030400b91aa 0xad43808052802f 0x404082820b0d46 0x167c10980d3002a)) (q (w 0x21244de81c70cbe 0x1e8c411882f1052 0x4c4454019904e 0xc6c1834013910a) (w 0x18b43c8401b856a 0x54080820b056a 0x71c2d1803301a6 0x1fac41188291092))))))) (q (q (q (q (q (w 0x82a00fc827105a 0x4041448ce30aca 0x5e46108005002a 0xa002c1990036) (w 0x81c19e40158126 0x86001801b806e 0xdc10389950011 0x1a7a004c0210006)) (q (w 0x6c0054017802e 0xc004879b0fea 0x25c17b8d028013 0x2fc41c9401b836a) (w 0x4d445784b28043 0x28ec76088e3009e 0x1dac433878d143a 0x843dc88711116))) (q (q (w 0x6cc0c4818f0306 0x6c1ca83930502 0x1bbc181801e8043 0x66446a8018803f) (w 0x5a011cb8f0aca 0x12411e80230112 0x10c18f8e85000a 0x641478c27118e)) (q (w 0x16171801f038e 0xc8c00986ef1111 0x209c1478c27118e 0x1601080050f72) (w 0xbdc30986711a79 0x3c10380590562 0x2aec09e801b1002 0x1c0018009000a)))) (q (q (q (w 0x4cc5048002800b 0x1fd40054005800a 0x5143d140078f36 0xa7c0bc40098332) (w 0x443f5400b802a 0xc3fa879b045a 0x3e00180930016 0x1da009cc070005)) (q (w 0x2b6200acb590116 0x5dc05f80150052 0xc3cd8445180e 0x2d474d8736802f) (w 0x1e6c001822d0fd6 0x4f400b87f30fea 0x24c02088010ff6 0x3c00580050006))) (q (q (w 0x24c5058820800b 0x2446a400f80b6 0x16c00780d101d2 0x1d72004c003000a) (w 0x5e401680f70dda 0x16c3d18823103e 0xc04980050012 0x1600180051762)) (q (w 0x140bb81330131 0xa004c0030126 0x3d4009400f8606 0x24007875d0fd6) (w 0xc02d8160801f 0x2c003400f801e 0x44003c0090006 0x3c5d080068013))))) (q (q (q (w 0x4e12180068017 0x1e6c3f980151001 0x5e4082810301fa 0x2402d80350026) (w 0x1c00580030126 0x1ffc0b187f88013 0x1bb400080030e6e 0x16c00780050012)) (q (w 0x1043fd4001800e 0x20040008291188e 0x1bb400880030e6e 0x1c004800f00b6) (w 0xc01a809314ae 0x34000c00700b6 0x161d580008007 0x392003c3a90001))) (q (q (w 0x2600380051972 0x441b89630211 0x2e0008837088a 0x2d2c775801d1039) (w 0x1e0c42884f1140a 0x2dc13681090266 0x4056884501ca 0x2c00380050006)) (w 0x12 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h39 h55 h56 h59 h61 h64 h79 h92 h94 h95 h107 h109 h120 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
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
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2575812 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z4049,(R u1 Z13 1),(R u1 Z13 1)⟩,(R u82 Z1009 82),(R u109 Z1886 109),(R u56 Z2878 56)⟩,⟨⟨(R u15 Z305 15),Z4151,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1182,(R u98 Z2151 98),(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨(R u15 Z529 15),Z1344,(R Z2351 u45 45),Z3706⟩,⟨Z816,Z1525,(R (R (R Z2619 u55 55) u59 59) u179 179),Z3947⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4070,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1053,(R u98 Z1942 98),(R (R Z2960 u123 123) u125 125)⟩,⟨(R (R Z375 u16 16) u136 136),Z1211,Z2226,Z3324⟩,⟨Z598,Z1400,Z2374,Z3847⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 (R u1 Z1666 1) 34),Z2655,Z3986⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4092,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z1087 18),(R u39 Z2016 39),Z2995⟩,⟨(R u1 Z420 1),Z1256,Z2261,Z3496⟩,⟨(R u15 Z632 15),Z1452,Z2479,Z3909⟩,⟨Z924,(R u98 Z1740 98),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4011⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4123 u107 107),(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R (R Z1153 u31 31) u55 55) u151 151),Z2080,Z3091⟩,⟨(R Z484 u2 2),Z1287,(R u109 Z2315 109),Z3585⟩,⟨Z701,Z1501,Z2541,Z3927⟩,⟨Z961,(R u34 Z1811 34),(R u56 Z2767 56),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4054 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1025,(R u34 Z1906 34),(R (R (R u56 (R Z2884 u55 55) 56) u64 64) u184 184)⟩,⟨⟨(R u15 Z314 15),Z4156,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1187,(R u98 Z2160 98),(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨Z541,(R (R (R Z1364 u31 31) u59 59) u155 155),(R u109 Z2358 109),Z3756⟩,⟨Z820,(R (R (R Z1628 u31 31) u64 64) u160 160),Z2624,Z3953⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4074,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1063,(R u98 Z1950 98),Z2966⟩,⟨Z380,Z1222,Z2230,Z3352⟩,⟨Z613,Z1404,Z2435,Z3866⟩,⟨(R u82 Z901 82),(R u98 (R u65 Z1692 65) 98),Z2671,Z3992⟩⟩,⟨⟨⟨Z185,Z4098,Z185,Z185⟩,(R u82 Z1103 82),(R u56 (R u39 Z2021 39) 56),Z3003⟩,⟨(R u1 Z426 1),Z1264,Z2267,Z3517⟩,⟨Z652,(R (R Z1468 u31 31) u157 157),(R Z2485 u128 128),Z3913⟩,⟨Z936,(R u39 Z1751 39),Z2736,Z4015⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4136,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1158,(R u109 Z2109 109),(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨Z498,(R u18 Z1297 18),(R (R u109 Z2325 109) u125 125),Z3613⟩,⟨Z719,Z1507,(R u34 (R u18 Z2561 18) 34),Z3933⟩,⟨Z966,(R u98 Z1826 98),Z2788,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4059,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1038,(R u34 Z1917 34),(R (R (R Z2933 u59 59) u61 61) u185 185)⟩,⟨⟨(R u39 Z319 39),Z4161,(R u39 Z319 39),(R u39 Z319 39)⟩,(R u56 Z1192 56),Z2179,(R (R Z3229 u94 94) u128 128)⟩,⟨(R (R Z564 u79 79) u107 107),(R (R Z1388 u92 92) u95 95),(R u109 Z2363 109),Z3774⟩,⟨(R Z825 u79 79),(R (R (R Z1653 u92 92) u94 94) u95 95),Z2643,Z3958⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4081 u107 107),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1070,(R u39 Z1971 39),Z2972⟩,⟨Z402,Z1235,Z2235,Z3445⟩,⟨(R Z617 u92 92),Z1411,(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),Z3898⟩,⟨(R u82 Z907 82),(R u34 (R Z1729 u2 2) 34),(R Z2696 u120 120),Z4000⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4102,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1121 82),(R u56 Z2030 56),Z3012⟩,⟨(R u65 Z443 65),Z1273,(R Z2271 u107 107),Z3545⟩,⟨(R u109 Z664 109),(R (R (R Z1473 u31 31) u61 61) u157 157),Z2499,Z3918⟩,⟨Z941,(R u39 Z1764 39),(R Z2750 u125 125),Z4019⟩⟩,⟨⟨⟨Z277,Z4141,Z277,Z277⟩,Z1167,(R u34 Z2122 34),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨Z515,(R u18 Z1305 18),Z2329,Z3639⟩,⟨(R Z723 u94 94),Z1512,(R u98 (R u82 Z2587 82) 98),Z3938⟩,⟨(R u18 Z972 18),(R u98 Z1837 98),(R Z2805 u120 120),(R Z4039 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4064,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1046,(R u98 Z1932 98),Z2947⟩,⟨(R (R Z348 u79 79) u103 103),(R u56 Z1200 56),(R (R (R Z2195 u47 47) u59 59) u171 171),Z3318⟩,⟨(R (R Z588 u16 16) u140 140),(R (R Z1393 u95 95) u123 123),Z2368,Z3813⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R Z1657 u92 92) u95 95) u128 128),Z2647,Z3982⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4088,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1076,(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z2990⟩,⟨Z406,Z1247,Z2241,Z3489⟩,⟨(R u15 Z621 15),Z1415,Z2465,Z3902⟩,⟨(R u82 Z914 82),(R u98 Z1735 98),Z2719,Z4005⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4118 u107 107),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1135,(R (R Z2058 u103 103) u120 120),Z3071⟩,⟨(R u65 Z450 65),Z1282,(R u109 Z2306 109),Z3560⟩,⟨Z681,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2525,Z3923⟩,⟨Z951,(R u34 Z1800 34),(R u56 Z2755 56),Z4025⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4147,(R Z296 u66 66),(R Z296 u66 66)⟩,(R Z1177 u95 95),(R u34 Z2132 34),Z3195⟩,⟨Z522,(R u82 Z1334 82),Z2344,Z3670⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),Z1516,Z2604,Z3943⟩,⟨(R u18 Z985 18),Z1852,(R (R Z2855 u103 103) u120 120),Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4050,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u82 Z1012 82),(R u109 Z1898 109),(R (R (R u56 (R Z2880 u55 55) 56) u64 64) u184 184)⟩,⟨⟨(R u15 Z308 15),Z4152,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1184,(R u98 Z2154 98),(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨(R u15 Z530 15),Z1349,(R Z2354 u45 45),Z3726⟩,⟨Z817,Z1526,(R (R (R Z2620 u55 55) u59 59) u179 179),Z3948⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4071,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1057,(R u98 Z1943 98),(R (R Z2961 u123 123) u125 125)⟩,⟨(R (R Z377 u16 16) u136 136),Z1213,Z2227,Z3325⟩,⟨Z604,Z1401,Z2375,Z3848⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 (R u1 Z1668 1) 34),Z2656,Z3987⟩⟩,⟨⟨⟨Z172,Z4093,Z172,Z172⟩,(R u18 Z1088 18),(R u56 (R u39 Z2017 39) 56),Z2997⟩,⟨(R u1 Z421 1),Z1259,Z2262,Z3498⟩,⟨(R Z643 u45 45),Z1453,(R Z2482 u128 128),Z3910⟩,⟨Z926,(R u98 Z1742 98),Z2727,Z4012⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4133,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R (R Z1154 u31 31) u55 55) u151 151),(R Z2086 u45 45),(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨Z486,Z1288,(R u109 Z2317 109),Z3587⟩,⟨Z704,Z1502,(R u34 (R u18 Z2551 18) 34),(R Z3929 u107 107)⟩,⟨Z962,(R u34 Z1812 34),(R u56 Z2768 56),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4056,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1027,(R u34 Z1910 34),Z2912⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z4157,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,(R u56 Z1189 56),(R u98 Z2163 98),(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨Z546,(R (R (R Z1366 u31 31) u59 59) u155 155),(R u109 Z2359 109),Z3765⟩,⟨Z821,(R (R (R (R Z1629 u16 16) u31 31) u64 64) u160 160),Z2627,Z3954⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4076,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1064,Z1955,Z2968⟩,⟨Z384,Z1225,Z2231,Z3357⟩,⟨(R Z614 u92 92),Z1406,Z2446,Z3868⟩,⟨(R u82 Z902 82),(R u98 (R u65 Z1694 65) 98),Z2681,(R Z3995 u107 107)⟩⟩,⟨⟨⟨Z194,Z4099,Z194,Z194⟩,(R u82 Z1108 82),(R u56 Z2025 56),Z3004⟩,⟨(R u65 Z434 65),Z1265,Z2268,Z3521⟩,⟨(R u109 Z653 109),(R (R (R Z1469 u31 31) u61 61) u157 157),(R Z2486 u128 128),Z3915⟩,⟨Z937,(R u39 Z1752 39),Z2742,Z4016⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4138,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1159,(R Z2114 u107 107),Z3111⟩,⟨(R Z510 u66 66),(R u18 Z1299 18),(R (R u109 Z2326 109) u125 125),Z3632⟩,⟨(R Z720 u94 94),Z1508,(R u98 (R u82 Z2577 82) 98),Z3934⟩,⟨Z967,(R u98 Z1827 98),Z2789,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4060,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1039,(R u34 Z1918 34),(R (R (R Z2934 u59 59) u61 61) u185 185)⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4165,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,Z1196,Z2185,(R u127 Z3260 127)⟩,⟨Z565,(R (R (R Z1389 u92 92) u95 95) u123 123),(R u109 Z2364 109),Z3799⟩,⟨(R Z827 u79 79),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R Z2644 u123 123),Z3959⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4082 u107 107),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1072,(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),Z2977⟩,⟨Z403,Z1236,Z2236,Z3447⟩,⟨Z618,Z1412,(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),Z3899⟩,⟨(R u82 Z909 82),(R u98 Z1730 98),(R Z2699 u120 120),Z4002⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4115 u107 107),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1129,(R u56 Z2031 56),Z3015⟩,⟨(R u65 Z446 65),Z1274,(R Z2273 u107 107),Z3547⟩,⟨(R Z665 u79 79),Z1490,Z2511,Z3920⟩,⟨Z948,(R (R Z1793 u103 103) u107 107),(R Z2751 u125 125),Z4020⟩⟩,⟨⟨⟨Z282,Z4142,Z282,Z282⟩,Z1168,(R u34 Z2125 34),(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨(R u15 Z517 15),(R u18 Z1306 18),Z2341,Z3641⟩,⟨(R u15 Z735 15),Z1513,Z2594,Z3939⟩,⟨(R u18 Z981 18),(R u98 Z1839 98),(R u127 Z2843 127),Z4041⟩⟩⟩,⟨⟨⟨⟨Z88,Z4065,Z88,Z88⟩,Z1048,(R u98 Z1936 98),Z2948⟩,⟨(R (R Z352 u79 79) u103 103),(R u56 Z1202 56),(R (R (R Z2196 u47 47) u59 59) u171 171),Z3319⟩,⟨(R (R Z590 u16 16) u140 140),Z1395,Z2369,Z3816⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R Z1658 u92 92) u94 94) u128 128),(R u56 Z2652 56),Z3983⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4089,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1077 18),Z2011,Z2991⟩,⟨(R u1 Z408 1),Z1248,Z2242,Z3491⟩,⟨Z624,Z1418,Z2466,Z3903⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1736 98),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4006⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4119 u107 107),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1141,(R (R Z2060 u103 103) u120 120),Z3085⟩,⟨(R u65 Z452 65),Z1283,(R u109 Z2309 109),Z3561⟩,⟨(R (R Z694 u16 16) u142 142),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2537,Z3924⟩,⟨Z952,(R u34 Z1801 34),(R u56 Z2756 56),Z4026⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4148,(R Z298 u66 66),(R Z298 u66 66)⟩,(R Z1179 u95 95),(R u34 Z2134 34),Z3196⟩,⟨(R u15 Z524 15),(R (R Z1337 u92 92) u94 94),Z2345,Z3697⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),Z1519,Z2610,Z3944⟩,⟨(R u82 Z997 82),(R u39 Z1855 39),(R u56 Z2871 56),Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4051,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z1021 u92 92),(R Z1901 u103 103),(R (R (R u56 (R Z2881 u55 55) 56) u64 64) u184 184)⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z4153,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,Z1185,(R u98 Z2157 98),(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨(R u15 Z531 15),Z1355,(R u109 Z2356 109),Z3745⟩,⟨Z818,Z1606,Z2621,(R Z3950 u107 107)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4072,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1058,(R u98 Z1944 98),(R (R Z2964 u123 123) u125 125)⟩,⟨(R (R Z378 u16 16) u136 136),Z1214,Z2228,Z3327⟩,⟨Z606,Z1402,Z2381,Z3849⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 (R u1 Z1669 1) 34),(R u56 Z2664 56),Z3988⟩⟩,⟨⟨⟨Z177,Z4094,Z177,Z177⟩,(R u18 Z1089 18),(R u56 (R u39 Z2019 39) 56),Z2998⟩,⟨(R u1 Z423 1),Z1260,Z2265,Z3500⟩,⟨Z650,Z1455,Z2483,Z3911⟩,⟨Z934,(R u98 (R Z1745 u66 66) 98),Z2729,Z4013⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4134,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R (R Z1155 u31 31) u55 55) u151 151),(R Z2089 u45 45),(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨Z495,(R u18 Z1290 18),(R (R u109 Z2323 109) u125 125),Z3602⟩,⟨Z706,Z1503,(R u34 (R u18 Z2557 18) 34),Z3931⟩,⟨Z963,(R u34 Z1813 34),Z2778,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4057,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1032,(R u34 Z1911 34),Z2921⟩,⟨⟨(R u15 Z317 15),Z4159,(R u15 Z317 15),(R u15 Z317 15)⟩,Z1190,Z2172,(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨(R (R Z560 u79 79) u107 107),(R (R (R Z1367 u31 31) u59 59) u155 155),(R u109 Z2361 109),Z3771⟩,⟨Z822,(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),(R Z2641 u123 123),Z3955⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4077,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1065,(R u39 Z1962 39),Z2969⟩,⟨Z400,(R Z1231 u120 120),Z2232,Z3359⟩,⟨(R Z615 u92 92),Z1407,(R (R (R Z2456 u47 47) u64 64) u176 176),Z3895⟩,⟨(R u82 Z903 82),(R u98 (R u65 Z1695 65) 98),Z2682,(R Z3996 u107 107)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4100,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u82 Z1109 82),(R u56 Z2027 56),Z3007⟩,⟨(R u65 Z437 65),Z1267,Z2269,Z3524⟩,⟨(R u109 Z654 109),(R (R (R Z1470 u31 31) u61 61) u157 157),(R Z2487 u128 128),Z3916⟩,⟨Z938,Z1756,(R Z2747 u125 125),Z4017⟩⟩,⟨⟨⟨Z244,Z4139,Z244,Z244⟩,Z1161,Z2117,(R (R Z3118 u123 123) u128 128)⟩,⟨Z512,(R u18 Z1302 18),(R (R u109 Z2327 109) u125 125),Z3633⟩,⟨(R Z721 u94 94),Z1509,(R u98 (R u82 Z2583 82) 98),Z3935⟩,⟨Z970,(R u98 Z1828 98),Z2799,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4062,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1043,(R u34 Z1922 34),(R (R (R Z2935 u59 59) u61 61) u185 185)⟩,⟨⟨Z329,Z4166,Z329,Z329⟩,(R u56 Z1197 56),(R (R (R Z2191 u47 47) u59 59) u171 171),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z575,(R (R (R Z1390 u92 92) u95 95) u123 123),(R u109 Z2365 109),Z3800⟩,⟨Z830,(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R Z2645 u123 123),Z3960⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4085,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1074,(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),Z2978⟩,⟨Z404,Z1239,Z2239,Z3449⟩,⟨(R u15 Z619 15),Z1413,Z2462,Z3900⟩,⟨(R u82 Z910 82),(R u98 Z1731 98),Z2700,Z4003⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4116 u107 107),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1130,Z2052,Z3016⟩,⟨(R u65 Z447 65),Z1277,(R u109 Z2303 109),Z3553⟩,⟨Z671,(R (R Z1494 u94 94) u95 95),Z2512,Z3921⟩,⟨Z949,(R (R Z1794 u103 103) u107 107),(R Z2752 u125 125),Z4021⟩⟩,⟨⟨⟨Z287,Z4143,Z287,Z287⟩,Z1171,(R u34 Z2128 34),Z3177⟩,⟨(R u15 Z518 15),(R u82 Z1322 82),Z2342,Z3661⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),Z1514,Z2597,Z3941⟩,⟨(R u18 Z982 18),(R u98 Z1841 98),(R u127 Z2847 127),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4066,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1051,(R u98 Z1937 98),Z2958⟩,⟨Z353,Z1203,Z2223,Z3321⟩,⟨Z592,Z1398,Z2370,Z3823⟩,⟨(R u18 (R u1 Z840 1) 18),Z1659,(R u56 Z2653 56),Z3984⟩⟩,⟨⟨⟨Z139,Z4090,Z139,Z139⟩,(R u18 Z1081 18),(R u39 Z2013 39),Z2992⟩,⟨(R u1 Z411 1),Z1251,Z2243,Z3493⟩,⟨Z626,Z1420,Z2468,Z3905⟩,⟨Z917,(R u98 Z1737 98),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4007⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4121 u107 107),(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1150 u31 31) u151 151),Z2064,Z3086⟩,⟨Z455,Z1285,(R u109 Z2311 109),Z3581⟩,⟨(R (R Z695 u16 16) u142 142),(R (R Z1498 u94 94) u125 125),Z2538,Z3925⟩,⟨Z953,(R u34 Z1802 34),(R u56 Z2757 56),Z4027⟩⟩,⟨⟨⟨Z300,Z4149,Z300,Z300⟩,(R Z1180 u95 95),(R u98 Z2145 98),Z3197⟩,⟨(R u15 Z525 15),Z1341,Z2348,Z3703⟩,⟨Z814,Z1520,(R (R (R Z2615 u55 55) u59 59) u179 179),Z3945⟩,⟨(R u82 Z999 82),(R u39 Z1868 39),(R u56 Z2872 56),Z4047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4052,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1023,Z1905,(R (R (R u56 (R Z2883 u55 55) 56) u64 64) u184 184)⟩,⟨⟨(R u39 Z310 39),Z4155,(R u39 Z310 39),(R u39 Z310 39)⟩,(R u56 Z1186 56),(R u98 Z2158 98),(R (R Z3224 u125 125) u128 128)⟩,⟨Z532,(R (R (R Z1363 u31 31) u59 59) u155 155),(R u109 Z2357 109),Z3749⟩,⟨Z819,Z1617,Z2623,Z3952⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4073,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1059,(R u98 Z1948 98),Z2965⟩,⟨(R (R Z379 u16 16) u136 136),Z1216,Z2229,Z3328⟩,⟨(R Z612 u92 92),Z1403,(R u127 (R u109 Z2411 109) 127),Z3854⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 (R u65 Z1689 65) 98),(R u56 Z2665 56),Z3990⟩⟩,⟨⟨⟨Z184,Z4097,Z184,Z184⟩,(R u18 Z1094 18),(R u39 Z2020 39),Z3001⟩,⟨(R u1 Z424 1),Z1262,Z2266,Z3505⟩,⟨(R u109 Z651 109),Z1464,(R Z2484 u128 128),Z3912⟩,⟨Z935,Z1746,Z2732,Z4014⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4135,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1156,(R u109 Z2096 109),(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨Z497,(R u18 Z1293 18),(R u109 Z2324 109),Z3604⟩,⟨(R Z718 u94 94),Z1504,(R u34 (R u18 Z2560 18) 34),Z3932⟩,⟨Z964,(R u34 Z1814 34),Z2787,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4058,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1037,(R u34 Z1916 34),Z2922⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z4160,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,(R u56 Z1191 56),Z2174,(R (R Z3228 u94 94) u125 125)⟩,⟨(R (R Z561 u79 79) u107 107),Z1381,(R u109 Z2362 109),Z3773⟩,⟨Z823,(R (R (R (R Z1631 u16 16) u31 31) u64 64) u160 160),(R Z2642 u123 123),Z3956⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4078,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1069,(R u39 Z1965 39),Z2971⟩,⟨Z401,(R Z1234 u120 120),Z2233,Z3417⟩,⟨(R Z616 u92 92),Z1410,(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),Z3896⟩,⟨(R u82 Z906 82),(R u34 Z1719 34),Z2693,Z3999⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4101,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1115 82),(R u56 Z2028 56),Z3010⟩,⟨(R u65 Z440 65),Z1268,(R Z2270 u107 107),Z3525⟩,⟨(R u109 Z663 109),(R (R (R Z1471 u31 31) u61 61) u157 157),Z2488,Z3917⟩,⟨Z940,(R u39 Z1763 39),(R Z2748 u125 125),Z4018⟩⟩,⟨⟨⟨Z275,Z4140,Z275,Z275⟩,Z1162,(R u34 Z2119 34),(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨(R u15 Z513 15),(R u18 Z1303 18),(R (R u109 Z2328 109) u125 125),Z3635⟩,⟨(R Z722 u94 94),Z1510,(R u98 (R u82 Z2586 82) 98),Z3937⟩,⟨(R u18 Z971 18),(R u98 Z1836 98),(R Z2802 u120 120),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4063,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1044,(R u34 Z1923 34),(R (R (R Z2938 u59 59) u61 61) u185 185)⟩,⟨⟨Z332,Z4167,Z332,Z332⟩,Z1199,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3317⟩,⟨(R (R Z587 u16 16) u140 140),(R (R (R Z1392 u92 92) u95 95) u123 123),Z2367,Z3810⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R Z1656 u94 94) u95 95) u128 128),(R Z2646 u123 123),Z3981⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4086,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1075,(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),Z2989⟩,⟨Z405,Z1242,Z2240,Z3488⟩,⟨(R u15 Z620 15),Z1414,Z2463,Z3901⟩,⟨(R u82 Z912 82),(R u98 Z1732 98),Z2707,Z4004⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4117 u107 107),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1132,Z2055,Z3017⟩,⟨(R u65 Z449 65),Z1280,(R u109 Z2304 109),Z3559⟩,⟨Z679,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2513,Z3922⟩,⟨Z950,Z1799,Z2753,(R Z4023 u107 107)⟩⟩,⟨⟨⟨Z288,Z4144,Z288,Z288⟩,(R Z1176 u95 95),(R u34 Z2131 34),Z3194⟩,⟨(R u15 Z519 15),(R u82 Z1323 82),Z2343,Z3665⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),Z1515,Z2598,Z3942⟩,⟨(R u18 Z983 18),Z1850,(R u127 Z2850 127),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z4068 u107 107),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1052,(R u98 Z1938 98),(R (R Z2959 u123 123) u125 125)⟩,⟨(R (R Z374 u16 16) u136 136),Z1210,Z2224,Z3323⟩,⟨Z595,Z1399,Z2371,Z3842⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 (R u1 Z1663 1) 34),(R u56 Z2654 56),Z3985⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4091,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 Z1083 18),(R u56 (R u39 Z2014 39) 56),Z2994⟩,⟨(R u1 Z417 1),Z1254,Z2247,Z3495⟩,⟨(R u15 Z630 15),Z1447,Z2474,(R Z3907 u107 107)⟩,⟨Z922,(R u98 Z1739 98),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4008⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4122 u107 107),(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R (R Z1151 u31 31) u55 55) u151 151),Z2067,Z3087⟩,⟨Z459,Z1286,(R u109 Z2313 109),Z3582⟩,⟨Z698,(R (R Z1499 u95 95) u125 125),Z2539,Z3926⟩,⟨Z960,(R u34 Z1810 34),Z2762,Z4028⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4150,(R u15 Z302 15),(R u15 Z302 15)⟩,(R Z1181 u95 95),(R u98 Z2148 98),(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨Z528,Z1343,Z2349,Z3704⟩,⟨Z815,Z1521,(R (R (R Z2616 u55 55) u59 59) u179 179),Z3946⟩,⟨(R u82 Z1000 82),(R Z1877 u45 45),(R u56 Z2875 56),Z4048⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
